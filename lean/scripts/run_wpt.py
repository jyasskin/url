#!/usr/bin/env python3
"""In-repo caching WPT differential test runner for compiled Lean `url_cli`.

Downloads and caches WPT URL test suites (`urltestdata.json`,
`urltestdata-javascript-only.json`, and `setters_tests.json`) into gitignored
`lean/.cache/wpt/` (or reads from `--wpt-dir` / `WPT_DIR`), validates downloaded
JSON structure before atomic cache writes, and runs all three WPT suites plus
three validation-error regression cases against `lean/.lake/build/bin/url_cli`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any, Callable

LEAN_DIR = Path(__file__).resolve().parent.parent
DEFAULT_CLI = LEAN_DIR / ".lake" / "build" / "bin" / "url_cli"
DEFAULT_CACHE_DIR = LEAN_DIR / ".cache" / "wpt"
WPT_BASE_URL = "https://raw.githubusercontent.com/web-platform-tests/wpt/{ref}/url/resources/{name}"
VALID_REF_RE = re.compile(r"^[A-Za-z0-9._/-]+$")

URL_FIELDS = (
    "href",
    "protocol",
    "username",
    "password",
    "host",
    "hostname",
    "port",
    "pathname",
    "search",
    "hash",
)


def validate_wpt_ref(ref: str) -> str:
    if not ref or ref.startswith("/") or ref.endswith("/") or ".." in ref.split("/") or not VALID_REF_RE.fullmatch(ref):
        raise ValueError(f"Invalid --wpt-ref value: {ref!r}")
    return ref


def to_usvstring(s: str) -> str:
    """Replace lone UTF-16 surrogates with U+FFFD per WebIDL USVString conversion."""
    return s.encode("utf-16-le", "surrogatepass").decode("utf-16-le", "replace")


def validate_urltestdata(data: Any, name: str) -> list[dict[str, Any]]:
    if not isinstance(data, list):
        raise ValueError(f"{name}: expected top-level JSON array, got {type(data).__name__}")
    cases: list[dict[str, Any]] = []
    for item in data:
        if isinstance(item, str):
            continue
        if not isinstance(item, dict) or not isinstance(item.get("input"), str):
            raise ValueError(f"{name}: unexpected entry {item!r}")
        cases.append(item)
    if not cases:
        raise ValueError(f"{name}: parsed zero test cases")
    return cases


def validate_setters(data: Any, name: str) -> dict[str, Any]:
    if not isinstance(data, dict):
        raise ValueError(f"{name}: expected top-level JSON object, got {type(data).__name__}")
    required_keys = {"href", "protocol", "host", "hostname", "port", "pathname", "search", "hash"}
    missing = required_keys - set(data.keys())
    if missing:
        raise ValueError(f"{name}: missing expected setter sections {sorted(missing)}")
    for attr, items in data.items():
        if attr == "comment":
            continue
        if not isinstance(items, list):
            raise ValueError(f"{name}: setter section {attr!r} is not a list")
        for item in items:
            if not (
                isinstance(item, dict)
                and isinstance(item.get("href"), str)
                and isinstance(item.get("new_value"), str)
                and isinstance(item.get("expected"), dict)
            ):
                raise ValueError(f"{name}: malformed setter entry in {attr!r}: {item!r}")
    return data


def download_and_cache(
    url: str,
    dest: Path,
    validator: Callable[[Any, str], Any],
    name: str,
) -> Any:
    dest.parent.mkdir(parents=True, exist_ok=True)
    req = urllib.request.Request(url, headers={"User-Agent": "bikeshed2lean-url-wpt-runner"})
    try:
        with urllib.request.urlopen(req, timeout=60) as resp:
            raw = resp.read()
    except urllib.error.URLError as exc:
        raise RuntimeError(f"Failed to download {url}: {exc}") from exc

    try:
        text = raw.decode("utf-8")
        parsed = json.loads(text)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        preview = raw[:200].decode("utf-8", errors="replace")
        raise RuntimeError(
            f"Downloaded payload from {url} is not valid UTF-8 JSON ({exc}); preview: {preview!r}"
        ) from exc

    validated = validator(parsed, name)

    fd, tmp_name = tempfile.mkstemp(prefix=f".{name}.", suffix=".tmp", dir=dest.parent)
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(raw)
        os.replace(tmp_path, dest)
    except Exception:
        tmp_path.unlink(missing_ok=True)
        raise
    return validated


def load_dataset(
    name: str,
    *,
    wpt_dir: Path | None,
    wpt_ref: str,
    cache_dir: Path,
    refresh: bool,
    validator: Callable[[Any, str], Any],
) -> Any:
    if wpt_dir is not None:
        local_path = wpt_dir / name
        if not local_path.is_file():
            raise FileNotFoundError(f"WPT file not found in --wpt-dir: {local_path}")
        parsed = json.loads(local_path.read_text(encoding="utf-8"))
        return validator(parsed, str(local_path))

    safe_ref = wpt_ref.replace("/", "_")
    cache_path = cache_dir / safe_ref / name
    if not refresh and cache_path.is_file():
        try:
            parsed = json.loads(cache_path.read_text(encoding="utf-8"))
            return validator(parsed, str(cache_path))
        except (UnicodeDecodeError, json.JSONDecodeError, ValueError):
            # Re-fetch if a previously cached file is corrupt.
            pass

    url = WPT_BASE_URL.format(ref=wpt_ref, name=name)
    return download_and_cache(url, cache_path, validator, name)


def run_cli(cli_path: Path, requests: list[dict[str, Any]]) -> list[dict[str, Any]]:
    payload = json.dumps(requests, ensure_ascii=False)
    proc = subprocess.run(
        [str(cli_path)],
        input=payload,
        text=True,
        capture_output=True,
        check=True,
    )
    out = json.loads(proc.stdout)
    if not isinstance(out, list) or len(out) != len(requests):
        raise RuntimeError(f"Unexpected url_cli response count: got {len(out) if isinstance(out, list) else type(out)}")
    return out


def test_parse_dataset(
    cli_path: Path,
    label: str,
    cases: list[dict[str, Any]],
    *,
    usv: bool,
) -> bool:
    requests: list[dict[str, Any]] = []
    for case in cases:
        inp = to_usvstring(case["input"]) if usv else case["input"]
        base = case.get("base")
        if base is not None and usv:
            base = to_usvstring(base)
        requests.append({"input": inp, "base": base})

    outputs = run_cli(cli_path, requests)
    mismatches: list[tuple[Any, ...]] = []
    failed_cases = 0
    for idx, (exp, got) in enumerate(zip(cases, outputs)):
        exp_fail = bool(exp.get("failure", False))
        got_fail = bool(got["failure"])
        if exp_fail != got_fail:
            failed_cases += 1
            mismatches.append((idx, exp["input"], exp.get("base"), "failure", exp_fail, got_fail))
            continue
        if not exp_fail:
            case_bad = False
            for field in URL_FIELDS:
                if field in exp and exp[field] != got[field]:
                    case_bad = True
                    mismatches.append((idx, exp["input"], exp.get("base"), field, exp[field], got[field]))
            if case_bad:
                failed_cases += 1

    print(f"[bikeshed2lean-url] WPT {label}: {len(cases) - failed_cases}/{len(cases)} passed, mismatches={len(mismatches)}")
    for mismatch in mismatches[:10]:
        print("  MISMATCH:", mismatch)
    return not mismatches


def test_setters(cli_path: Path, setter_data: dict[str, Any]) -> bool:
    cases: list[tuple[str, dict[str, Any]]] = []
    requests: list[dict[str, Any]] = []
    for attr, items in setter_data.items():
        if attr == "comment":
            continue
        for item in items:
            cases.append((attr, item))
            requests.append({
                "input": item["href"],
                "setter": attr,
                "newValue": item["new_value"],
            })

    outputs = run_cli(cli_path, requests)
    mismatches: list[tuple[Any, ...]] = []
    failed_cases = 0
    for idx, ((attr, item), got) in enumerate(zip(cases, outputs)):
        if got["failure"]:
            failed_cases += 1
            mismatches.append((idx, attr, item["href"], item["new_value"], "failure", got["errors"]))
            continue
        case_bad = False
        for key, exp_val in item["expected"].items():
            if got.get(key) != exp_val:
                case_bad = True
                mismatches.append((idx, attr, item["href"], item["new_value"], key, exp_val, got.get(key)))
        if case_bad:
            failed_cases += 1

    print(f"[bikeshed2lean-url] WPT setters_tests.json: {len(cases) - failed_cases}/{len(cases)} passed, mismatches={len(mismatches)}")
    for mismatch in mismatches[:10]:
        print("  SETTER MISMATCH:", mismatch)
    return not mismatches


def test_regression_cases(cli_path: Path) -> bool:
    cases = [
        {
            "request": {"input": "https://\ufeff1.2.3.4/", "base": None},
            "expect_failure": False,
            "expect_href": "https://1.2.3.4/",
            "expect_errors": ["IPv4-non-ASCII-input"],
        },
        {
            "request": {"input": "https://example.com/././foo", "base": None},
            "expect_failure": False,
            "expect_href": "https://example.com/foo",
            "expect_errors": [],
        },
        {
            "request": {"input": "#frag", "base": None},
            "expect_failure": True,
            "expect_href": None,
            "expect_errors": ["missing-scheme-non-relative-URL"],
        },
    ]
    outputs = run_cli(cli_path, [c["request"] for c in cases])
    ok = True
    for case, got in zip(cases, outputs):
        if case["expect_failure"]:
            if not got["failure"] or got["errors"] != case["expect_errors"]:
                print("[bikeshed2lean-url] REGRESSION FAIL:", case, got)
                ok = False
        else:
            if got["failure"] or got["href"] != case["expect_href"] or got["errors"] != case["expect_errors"]:
                print("[bikeshed2lean-url] REGRESSION FAIL:", case, got)
                ok = False
    print(f"[bikeshed2lean-url] Gap regression checks: {'PASS' if ok else 'FAIL'}")
    return ok


def main() -> None:
    env_wpt_dir = os.environ.get("WPT_DIR")
    parser = argparse.ArgumentParser(description="Run cached WPT URL tests against url_cli.")
    parser.add_argument("--cli", type=Path, default=DEFAULT_CLI, help="Path to url_cli executable")
    parser.add_argument(
        "--wpt-ref",
        default=os.environ.get("WPT_REF", "master"),
        help="Git ref in web-platform-tests/wpt (default: WPT_REF or 'master')",
    )
    parser.add_argument(
        "--wpt-dir",
        type=Path,
        default=Path(env_wpt_dir) if env_wpt_dir else None,
        help="Optional local directory containing WPT JSON files (skips download)",
    )
    parser.add_argument(
        "--cache-dir",
        type=Path,
        default=DEFAULT_CACHE_DIR,
        help="Cache directory for downloaded WPT JSON files",
    )
    parser.add_argument(
        "--refresh",
        action="store_true",
        help="Re-download WPT files even if cached",
    )
    args = parser.parse_args()

    wpt_ref = validate_wpt_ref(args.wpt_ref)
    if not args.cli.is_file():
        print(f"ERROR: url_cli binary not found: {args.cli}", file=sys.stderr)
        sys.exit(1)

    cases_main = load_dataset(
        "urltestdata.json",
        wpt_dir=args.wpt_dir,
        wpt_ref=wpt_ref,
        cache_dir=args.cache_dir,
        refresh=args.refresh,
        validator=validate_urltestdata,
    )
    cases_js = load_dataset(
        "urltestdata-javascript-only.json",
        wpt_dir=args.wpt_dir,
        wpt_ref=wpt_ref,
        cache_dir=args.cache_dir,
        refresh=args.refresh,
        validator=validate_urltestdata,
    )
    setter_data = load_dataset(
        "setters_tests.json",
        wpt_dir=args.wpt_dir,
        wpt_ref=wpt_ref,
        cache_dir=args.cache_dir,
        refresh=args.refresh,
        validator=validate_setters,
    )

    ok_main = test_parse_dataset(args.cli, "urltestdata.json", cases_main, usv=False)
    ok_js = test_parse_dataset(args.cli, "urltestdata-javascript-only.json", cases_js, usv=True)
    ok_reg = test_regression_cases(args.cli)
    ok_set = test_setters(args.cli, setter_data)

    if not (ok_main and ok_js and ok_reg and ok_set):
        sys.exit(1)
    print("ALL WPT DIFFERENTIAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
