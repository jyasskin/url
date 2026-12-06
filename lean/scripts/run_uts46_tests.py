#!/usr/bin/env python3
"""In-repo caching UTS #46 differential test runner for compiled Lean `uts46_tests`.

Downloads and caches Unicode 18.0.0 `IdnaTestV2.txt` and WPT `toascii.json`
into gitignored `lean/.cache/uts46/` (or reads from `--unicode-dir` / `--wpt-dir`
/ `UNICODE_DIR` / `WPT_DIR`), validates downloaded payloads before atomic cache
writes, and runs `lean/.lake/build/bin/uts46_tests`.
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
from typing import Callable

LEAN_DIR = Path(__file__).resolve().parent.parent
DEFAULT_BIN = LEAN_DIR / ".lake" / "build" / "bin" / "uts46_tests"
DEFAULT_CACHE_DIR = LEAN_DIR / ".cache" / "uts46"
IDNA_TEST_V2_URL = "https://www.unicode.org/Public/18.0.0/idna/IdnaTestV2.txt"
TOASCII_URL = "https://raw.githubusercontent.com/web-platform-tests/wpt/{ref}/url/resources/toascii.json"
VALID_REF_RE = re.compile(r"^[A-Za-z0-9._/-]+$")


def validate_wpt_ref(ref: str) -> str:
    if not ref or ref.startswith("/") or ref.endswith("/") or ".." in ref.split("/") or not VALID_REF_RE.fullmatch(ref):
        raise ValueError(f"Invalid --wpt-ref value: {ref!r}")
    return ref


def validate_idna_test_v2(raw: bytes, label: str) -> None:
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValueError(f"{label}: invalid UTF-8 ({exc})") from exc
    if "# IdnaTestV2.txt" not in text or "# Version: 18.0.0" not in text:
        preview = text[:200]
        raise ValueError(f"{label}: missing Unicode 18.0.0 IdnaTestV2 header; preview: {preview!r}")
    data_lines = 0
    for line in text.splitlines():
        code = line.split("#", 1)[0].strip()
        if code and len(code.split(";")) >= 5:
            data_lines += 1
    if data_lines < 1000:
        raise ValueError(f"{label}: expected >= 1000 IdnaTestV2 test lines, found {data_lines}")


def validate_toascii_json(raw: bytes, label: str) -> None:
    try:
        parsed = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        preview = raw[:200].decode("utf-8", errors="replace")
        raise ValueError(f"{label}: invalid UTF-8 JSON ({exc}); preview: {preview!r}") from exc
    if not isinstance(parsed, list):
        raise ValueError(f"{label}: expected top-level JSON array, got {type(parsed).__name__}")
    cases = 0
    for item in parsed:
        if isinstance(item, str):
            continue
        if not (isinstance(item, dict) and isinstance(item.get("input"), str) and "output" in item):
            raise ValueError(f"{label}: malformed toascii.json entry {item!r}")
        cases += 1
    if cases == 0:
        raise ValueError(f"{label}: parsed zero toascii.json test cases")


def download_and_cache(
    url: str,
    dest: Path,
    validator: Callable[[bytes, str], None],
    name: str,
) -> Path:
    dest.parent.mkdir(parents=True, exist_ok=True)
    req = urllib.request.Request(url, headers={"User-Agent": "bikeshed2lean-uts46-runner"})
    try:
        with urllib.request.urlopen(req, timeout=60) as resp:
            raw = resp.read()
    except urllib.error.URLError as exc:
        raise RuntimeError(f"Failed to download {url}: {exc}") from exc

    validator(raw, url)

    fd, tmp_name = tempfile.mkstemp(prefix=f".{name}.", suffix=".tmp", dir=dest.parent)
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(raw)
        os.replace(tmp_path, dest)
    except Exception:
        tmp_path.unlink(missing_ok=True)
        raise
    return dest


def resolve_idna_test_v2(
    *,
    unicode_dir: Path | None,
    cache_dir: Path,
    refresh: bool,
) -> Path:
    if unicode_dir is not None:
        for cand in (unicode_dir / "idna" / "IdnaTestV2.txt", unicode_dir / "IdnaTestV2.txt"):
            if cand.is_file():
                validate_idna_test_v2(cand.read_bytes(), str(cand))
                return cand
        raise FileNotFoundError(
            f"IdnaTestV2.txt not found under --unicode-dir {unicode_dir}"
        )

    cache_path = cache_dir / "IdnaTestV2.txt"
    if not refresh and cache_path.is_file():
        try:
            validate_idna_test_v2(cache_path.read_bytes(), str(cache_path))
            return cache_path
        except ValueError:
            pass

    return download_and_cache(IDNA_TEST_V2_URL, cache_path, validate_idna_test_v2, "IdnaTestV2.txt")


def resolve_toascii_json(
    *,
    wpt_dir: Path | None,
    wpt_ref: str,
    cache_dir: Path,
    refresh: bool,
) -> Path:
    if wpt_dir is not None:
        local_path = wpt_dir / "toascii.json"
        if not local_path.is_file():
            raise FileNotFoundError(f"toascii.json not found in --wpt-dir: {local_path}")
        validate_toascii_json(local_path.read_bytes(), str(local_path))
        return local_path

    safe_ref = wpt_ref.replace("/", "_")
    cache_path = cache_dir / safe_ref / "toascii.json"
    if not refresh and cache_path.is_file():
        try:
            validate_toascii_json(cache_path.read_bytes(), str(cache_path))
            return cache_path
        except ValueError:
            pass

    url = TOASCII_URL.format(ref=wpt_ref)
    return download_and_cache(url, cache_path, validate_toascii_json, "toascii.json")


def main() -> None:
    env_unicode_dir = os.environ.get("UNICODE_DIR")
    env_wpt_dir = os.environ.get("WPT_DIR")
    parser = argparse.ArgumentParser(description="Run cached Unicode 18.0.0 + WPT UTS #46 tests.")
    parser.add_argument("--bin", type=Path, default=DEFAULT_BIN, help="Path to uts46_tests executable")
    parser.add_argument(
        "--unicode-dir",
        type=Path,
        default=Path(env_unicode_dir) if env_unicode_dir else None,
        help="Optional local Unicode 18.0.0 directory containing idna/IdnaTestV2.txt",
    )
    parser.add_argument(
        "--wpt-dir",
        type=Path,
        default=Path(env_wpt_dir) if env_wpt_dir else None,
        help="Optional local directory containing WPT toascii.json",
    )
    parser.add_argument(
        "--wpt-ref",
        default=os.environ.get("WPT_REF", "master"),
        help="Git ref in web-platform-tests/wpt for toascii.json (default: WPT_REF or 'master')",
    )
    parser.add_argument(
        "--cache-dir",
        type=Path,
        default=DEFAULT_CACHE_DIR,
        help="Cache directory for downloaded UTS #46 test files",
    )
    parser.add_argument(
        "--refresh",
        action="store_true",
        help="Re-download test files even if cached",
    )
    args = parser.parse_args()

    wpt_ref = validate_wpt_ref(args.wpt_ref)
    if not args.bin.is_file():
        print(f"ERROR: uts46_tests binary not found: {args.bin}", file=sys.stderr)
        sys.exit(1)

    idna_path = resolve_idna_test_v2(
        unicode_dir=args.unicode_dir,
        cache_dir=args.cache_dir,
        refresh=args.refresh,
    )
    toascii_path = resolve_toascii_json(
        wpt_dir=args.wpt_dir,
        wpt_ref=wpt_ref,
        cache_dir=args.cache_dir,
        refresh=args.refresh,
    )

    proc = subprocess.run([str(args.bin), str(idna_path), str(toascii_path)], check=False)
    sys.exit(proc.returncode)


if __name__ == "__main__":
    main()
