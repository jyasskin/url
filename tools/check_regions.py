#!/usr/bin/env python3
"""Generate and verify auto-linked Bikeshed `.inc` fragments from `lean/URL/Spec/*.lean`.

Modes:
- Default check mode (`python3 tools/check_regions.py [root]`):
  1. Verify all `-- #region <id>` .. `-- #endregion <id>` markers in `lean/URL/Spec/*.lean`
     are properly paired, unique, and have non-empty bodies (`lo < hi`).
  2. Reject any remaining `<pre class="include-code">` blocks in `url.bs`.
  3. Verify every `<pre class="include">` block in `url.bs` points to
     `lean/includes/<region-id>.inc` for a known region, and all regions are included.
  4. Verify `lean/includes/` contains exactly the expected `.inc` files matching the
     freshly generated auto-linked HTML byte-for-byte.
- Write mode (`python3 tools/check_regions.py --write [root]`):
  Re-render all `lean/includes/<region-id>.inc` files and remove stale `.inc` files.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import html
from pathlib import Path
import re
import sys


REGION_RE = re.compile(r"^\s*--\s*#(end)?region\s+(\S+)\s*$")
INCLUDE_CODE_RE = re.compile(r'<pre\b[^>]*\bclass=(?:"include-code"|include-code(?=[\s>]))')
INCLUDE_BLOCK_RE = re.compile(
    r'<pre\s+class=(?:"include"|include)>\s*(.*?)\s*</pre>',
    re.DOTALL,
)
RAW_INCLUDE_TAG_RE = re.compile(r'<pre\b[^>]*\bclass=(?:"include"|include(?=[\s>]))')
CHAR_LIT_RE = re.compile(
    r"'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|U[0-9A-Fa-f]{8}|.))'"
)

# All 47 StepM/driver identifiers linked with `<a for="StepM">...</a>` inside URLParser.lean regions.
# Note: `StepAction` and `setBuffer` are intentionally omitted (internal, 0 included uses).
STEPM_IDENTIFIERS: frozenset[str] = frozenset(
    {
        # Core/driver (5)
        "ParserState",
        "URLMachineState",
        "StepM",
        "preprocessInputWith",
        "runMachineFuel",
        # Control flow (8)
        "stay",
        "transitionTo",
        "reconsumeIn",
        "skipOneTo",
        "rewindBufferTo",
        "startOverIn",
        "finish",
        "fail",
        # Errors (1)
        "validationError",
        # Accessors/mutators (28)
        "getURL",
        "setURL",
        "modifyURL",
        "getBuffer",
        "getBufferString",
        "clearBuffer",
        "appendBuffer",
        "appendBufferStr",
        "getAtSignSeen",
        "setAtSignSeen",
        "getInsideBrackets",
        "setInsideBrackets",
        "getPasswordTokenSeen",
        "setPasswordTokenSeen",
        "setScheme",
        "setHost",
        "setPort",
        "setQuery",
        "setFragment",
        "setPath",
        "setOpaquePath",
        "shortenURLPath",
        "appendPathSegment",
        "appendOpaquePath",
        "appendQuery",
        "appendFragment",
        "copyAuthorityFrom",
        "copyAuthorityPathQueryFrom",
        # Domain helpers (5)
        "remainingStartsWith",
        "remainingStartsWithDoubleSlash",
        "parseHostOrFail",
        "validateURLUnit",
        "encodeQueryForScheme",
    }
)

# All 21 dot-prefixed ParserState constructors linked inside URLParser.lean regions.
PARSER_STATE_LINKS: dict[str, str] = {
    "schemeStart": "scheme start state",
    "scheme": "scheme state",
    "noScheme": "no scheme state",
    "specialRelativeOrAuthority": "special relative or authority state",
    "pathOrAuthority": "path or authority state",
    "relative": "relative state",
    "relativeSlash": "relative slash state",
    "specialAuthoritySlashes": "special authority slashes state",
    "specialAuthorityIgnoreSlashes": "special authority ignore slashes state",
    "authority": "authority state",
    "host": "host state",
    "hostname": "hostname state",
    "port": "port state",
    "file": "file state",
    "fileSlash": "file slash state",
    "fileHost": "file host state",
    "pathStart": "path start state",
    "path": "path state",
    "opaquePath": "opaque path state",
    "query": "query state",
    "fragment": "fragment state",
}


@dataclass(frozen=True)
class SpecRegion:
    name: str
    rel_path: str
    lo: int
    hi: int
    body: str


def is_ascii_ident_cont(ch: str) -> bool:
    return ("A" <= ch <= "Z") or ("a" <= ch <= "z") or ("0" <= ch <= "9") or ch in ("_", "'")


def is_ident_start(ch: str) -> bool:
    return ch.isalpha() or ch == "_"


def is_ident_cont(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def load_validation_error_map(types_path: Path) -> tuple[dict[str, str], list[str]]:
    """Read `ValidationError` constructors and `ValidationError.toSpecName` from `Types.lean`."""
    if not types_path.is_file():
        return {}, [f"Missing Types.lean at {types_path}"]

    lines = types_path.read_text(encoding="utf-8").splitlines()
    ctors: list[str] = []
    in_inductive = False
    for line in lines:
        if re.match(r"^\s*inductive\s+ValidationError\s+where\b", line):
            in_inductive = True
            continue
        if in_inductive:
            if re.match(r"^\s*deriving\b", line):
                break
            m = re.match(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_']*)\s*$", line)
            if m:
                ctors.append(m.group(1))

    spec_map: dict[str, str] = {}
    in_to_spec = False
    for line in lines:
        if re.match(r"^\s*def\s+ValidationError\.toSpecName\b", line):
            in_to_spec = True
            continue
        if in_to_spec:
            m = re.match(r'^\s*\|\s*\.([A-Za-z_][A-Za-z0-9_\']*)\s*=>\s*"([^"]+)"\s*$', line)
            if m:
                spec_map[m.group(1)] = m.group(2)
            elif line.strip() and not line.lstrip().startswith("--"):
                break

    errors: list[str] = []
    if not ctors:
        errors.append(f"{types_path}: failed to parse `inductive ValidationError` constructors")
    if set(ctors) != set(spec_map.keys()):
        missing = sorted(set(ctors) - set(spec_map.keys()))
        extra = sorted(set(spec_map.keys()) - set(ctors))
        errors.append(
            f"{types_path}: ValidationError mismatch between inductive ({len(ctors)}) and toSpecName ({len(spec_map)}); missing={missing}, extra={extra}"
        )
    return spec_map, errors


def parse_spec_regions(spec_dir: Path) -> tuple[dict[str, SpecRegion], list[str]]:
    errors: list[str] = []
    regions: dict[str, SpecRegion] = {}

    lean_files = sorted(spec_dir.glob("*.lean"))
    if not lean_files:
        errors.append(f"No .lean files found under {spec_dir}")
        return regions, errors

    for path in lean_files:
        rel_path = f"lean/URL/Spec/{path.name}"
        lines = path.read_text(encoding="utf-8").splitlines()
        starts: dict[str, int] = {}
        for lineno, line in enumerate(lines, 1):
            match = REGION_RE.match(line)
            if not match:
                continue
            is_end, name = bool(match.group(1)), match.group(2)
            if not is_end:
                if name in starts:
                    errors.append(f"{rel_path}:{lineno}: duplicate region start `{name}`")
                else:
                    starts[name] = lineno
            else:
                if name not in starts:
                    errors.append(f"{rel_path}:{lineno}: unmatched `#endregion {name}`")
                    continue
                start_line = starts.pop(name)
                lo = start_line + 1
                hi = lineno - 1
                if not (lo < hi):
                    errors.append(
                        f"{rel_path}:{start_line}-{lineno}: region `{name}` has invalid body span {lo}-{hi} (requires lo < hi)"
                    )
                    continue
                if name in regions:
                    errors.append(
                        f"{rel_path}:{start_line}: duplicate region name `{name}` (already in {regions[name].rel_path})"
                    )
                    continue
                body = "\n".join(lines[lo - 1 : hi])
                regions[name] = SpecRegion(
                    name=name,
                    rel_path=rel_path,
                    lo=lo,
                    hi=hi,
                    body=body,
                )
        for unclosed, start_line in sorted(starts.items()):
            errors.append(f"{rel_path}:{start_line}: unclosed `#region {unclosed}`")

    return regions, errors


def scan_ident(code: str, pos: int) -> int:
    n = len(code)
    j = pos + 1
    while j < n and is_ident_cont(code[j]):
        j += 1
    return j


def link_lean_code(code: str, is_url_parser: bool, validation_errors: dict[str, str]) -> str:
    """Safely tokenize Lean source and wrap spec links while escaping `&`, `<`, `>`."""
    out: list[str] = []
    i = 0
    n = len(code)

    while i < n:
        # 1. Nested /- ... -/ block comments (including /-- ... -/ docstrings).
        if code.startswith("/-", i):
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if code.startswith("/-", j):
                    depth += 1
                    j += 2
                elif code.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            out.append(html.escape(code[i:j], quote=False))
            i = j
            continue

        # 2. Single-line -- ... comments.
        if code.startswith("--", i):
            j = code.find("\n", i)
            if j == -1:
                j = n
            out.append(html.escape(code[i:j], quote=False))
            i = j
            continue

        # 3. String literals "..." with backslash escapes.
        if code[i] == '"':
            j = i + 1
            while j < n:
                if code[j] == "\\" and j + 1 < n:
                    j += 2
                elif code[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            out.append(html.escape(code[i:j], quote=False))
            i = j
            continue

        # 4. Character literals '...' when not immediately preceded by an identifier character.
        if code[i] == "'" and (i == 0 or not is_ascii_ident_cont(code[i - 1])):
            m_char = CHAR_LIT_RE.match(code, i)
            if m_char:
                out.append(html.escape(m_char.group(0), quote=False))
                i = m_char.end()
                continue

        # 5. Numeric literals (avoid splitting hex literals such as `0x7F`).
        if code[i].isdigit() and (i == 0 or not is_ascii_ident_cont(code[i - 1])):
            j = i + 1
            while j < n and is_ascii_ident_cont(code[j]):
                j += 1
            out.append(html.escape(code[i:j], quote=False))
            i = j
            continue

        # 6. Identifiers, `ValidationError.<ctor>`, and record projections `ident.<field>`.
        if is_ident_start(code[i]):
            j = scan_ident(code, i)
            ident = code[i:j]

            # Check qualified constructor `ValidationError.<ctor>`.
            if (
                ident == "ValidationError"
                and j + 1 < n
                and code[j] == "."
                and is_ident_start(code[j + 1])
            ):
                k = scan_ident(code, j + 1)
                ctor = code[j + 1 : k]
                if ctor in validation_errors:
                    lt = html.escape(validation_errors[ctor], quote=True)
                    text = html.escape(f"ValidationError.{ctor}", quote=False)
                    out.append(f'<a lt="{lt}">{text}</a>')
                    i = k
                    continue

            if is_url_parser and ident in STEPM_IDENTIFIERS:
                out.append(f'<a for="StepM">{html.escape(ident, quote=False)}</a>')
            else:
                out.append(html.escape(ident, quote=False))

            # Consume any chained field projection `.field` verbatim so record fields are never mislinked.
            while j + 1 < n and code[j] == "." and is_ident_start(code[j + 1]):
                k = scan_ident(code, j + 1)
                out.append(html.escape(code[j:k], quote=False))
                j = k

            i = j
            continue

        # 7. Standalone dot-prefixed constructors (not preceded by [A-Za-z0-9_']).
        if (
            code[i] == "."
            and i + 1 < n
            and is_ident_start(code[i + 1])
            and (i == 0 or not is_ascii_ident_cont(code[i - 1]))
        ):
            j = scan_ident(code, i + 1)
            ctor = code[i + 1 : j]
            if ctor in validation_errors:
                lt = html.escape(validation_errors[ctor], quote=True)
                out.append(f'<a lt="{lt}">.{html.escape(ctor, quote=False)}</a>')
            elif is_url_parser and ctor in PARSER_STATE_LINKS:
                lt = html.escape(PARSER_STATE_LINKS[ctor], quote=True)
                out.append(f'<a for="basic URL parser" lt="{lt}">.{html.escape(ctor, quote=False)}</a>')
            else:
                out.append(html.escape("." + ctor, quote=False))
            i = j
            continue

        # 8. Everything else verbatim (HTML-escaped).
        out.append(html.escape(code[i], quote=False))
        i += 1

    return "".join(out)


def render_include_html(region: SpecRegion, validation_errors: dict[str, str]) -> str:
    is_url_parser = region.rel_path.endswith("/URLParser.lean")
    linked = link_lean_code(region.body, is_url_parser=is_url_parser, validation_errors=validation_errors)
    return f'<pre class="highlight" data-language="lean">{linked}\n</pre>\n'


def write_includes(root: Path) -> tuple[int, list[str]]:
    spec_dir = root / "lean" / "URL" / "Spec"
    includes_dir = root / "lean" / "includes"

    validation_errors, ve_errors = load_validation_error_map(spec_dir / "Types.lean")
    regions, reg_errors = parse_spec_regions(spec_dir)
    errors = ve_errors + reg_errors
    if errors:
        return 0, errors

    includes_dir.mkdir(parents=True, exist_ok=True)
    expected_names = {f"{name}.inc" for name in regions}

    # Remove any stale `.inc` files in `lean/includes/`.
    for existing in includes_dir.iterdir():
        if existing.is_file() and existing.suffix == ".inc" and existing.name not in expected_names:
            existing.unlink()

    for name, region in sorted(regions.items()):
        target = includes_dir / f"{name}.inc"
        content = render_include_html(region, validation_errors)
        target.write_text(content, encoding="utf-8")

    return len(regions), []


def check_all(root: Path) -> tuple[int, int, list[str]]:
    spec_dir = root / "lean" / "URL" / "Spec"
    includes_dir = root / "lean" / "includes"
    url_bs = root / "url.bs"

    validation_errors, ve_errors = load_validation_error_map(spec_dir / "Types.lean")
    regions, reg_errors = parse_spec_regions(spec_dir)
    errors = ve_errors + reg_errors

    if not url_bs.is_file():
        errors.append(f"Missing spec file: {url_bs}")
        return 0, len(regions), errors

    text = url_bs.read_text(encoding="utf-8")

    # 2. Reject any remaining <pre class="include-code"> blocks in url.bs.
    for m in INCLUDE_CODE_RE.finditer(text):
        bs_line = text[: m.start()].count("\n") + 1
        errors.append(
            f"url.bs:{bs_line}: legacy `<pre class=\"include-code\">` block must be replaced with `<pre class=\"include\">`"
        )

    # 3. Verify every <pre class="include"> block in url.bs points to lean/includes/<region-id>.inc.
    raw_include_count = len(RAW_INCLUDE_TAG_RE.findall(text))
    blocks = list(INCLUDE_BLOCK_RE.finditer(text))
    if len(blocks) != raw_include_count:
        errors.append(
            f"url.bs: found {raw_include_count} include <pre> tags, but only {len(blocks)} matched `<pre class=\"include\">...</pre>`"
        )

    included_regions: set[str] = set()
    for match in blocks:
        bs_line = text[: match.start()].count("\n") + 1
        fields: dict[str, str] = {}
        for raw_line in match.group(1).splitlines():
            stripped = raw_line.strip()
            if not stripped:
                continue
            if ":" not in stripped:
                errors.append(f"url.bs:{bs_line}: malformed include line `{stripped}`")
                continue
            key, val = stripped.split(":", 1)
            fields[key.strip().lower()] = val.strip()

        rel_path = fields.get("path", "")
        if not rel_path:
            errors.append(f"url.bs:{bs_line}: include block missing `path:`")
            continue

        m_inc = re.fullmatch(r"lean/includes/([A-Za-z0-9._-]+)\.inc", rel_path)
        if not m_inc:
            errors.append(
                f"url.bs:{bs_line}: include path `{rel_path}` must match `lean/includes/<region-id>.inc`"
            )
            continue

        region_id = m_inc.group(1)
        if region_id not in regions:
            errors.append(
                f"url.bs:{bs_line}: include path `{rel_path}` references unknown Lean region `{region_id}`"
            )
            continue

        included_regions.add(region_id)

    missing_regions = sorted(set(regions.keys()) - included_regions)
    for name in missing_regions:
        reg = regions[name]
        errors.append(f"{reg.rel_path}:{reg.lo - 1}: normative region `{name}` is NOT included in url.bs")

    # 4. Verify lean/includes/ contains exactly the expected .inc files matching freshly generated HTML byte-for-byte.
    if not includes_dir.is_dir():
        errors.append(
            f"Missing directory `lean/includes/` — run `python3 tools/check_regions.py --write` to generate include files."
        )
        return len(blocks), len(regions), errors

    expected_files = {f"{name}.inc": name for name in regions}
    actual_entries = sorted(includes_dir.iterdir(), key=lambda p: p.name)
    actual_names = {p.name for p in actual_entries if p.is_file()}

    for entry in actual_entries:
        if not entry.is_file():
            errors.append(
                f"lean/includes/{entry.name}: unexpected non-file entry — run `python3 tools/check_regions.py --write`."
            )
        elif entry.name not in expected_files:
            errors.append(
                f"lean/includes/{entry.name}: unexpected or stale include file — run `python3 tools/check_regions.py --write`."
            )

    for fname, name in sorted(expected_files.items()):
        target = includes_dir / fname
        if fname not in actual_names:
            errors.append(
                f"lean/includes/{fname}: missing generated include file — run `python3 tools/check_regions.py --write`."
            )
            continue
        expected_bytes = render_include_html(regions[name], validation_errors).encode("utf-8")
        actual_bytes = target.read_bytes()
        if actual_bytes != expected_bytes:
            errors.append(
                f"lean/includes/{fname}: out of sync with `{regions[name].rel_path}` region `{name}` ({regions[name].lo}-{regions[name].hi}) — run `python3 tools/check_regions.py --write`."
            )

    return len(blocks), len(regions), errors


def main() -> int:
    default_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(
        description="Generate and verify auto-linked Bikeshed `.inc` fragments from Lean Spec regions."
    )
    parser.add_argument(
        "--write",
        action="store_true",
        help="Generate/update `lean/includes/<region-id>.inc` files and remove stale `.inc` files.",
    )
    parser.add_argument("root", nargs="?", type=Path, default=default_root, help="Workspace root directory")
    args = parser.parse_args()
    root = args.root.resolve()

    if args.write:
        num_written, errors = write_includes(root)
        if errors:
            print(f"FAIL: {len(errors)} region generation error(s):", file=sys.stderr)
            for err in errors:
                print(f"  - {err}", file=sys.stderr)
            return 1
        print(f"OK: wrote {num_written} .inc file(s) under lean/includes/ from {num_written} Lean Spec regions.")
        return 0

    num_blocks, num_regions, errors = check_all(root)
    if errors:
        print(f"FAIL: {len(errors)} region check error(s):", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    print(
        f"OK: verified {num_blocks} <pre class=\"include\"> block(s) and {num_regions}/{num_regions} synced lean/includes/*.inc files."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
