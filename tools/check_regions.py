#!/usr/bin/env python3
"""Verify `<pre class="include-code">` regions in `url.bs` match `lean/URL/Spec/*.lean`.

Checks:
1. Every `-- #region <id>` .. `-- #endregion <id>` pair in `lean/URL/Spec/*.lean` is properly
   paired, non-empty, and yields `lo < hi` where `lo = region_start + 1` and `hi = region_end - 1`.
2. Every `<pre class="include-code">` block in `url.bs` points to an existing file in
   `lean/URL/Spec/`, specifies `highlight: lean`, and specifies `show: lo-hi` (`lo < hi`)
   matching an exact `-- #region <id>` .. `-- #endregion <id>` body `(R+1)-(E-1)`.
3. Every normative region defined in `lean/URL/Spec/*.lean` is included in `url.bs` at least once.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys


REGION_RE = re.compile(r"^\s*--\s*#(end)?region\s+(\S+)\s*$")
INCLUDE_BLOCK_RE = re.compile(
    r'<pre\s+class="include-code">\s*(.*?)\s*</pre>',
    re.DOTALL,
)


def parse_spec_regions(spec_dir: Path) -> tuple[dict[tuple[str, int, int], str], dict[str, tuple[str, int, int]], list[str]]:
    errors: list[str] = []
    by_span: dict[tuple[str, int, int], str] = {}
    by_name: dict[str, tuple[str, int, int]] = {}

    lean_files = sorted(spec_dir.glob("*.lean"))
    if not lean_files:
        errors.append(f"No .lean files found under {spec_dir}")
        return by_span, by_name, errors

    for path in lean_files:
        rel_path = f"lean/URL/Spec/{path.name}"
        starts: dict[str, int] = {}
        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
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
                span = (rel_path, lo, hi)
                if name in by_name:
                    errors.append(f"{rel_path}:{start_line}: duplicate region name `{name}` (already in {by_name[name][0]})")
                by_name[name] = span
                by_span[span] = name
        for unclosed, start_line in sorted(starts.items()):
            errors.append(f"{rel_path}:{start_line}: unclosed `#region {unclosed}`")

    return by_span, by_name, errors


def check_url_bs(root: Path) -> tuple[int, int, list[str]]:
    spec_dir = root / "lean" / "URL" / "Spec"
    url_bs = root / "url.bs"
    if not url_bs.is_file():
        return 0, 0, [f"Missing spec file: {url_bs}"]

    by_span, by_name, errors = parse_spec_regions(spec_dir)
    text = url_bs.read_text(encoding="utf-8")

    # Guard against malformed include-code blocks that omit closing </pre> or use different quotes.
    raw_include_count = len(re.findall(r'<pre\b[^>]*include-code', text))
    blocks = list(INCLUDE_BLOCK_RE.finditer(text))
    if len(blocks) != raw_include_count:
        errors.append(
            f"url.bs: found {raw_include_count} include-code <pre> tags, but only {len(blocks)} matched `<pre class=\"include-code\">...</pre>`"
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
                errors.append(f"url.bs:{bs_line}: malformed include-code line `{stripped}`")
                continue
            key, val = stripped.split(":", 1)
            fields[key.strip().lower()] = val.strip()

        rel_path = fields.get("path", "")
        highlight = fields.get("highlight", "")
        show = fields.get("show", "")

        if not rel_path:
            errors.append(f"url.bs:{bs_line}: include-code missing `path:`")
            continue
        if highlight != "lean":
            errors.append(f"url.bs:{bs_line}: include-code `{rel_path}` must specify `highlight: lean` (got `{highlight}`)")

        target_file = root / rel_path
        if not rel_path.startswith("lean/URL/Spec/") or not target_file.is_file():
            errors.append(f"url.bs:{bs_line}: include-code path `{rel_path}` does not exist inside `lean/URL/Spec/`")
            continue

        show_match = re.fullmatch(r"(\d+)-(\d+)", show)
        if not show_match:
            errors.append(f"url.bs:{bs_line}: include-code `{rel_path}` has invalid `show:` value `{show}` (expected `lo-hi`)")
            continue

        lo, hi = int(show_match.group(1)), int(show_match.group(2))
        if not (lo < hi):
            errors.append(f"url.bs:{bs_line}: include-code `{rel_path}` has `show: {lo}-{hi}` violating strictly `lo < hi`")
            continue

        line_count = len(target_file.read_text(encoding="utf-8").splitlines())
        if hi > line_count:
            errors.append(f"url.bs:{bs_line}: `{rel_path}` `show: {lo}-{hi}` exceeds file length {line_count}")
            continue

        span = (rel_path, lo, hi)
        if span not in by_span:
            # Give a helpful diagnostic identifying nearby region if lines shifted.
            candidates = [
                f"{r_name} ({r_lo}-{r_hi})"
                for r_name, (r_path, r_lo, r_hi) in by_name.items()
                if r_path == rel_path and (abs(r_lo - lo) <= 30 or abs(r_hi - hi) <= 30)
            ]
            hint = f"; nearby regions in {rel_path}: {', '.join(candidates[:4])}" if candidates else ""
            errors.append(
                f"url.bs:{bs_line}: stale or unmatched `show: {lo}-{hi}` for `{rel_path}` (must match `-- #region <id>` .. `-- #endregion <id>` as `(R+1)-(E-1)`{hint})"
            )
            continue

        included_regions.add(by_span[span])

    missing_regions = sorted(set(by_name.keys()) - included_regions)
    for name in missing_regions:
        rel_path, lo, hi = by_name[name]
        errors.append(f"{rel_path}:{lo - 1}: normative region `{name}` ({lo}-{hi}) is NOT included in url.bs")

    return len(blocks), len(by_name), errors


def main() -> int:
    default_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description="Verify url.bs include-code blocks against Lean Spec regions.")
    parser.add_argument("root", nargs="?", type=Path, default=default_root, help="Workspace root directory")
    args = parser.parse_args()

    num_blocks, num_regions, errors = check_url_bs(args.root.resolve())
    if errors:
        print(f"FAIL: {len(errors)} region check error(s):", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    print(f"OK: verified {num_blocks} <pre class=\"include-code\"> block(s) covering {num_regions}/{num_regions} Lean Spec regions.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
