#!/usr/bin/env python3
"""Verify 1-to-1 synchronization between WHATWG url.bs prose, inline
`<pre class="include-code">` snippets, `proofs/URL/Spec/*.lean` regions,
and `proofs/sync-manifest.json`.

Usage:
  python3 tools/check_sync.py                # CI check (exits non-zero on drift)
  python3 tools/check_sync.py --update       # Refresh proofs/sync-manifest.json
  python3 tools/check_sync.py --fix-lines    # Sync `show: lo-hi` in url.bs to Lean regions
"""

from __future__ import annotations

import argparse
from bisect import bisect_right
import dataclasses
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Iterable


ROOT = Path(__file__).resolve().parent.parent
URL_BS = ROOT / "url.bs"
SPEC_DIR = ROOT / "proofs" / "URL" / "Spec"
MANIFEST_PATH = ROOT / "proofs" / "sync-manifest.json"


@dataclasses.dataclass(frozen=True)
class LeanRegion:
  region_id: str
  rel_path: str  # relative to ROOT, e.g. proofs/URL/Spec/ParserStates.lean
  lo: int  # 1-based inclusive start line inside region
  hi: int  # 1-based inclusive end line inside region
  raw_slice: str
  normalized_sha256: str


@dataclasses.dataclass(frozen=True)
class IncludeCodeBlock:
  path: str
  highlight: str
  show_lo: int
  show_hi: int
  offset_start: int
  offset_end: int
  line_start: int
  line_end: int


@dataclasses.dataclass(frozen=True)
class ProseRegion:
  region_id: str
  kind: str
  spans: tuple[tuple[int, int], ...]
  line_start: int
  line_end: int
  normalized_prose: str
  prose_sha256: str


class SyncError(Exception):
  """Raised when url.bs or Lean regions have structural errors."""


class LineIndex:
  """Maps byte/char offsets in a string to 1-based line numbers."""

  def __init__(self, text: str) -> None:
    self.starts = [0]
    for idx, ch in enumerate(text):
      if ch == "\n":
        self.starts.append(idx + 1)

  def line_of(self, offset: int) -> int:
    return bisect_right(self.starts, offset)


def sha256_text(text: str) -> str:
  return hashlib.sha256(text.encode("utf-8")).hexdigest()


def parse_lean_regions() -> dict[str, LeanRegion]:
  regions: dict[str, LeanRegion] = {}
  start_re = re.compile(r"^\s*--\s*#region\s+(\S+)\s*$")
  end_re = re.compile(r"^\s*--\s*#endregion\s+(\S+)\s*$")

  for lean_path in sorted(SPEC_DIR.glob("*.lean")):
    rel_path = lean_path.relative_to(ROOT).as_posix()
    lines = lean_path.read_text(encoding="utf-8").splitlines()
    stack: dict[str, int] = {}
    for lineno, line in enumerate(lines, start=1):
      if m := start_re.match(line):
        rid = m.group(1)
        if rid in stack or rid in regions:
          raise SyncError(f"Duplicate Lean region '{rid}' in {rel_path}:{lineno}")
        stack[rid] = lineno
      elif m := end_re.match(line):
        rid = m.group(1)
        if rid not in stack:
          raise SyncError(f"Unmatched -- #endregion {rid} in {rel_path}:{lineno}")
        start_line = stack.pop(rid)
        lo = start_line + 1
        hi = lineno - 1
        if lo >= hi:
          raise SyncError(
              f"Lean region '{rid}' in {rel_path}:{lo}-{hi} must span >= 2 lines "
              "(Bikeshed requires lo < hi for `show: lo-hi`)."
          )
        slice_lines = [ln.rstrip() for ln in lines[lo - 1 : hi]]
        raw_slice = "\n".join(slice_lines)
        regions[rid] = LeanRegion(
            region_id=rid,
            rel_path=rel_path,
            lo=lo,
            hi=hi,
            raw_slice=raw_slice,
            normalized_sha256=sha256_text(raw_slice),
        )
    if stack:
      unclosed = ", ".join(f"{k}@{v}" for k, v in stack.items())
      raise SyncError(f"Unclosed Lean region(s) in {rel_path}: {unclosed}")
  return regions


def find_balanced_tag(text: str, start: int, tag_name: str) -> int:
  """Return offset immediately after the matching closing </tag_name>."""
  token_re = re.compile(
      rf"</?{re.escape(tag_name)}(?=[\s>/])[^>]*>", re.IGNORECASE
  )
  depth = 0
  for m in token_re.finditer(text, start):
    tok = m.group(0)
    if tok.startswith("</"):
      depth -= 1
      if depth == 0:
        return m.end()
    else:
      depth += 1
  raise SyncError(f"Unclosed <{tag_name}> starting at offset {start}")


def strip_balanced_blocks(text: str, open_re: re.Pattern[str], tag: str) -> str:
  out: list[str] = []
  pos = 0
  while pos < len(text):
    m = open_re.search(text, pos)
    if not m:
      out.append(text[pos:])
      break
    out.append(text[pos : m.start()])
    end = find_balanced_tag(text, m.start(), tag)
    pos = end
  return "".join(out)


def strip_non_normative_p(text: str) -> str:
  """Strip `<p class=note|warning|XXX|example>` using HTML5 auto-close rules."""
  p_open_re = re.compile(
      r'<p\b[^>]*\bclass\s*=\s*(?:"(?:[^"]*\b)?(?:note|warning|XXX|example)\b[^"]*"|(?:note|warning|XXX|example)\b)[^>]*>',
      re.IGNORECASE,
  )
  block_boundary_re = re.compile(
      r"</p\s*>|</?(?:p|ol|ul|dl|dt|dd|li|div|h[1-6]|pre|hr|details|blockquote|table)(?=[\s>/])",
      re.IGNORECASE,
  )
  out: list[str] = []
  pos = 0
  while pos < len(text):
    m = p_open_re.search(text, pos)
    if not m:
      out.append(text[pos:])
      break
    out.append(text[pos : m.start()])
    bm = block_boundary_re.search(text, m.end())
    if not bm:
      pos = len(text)
    elif bm.group(0).lower().startswith("</p"):
      pos = bm.end()
    else:
      # HTML5 implicitly closes `<p>` right before the next block boundary tag.
      pos = bm.start()
  return "".join(out)


def normalize_normative_prose(raw_html: str) -> str:
  cleaned = raw_html
  # 1. Strip embedded Lean spec callouts and include-code blocks.
  cleaned = strip_balanced_blocks(
      cleaned,
      re.compile(
          r'<details\b[^>]*\bclass\s*=\s*(?:"[^"]*\blean-spec\b[^"]*"|lean-spec\b)[^>]*>',
          re.IGNORECASE,
      ),
      "details",
  )
  cleaned = strip_balanced_blocks(
      cleaned,
      re.compile(
          r'<pre\b[^>]*\bclass\s*=\s*(?:"[^"]*\binclude-code\b[^"]*"|include-code\b)[^>]*>',
          re.IGNORECASE,
      ),
      "pre",
  )
  # 2. Strip HTML comments.
  cleaned = re.sub(r"<!--.*?-->", "", cleaned, flags=re.DOTALL)
  # 3. Strip non-normative note/warning/XXX/example containers.
  cleaned = strip_balanced_blocks(
      cleaned,
      re.compile(
          r'<div\b[^>]*\bclass\s*=\s*(?:"(?:[^"]*\b)?(?:note|warning|XXX|example)\b[^"]*"|(?:note|warning|XXX|example)\b)[^>]*>',
          re.IGNORECASE,
      ),
      "div",
  )
  cleaned = strip_balanced_blocks(
      cleaned,
      re.compile(
          r'<span\b[^>]*\bclass\s*=\s*(?:"(?:[^"]*\b)?(?:note|warning|XXX)\b[^"]*"|(?:note|warning|XXX)\b)[^>]*>',
          re.IGNORECASE,
      ),
      "span",
  )
  cleaned = strip_non_normative_p(cleaned)
  # 4. Collapse whitespace deterministically.
  return re.sub(r"[ \t\r\n]+", " ", cleaned).strip()


def extract_include_blocks(
    text: str, lindex: LineIndex
) -> list[IncludeCodeBlock]:
  pre_re = re.compile(
      r'<pre\b[^>]*\bclass\s*=\s*"include-code"[^>]*>(.*?)</pre>',
      re.IGNORECASE | re.DOTALL,
  )
  blocks: list[IncludeCodeBlock] = []
  for m in pre_re.finditer(text):
    body = m.group(1)
    kv: dict[str, str] = {}
    for line in body.splitlines():
      stripped = line.strip()
      if not stripped or ":" not in stripped:
        continue
      k, v = stripped.split(":", 1)
      kv[k.strip().lower()] = v.strip()
    path = kv.get("path", "")
    highlight = kv.get("highlight", "")
    show_raw = kv.get("show", "")
    sm = re.fullmatch(r"(\d+)-(\d+)", show_raw)
    if not path or not sm:
      raise SyncError(
          f"Malformed include-code block at url.bs:{lindex.line_of(m.start())}: "
          f"path={path!r}, show={show_raw!r}"
      )
    blocks.append(
        IncludeCodeBlock(
            path=path,
            highlight=highlight,
            show_lo=int(sm.group(1)),
            show_hi=int(sm.group(2)),
            offset_start=m.start(),
            offset_end=m.end(),
            line_start=lindex.line_of(m.start()),
            line_end=lindex.line_of(m.end()),
        )
    )
  return blocks


def find_section_bounds(text: str, heading_id: str) -> tuple[int, int]:
  start_m = re.search(
      rf'<h([23])\b[^>]*\bid\s*=\s*(?:"{re.escape(heading_id)}"|{re.escape(heading_id)})\b',
      text,
  )
  if not start_m:
    raise SyncError(f"Could not find heading id={heading_id} in url.bs")
  level = int(start_m.group(1))
  next_h_re = re.compile(r"<h([23])\b")
  for nm in next_h_re.finditer(text, start_m.end()):
    if int(nm.group(1)) <= level:
      return start_m.start(), nm.start()
  return start_m.start(), len(text)


def find_div_algorithms(text: str, start: int, end: int) -> list[tuple[int, int]]:
  div_re = re.compile(r"<div\b[^>]*\balgorithm\b[^>]*>", re.IGNORECASE)
  divs: list[tuple[int, int]] = []
  pos = start
  while pos < end:
    m = div_re.search(text, pos, end)
    if not m:
      break
    close_end = find_balanced_tag(text, m.start(), "div")
    divs.append((m.start(), close_end))
    pos = close_end
  return divs


def find_single_div_algorithm(
    text: str, needle: str, start: int = 0, end: int | None = None
) -> tuple[int, int]:
  if end is None:
    end = len(text)
  matches = [
      (s, e)
      for s, e in find_div_algorithms(text, start, end)
      if needle in text[s:e]
  ]
  if len(matches) != 1:
    raise SyncError(
        f"Expected 1 <div algorithm> matching {needle!r}, found {len(matches)}"
    )
  return matches[0]


def make_prose_region(
    region_id: str,
    kind: str,
    text: str,
    lindex: LineIndex,
    spans: Iterable[tuple[int, int]],
) -> ProseRegion:
  span_tuple = tuple(spans)
  raw_combined = "\n".join(text[s:e] for s, e in span_tuple)
  norm = normalize_normative_prose(raw_combined)
  return ProseRegion(
      region_id=region_id,
      kind=kind,
      spans=span_tuple,
      line_start=lindex.line_of(span_tuple[0][0]),
      line_end=lindex.line_of(max(span_tuple[-1][1] - 1, span_tuple[0][0])),
      normalized_prose=norm,
      prose_sha256=sha256_text(norm),
  )


def find_p_before(text: str, offset: int, limit: int) -> int:
  idx = text.rfind("<p", limit, offset)
  if idx == -1:
    raise SyncError(f"Could not find enclosing <p> before offset {offset}")
  return idx


def extract_prose_regions(text: str, lindex: LineIndex) -> list[ProseRegion]:
  regions: list[ProseRegion] = []

  # 1. #percent-encoded-bytes
  pe_s, pe_e = find_section_bounds(text, "percent-encoded-bytes")
  pe_divs = find_div_algorithms(text, pe_s, pe_e)
  pe_matched_divs: set[tuple[int, int]] = set()

  def take_pe_div(rid: str, needle: str) -> tuple[int, int]:
    hits = [d for d in pe_divs if needle in text[d[0] : d[1]]]
    if len(hits) != 1:
      raise SyncError(f"Expected 1 #percent-encoded-bytes div for {rid}, got {len(hits)}")
    pe_matched_divs.add(hits[0])
    regions.append(make_prose_region(rid, "percent-encoding", text, lindex, [hits[0]]))
    return hits[0]

  take_pe_div("percent-encode-byte", "id=percent-encode>")
  take_pe_div("percent-decode-bytes", "id=percent-decode>")
  take_pe_div("percent-decode-string", "<dfn export for=string>percent-decode</dfn>")
  pe_after_div = take_pe_div(
      "percent-encode-after-encoding",
      "<dfn for=string>percent-encode after encoding</dfn>",
  )

  sets_anchor = text.find("<dfn>percent-encode set</dfn>", pe_s, pe_e)
  if sets_anchor == -1:
    raise SyncError("Missing <dfn>percent-encode set</dfn> in url.bs")
  sets_start = find_p_before(text, sets_anchor, pe_s)
  regions.append(
      make_prose_region(
          "percent-encode-sets",
          "percent-encoding",
          text,
          lindex,
          [(sets_start, pe_after_div[0])],
      )
  )

  utf8_cp_hits = [d for d in pe_divs if "id=utf-8-percent-encode>" in text[d[0] : d[1]]]
  utf8_str_hits = [
      d
      for d in pe_divs
      if "<dfn export for=string>UTF-8 percent-encode</dfn>" in text[d[0] : d[1]]
  ]
  if len(utf8_cp_hits) != 1 or len(utf8_str_hits) != 1:
    raise SyncError("Could not uniquely locate UTF-8 percent-encode blocks")
  pe_matched_divs.add(utf8_cp_hits[0])
  pe_matched_divs.add(utf8_str_hits[0])
  regions.append(
      make_prose_region(
          "utf8-percent-encode",
          "percent-encoding",
          text,
          lindex,
          [(utf8_cp_hits[0][0], utf8_str_hits[0][1])],
      )
  )
  unmatched_pe = set(pe_divs) - pe_matched_divs
  if unmatched_pe:
    lines = ", ".join(str(lindex.line_of(s)) for s, _ in sorted(unmatched_pe))
    raise SyncError(f"Unregistered <div algorithm> in #percent-encoded-bytes at line(s): {lines}")

  # 2. #idna (note: domain to Unicode is intentionally outside parser scope)
  idna_s, idna_e = find_section_bounds(text, "idna")
  regions.append(
      make_prose_region(
          "domain-parser",
          "idna",
          text,
          lindex,
          [find_single_div_algorithm(text, "id=concept-domain-to-ascii>", idna_s, idna_e)],
      )
  )
  regions.append(
      make_prose_region(
          "domain-parser-toascii",
          "idna",
          text,
          lindex,
          [find_single_div_algorithm(text, "<dfn>domain parser ToASCII</dfn>", idna_s, idna_e)],
      )
  )

  # 3. #host-writing
  hw_s, hw_e = find_section_bounds(text, "host-writing")
  hw_anchors = [
      ("valid-host-string", "<dfn export oldids=syntax-host>valid host string</dfn>"),
      ("valid-ipv4-address-string", "<dfn export oldids=syntax-host-ipv4>valid IPv4-address string</dfn>"),
      ("valid-ipv6-address-string", "<dfn export oldids=syntax-host-ipv6>valid IPv6-address string</dfn>"),
      ("valid-ipv6-pieces-and-ipv4-string", "<dfn>valid IPv6-pieces-and-IPv4 string</dfn>"),
      ("valid-ipv6-pieces-string", "<dfn>valid IPv6-pieces string</dfn>"),
      ("valid-ipv6-piece-string", "<dfn>valid IPv6-piece string</dfn>"),
      ("valid-opaque-host-string", "<dfn export>valid opaque-host string</dfn>"),
  ]
  hw_starts: list[tuple[str, int]] = []
  for rid, pat in hw_anchors:
    pos = text.find(pat, hw_s, hw_e)
    if pos == -1:
      raise SyncError(f"Missing #host-writing anchor {pat!r}")
    hw_starts.append((rid, find_p_before(text, pos, hw_s)))
  hw_spans: dict[str, tuple[int, int]] = {}
  for idx, (rid, p_start) in enumerate(hw_starts):
    span_end = hw_starts[idx + 1][1] if idx + 1 < len(hw_starts) else hw_e
    hw_spans[rid] = (p_start, span_end)
    regions.append(make_prose_region(rid, "host-grammar", text, lindex, [(p_start, span_end)]))

  # Completeness check in #host-writing: every <dfn> must belong to the known set.
  hw_expected_dfns = {
      "valid host string",
      "valid domain",
      "valid domain string",
      "valid IPv4-address string",
      "valid IPv6-address string",
      "valid IPv6-pieces-and-IPv4 string",
      "valid IPv6-pieces string",
      "valid IPv6-piece string",
      "effective piece length",
      "valid opaque-host string",
  }
  for dfn_m in re.finditer(r"<dfn\b[^>]*>(.*?)</dfn>", text[hw_s:hw_e], re.DOTALL):
    dfn_text = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", dfn_m.group(1))).strip()
    if dfn_text not in hw_expected_dfns:
      raise SyncError(
          f"Unregistered <dfn> {dfn_text!r} in #host-writing at url.bs:"
          f"{lindex.line_of(hw_s + dfn_m.start())}"
      )

  # 4. #host-parsing
  hp_s, hp_e = find_section_bounds(text, "host-parsing")
  hp_divs = find_div_algorithms(text, hp_s, hp_e)
  hp_specs = [
      ("host-parser", "id=concept-host-parser"),
      ("ends-in-number", "<dfn>ends in a number checker</dfn>"),
      ("ipv4-parser", "id=concept-ipv4-parser>"),
      ("ipv4-number-parser", "<dfn>IPv4 number parser</dfn>"),
      ("ipv6-parser", "id=concept-ipv6-parser>"),
      ("opaque-host-parser", "id=concept-opaque-host-parser>"),
  ]
  hp_matched: set[tuple[int, int]] = set()
  for rid, needle in hp_specs:
    hits = [d for d in hp_divs if needle in text[d[0] : d[1]]]
    if len(hits) != 1:
      raise SyncError(f"Expected 1 #host-parsing div for {rid}, got {len(hits)}")
    hp_matched.add(hits[0])
    regions.append(make_prose_region(rid, "host-parser", text, lindex, [hits[0]]))
  unmatched_hp = set(hp_divs) - hp_matched
  if unmatched_hp:
    lines = ", ".join(str(lindex.line_of(s)) for s, _ in sorted(unmatched_hp))
    raise SyncError(f"Unregistered <div algorithm> in #host-parsing at line(s): {lines}")

  # 5. #url-miscellaneous helpers
  misc_s, misc_e = find_section_bounds(text, "url-miscellaneous")
  chupp_anchor = text.find("<dfn export>cannot have a username/password/port</dfn>", misc_s, misc_e)
  base_anchor = text.find("<dfn id=concept-base-url>base URL</dfn>", misc_s, misc_e)
  if chupp_anchor == -1 or base_anchor == -1:
    raise SyncError("Could not locate cannot-have-username-password-port span")
  regions.append(
      make_prose_region(
          "cannot-have-username-password-port",
          "url-helper",
          text,
          lindex,
          [(find_p_before(text, chupp_anchor, misc_s), find_p_before(text, base_anchor, misc_s))],
      )
  )
  regions.append(
      make_prose_region(
          "shorten-urls-path",
          "url-helper",
          text,
          lindex,
          [find_single_div_algorithm(text, "id=pop-a-urls-path>", misc_s, misc_e)],
      )
  )

  # 6. #url-writing (all 21 syntax productions)
  uw_s, uw_e = find_section_bounds(text, "url-writing")
  uw_anchors = [
      ("valid-url-string", "<dfn export oldids=syntax-url>valid URL string</dfn>"),
      ("absolute-url-with-fragment-string", "<dfn export oldids=syntax-url-absolute-with-fragment>absolute-URL-with-fragment string</dfn>"),
      ("absolute-url-string", "<dfn export oldids=syntax-url-absolute>absolute-URL string</dfn>"),
      ("url-scheme-string", "<dfn export oldids=syntax-url-scheme>URL-scheme string</dfn>"),
      ("relative-url-with-fragment-string", "<dfn export oldids=syntax-url-relative-with-fragment>relative-URL-with-fragment string</dfn>"),
      ("relative-url-string", "<dfn export oldids=syntax-url-relative>relative-URL string</dfn>"),
      ("scheme-relative-special-url-string", "<dfn export>scheme-relative-special-URL string</dfn>"),
      ("url-port-string", "<dfn export oldids=syntax-url-port>URL-port string</dfn>"),
      ("scheme-relative-url-string", "<dfn export oldids=syntax-url-scheme-relative>scheme-relative-URL string</dfn>"),
      ("opaque-host-and-port-string", "<dfn export>opaque-host-and-port string</dfn>"),
      ("scheme-relative-file-url-string", "<dfn export oldids=syntax-url-file-scheme-relative>scheme-relative-file-URL string</dfn>"),
      ("path-absolute-url-string", "<dfn export oldids=syntax-url-path-absolute>path-absolute-URL string</dfn>"),
      ("path-absolute-non-authority-url-string", "<dfn>path-absolute-non-authority-URL string</dfn>"),
      ("path-relative-url-string", "<dfn export oldids=syntax-url-path-relative>path-relative-URL string</dfn>"),
      ("path-relative-scheme-less-url-string", "<dfn export oldids=syntax-url-path-relative-scheme-less>path-relative-scheme-less-URL string</dfn>"),
      ("opaque-path-url-string", "<dfn export>opaque-path-URL string</dfn>"),
      ("url-path-segment-string", "<dfn export oldids=syntax-url-path-segment>URL-path-segment string</dfn>"),
      ("url-query-string", "<dfn export oldids=syntax-url-query>URL-query string</dfn>"),
      ("url-fragment-string", "<dfn export oldids=syntax-url-fragment>URL-fragment string</dfn>"),
      ("url-code-points", '<dfn export lt="URL code point" id=url-code-points>URL code points</dfn>'),
      ("url-units", "<dfn>URL units</dfn>"),
  ]
  uw_starts: list[tuple[str, int]] = []
  for rid, pat in uw_anchors:
    pos = text.find(pat, uw_s, uw_e)
    if pos == -1:
      raise SyncError(f"Missing #url-writing anchor {pat!r}")
    uw_starts.append((rid, find_p_before(text, pos, uw_s)))
  for idx, (rid, p_start) in enumerate(uw_starts):
    span_end = uw_starts[idx + 1][1] if idx + 1 < len(uw_starts) else uw_e
    regions.append(make_prose_region(rid, "url-grammar", text, lindex, [(p_start, span_end)]))

  uw_expected_dfns = {
      "valid URL string",
      "absolute-URL-with-fragment string",
      "absolute-URL string",
      "URL-scheme string",
      "relative-URL-with-fragment string",
      "relative-URL string",
      "scheme-relative-special-URL string",
      "URL-port string",
      "scheme-relative-URL string",
      "opaque-host-and-port string",
      "scheme-relative-file-URL string",
      "path-absolute-URL string",
      "path-absolute-non-authority-URL string",
      "path-relative-URL string",
      "path-relative-scheme-less-URL string",
      "opaque-path-URL string",
      "URL-path-segment string",
      "URL-query string",
      "URL-fragment string",
      "URL code points",
      "URL units",
  }
  for dfn_m in re.finditer(r"<dfn\b[^>]*>(.*?)</dfn>", text[uw_s:uw_e], re.DOTALL):
    dfn_text = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", dfn_m.group(1))).strip()
    if dfn_text not in uw_expected_dfns:
      raise SyncError(
          f"Unregistered <dfn> {dfn_text!r} in #url-writing at url.bs:"
          f"{lindex.line_of(uw_s + dfn_m.start())}"
      )

  # 7. basic URL parser (preamble, loop, and all 20 states)
  bp_s, bp_e = find_single_div_algorithm(text, '<div algorithm="basic URL parser">')
  loop_anchor = text.find("Keep running the following state machine", bp_s, bp_e)
  if loop_anchor == -1:
    raise SyncError("Could not find state machine loop step in basic URL parser")
  step9_li = text.rfind("<li>", bp_s, loop_anchor)
  dl_m = re.search(r"<dl\s+class=switch>", text[loop_anchor:bp_e])
  if step9_li == -1 or not dl_m:
    raise SyncError("Could not find <dl class=switch> in basic URL parser")
  dl_s = loop_anchor + dl_m.start()
  dl_e = find_balanced_tag(text, dl_s, "dl")

  regions.append(
      make_prose_region(
          "basic-url-parser-preamble",
          "parser-driver",
          text,
          lindex,
          [(bp_s, step9_li)],
      )
  )
  regions.append(
      make_prose_region(
          "basic-url-parser-loop",
          "parser-driver",
          text,
          lindex,
          [(step9_li, dl_s), (dl_e, bp_e)],
      )
  )

  # Parse all <dt>..<dd> groups inside <dl class=switch>
  dt_re = re.compile(r"<dt>(.*?)\n", re.DOTALL)
  dd_re = re.compile(r"<dd>")
  state_id_map = {
      "scheme-start-state": "state-scheme-start",
      "scheme-state": "state-scheme",
      "no-scheme-state": "state-no-scheme",
      "special-relative-or-authority-state": "state-special-relative-or-authority",
      "path-or-authority-state": "state-path-or-authority",
      "relative-state": "state-relative",
      "relative-slash-state": "state-relative-slash",
      "special-authority-slashes-state": "state-special-authority-slashes",
      "special-authority-ignore-slashes-state": "state-special-authority-ignore-slashes",
      "authority-state": "state-authority",
      "host-state": "state-host",
      "hostname-state": "state-host",
      "port-state": "state-port",
      "file-state": "state-file",
      "file-slash-state": "state-file-slash",
      "file-host-state": "state-file-host",
      "path-start-state": "state-path-start",
      "path-state": "state-path",
      "cannot-be-a-base-url-path-state": "state-opaque-path",
      "query-state": "state-query",
      "fragment-state": "state-fragment",
  }
  dl_body_end = text.rfind("</dl>", dl_s, dl_e)
  dd_positions = [dl_s + m.start() for m in dd_re.finditer(text[dl_s:dl_body_end])]
  seen_states: set[str] = set()
  for idx, dd_pos in enumerate(dd_positions):
    prev_end = dd_positions[idx - 1] if idx > 0 else dl_s
    first_dt = text.find("<dt>", prev_end, dd_pos)
    if first_dt == -1:
      raise SyncError(f"Missing <dt> before <dd> at url.bs:{lindex.line_of(dd_pos)}")
    if idx + 1 < len(dd_positions):
      next_dt = text.find("<dt>", dd_pos, dd_positions[idx + 1])
      entry_end = next_dt if next_dt != -1 else dd_positions[idx + 1]
    else:
      entry_end = dl_body_end
    dt_chunk = text[first_dt:dd_pos]
    ids = re.findall(r'\bid=([a-z0-9-]+)', dt_chunk)
    if not ids:
      raise SyncError(f"Unidentified parser state <dt> at url.bs:{lindex.line_of(first_dt)}")
    mapped = {state_id_map.get(i) for i in ids}
    if None in mapped or len(mapped) != 1:
      raise SyncError(
          f"Unknown or ambiguous parser state <dt> IDs {ids} at url.bs:{lindex.line_of(first_dt)}"
      )
    state_rid = next(iter(mapped))
    assert state_rid is not None
    if state_rid in seen_states:
      raise SyncError(f"Duplicate parser state region {state_rid}")
    seen_states.add(state_rid)
    regions.append(
        make_prose_region(state_rid, "parser-state", text, lindex, [(first_dt, entry_end)])
    )
  missing_states = set(state_id_map.values()) - seen_states
  if missing_states:
    raise SyncError(f"Missing parser states in url.bs: {sorted(missing_states)}")

  # 8. Setters: set-the-username, set-the-password, and all `<div algorithm="... setter">`
  regions.append(
      make_prose_region(
          "set-the-username",
          "setter",
          text,
          lindex,
          [find_single_div_algorithm(text, "id=set-the-username")],
      )
  )
  regions.append(
      make_prose_region(
          "set-the-password",
          "setter",
          text,
          lindex,
          [find_single_div_algorithm(text, "id=set-the-password")],
      )
  )
  setter_re = re.compile(r'<div\s+algorithm="([a-z]+)\s+setter">', re.IGNORECASE)
  expected_setters = {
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
  }
  seen_setters: set[str] = set()
  for m in setter_re.finditer(text):
    name = m.group(1)
    if name not in expected_setters:
      raise SyncError(
          f"Unregistered setter '{name} setter' at url.bs:{lindex.line_of(m.start())}"
      )
    seen_setters.add(name)
    close_end = find_balanced_tag(text, m.start(), "div")
    regions.append(
        make_prose_region(f"setter-{name}", "setter", text, lindex, [(m.start(), close_end)])
    )
  missing_setters = expected_setters - seen_setters
  if missing_setters:
    raise SyncError(f"Missing setter <div algorithm> blocks: {sorted(missing_setters)}")

  return regions


def attach_include_blocks(
    prose_regions: list[ProseRegion], include_blocks: list[IncludeCodeBlock]
) -> dict[str, IncludeCodeBlock]:
  """Map each prose region to the single IncludeCodeBlock nested inside its spans."""
  by_region: dict[str, IncludeCodeBlock] = {}
  used_offsets: set[int] = set()
  for pr in prose_regions:
    inside = [
        blk
        for blk in include_blocks
        if any(s <= blk.offset_start and blk.offset_end <= e for s, e in pr.spans)
    ]
    if len(inside) == 0:
      raise SyncError(
          f"Missing inline <pre class=\"include-code\"> for region '{pr.region_id}' "
          f"(url.bs:{pr.line_start}-{pr.line_end})"
      )
    if len(inside) > 1:
      lines = ", ".join(str(b.line_start) for b in inside)
      raise SyncError(
          f"Multiple <pre class=\"include-code\"> blocks found inside region '{pr.region_id}' "
          f"at lines {lines}"
      )
    blk = inside[0]
    by_region[pr.region_id] = blk
    used_offsets.add(blk.offset_start)

  unowned = [b for b in include_blocks if b.offset_start not in used_offsets]
  if unowned:
    desc = ", ".join(f"{b.path}:{b.show_lo}-{b.show_hi}@{b.line_start}" for b in unowned)
    raise SyncError(f"Unowned <pre class=\"include-code\"> block(s) in url.bs: {desc}")
  return by_region


def fix_lines_in_url_bs(
    text: str,
    prose_regions: list[ProseRegion],
    lean_regions: dict[str, LeanRegion],
) -> tuple[str, int]:
  include_blocks = extract_include_blocks(text, LineIndex(text))
  attached = attach_include_blocks(prose_regions, include_blocks)
  edits: list[tuple[int, int, str]] = []
  for pr in prose_regions:
    blk = attached[pr.region_id]
    lr = lean_regions.get(pr.region_id)
    if not lr:
      raise SyncError(f"Missing Lean -- #region {pr.region_id}")
    raw_block = text[blk.offset_start : blk.offset_end]
    new_block = raw_block
    new_block = re.sub(r"(?m)^(\s*path:\s*).*$", rf"\g<1>{lr.rel_path}", new_block)
    new_block = re.sub(r"(?m)^(\s*show:\s*).*$", rf"\g<1>{lr.lo}-{lr.hi}", new_block)
    if new_block != raw_block:
      edits.append((blk.offset_start, blk.offset_end, new_block))
  if not edits:
    return text, 0
  edits.sort(key=lambda e: e[0], reverse=True)
  updated = text
  for s, e, rep in edits:
    updated = updated[:s] + rep + updated[e:]
  return updated, len(edits)


def build_manifest(
    prose_regions: list[ProseRegion],
    lean_regions: dict[str, LeanRegion],
    attached: dict[str, IncludeCodeBlock],
) -> dict:
  entries = {}
  for pr in prose_regions:
    lr = lean_regions[pr.region_id]
    entries[pr.region_id] = {
        "kind": pr.kind,
        "url_bs_lines": f"{pr.line_start}-{pr.line_end}",
        "prose_sha256": pr.prose_sha256,
        "lean_file": lr.rel_path,
        "lean_show": f"{lr.lo}-{lr.hi}",
        "lean_sha256": lr.normalized_sha256,
        "include_code_lines": f"{attached[pr.region_id].line_start}-{attached[pr.region_id].line_end}",
    }
  return {
      "version": 1,
      "region_count": len(entries),
      "regions": entries,
  }


def format_excerpt(s: str, limit: int = 240) -> str:
  return s if len(s) <= limit else s[:limit] + "..."


def check_sync(
    text: str,
    prose_regions: list[ProseRegion],
    lean_regions: dict[str, LeanRegion],
) -> list[str]:
  errors: list[str] = []
  lindex = LineIndex(text)
  include_blocks = extract_include_blocks(text, lindex)
  attached = attach_include_blocks(prose_regions, include_blocks)

  if not MANIFEST_PATH.exists():
    return [f"Manifest file missing: {MANIFEST_PATH} (run with --update to generate)."]
  manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
  manifest_regions: dict[str, dict] = manifest.get("regions", {})

  prose_ids = {p.region_id for p in prose_regions}
  lean_ids = set(lean_regions.keys())
  manifest_ids = set(manifest_regions.keys())

  for rid in sorted(prose_ids - lean_ids):
    errors.append(f"[{rid}] Present in url.bs, missing `-- #region {rid}` in proofs/URL/Spec/*.lean")
  for rid in sorted(lean_ids - prose_ids):
    lr = lean_regions[rid]
    errors.append(f"[{rid}] Present in {lr.rel_path}:{lr.lo}-{lr.hi}, missing in url.bs")
  for rid in sorted(prose_ids - manifest_ids):
    errors.append(f"[{rid}] Present in url.bs, NOT registered in proofs/sync-manifest.json")
  for rid in sorted(manifest_ids - prose_ids):
    errors.append(f"[{rid}] Registered in proofs/sync-manifest.json, missing from url.bs")

  for pr in prose_regions:
    rid = pr.region_id
    lr = lean_regions.get(rid)
    m_entry = manifest_regions.get(rid)
    blk = attached.get(rid)
    if not lr or not m_entry or not blk:
      continue

    lean_preview = "\n".join(f"    {ln}" for ln in lr.raw_slice.splitlines()[:10])
    if len(lr.raw_slice.splitlines()) > 10:
      lean_preview += "\n    ..."

    # 1. Check inline <pre class="include-code"> metadata vs live Lean region
    if blk.path != lr.rel_path or (blk.show_lo, blk.show_hi) != (lr.lo, lr.hi):
      errors.append(
          f"[{rid}] INCLUDE-CODE RANGE MISMATCH\n"
          f"  url.bs <pre class=\"include-code\"> at url.bs:{blk.line_start}-{blk.line_end} "
          f"points to: {blk.path} show: {blk.show_lo}-{blk.show_hi}\n"
          f"  Live Lean `-- #region {rid}` is at: {lr.rel_path} show: {lr.lo}-{lr.hi}\n"
          f"  Attached Lean slice:\n{lean_preview}"
      )
    if blk.highlight != "lean":
      errors.append(
          f"[{rid}] Unexpected highlight={blk.highlight!r} at url.bs:{blk.line_start} (expected 'lean')"
      )

    # 2. Check normalized prose SHA-256 against manifest
    if pr.prose_sha256 != m_entry["prose_sha256"]:
      errors.append(
          f"[{rid}] NORMATIVE PROSE CHANGED WITHOUT SYNC\n"
          f"  url.bs lines: {pr.line_start}-{pr.line_end}\n"
          f"  manifest prose_sha256: {m_entry['prose_sha256']}\n"
          f"  actual   prose_sha256: {pr.prose_sha256}\n"
          f"  normalized prose excerpt: {format_excerpt(pr.normalized_prose)}\n"
          f"  paired Lean region ({lr.rel_path}:{lr.lo}-{lr.hi}):\n{lean_preview}\n"
          f"  Action: review/update {lr.rel_path}, verify `lake build`, then run `python3 tools/check_sync.py --update`."
      )

    # 3. Check normalized Lean SHA-256 + location against manifest
    if lr.normalized_sha256 != m_entry["lean_sha256"] or lr.rel_path != m_entry["lean_file"] or f"{lr.lo}-{lr.hi}" != m_entry["lean_show"]:
      errors.append(
          f"[{rid}] LEAN SPEC REGION CHANGED WITHOUT SYNC\n"
          f"  manifest: {m_entry['lean_file']}:{m_entry['lean_show']} sha256={m_entry['lean_sha256']}\n"
          f"  actual:   {lr.rel_path}:{lr.lo}-{lr.hi} sha256={lr.normalized_sha256}\n"
          f"  url.bs prose block: url.bs:{pr.line_start}-{pr.line_end}\n"
          f"  Action: run `python3 tools/check_sync.py --fix-lines --update` after reviewing pairing."
      )

  return errors


def main() -> int:
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument(
      "--update",
      action="store_true",
      help="Update proofs/sync-manifest.json from current url.bs and Lean regions.",
  )
  parser.add_argument(
      "--fix-lines",
      action="store_true",
      help="Update path: and show: lo-hi in url.bs <pre class=\"include-code\"> to match Lean -- #region markers.",
  )
  args = parser.parse_args()

  try:
    text = URL_BS.read_text(encoding="utf-8")
    lindex = LineIndex(text)
    lean_regions = parse_lean_regions()
    prose_regions = extract_prose_regions(text, lindex)

    if args.fix_lines:
      new_text, count = fix_lines_in_url_bs(text, prose_regions, lean_regions)
      if count:
        URL_BS.write_text(new_text, encoding="utf-8")
        print(f"Updated `show:`/`path:` in {count} <pre class=\"include-code\"> block(s) in url.bs.")
        text = new_text
        lindex = LineIndex(text)
        prose_regions = extract_prose_regions(text, lindex)

    if args.update:
      include_blocks = extract_include_blocks(text, lindex)
      attached = attach_include_blocks(prose_regions, include_blocks)
      missing_lean = {p.region_id for p in prose_regions} - set(lean_regions.keys())
      extra_lean = set(lean_regions.keys()) - {p.region_id for p in prose_regions}
      if missing_lean or extra_lean:
        raise SyncError(
            f"Cannot update manifest while region sets differ: missing_lean={sorted(missing_lean)}, "
            f"extra_lean={sorted(extra_lean)}"
        )
      manifest = build_manifest(prose_regions, lean_regions, attached)
      MANIFEST_PATH.write_text(
          json.dumps(manifest, indent=2, sort_keys=False) + "\n",
          encoding="utf-8",
      )
      print(
          f"Updated {MANIFEST_PATH.relative_to(ROOT)} with {manifest['region_count']} synchronized regions."
      )
      return 0

    errors = check_sync(text, prose_regions, lean_regions)
    if errors:
      print(f"SYNC CHECK FAILED ({len(errors)} issue(s)):\n", file=sys.stderr)
      for err in errors:
        print(err, file=sys.stderr)
        print("-" * 72, file=sys.stderr)
      return 1

    print(
        f"SYNC CHECK PASSED: {len(prose_regions)} normative prose blocks, "
        f"{len(prose_regions)} inline <pre class=\"include-code\"> snippets, "
        f"and {len(lean_regions)} Lean spec regions match proofs/sync-manifest.json."
    )
    return 0

  except SyncError as exc:
    print(f"SYNC STRUCTURAL ERROR: {exc}", file=sys.stderr)
    return 1


if __name__ == "__main__":
  sys.exit(main())
