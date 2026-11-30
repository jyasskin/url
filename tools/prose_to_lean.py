#!/usr/bin/env python3
"""
Natural WHATWG Prose -> Lean 4 Compiler for URL Standard (`url.bs`).

Parses Bikeshed HTML DOM, tables, character-set prose definitions,
writing grammar rules (#host-writing / #url-writing), and imperative
algorithm prose (#percent-encoded-bytes, #idna, #host-parsing,
#host-serializing, #url-miscellaneous, #url-parsing, #url-serializing, #api)
into structured ASTs / IRs and compiles them to `proofs/URL/Spec/Generated.lean`.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import html as htmllib
from html.parser import HTMLParser
from pathlib import Path
import re
import sys
from typing import Any, Optional


class CompileError(RuntimeError):
    """Raised when normative prose in url.bs cannot be parsed unambiguously."""


# ============================================================================
# 1. Bikeshed / HTML DOM Parser
# ============================================================================

VOID_TAGS = {"br", "hr", "img", "input", "meta", "link", "wbr"}
INLINE_TAGS = {"a", "dfn", "var", "code", "i", "em", "sup", "span", "b", "strong", "cite", "u"}
NON_NORMATIVE_CLASSES = {"note", "example", "XXX", "warning"}

# Sentinel markers for preserving inline HTML semantic tags unambiguously in prose strings
S_START = "\x01"
S_END = "\x02"
S_SEP = "\x03"


def m_var(name: str) -> str:
    return f"{S_START}V{name}{S_END}"


def m_code(text: str) -> str:
    return f"{S_START}C{text}{S_END}"


def m_a(text: str, lt: str = "", for_attr: str = "") -> str:
    return f"{S_START}A{text}{S_SEP}{lt}{S_SEP}{for_attr}{S_END}"


def m_dfn(text: str, lt: str = "", id_attr: str = "") -> str:
    return f"{S_START}D{text}{S_SEP}{lt}{S_SEP}{id_attr}{S_END}"


def m_sup(text: str) -> str:
    return f"{S_START}S{text}{S_END}"


_RE_MARKERS = re.compile(r"\x01([VCADS])([^\x02]*)\x02")


def strip_markers(s: str) -> str:
    def repl(m: re.Match[str]) -> str:
        kind, payload = m.group(1), m.group(2)
        if kind in ("A", "D"):
            return payload.split(S_SEP, 1)[0]
        if kind == "S":
            return f"^({strip_markers(payload)})"
        return payload

    return _RE_MARKERS.sub(repl, s)


def extract_anchors(s: str) -> list[tuple[str, str, str]]:
    """Return list of (visible_text, lt_attr, for_attr) from <a> markers."""
    out: list[tuple[str, str, str]] = []
    for m in _RE_MARKERS.finditer(s):
        if m.group(1) == "A":
            parts = m.group(2).split(S_SEP)
            out.append((parts[0], parts[1] if len(parts) > 1 else "", parts[2] if len(parts) > 2 else ""))
    return out


def extract_vars(s: str) -> list[str]:
    return [m.group(2) for m in _RE_MARKERS.finditer(s) if m.group(1) == "V"]


def extract_codes(s: str) -> list[str]:
    return [m.group(2) for m in _RE_MARKERS.finditer(s) if m.group(1) == "C"]


def norm_ws(s: str) -> str:
    s = re.sub(r"\[\[!?[A-Za-z0-9_.:/-]+\]\]", "", s)
    return re.sub(r"[ \t\r\n]+", " ", s).strip()


@dataclass
class DOMNode:
    tag: str
    attrs: dict[str, str] = field(default_factory=dict)
    children: list[DOMNode | str] = field(default_factory=list)

    def classes(self) -> set[str]:
        return set(self.attrs.get("class", "").split())

    def is_non_normative(self) -> bool:
        return self.tag == "pre" or bool(self.classes() & NON_NORMATIVE_CLASSES)

    def plain_text(self) -> str:
        if self.is_non_normative():
            return ""
        parts = [c if isinstance(c, str) else c.plain_text() for c in self.children]
        return "".join(parts)

    def marked_text(self) -> str:
        if self.is_non_normative():
            return ""
        if self.tag == "var":
            return m_var(self.plain_text().strip())
        if self.tag == "code":
            return m_code(self.plain_text())
        if self.tag == "a":
            return m_a(self.plain_text(), self.attrs.get("lt", ""), self.attrs.get("for", ""))
        if self.tag == "dfn":
            return m_dfn(self.plain_text(), self.attrs.get("lt", ""), self.attrs.get("id", ""))
        inner = "".join(c if isinstance(c, str) else c.marked_text() for c in self.children)
        if self.tag == "sup":
            return m_sup(inner.strip())
        return inner


class BikeshedDOMBuilder(HTMLParser):
    """HTML5-tolerant DOM builder handling Bikeshed optional end tags."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=False)
        self.root = DOMNode("root")
        self.stack: list[DOMNode] = [self.root]

    def _close_inlines_and_p(self) -> None:
        while len(self.stack) > 1 and self.stack[-1].tag in (INLINE_TAGS | {"p"}):
            self.stack.pop()

    def handle_starttag(self, tag: str, attrs: list[tuple[str, Optional[str]]]) -> None:
        tag = tag.lower()
        attr_dict = {k: (v if v is not None else "") for k, v in attrs}
        if tag in VOID_TAGS:
            self.stack[-1].children.append(DOMNode(tag, attr_dict))
            return
        if tag in ("p", "ol", "ul", "dl", "table", "div", "h2", "h3", "h4", "hr"):
            self._close_inlines_and_p()
        elif tag == "li":
            while len(self.stack) > 1 and self.stack[-1].tag not in ("ol", "ul"):
                if self.stack[-1].tag == "li":
                    self.stack.pop()
                    break
                self.stack.pop()
        elif tag in ("dt", "dd"):
            while len(self.stack) > 1 and self.stack[-1].tag != "dl":
                self.stack.pop()
        elif tag == "tr":
            while len(self.stack) > 1 and self.stack[-1].tag not in ("table", "tbody", "thead"):
                self.stack.pop()
        elif tag in ("td", "th"):
            while len(self.stack) > 1 and self.stack[-1].tag != "tr":
                self.stack.pop()
        node = DOMNode(tag, attr_dict)
        self.stack[-1].children.append(node)
        self.stack.append(node)

    def handle_endtag(self, tag: str) -> None:
        tag = tag.lower()
        if tag in VOID_TAGS:
            return
        for i in range(len(self.stack) - 1, 0, -1):
            if self.stack[i].tag == tag:
                del self.stack[i:]
                return

    def handle_data(self, data: str) -> None:
        if data:
            self.stack[-1].children.append(data)

    def handle_entityref(self, name: str) -> None:
        self.stack[-1].children.append(htmllib.unescape(f"&{name};"))

    def handle_charref(self, name: str) -> None:
        self.stack[-1].children.append(htmllib.unescape(f"&#{name};"))

    def handle_comment(self, data: str) -> None:
        pass


def parse_bikeshed_dom(text: str) -> DOMNode:
    builder = BikeshedDOMBuilder()
    builder.feed(text)
    builder.close()
    return builder.root


def collect_sections(root: DOMNode) -> dict[str, list[DOMNode]]:
    """Group top-level children under their enclosing h2/h3/h4 heading IDs."""
    sections: dict[str, list[DOMNode]] = {}
    stack_ids: dict[int, str] = {}

    def walk(node: DOMNode) -> None:
        for child in node.children:
            if isinstance(child, str):
                continue
            if child.is_non_normative():
                continue
            if child.tag in ("h2", "h3", "h4"):
                level = int(child.tag[1])
                hid = child.attrs.get("id", "").strip()
                if hid:
                    stack_ids[level] = hid
                    for k in [k for k in stack_ids if k > level]:
                        del stack_ids[k]
                    sections.setdefault(hid, [])
            else:
                for sid in stack_ids.values():
                    sections.setdefault(sid, []).append(child)
                if child.tag in ("div", "section"):
                    walk(child)

    walk(root)
    return sections


def find_nodes(root: DOMNode, pred) -> list[DOMNode]:
    out: list[DOMNode] = []
    if pred(root):
        out.append(root)
    for c in root.children:
        if isinstance(c, DOMNode) and not c.is_non_normative():
            out.extend(find_nodes(c, pred))
    return out


# ============================================================================
# 2. Validation Errors Table (#writing)
# ============================================================================

@dataclass
class ValidationErrorSpec:
    spec_name: str
    lean_name: str


def error_name_to_lean(spec_name: str) -> str:
    acronyms = {"ASCII": "ASCII", "IPv4": "IPv4", "IPv6": "IPv6", "URL": "URL", "UTF": "UTF"}
    parts = spec_name.split("-")
    out: list[str] = []
    for i, p in enumerate(parts):
        if i == 0:
            if p == "IPv4":
                out.append("ipv4")
            elif p == "IPv6":
                out.append("ipv6")
            elif p == "URL":
                out.append("url")
            else:
                out.append(p[:1].lower() + p[1:])
        else:
            if p in acronyms:
                out.append(acronyms[p])
            else:
                out.append(p[:1].upper() + p[1:])
    return "".join(out)


def parse_validation_errors(sections: dict[str, list[DOMNode]]) -> list[ValidationErrorSpec]:
    writing_nodes = sections.get("writing", [])
    tables = [n for top in writing_nodes for n in find_nodes(top, lambda x: x.tag == "table")]
    if not tables:
        raise CompileError("Could not find validation error table under #writing")
    seen: set[str] = set()
    errors: list[ValidationErrorSpec] = []
    for tr in find_nodes(tables[0], lambda x: x.tag == "tr"):
        tds = [c for c in tr.children if isinstance(c, DOMNode) and c.tag == "td"]
        if not tds:
            continue
        dfns = find_nodes(tds[0], lambda x: x.tag == "dfn")
        if not dfns:
            continue
        spec_name = norm_ws(dfns[0].plain_text())
        if spec_name and spec_name not in seen:
            seen.add(spec_name)
            errors.append(ValidationErrorSpec(spec_name=spec_name, lean_name=error_name_to_lean(spec_name)))
    if not errors:
        raise CompileError("No validation error rows parsed from #writing table")
    return errors


# ============================================================================
# 3. Code Point / Character Set Expression Parser
# ============================================================================

class CharSetExpr:
    pass


@dataclass
class CSChar(CharSetExpr):
    cp: int


@dataclass
class CSRange(CharSetExpr):
    lo: int
    hi: int


@dataclass
class CSGreaterThan(CharSetExpr):
    cp: int


@dataclass
class CSBuiltin(CharSetExpr):
    kind: str  # C0, ASCII_ALNUM, SURROGATE, NONCHARACTER


@dataclass
class CSRef(CharSetExpr):
    lean_pred: str


@dataclass
class CSUnion(CharSetExpr):
    items: list[CharSetExpr]


@dataclass
class CSDiff(CharSetExpr):
    base: CharSetExpr
    excluded: list[CharSetExpr]


CHARSET_REF_MAP = {
    "forbidden host code point": "isForbiddenHostCP",
    "forbidden host code points": "isForbiddenHostCP",
    "forbidden domain code point": "isForbiddenDomainCP",
    "forbidden domain code points": "isForbiddenDomainCP",
    "c0 control percent-encode set": "inC0EncodeSet",
    "the c0 control percent-encode set": "inC0EncodeSet",
    "fragment percent-encode set": "inFragmentEncodeSet",
    "the fragment percent-encode set": "inFragmentEncodeSet",
    "query percent-encode set": "inQueryEncodeSet",
    "the query percent-encode set": "inQueryEncodeSet",
    "special-query percent-encode set": "inSpecialQueryEncodeSet",
    "the special-query percent-encode set": "inSpecialQueryEncodeSet",
    "path percent-encode set": "inPathEncodeSet",
    "the path percent-encode set": "inPathEncodeSet",
    "userinfo percent-encode set": "inUserinfoEncodeSet",
    "the userinfo percent-encode set": "inUserinfoEncodeSet",
    "component percent-encode set": "inComponentEncodeSet",
    "the component percent-encode set": "inComponentEncodeSet",
    "application/x-www-form-urlencoded percent-encode set": "inFormUrlencodedEncodeSet",
    "the application/x-www-form-urlencoded percent-encode set": "inFormUrlencodedEncodeSet",
    "url code points": "isURLCodePoint",
    "url code point": "isURLCodePoint",
}


_CP_PAT = r"U\+([0-9A-Fa-f]{4,6})(?:\s*\((?:[^()\n]|\(|\))\)|\s*\([A-Za-z0-9 -]+\)|\s+[A-Z0-9-]+(?:\s+[A-Z0-9-]+)*)?"


def parse_cp_token(tok: str) -> int:
    m = re.fullmatch(_CP_PAT, tok.strip(), re.I)
    if not m:
        raise CompileError(f"Expected U+XXXX token, got {tok!r}")
    return int(m.group(1), 16)


def parse_charset_rhs(marked_rhs: str) -> CharSetExpr:
    plain = norm_ws(strip_markers(marked_rhs))
    # Split off trailing ", excluding X and Y"
    excl_items: list[CharSetExpr] = []
    m_excl = re.search(r",\s*excluding\s+(.+)$", plain)
    if m_excl:
        excl_part = m_excl.group(1).strip().rstrip(".")
        plain = plain[: m_excl.start()].strip()
        for chunk in re.split(r"\s*(?:,|\band\b|\bor\b)\s*", excl_part):
            c = chunk.strip().lower()
            if not c:
                continue
            if c in ("surrogates", "surrogate"):
                excl_items.append(CSBuiltin("SURROGATE"))
            elif c in ("noncharacters", "noncharacter"):
                excl_items.append(CSBuiltin("NONCHARACTER"))
            elif re.match(r"^u\+[0-9a-f]+", c, re.I):
                excl_items.append(CSChar(parse_cp_token(chunk)))
            elif c in CHARSET_REF_MAP:
                excl_items.append(CSRef(CHARSET_REF_MAP[c]))
            else:
                raise CompileError(f"Unknown charset exclusion item: {chunk!r}")

    work = plain.rstrip(".")
    work = re.sub(r"^(?:a\s+)?percent-encode set consisting of\s+", "", work, flags=re.I)
    # Protect U+XXXX (c) and ranges before splitting on commas / conjunctions
    protected: list[str] = []

    def _prot(m: re.Match[str]) -> str:
        protected.append(m.group(0))
        return f"__CP{len(protected) - 1}__"

    work = re.sub(_CP_PAT, _prot, work)
    work = re.sub(r",\s*inclusive\b", " INCLUSIVE_MARK", work)
    raw_clauses = re.split(r"\s*(?:,|\band\b|\bor\b)\s*", work)

    def _unprot(s: str) -> str:
        return re.sub(r"__CP(\d+)__", lambda mm: protected[int(mm.group(1))], s)

    items: list[CharSetExpr] = []
    for raw in raw_clauses:
        cl_norm = re.sub(r"\s+", " ", _unprot(raw)).strip()
        if not cl_norm:
            continue
        cl_low = cl_norm.lower()
        # Strip leading articles / descriptors
        cl_low_s = re.sub(r"^(?:the|a|an)\s+", "", cl_low)
        cl_low_s = re.sub(r"^(?:all\s+)?code points\s+", "", cl_low_s)
        # 1. "greater than U+XXXX ..."
        m_gt = re.match(r"^greater than\s+(" + _CP_PAT + r")$", cl_low_s, re.I)
        if m_gt:
            items.append(CSGreaterThan(parse_cp_token(m_gt.group(1))))
            continue
        # 2. "in the range U+XXXX ... to U+YYYY ... INCLUSIVE_MARK" or "U+XXXX ... to U+YYYY ... INCLUSIVE_MARK"
        m_rng = re.match(
            r"^(?:in the range\s+)?(" + _CP_PAT + r")\s+to\s+(" + _CP_PAT + r")\s*INCLUSIVE_MARK$",
            re.sub(r"^(?:code points?\s+)", "", cl_norm, flags=re.I),
            re.I,
        )
        if m_rng:
            items.append(CSRange(parse_cp_token(m_rng.group(1)), parse_cp_token(m_rng.group(3))))
            continue
        # Strip leading "code point " / "code points " from U+...
        cl_cp = re.sub(r"^code points?\s+", "", cl_norm, flags=re.I)
        if re.match(r"^U\+[0-9A-Fa-f]{4,6}", cl_cp):
            items.append(CSChar(parse_cp_token(cl_cp)))
            continue
        if cl_low_s in ("c0 control", "c0 controls"):
            items.append(CSBuiltin("C0"))
            continue
        if cl_low_s in ("ascii alphanumeric",):
            items.append(CSBuiltin("ASCII_ALNUM"))
            continue
        if cl_low_s in CHARSET_REF_MAP:
            items.append(CSRef(CHARSET_REF_MAP[cl_low_s]))
            continue
        raise CompileError(f"Unrecognized CharSet clause: {cl_norm!r} (from {plain!r})")

    base: CharSetExpr = items[0] if len(items) == 1 else CSUnion(items)
    if excl_items:
        return CSDiff(base, excl_items)
    return base


def emit_charset_expr(expr: CharSetExpr, var: str = "c") -> str:
    if isinstance(expr, CSChar):
        return f"{var}.toNat == 0x{expr.cp:04X}"
    if isinstance(expr, CSRange):
        return f"(0x{expr.lo:04X} ≤ {var}.toNat && {var}.toNat ≤ 0x{expr.hi:04X})"
    if isinstance(expr, CSGreaterThan):
        return f"{var}.toNat > 0x{expr.cp:04X}"
    if isinstance(expr, CSBuiltin):
        if expr.kind == "C0":
            return f"isC0Control {var}"
        if expr.kind == "ASCII_ALNUM":
            return f"isASCIIAlnum {var}"
        if expr.kind == "SURROGATE":
            # Lean `Char` is already a valid Unicode scalar value (non-surrogate).
            return "false"
        if expr.kind == "NONCHARACTER":
            return f"isNoncharacter {var}"
        raise CompileError(f"Unknown builtin charset kind: {expr.kind}")
    if isinstance(expr, CSRef):
        return f"{expr.lean_pred} {var}"
    if isinstance(expr, CSUnion):
        if not expr.items:
            return "false"
        parts = [emit_charset_expr(x, var) for x in expr.items]
        if len(parts) == 1:
            return parts[0]
        return "(" + " ||\n   ".join(parts) + ")"
    if isinstance(expr, CSDiff):
        b = emit_charset_expr(expr.base, var)
        ex = " || ".join(emit_charset_expr(e, var) for e in expr.excluded)
        return f"({b} && !({ex}))"
    raise CompileError(f"Unhandled CharSetExpr: {expr!r}")


def parse_charsets(sections: dict[str, list[DOMNode]]) -> dict[str, tuple[str, CharSetExpr]]:
    """Parse forbidden host/domain CP, 8 percent-encode sets, and URL code points."""
    target_map = {
        "forbidden host code point": "isForbiddenHostCP",
        "forbidden domain code point": "isForbiddenDomainCP",
        "C0 control percent-encode set": "inC0EncodeSet",
        "fragment percent-encode set": "inFragmentEncodeSet",
        "query percent-encode set": "inQueryEncodeSet",
        "special-query percent-encode set": "inSpecialQueryEncodeSet",
        "path percent-encode set": "inPathEncodeSet",
        "userinfo percent-encode set": "inUserinfoEncodeSet",
        "component percent-encode set": "inComponentEncodeSet",
        "application/x-www-form-urlencoded percent-encode set": "inFormUrlencodedEncodeSet",
        "URL code point": "isURLCodePoint",
        "URL code points": "isURLCodePoint",
    }
    found: dict[str, tuple[str, CharSetExpr]] = {}
    for sec in ("host-miscellaneous", "percent-encoded-bytes", "url-writing"):
        for top in sections.get(sec, []):
            for p in find_nodes(top, lambda x: x.tag == "p"):
                plain = norm_ws(p.plain_text())
                for idx, ch in enumerate(p.children):
                    if isinstance(ch, DOMNode) and ch.tag == "dfn":
                        dvis = norm_ws(ch.plain_text())
                        if dvis in target_map:
                            lean_name = target_map[dvis]
                            after_nodes = p.children[idx + 1 :]
                            after_marked = norm_ws("".join(c if isinstance(c, str) else c.marked_text() for c in after_nodes))
                            m_rhs = re.match(r"^(?:is|are|includes)\s+(.+)$", after_marked)
                            if not m_rhs:
                                raise CompileError(f"Expected 'is/are/includes' after {dvis!r} in: {plain}")
                            found[lean_name] = (plain, parse_charset_rhs(m_rhs.group(1)))

    missing = set(target_map.values()) - set(found.keys())
    if missing:
        raise CompileError(f"Missing character set definitions: {sorted(missing)}")
    return found


# ============================================================================
# 4. Special Schemes Table & URL Miscellaneous (#url-miscellaneous)
# ============================================================================

def parse_special_schemes_table(sections: dict[str, list[DOMNode]]) -> list[tuple[str, Optional[int]]]:
    nodes = sections.get("url-miscellaneous", [])
    tables = [n for top in nodes for n in find_nodes(top, lambda x: x.tag == "table")]
    if not tables:
        raise CompileError("Could not find special scheme / default port table under #url-miscellaneous")
    out: list[tuple[str, Optional[int]]] = []
    for tr in find_nodes(tables[0], lambda x: x.tag == "tr"):
        cells = [c for c in tr.children if isinstance(c, DOMNode) and c.tag in ("td", "th")]
        if len(cells) < 2 or cells[0].tag == "th":
            continue
        scheme = norm_ws(cells[0].plain_text()).strip('"').strip("'")
        port_txt = norm_ws(cells[1].plain_text()).lower()
        port = None if port_txt == "null" else int(port_txt)
        out.append((scheme, port))
    if not out:
        raise CompileError("Empty special scheme table")
    return out


def parse_dot_segments(sections: dict[str, list[DOMNode]]) -> tuple[list[str], list[str]]:
    """Extract single-dot and double-dot case-insensitive patterns from #url-representation / #url-miscellaneous."""
    single: list[str] = []
    double: list[str] = []
    for sec in ("url-representation", "url-miscellaneous"):
        for top in sections.get(sec, []):
            for p in find_nodes(top, lambda x: x.tag == "p"):
                dfns = [norm_ws(d.plain_text()) for d in find_nodes(p, lambda x: x.tag == "dfn")]
                codes = [norm_ws(c.plain_text()).lower() for c in find_nodes(p, lambda x: x.tag == "code")]
                if "single-dot URL path segment" in dfns:
                    single = codes
                elif "double-dot URL path segment" in dfns:
                    double = codes
    if not single or not double:
        raise CompileError("Failed to parse single-dot / double-dot URL path segments")
    return single, double


# ============================================================================
# 5. Writing Grammars AST & Compiler (#host-writing & #url-writing)
# ============================================================================

def parse_single_cp_lit(marked_txt: str) -> Optional[str]:
    plain = norm_ws(strip_markers(marked_txt))
    m = re.fullmatch(r"U\+([0-9A-Fa-f]{4,6})\s*\([^)]*\)", plain)
    if m:
        return chr(int(m.group(1), 16))
    return None


@dataclass
class HostWritingSpec:
    ipv4_parts: int
    ipv4_min: int
    ipv4_max: int
    ipv4_sep: str
    ipv6_piece_min: int
    ipv6_piece_max: int
    ipv6_sep: str
    ipv6_full_pieces: int
    ipv6_compress_tok: str
    ipv6_max_compressed_pieces: int
    ipv6_v4_extra_pieces: int
    host_lbracket: str
    host_rbracket: str
    opaque_nonempty: bool
    opaque_has_ipv6: bool
    opaque_excl_fn: str


def parse_host_writing(sections: dict[str, list[DOMNode]]) -> HostWritingSpec:
    nodes = sections.get("host-writing", [])
    by_dfn: dict[str, DOMNode] = {}
    for top in nodes:
        if top.tag == "p":
            for d in find_nodes(top, lambda x: x.tag == "dfn"):
                by_dfn[norm_ws(d.plain_text())] = top
    # Extract ULs following <p> definitions
    ul_after: dict[str, DOMNode] = {}
    ol_after: dict[str, DOMNode] = {}
    for i, node in enumerate(nodes):
        if node.tag == "p":
            for d in find_nodes(node, lambda x: x.tag == "dfn"):
                dn = norm_ws(d.plain_text())
                if i + 1 < len(nodes) and nodes[i + 1].tag == "ul":
                    ul_after[dn] = nodes[i + 1]
                elif i + 1 < len(nodes) and nodes[i + 1].tag == "ol":
                    ol_after[dn] = nodes[i + 1]

    # Validate valid host string
    vh = norm_ws(by_dfn["valid host string"].plain_text())
    m_vh = re.search(r"U\+([0-9A-Fa-f]+)\s*\([^)]*\),\s*followed by a valid IPv6-address string,\s*followed by U\+([0-9A-Fa-f]+)\s*\([^)]*\)", vh)
    if not m_vh:
        raise CompileError(f"Cannot parse valid host string: {vh}")
    host_lb = chr(int(m_vh.group(1), 16))
    host_rb = chr(int(m_vh.group(2), 16))

    # Validate valid IPv4-address string
    v4 = norm_ws(by_dfn["valid IPv4-address string"].plain_text())
    m_v4 = re.search(
        r"four shortest possible strings of ASCII digits,\s*representing a decimal number in the range (\d+) to (\d+),\s*inclusive,\s*separated from each other by U\+([0-9A-Fa-f]+)",
        v4,
    )
    if not m_v4:
        raise CompileError(f"Cannot parse valid IPv4-address string: {v4}")
    ipv4_min, ipv4_max, ipv4_sep = int(m_v4.group(1)), int(m_v4.group(2)), chr(int(m_v4.group(3), 16))

    # Validate valid IPv6-piece string & pieces & address string
    v6p = norm_ws(by_dfn["valid IPv6-piece string"].plain_text())
    m_v6p = re.search(r"in the range (\d+) to (0x[0-9A-Fa-f]+|\d+),\s*inclusive", v6p)
    if not m_v6p:
        raise CompileError(f"Cannot parse valid IPv6-piece string: {v6p}")
    ipv6_piece_min = int(m_v6p.group(1), 0)
    ipv6_piece_max = int(m_v6p.group(2), 0)

    v6ps = norm_ws(by_dfn["valid IPv6-pieces string"].plain_text())
    m_v6ps = re.search(r"separated from each other by U\+([0-9A-Fa-f]+)", v6ps)
    if not m_v6ps:
        raise CompileError(f"Cannot parse valid IPv6-pieces string: {v6ps}")
    ipv6_sep = chr(int(m_v6ps.group(1), 16))

    v6_bullets = [norm_ws(li.plain_text()) for li in ul_after["valid IPv6-address string"].children if isinstance(li, DOMNode) and li.tag == "li"]
    if len(v6_bullets) != 3:
        raise CompileError(f"Expected 3 bullets for valid IPv6-address string, got {len(v6_bullets)}")
    m_full = re.search(r"effective piece length (\d+)", v6_bullets[0])
    m_comp = re.search(r"(U\+[0-9A-Fa-f]+\s+U\+[0-9A-Fa-f]+\s*\([^)]+\)).*is at most (\d+)", v6_bullets[2])
    if not m_full or not m_comp:
        raise CompileError(f"Cannot parse IPv6 bullets: {v6_bullets}")
    ipv6_full = int(m_full.group(1))
    ipv6_max_comp = int(m_comp.group(2))

    eff = norm_ws(by_dfn["effective piece length"].plain_text())
    m_eff = re.search(r"plus (\d+)\.", eff)
    if not m_eff:
        raise CompileError(f"Cannot parse effective piece length: {eff}")
    ipv6_v4_extra = int(m_eff.group(1))

    # valid opaque-host string
    oh_bullets = [norm_ws(li.plain_text()) for li in ul_after["valid opaque-host string"].children if isinstance(li, DOMNode) and li.tag == "li"]
    if len(oh_bullets) != 2:
        raise CompileError(f"Expected 2 bullets for valid opaque-host string, got {oh_bullets}")
    opaque_nonempty = "one or more" in oh_bullets[0]
    if not opaque_nonempty and "zero or more" not in oh_bullets[0]:
        raise CompileError(f"Unexpected opaque-host quantifier: {oh_bullets[0]}")
    if "excluding forbidden host code points" not in oh_bullets[0]:
        raise CompileError(f"Unexpected opaque-host exclusion: {oh_bullets[0]}")
    opaque_has_ipv6 = "valid IPv6-address string" in oh_bullets[1]

    return HostWritingSpec(
        ipv4_parts=4,
        ipv4_min=ipv4_min,
        ipv4_max=ipv4_max,
        ipv4_sep=ipv4_sep,
        ipv6_piece_min=ipv6_piece_min,
        ipv6_piece_max=ipv6_piece_max,
        ipv6_sep=ipv6_sep,
        ipv6_full_pieces=ipv6_full,
        ipv6_compress_tok="::",
        ipv6_max_compressed_pieces=ipv6_max_comp,
        ipv6_v4_extra_pieces=ipv6_v4_extra,
        host_lbracket=host_lb,
        host_rbracket=host_rb,
        opaque_nonempty=opaque_nonempty,
        opaque_has_ipv6=opaque_has_ipv6,
        opaque_excl_fn="isForbiddenHostCP",
    )


@dataclass
class URLWritingSpec:
    # Extracted characters, exclusions, constraints, and structures from #url-writing
    scheme_head_pred: str
    scheme_tail_base_pred: str
    scheme_extra_chars: list[str]
    port_max: int
    frag_sep: str
    query_sep: str
    scheme_sep: str
    authority_prefix: str
    path_sep: str
    non_auth_prefix: str
    query_excl: list[str]
    frag_excl: list[str]
    seg_excl: list[str]
    seg_forbid_dots: bool
    seg_has_dot_alts: bool
    opaque_path_excl: list[str]
    opaque_path_head_not: Optional[str]
    rel_frag_requires_base: bool
    url_requires_base_for_rel: bool
    rel_switch_cases: list[tuple[str, str]]
    file_rel_branches: list[str]
    abs_url_branches: list[str]
    non_special_body_alts: list[str]


def parse_cp_list_phrase(phrase: str) -> list[str]:
    """Parse 'U+002F (/) and U+003F (?)' etc. into Python chars."""
    cps = re.findall(r"U\+([0-9A-Fa-f]{4,6})", phrase)
    if not cps:
        raise CompileError(f"Expected U+XXXX list in {phrase!r}")
    return [chr(int(c, 16)) for c in cps]


def parse_url_writing(sections: dict[str, list[DOMNode]]) -> URLWritingSpec:
    nodes = sections.get("url-writing", [])
    by_dfn: dict[str, str] = {}
    after_nodes: dict[str, list[DOMNode]] = {}
    for idx, node in enumerate(nodes):
        if node.tag == "p":
            for d in find_nodes(node, lambda x: x.tag == "dfn"):
                dn = norm_ws(d.plain_text())
                by_dfn[dn] = norm_ws(node.plain_text())
                after_nodes[dn] = nodes[idx + 1 :]

    def need(name: str) -> str:
        if name not in by_dfn:
            raise CompileError(f"Missing #url-writing definition: {name!r}")
        return by_dfn[name]

    # 1. valid URL string
    v_url = need("valid URL string")
    if "absolute-URL-with-fragment string" not in v_url or "relative-URL-with-fragment string" not in v_url:
        raise CompileError(f"Unexpected valid URL string: {v_url}")
    url_req_base = "when a non-null base URL is given" in v_url

    # 2. absolute-URL-with-fragment string
    v_abs_frag = need("absolute-URL-with-fragment string")
    m_af = re.search(r"optionally followed by U\+([0-9A-Fa-f]+) \([^)]*\) and a URL-fragment string", v_abs_frag)
    if not m_af:
        raise CompileError(f"Unexpected absolute-URL-with-fragment string: {v_abs_frag}")
    frag_sep = chr(int(m_af.group(1), 16))

    # 3. absolute-URL string + trailing "any optionally followed by U+003F (?) and a URL-query string."
    v_abs = need("absolute-URL string")
    if "must be one of the following" not in v_abs:
        raise CompileError(f"Unexpected absolute-URL string: {v_abs}")
    abs_ul = next((n for n in after_nodes["absolute-URL string"] if n.tag == "ul"), None)
    abs_tail = next((n for n in after_nodes["absolute-URL string"] if n.tag == "p"), None)
    if not abs_ul or not abs_tail:
        raise CompileError("Missing <ul> or trailing <p> in absolute-URL string")
    abs_tail_txt = norm_ws(abs_tail.plain_text())
    m_q = re.search(r"any optionally followed by U\+([0-9A-Fa-f]+) \([^)]*\) and a URL-query string", abs_tail_txt)
    if not m_q:
        raise CompileError(f"Unexpected trailing query clause in absolute-URL string: {abs_tail_txt}")
    query_sep = chr(int(m_q.group(1), 16))
    abs_lis = [norm_ws(li.plain_text()) for li in abs_ul.children if isinstance(li, DOMNode) and li.tag == "li"]
    if len(abs_lis) != 3:
        raise CompileError(f"Expected 3 branches in absolute-URL string, got {abs_lis}")
    m_sc = re.search(r"followed by U\+([0-9A-Fa-f]+) \([^)]*\)", abs_lis[0])
    if not m_sc:
        raise CompileError(f"Cannot extract scheme separator from {abs_lis[0]}")
    scheme_sep = chr(int(m_sc.group(1), 16))
    # Parse non-special body alts from abs_lis[1]
    m_ns = re.search(r"one of:\s*(.+)$", abs_lis[1])
    if not m_ns:
        raise CompileError(f"Cannot extract non-special alternatives from {abs_lis[1]}")
    non_special_alts = [re.sub(r"^(?:or\s+)?(?:a|an)\s+", "", x.strip()).rstrip(".") for x in re.split(r",\s*(?:or\s+)?|\s+or\s+", m_ns.group(1))]

    # 4. URL-scheme string
    v_sch = need("URL-scheme string")
    cls_map = {
        "ascii alpha": "isASCIIAlpha",
        "ascii alphanumeric": "isASCIIAlnum",
        "ascii digit": "isASCIIDigit",
        "ascii upper alpha": "isASCIIUpperAlpha",
        "ascii lower alpha": "isASCIILowerAlpha",
    }
    m_sch = re.search(
        r"must be one ([^,]+),\s*followed by zero or more of (ASCII alpha|ASCII alphanumeric|ASCII digit)(?:,\s*(.+?))?\.",
        v_sch,
    )
    if not m_sch:
        raise CompileError(f"Cannot parse URL-scheme string: {v_sch}")
    head_key = m_sch.group(1).strip().lower()
    tail_key = m_sch.group(2).strip().lower()
    if head_key not in cls_map or tail_key not in cls_map:
        raise CompileError(f"Unknown character class in URL-scheme string: {v_sch}")
    scheme_head_pred = cls_map[head_key]
    scheme_tail_base_pred = cls_map[tail_key]
    scheme_extra_chars = parse_cp_list_phrase(m_sch.group(3)) if m_sch.group(3) else []

    # 5. relative-URL-with-fragment string
    v_rel_frag = need("relative-URL-with-fragment string")
    rel_req_base = "requires a non-null base URL" in v_rel_frag
    if "if base URL has an opaque path" not in v_rel_frag or "relative-URL string" not in v_rel_frag:
        raise CompileError(f"Unexpected relative-URL-with-fragment string: {v_rel_frag}")

    # 6. relative-URL string
    v_rel = need("relative-URL string")
    rel_ul = next((n for n in after_nodes["relative-URL string"] if n.tag == "ul"), None)
    rel_tail = next((n for n in after_nodes["relative-URL string"] if n.tag == "p"), None)
    if not rel_ul or not rel_tail:
        raise CompileError("Missing <ul> or trailing <p> in relative-URL string")
    rel_tail_txt = norm_ws(rel_tail.plain_text())
    if f"U+{ord(query_sep):04X}" not in rel_tail_txt or "URL-query string" not in rel_tail_txt:
        raise CompileError(f"Query separator mismatch in relative-URL string: {rel_tail_txt}")
    dl_in_rel = find_nodes(rel_ul, lambda x: x.tag == "dl")
    if not dl_in_rel:
        raise CompileError("Missing <dl class=switch> in relative-URL string")
    dts = [norm_ws(c.plain_text()) for c in dl_in_rel[0].children if isinstance(c, DOMNode) and c.tag == "dt"]
    dds = [norm_ws(c.plain_text()) for c in dl_in_rel[0].children if isinstance(c, DOMNode) and c.tag == "dd"]
    rel_switch_cases = list(zip(dts, dds))
    if len(rel_switch_cases) != 3:
        raise CompileError(f"Expected 3 relative-URL switch cases, got {rel_switch_cases}")

    # 7. scheme-relative-special-URL / scheme-relative-URL / opaque-host-and-port / URL-port
    v_srs = need("scheme-relative-special-URL string")
    m_auth = re.search(r'must be\s+"([^"]+)"', v_srs)
    if not m_auth:
        raise CompileError(f"Cannot extract '//' from scheme-relative-special-URL string: {v_srs}")
    authority_prefix = m_auth.group(1)

    port_ul = next((n for n in after_nodes["URL-port string"] if n.tag == "ul"), None)
    if not port_ul:
        raise CompileError("Missing <ul> in URL-port string")
    port_lis = [norm_ws(li.plain_text()) for li in port_ul.children if isinstance(li, DOMNode) and li.tag == "li"]
    if len(port_lis) != 2 or "16-bit unsigned integer" not in port_lis[1]:
        raise CompileError(f"Unexpected URL-port string bullets: {port_lis}")
    port_max = 65535

    v_sru = need("scheme-relative-URL string")
    if f'"{authority_prefix}"' not in v_sru or "opaque-host-and-port string" not in v_sru:
        raise CompileError(f"Unexpected scheme-relative-URL string: {v_sru}")

    v_ohp = need("opaque-host-and-port string")
    if "empty string" not in v_ohp or "valid opaque-host string" not in v_ohp or "URL-port string" not in v_ohp:
        raise CompileError(f"Unexpected opaque-host-and-port string: {v_ohp}")

    # 8. scheme-relative-file-URL string
    v_srf = need("scheme-relative-file-URL string")
    if f'"{authority_prefix}"' not in v_srf:
        raise CompileError(f"Unexpected scheme-relative-file-URL string: {v_srf}")
    srf_ul = next((n for n in after_nodes["scheme-relative-file-URL string"] if n.tag == "ul"), None)
    srf_lis = [norm_ws(li.plain_text()) for li in srf_ul.children if isinstance(li, DOMNode) and li.tag == "li"] if srf_ul else []
    if len(srf_lis) != 2:
        raise CompileError(f"Expected 2 bullets in scheme-relative-file-URL string, got {srf_lis}")

    # 9. path-absolute-URL / path-absolute-non-authority-URL
    v_pa = need("path-absolute-URL string")
    m_psep = re.search(r"must be U\+([0-9A-Fa-f]+) \([^)]*\),\s*followed by one or more URL-path-segment strings,\s*separated from each other by U\+([0-9A-Fa-f]+)", v_pa)
    if not m_psep:
        raise CompileError(f"Cannot parse path-absolute-URL string: {v_pa}")
    path_sep = chr(int(m_psep.group(1), 16))
    if chr(int(m_psep.group(2), 16)) != path_sep:
        raise CompileError("Path separator mismatch in path-absolute-URL string")

    v_pana = need("path-absolute-non-authority-URL string")
    m_nauth = re.search(r"that does not start with two U\+([0-9A-Fa-f]+) \([^)]*\) code points", v_pana)
    if not m_nauth:
        raise CompileError(f"Cannot parse path-absolute-non-authority-URL string: {v_pana}")
    c_nauth = chr(int(m_nauth.group(1), 16))
    non_auth_prefix = c_nauth + c_nauth

    # 10. path-relative-URL / path-relative-scheme-less-URL
    v_pr = need("path-relative-URL string")
    if "one or more URL-path-segment strings" not in v_pr or f"not start with U+{ord(path_sep):04X}" not in v_pr:
        raise CompileError(f"Unexpected path-relative-URL string: {v_pr}")
    v_prsl = need("path-relative-scheme-less-URL string")
    if "path-relative-URL string" not in v_prsl or "URL-scheme string" not in v_prsl:
        raise CompileError(f"Unexpected path-relative-scheme-less-URL string: {v_prsl}")

    # 11. opaque-path-URL string
    v_op = need("opaque-path-URL string")
    m_op = re.search(r"zero or more URL units(.*?),\s*the first of which \(if any\) is not U\+([0-9A-Fa-f]+)", v_op)
    if not m_op:
        raise CompileError(f"Cannot parse opaque-path-URL string: {v_op}")
    op_excl_clause = m_op.group(1).strip()
    opaque_path_excl = parse_cp_list_phrase(op_excl_clause) if "excluding" in op_excl_clause else []
    opaque_path_head_not = chr(int(m_op.group(2), 16))

    # 12. URL-path-segment string
    seg_ul = next((n for n in after_nodes["URL-path-segment string"] if n.tag == "ul"), None)
    if not seg_ul:
        raise CompileError("Missing <ul> in URL-path-segment string")
    seg_lis = [norm_ws(li.plain_text()) for li in seg_ul.children if isinstance(li, DOMNode) and li.tag == "li"]
    if len(seg_lis) != 3:
        raise CompileError(f"Expected 3 bullets in URL-path-segment string, got {seg_lis}")
    m_se = re.search(r"excluding (.+?),\s*that together are not a single-dot URL path segment or a double-dot URL path segment", seg_lis[0])
    if not m_se:
        raise CompileError(f"Cannot parse URL-path-segment exclusions: {seg_lis[0]}")
    seg_excl = parse_cp_list_phrase(m_se.group(1))
    seg_has_dots = ("single-dot" in seg_lis[1]) and ("double-dot" in seg_lis[2])

    # 13. URL-query string & URL-fragment string
    v_q = need("URL-query string")
    m_qe = re.search(r"excluding (.+?)\.?$", v_q)
    query_excl = parse_cp_list_phrase(m_qe.group(1)) if m_qe else []
    if not m_qe and "zero or more URL units." not in v_q:
        raise CompileError(f"Unexpected URL-query string: {v_q}")

    v_f = need("URL-fragment string")
    m_fe = re.search(r"excluding (.+?)\.?$", v_f)
    frag_excl = parse_cp_list_phrase(m_fe.group(1)) if m_fe else []
    if not m_fe and "zero or more URL units." not in v_f:
        raise CompileError(f"Unexpected URL-fragment string: {v_f}")

    return URLWritingSpec(
        scheme_head_pred=scheme_head_pred,
        scheme_tail_base_pred=scheme_tail_base_pred,
        scheme_extra_chars=scheme_extra_chars,
        port_max=port_max,
        frag_sep=frag_sep,
        query_sep=query_sep,
        scheme_sep=scheme_sep,
        authority_prefix=authority_prefix,
        path_sep=path_sep,
        non_auth_prefix=non_auth_prefix,
        query_excl=query_excl,
        frag_excl=frag_excl,
        seg_excl=seg_excl,
        seg_forbid_dots=True,
        seg_has_dot_alts=seg_has_dots,
        opaque_path_excl=opaque_path_excl,
        opaque_path_head_not=opaque_path_head_not,
        rel_frag_requires_base=rel_req_base,
        url_requires_base_for_rel=url_req_base,
        rel_switch_cases=rel_switch_cases,
        file_rel_branches=srf_lis,
        abs_url_branches=abs_lis,
        non_special_body_alts=non_special_alts,
    )


# ============================================================================
# 6. Imperative Algorithm AST / IR & Prose Parser
# ============================================================================

# Step / Statement IR nodes
@dataclass
class Stmt:
    pass


@dataclass
class SLet(Stmt):
    var: str
    expr: str  # Lean expression


@dataclass
class SSet(Stmt):
    target: str  # variable or field path like "url.scheme"
    expr: str


@dataclass
class SIf(Stmt):
    cond: str
    then_stmts: list[Stmt]
    else_stmts: list[Stmt] = field(default_factory=list)


@dataclass
class SReturn(Stmt):
    value: Optional[str] = None  # None => non-failure early return; "FAILURE" => failure


@dataclass
class SError(Stmt):
    err_ctor: str


@dataclass
class SAppend(Stmt):
    item: str
    target: str


@dataclass
class SPrepend(Stmt):
    item: str
    target: str


@dataclass
class SDeltaPointer(Stmt):
    delta: str  # Int expr to add to endPtr (negative for decrease)


@dataclass
class SStartOver(Stmt):
    pass


@dataclass
class SForEachChar(Stmt):
    var: str
    seq: str
    body: list[Stmt]


@dataclass
class SContinue(Stmt):
    pass


@dataclass
class SBreak(Stmt):
    pass


@dataclass
class SShortenPath(Stmt):
    pass


@dataclass
class SReplaceSecondChar(Stmt):
    target: str
    ch: str


@dataclass
class SAssert(Stmt):
    note: str


@dataclass
class SAction(Stmt):
    """Complex lower-level domain operation parsed from prose (e.g. setter/URL unit validation)."""
    code: str


def clean_code_lit(raw: str) -> str:
    return raw


def lean_char_lit(ch: str) -> str:
    if ch == "\\":
        return "'\\\\'"
    if ch == "'":
        return "'\\''"
    if ch == "\n":
        return "'\\n'"
    if ch == "\r":
        return "'\\r'"
    if ch == "\t":
        return "'\\t'"
    return f"'{ch}'"


def lean_str_lit(s: str) -> str:
    esc = s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\r", "\\r").replace("\t", "\\t")
    return f'"{esc}"'


def split_top_clauses(marked_text: str) -> list[str]:
    """
    Split a marked prose sentence into comma/semicolon-separated action clauses
    WITHOUT breaking inside:
      - `U+002E (.)` / `U+002C (,)` parentheticals
      - markers (\x01...\x02)
      - 'X, or Y' / 'X, and Y' inside conditions before 'then'
    """
    parts: list[str] = []
    cur: list[str] = []
    paren = 0
    in_marker = 0
    i = 0
    n = len(marked_text)
    while i < n:
        ch = marked_text[i]
        if ch == S_START:
            in_marker += 1
            cur.append(ch)
        elif ch == S_END:
            in_marker = max(0, in_marker - 1)
            cur.append(ch)
        elif in_marker == 0 and ch == "(":
            paren += 1
            cur.append(ch)
        elif in_marker == 0 and ch == ")":
            paren = max(0, paren - 1)
            cur.append(ch)
        elif in_marker == 0 and paren == 0 and ch in (",", ";"):
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
        i += 1
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


class ProseParser:
    """
    Honest prose parser for WHATWG URL algorithms:
      - `basic URL parser` (21 states / 20 <dd> state handlers)
      - `#host-parsing` (`host parser`, `domain parser`, `ends in a number checker`,
        `IPv4 parser`, `IPv4 number parser`, `IPv6 parser`, `opaque-host parser`)
      - `#percent-encoded-bytes`, `#url-miscellaneous`, `#host-serializing`, `#url-serializing`, `#api` setters.
    """

    def __init__(self, err_map: dict[str, str], state_map: dict[str, str]) -> None:
        self.err_map = err_map
        self.state_map = state_map

    # ---- Rich atom parsing ----

    def parse_atom_val(self, m: str, ctx_vars: dict[str, str]) -> str:
        t = norm_ws(m).rstrip(".,")
        p = norm_ws(strip_markers(t)).rstrip(".,")
        # 0. `a clone of X` (immutable in Lean!)
        m_cln = re.fullmatch(r"(?:a\s+)?\x01Aclone[^\x02]*\x02\s+of\s+(.+)", t)
        if m_cln:
            return self.parse_atom_val(m_cln.group(1), ctx_vars)
        # 1. Exact var `<x>`
        m_v = re.fullmatch(r"\x01V([^\x02]+)\x02", t)
        if m_v:
            v = m_v.group(1)
            if v in ctx_vars:
                return ctx_vars[v]
            return self.map_var(v)
        # 2. Code literal `...` or `"<code>...</code>"`
        m_q = re.fullmatch(r'"\x01C([^\x02]*)\x02"', t) or re.fullmatch(r"\x01C([^\x02]*)\x02", t)
        if m_q:
            return lean_str_lit(m_q.group(1))
        # 3. Link `[c]` or `[remaining]` or `the empty string` or percent-encode set
        m_a = re.fullmatch(r"\x01A([^\x02]+)\x02", t)
        if m_a:
            vis = m_a.group(1).split(S_SEP)[0]
            if vis == "c":
                return "cChar"
            if vis == "remaining":
                return "remaining"
            if vis == "UTF-8":
                return "UTF8"
            if vis in self.state_map:
                return f"ParserState.{self.state_map[vis]}"
            if vis.lower() in CHARSET_REF_MAP:
                return CHARSET_REF_MAP[vis.lower()]
        if p.lower() in CHARSET_REF_MAP:
            return CHARSET_REF_MAP[p.lower()]
        if p.lower().startswith("the ") and p.lower() in CHARSET_REF_MAP:
            return CHARSET_REF_MAP[p.lower()]
        # 3a. Strip leading `the ` before `<a>...percent-encode set</a>`
        if p.lower().startswith("the ") and p.lower()[4:] in CHARSET_REF_MAP:
            return CHARSET_REF_MAP[p.lower()[4:]]
        # 3b. `<a>encoding</a> is not <a>UTF-8</a>` handled in cond; allow value `'the <a...>percent-encode set</a>'`
        # 4. U+XXXX (ch) or U+XXXX NAME
        if re.fullmatch(_CP_PAT, p, re.I):
            cp = parse_cp_token(p)
            return lean_char_lit(chr(cp))
        # 5. The empty string / null / true / false / failure / « »
        if p in ("the empty string", "an empty string"):
            return '""'
        if p == "« »":
            return "URLPath.list []"
        if p == "the empty host" or p == "an empty host":
            return "Host.empty"
        if re.fullmatch(r"(.+)'s\s+\x01Apath[^\x02]*\x02\[0\]", t):
            owner_m = re.match(r"\x01V([^\x02]+)\x02", t)
            if owner_m and owner_m.group(1) == "base":
                return "((match (base.getD {}).path with | .list (s :: _) => s | _ => \"\"))"
            if owner_m:
                ov = self.map_var(owner_m.group(1))
                return f"((match {ov}.path with | .list (s :: _) => s | _ => \"\"))"
        if p == "null":
            return "none"
        if p == "true":
            return "true"
        if p == "false":
            return "false"
        if re.fullmatch(r"\d+", p):
            return p
        # 6. `<a>c</a>, <a>lowercased</a>` / `<c> lowercased`
        if re.fullmatch(r"(?:\x01V[^\x02]+\x02|\x01A[^\x02]+\x02),\s*\x01A[^\x02]+\x02", t):
            base_part = t.split(",", 1)[0].strip()
            base_expr = self.parse_atom_val(base_part, ctx_vars)
            if "ASCII lowercase" in t or "lowercased" in strip_markers(t):
                if base_expr == "cChar":
                    return "asciiLowerChar cChar"
                return f"asciiLowercase {base_expr}"
        # 7. Field access `<var>'s <field>`
        m_fld = re.fullmatch(r"(?:\x01V([^\x02]+)\x02|\x01Athis[^\x02]*\x02)(?:'s|'s)\s+(.+)", t)
        if m_fld:
            owner_raw = m_fld.group(1) or "this"
            fld_raw = norm_ws(strip_markers(m_fld.group(2))).lower()
            return self.map_field(owner_raw, fld_raw, ctx_vars)
        # 8. `[this]'s [URL]'s <field>`
        m_this_fld = re.fullmatch(r"\x01Athis[^\x02]*\x02's\s+\x01AURL[^\x02]*\x02's\s+(.+)", t)
        if m_this_fld:
            fld_raw = norm_ws(strip_markers(m_this_fld.group(1))).lower()
            return self.map_field("url", fld_raw, ctx_vars)
        # 9. `<a>url</a>'s <field>'s default port`
        if "default port" in p:
            return "defaultPort url.scheme"
        # 10. `<a>UTF-8 percent-encode</a> <a>c</a> using the <a>...</a>`
        m_pe = re.match(
            r"\x01AUTF-8 percent-encode[^\x02]*\x02\s+(.+?)\s+using the\s+(.+)$",
            t,
        )
        if m_pe:
            arg = self.parse_atom_val(m_pe.group(1), ctx_vars)
            eset = self.map_encode_set(m_pe.group(2))
            if arg in ("cChar", "cp", "codePoint"):
                return f"utf8PercentEncodeByte {eset} {arg}"
            return f"utf8PercentEncodeString {eset} {arg}"
        # 11. `"foo", followed by ...` or `U+002E (.), followed by ...`
        if ", followed by " in t:
            idx = t.index(", followed by ")
            lhs = self.parse_atom_val(t[:idx], ctx_vars)
            rhs = self.parse_atom_val(t[idx + len(", followed by ") :], ctx_vars)
            return f"({lhs} ++ {rhs})"
        raise CompileError(f"Cannot parse value expression: {t!r} (plain: {p!r})")

    def map_var(self, v: str) -> str:
        mapping = {
            "state override": "stateOverride",
            "state": "st.state",
            "url": "st.url",
            "base": "base",
            "buffer": "st.buffer",
            "pointer": "st.pointer",
            "atSignSeen": "st.atSignSeen",
            "insideBrackets": "st.insideBrackets",
            "passwordTokenSeen": "st.passwordTokenSeen",
            "encoding": "encoding",
            "encodedCodePoints": "encodedCodePoints",
            "codePoint": "cp",
            "host": "parsedHost",
            "port": "parsedPort",
            "asciiDomain": "asciiDomain",
            "strictResult": "strictResult",
            "result": "result",
            "domain": "domain",
            "input": "input",
            "address": "address",
            "output": "output",
            "compress": "compress",
            "pieceIndex": "pieceIndex",
            "swaps": "swaps",
            "numbersSeen": "numbersSeen",
            "ipv4Piece": "ipv4Piece",
            "number": "num",
            "value": "val",
            "length": "len",
            "R": "radix",
            "validationError": "hasErr",
            "parts": "parts",
            "part": "part",
            "last": "last",
            "numbers": "numbers",
            "ipv4": "ipv4",
            "counter": "counter",
            "n": "n",
            "i": "i",
            "ignore0": "ignore0",
            "separator": "sep",
            "longestIndex": "longestIndex",
            "longestSize": "longestSize",
            "foundIndex": "foundIndex",
            "foundSize": "foundSize",
        }
        return mapping.get(v, v)

    def map_field(self, owner: str, fld_raw: str, ctx_vars: dict[str, str]) -> str:
        o = ctx_vars.get(owner, self.map_var(owner))
        if owner == "base" and o == "base":
            o = "(base.getD {})"
        fld_map = {
            "scheme": f"{o}.scheme",
            "username": f"{o}.username",
            "password": f"{o}.password",
            "host": f"{o}.host",
            "port": f"{o}.port",
            "path": f"{o}.path",
            "query": f"{o}.query",
            "fragment": f"{o}.fragment",
            "code point length": f"{o}.length",
            "length": f"{o}.length",
            "size": f"{o}.length",
        }
        if fld_raw in fld_map:
            return fld_map[fld_raw]
        m_sub = re.match(r"(.+?)'s\s+(.+)", fld_raw)
        if m_sub:
            sub = self.map_field(owner, m_sub.group(1), ctx_vars)
            rest = m_sub.group(2)
            if rest in ("size", "length"):
                return f"{sub}.length"
            if rest == "default port":
                return f"defaultPort {sub}"
        raise CompileError(f"Unknown field access {owner!r}'s {fld_raw!r}")

    def map_encode_set(self, m: str) -> str:
        p = norm_ws(strip_markers(m)).lower()
        for k, v in CHARSET_REF_MAP.items():
            if k in p:
                return v
        raise CompileError(f"Unknown percent-encode set: {p!r}")

    # ---- Condition parsing ----

    def parse_cond(self, marked: str, ctx_vars: dict[str, str]) -> str:
        t = norm_ws(marked).rstrip(".,:")
        t = re.sub(r"^if\s+", "", t, flags=re.I).strip()
        plain = norm_ws(strip_markers(t))

        # 1. "neither A, nor B"
        m_nei = re.match(r"^neither\s+(.+?),\s*nor\s+(.+)$", t, re.I)
        if m_nei:
            a = self.parse_cond(m_nei.group(1), ctx_vars)
            b = self.parse_cond(m_nei.group(2), ctx_vars)
            return f"!({a} || {b})"

        # Strip balanced outer "either ..." when splitting disjunction
        if t.lower().startswith("either "):
            # e.g. "either url includes credentials or url's port is non-null"
            inner_e = t[7:].strip()
            ts = self._split_top_bool(inner_e)
            if ts is not None:
                op, parts = ts
                sub_conds = [self.parse_cond(pt, ctx_vars) for pt in parts]
                joiner = " && " if op == "and" else " || "
                return "(" + joiner.join(sub_conds) + ")"

        # 2. Check top-level boolean connectives by English precedence (semicolon > comma-conj > bare conj)
        top_split = self._split_top_bool(t)
        if top_split is not None:
            op, parts = top_split
            sub_conds = [self.parse_cond(pt, ctx_vars) for pt in parts]
            joiner = " && " if op == "and" else " || "
            return "(" + joiner.join(sub_conds) + ")"

        # 3. Single predicate patterns
        # `<subj> has a [non-null|null] <field>`
        m_has_fld = re.fullmatch(r"(.+?)\s+has\s+a\s+(non-null|null)\s+(.+)", t)
        if m_has_fld:
            owner_raw = m_has_fld.group(1).strip()
            kind = m_has_fld.group(2)
            fld_raw = norm_ws(strip_markers(m_has_fld.group(3))).lower()
            ov = extract_vars(owner_raw)
            fld_expr = self.map_field(ov[0] if ov else strip_markers(owner_raw), fld_raw, ctx_vars)
            return f"{fld_expr}.isSome" if kind == "non-null" else f"{fld_expr}.isNone"

        # Special phrase: "url is special" / "base is special" / "url is not special"
        m_sp = re.fullmatch(r"\x01V([^\x02]+)\x02\s+\x01Ais (not )?special[^\x02]*\x02", t)
        if m_sp:
            v = ctx_vars.get(m_sp.group(1), self.map_var(m_sp.group(1)))
            if m_sp.group(1) == "base":
                v = "(base.getD {})"
            return f"!{v}.isSpecial" if m_sp.group(2) else f"{v}.isSpecial"
        # "base is non-null" / "base is null" / "state override is given" / "state override is not given"
        m_giv = re.fullmatch(r"(\x01V[^\x02]+\x02)\s+is\s+(not\s+)?given", t)
        if m_giv:
            v = self.parse_atom_val(m_giv.group(1), ctx_vars)
            return f"{v}.isNone" if m_giv.group(2) else f"{v}.isSome"
        m_nul = re.fullmatch(r"(.+?)\s+is\s+(non-null|null)", t)
        if m_nul:
            subj = self.parse_atom_val(m_nul.group(1), ctx_vars)
            return f"{subj}.isSome" if m_nul.group(2) == "non-null" else f"{subj}.isNone"
        # "X has an opaque path" / "X does not have an opaque path"
        m_opq = re.fullmatch(r"(.+?)\s+(does not have|has)\s+an?\s+\x01Aopaque path[^\x02]*\x02", t)
        if m_opq:
            subj = self.parse_atom_val(m_opq.group(1), ctx_vars)
            if subj == "base":
                subj = "(base.getD {})"
            neg = "not" in m_opq.group(2)
            return f"!{subj}.opaquePath" if neg else f"{subj}.opaquePath"
        # "X includes credentials"
        m_cred = re.fullmatch(r"(.+?)\s+\x01Aincludes credentials[^\x02]*\x02", t)
        if m_cred:
            subj = self.parse_atom_val(m_cred.group(1), ctx_vars)
            return f"{subj}.includesCredentials"
        # "X cannot have a username/password/port"
        m_cnh = re.fullmatch(r"(.+?)\s+\x01Acannot have a username/password/port[^\x02]*\x02", t)
        if m_cnh:
            subj = self.parse_atom_val(m_cnh.group(1), ctx_vars)
            return f"cannotHaveUsernamePasswordPort {subj}"
        # "X's path is empty" / "path is not empty"
        m_emp = re.fullmatch(r"(.+?)\s+\x01Ais\s+empty[^\x02]*\x02", t)
        if m_emp:
            subj = self.parse_atom_val(m_emp.group(1), ctx_vars)
            return f"({subj} == .list [])"
        # "remaining starts with ..." / "remaining does not start with ..."
        m_st = re.fullmatch(
            r"(.+?)\s+(starts with|does not start with)\s+(.+)",
            t,
        )
        if m_st:
            subj = self.parse_atom_val(m_st.group(1), ctx_vars)
            neg = "does not" in m_st.group(2)
            rhs_t = m_st.group(3).strip()
            expr = self._parse_starts_with(subj, rhs_t)
            return f"!({expr})" if neg else expr
        # "code point substring from pointer to the end of input does not start with a Windows drive letter"
        m_win = re.search(
            r"(?:the\s+)?(?:\x01Acode point substring[^\x02]*\x02|substring(?:\s+of\s+\x01Vinput\x02)?)\s+from\s+\x01Vpointer\x02\s+to the end of\s+\x01Vinput\x02\s+(does not\s+)?\x01Astarts? with a Windows drive letter[^\x02]*\x02",
            t,
        )
        if m_win:
            e = "startsWithWindowsDriveLetterList (cs.drop st.pointer)"
            return f"!{e}" if m_win.group(1) else e
        # "<a>c</a> is U+0025 (%) and <a>remaining</a> does not start with two <a>ASCII hex digits</a>" handled by top_split;
        # Single clause "remaining does not start with two ASCII hex digits":
        if re.fullmatch(r"\x01Aremaining[^\x02]*\x02\s+does not start with two\s+\x01AASCII hex digits[^\x02]*\x02", t):
            return "!hasTwoHexAfter cs st.pointer"
        # "url's path[0] is [not] a normalized Windows drive letter"
        m_nwdl = re.fullmatch(r"(.+?)\s+is\s+(not\s+)?a\s+\x01Anormalized Windows drive letter[^\x02]*\x02", t)
        if m_nwdl:
            lhs = m_nwdl.group(1)
            if "path" in strip_markers(lhs):
                ov = extract_vars(lhs)
                obj = "(base.getD {})" if (ov and ov[0] == "base") else "st.url"
                e = f"(match {obj}.path with | .list (s :: _) => isNormalizedWindowsDriveLetter s | _ => false)"
                return f"!{e}" if m_nwdl.group(2) else e
        # "<owner>'s path's size is greater than N" / "is less than N"
        m_sz = re.fullmatch(r"(.+?)'s\s+\x01Apath[^\x02]*\x02's\s+\x01Asize[^\x02]*\x02\s+is\s+(greater|less)\s+than\s+(\d+)", t)
        if m_sz:
            ov = extract_vars(m_sz.group(1))
            obj = "(base.getD {})" if (ov and ov[0] == "base") else (self.map_var(ov[0]) if ov else "st.url")
            op = ">" if m_sz.group(2) == "greater" else "<"
            num = m_sz.group(3)
            return f"(match {obj}.path with | .list segs => segs.length {op} {num} | .opaque _ => false)"
        # "buffer is a single-dot URL path segment" / "double-dot URL path segment"
        m_dot = re.fullmatch(r"(.+?)\s+is\s+(not\s+)?a\s+\x01A(single-dot|double-dot) URL path segment[^\x02]*\x02", t)
        if m_dot:
            subj = self.parse_atom_val(m_dot.group(1), ctx_vars)
            fn = "isSingleDotSegment" if m_dot.group(3) == "single-dot" else "isDoubleDotSegment"
            return f"!{fn} {subj}" if m_dot.group(2) else f"{fn} {subj}"
        # "buffer is a Windows drive letter"
        m_wd = re.fullmatch(r"(.+?)\s+is\s+(not\s+)?a\s+\x01AWindows drive letter[^\x02]*\x02", t)
        if m_wd:
            subj = self.parse_atom_val(m_wd.group(1), ctx_vars)
            return f"!isWindowsDriveLetter {subj}" if m_wd.group(2) else f"isWindowsDriveLetter {subj}"
        # "<subj> is [not] ..." (EOF, char list, char class, var, string, failure)
        m_is = re.fullmatch(r"(.+?)\s+is\s+(.+)", t)
        if m_is:
            subj_raw, rhs_raw = m_is.group(1).strip(), m_is.group(2).strip()
            return self._parse_is_pred(subj_raw, rhs_raw, ctx_vars)

        raise CompileError(f"Unrecognized condition: {t!r} (plain: {plain!r})")

    def _split_top_bool(self, t: str) -> Optional[tuple[str, list[str]]]:
        """Split compound boolean conditions by English precedence: `;` > `, conj` > bare `conj`."""
        pred_kw = re.compile(r"\b(?:is|are|has|have|starts?|includes|cannot|neither|contains|does)\b", re.I)
        ellipsis_verb = re.compile(r"^(?:has|is|are|does\s+not|cannot|includes)\b", re.I)

        # Tiered separators from lowest precedence to highest
        tiers = [
            [("; or ", "or"), ("; and ", "and")],
            [(", and ", "and"), (", or ", "or")],
            [(" and ", "and"), (" or ", "or")],
        ]

        # Collect all top-level separator matches (do not split inside a `neither ... nor ...` phrase!)
        def find_seps(src: str, sep_list):
            hits: list[tuple[int, int, str]] = []
            i, n, paren, in_m = 0, len(src), 0, 0
            while i < n:
                ch = src[i]
                if ch == S_START:
                    in_m += 1
                elif ch == S_END:
                    in_m = max(0, in_m - 1)
                elif in_m == 0 and ch == "(":
                    paren += 1
                elif in_m == 0 and ch == ")":
                    paren = max(0, paren - 1)
                elif in_m == 0 and paren == 0:
                    if re.match(r"neither\b", src[i:], re.I):
                        # `neither ... nor ...` binds all remaining bare conjunctions in this span
                        break
                    for sep, op in sep_list:
                        if src.startswith(sep, i):
                            hits.append((i, i + len(sep), op))
                            i += len(sep) - 1
                            break
                i += 1
            return hits

        def split_with_ellipsis(op_filter: str, hits: list[tuple[int, int, str]]) -> Optional[tuple[str, list[str]]]:
            pts = [(a, b) for (a, b, op) in hits if op == op_filter]
            if not pts:
                return None
            pieces: list[str] = []
            prev = 0
            valid_pts: list[tuple[int, int]] = []
            for idx_p, (a, b) in enumerate(pts):
                left = t[prev:a].strip()
                next_a = pts[idx_p + 1][0] if idx_p + 1 < len(pts) else len(t)
                right = t[b:next_a].strip()
                if pred_kw.search(strip_markers(left)) and pred_kw.search(strip_markers(right)):
                    valid_pts.append((a, b))
                    pieces.append(left)
                    prev = b
            if not valid_pts:
                return None
            pieces.append(t[prev:].strip())
            # Handle "A, B, and C" where pieces[0] has top-level comma between two predicates
            expanded: list[str] = []
            for idx_pc, pc in enumerate(pieces):
                if idx_pc == 0 and op_filter in ("and", "or"):
                    c_hits = find_seps(pc, [(", ", op_filter)])
                    sub_prev = 0
                    sub_pieces: list[str] = []
                    for ca, cb, _ in c_hits:
                        l_s = pc[sub_prev:ca].strip()
                        r_s = pc[cb:].strip()
                        if pred_kw.search(strip_markers(l_s)) and pred_kw.search(strip_markers(r_s)):
                            sub_pieces.append(l_s)
                            sub_prev = cb
                    if sub_pieces:
                        sub_pieces.append(pc[sub_prev:].strip())
                        expanded.extend(sub_pieces)
                        continue
                expanded.append(pc)
            # Propagate leading `<var>` subject for verb-initial ellipsis (`url includes X or has Y`)
            # and possessive anaphora (`its host` -> `<var>'s host`)
            fixed: list[str] = []
            m_first_subj = re.match(r"^(\x01V[^\x02]+\x02)(?:'s|\s+)", expanded[0])
            subj_tok = m_first_subj.group(1) if m_first_subj else None
            for k, pc in enumerate(expanded):
                if k > 0 and subj_tok:
                    if ellipsis_verb.match(strip_markers(pc)):
                        pc = f"{subj_tok} {pc}"
                    elif re.match(r"^its\s+", pc, re.I):
                        pc = re.sub(r"^its\s+", f"{subj_tok}'s ", pc, count=1, flags=re.I)
                fixed.append(pc)
            return (op_filter, fixed)

        for tier in tiers:
            hits = find_seps(t, tier)
            if not hits:
                continue
            # Prefer `or` then `and` within same precedence tier (e.g. `, or ` vs `, and `)
            ops_present = {op for _, _, op in hits}
            for op_cand in ("or", "and"):
                if op_cand in ops_present:
                    res = split_with_ellipsis(op_cand, hits)
                    if res is not None:
                        return res
        return None

    def _parse_starts_with(self, subj: str, rhs: str) -> str:
        rhs_s = norm_ws(rhs)
        rhs_p = norm_ws(strip_markers(rhs_s))
        # Handle `X or Y` alternatives inside starts-with
        if " or " in rhs_s and not rhs_s.startswith('"'):
            alts = [a.strip() for a in rhs_s.split(" or ")]
            return "(" + " || ".join(self._parse_starts_with(subj, a) for a in alts) + ")"
        if rhs_p.startswith("a ") or rhs_p.startswith("an "):
            rhs_s = re.sub(r"^(?:a|an)\s+", "", rhs_s, count=1)
        m_c = re.fullmatch(r'"\x01C([^\x02]*)\x02"', rhs_s)
        if m_c:
            lit = m_c.group(1)
            chars = ", ".join(lean_char_lit(ch) for ch in lit)
            if subj == "remaining":
                return f"remaining.take {len(lit)} == [{chars}]"
            return f"({subj}.startsWith {lean_str_lit(lit)})"
        if re.fullmatch(_CP_PAT, norm_ws(strip_markers(rhs_s)), re.I):
            ch = chr(parse_cp_token(strip_markers(rhs_s)))
            if subj == "remaining":
                return f"remaining.head? == some {lean_char_lit(ch)}"
        if rhs_p == "two ASCII hex digits" and subj == "remaining":
            return "hasTwoHexAfter cs st.pointer"
        if "Windows drive letter" in rhs_p:
            if subj == "remaining":
                return "startsWithWindowsDriveLetterList remaining"
            return f"startsWithWindowsDriveLetter {subj}"
        raise CompileError(f"Unsupported 'starts with' target: {rhs_s!r} on {subj}")

    def _parse_is_pred(self, subj_raw: str, rhs_raw: str, ctx_vars: dict[str, str]) -> str:
        subj_p = norm_ws(strip_markers(subj_raw))
        # Special case: `<a>c</a> is [not] ...` where `c : Option Char`!
        if subj_p == "c":
            return self._parse_c_pred(rhs_raw)
        subj = self.parse_atom_val(subj_raw, ctx_vars)
        rhs = rhs_raw.strip()
        neg = False
        if rhs.startswith("not "):
            neg = True
            rhs = rhs[4:].strip()
        rhs_p = norm_ws(strip_markers(rhs))

        if rhs_p == "failure":
            cond = f"{subj}.isNone"
            return f"!{cond}" if neg else cond
        if rhs_p == "the empty string":
            cond = f'({subj} == "")'
            return f"!{cond}" if neg else cond
        if rhs_p == "the empty host" or rhs_p == "an empty host":
            cond = f"({subj} == some Host.empty)" if subj.endswith(".host") else f"({subj} == Host.empty)"
            return f"!{cond}" if neg else cond
        if rhs_p == "a special scheme":
            cond = f"isSpecialScheme {subj}"
            return f"!{cond}" if neg else cond
        if rhs_p == "a 16-bit unsigned integer":
            cond = f"({subj} ≤ 65535)"
            return f"!{cond}" if neg else cond
        if rhs_p in ("an ASCII alpha", "an ASCII alphanumeric", "an ASCII digit", "an ASCII hex digit"):
            fn = {
                "an ASCII alpha": "isASCIIAlpha",
                "an ASCII alphanumeric": "isASCIIAlnum",
                "an ASCII digit": "isASCIIDigit",
                "an ASCII hex digit": "isASCIIHexDigit",
            }[rhs_p]
            cond = f"{fn} {subj}"
            return f"!{cond}" if neg else cond
        # `"http"` or `"ws" or "wss"` or `<state>` or `<var>`
        # Split alternatives by `, or ` / ` or `
        alts = [x.strip() for x in re.split(r"\s*,\s*or\s+|\s+or\s+|\s*,\s*", rhs) if x.strip()]
        if len(alts) > 1 and all(
            re.fullmatch(r'"\x01C[^\x02]*\x02"', a) or re.fullmatch(_CP_PAT, norm_ws(strip_markers(a)), re.I)
            for a in alts
        ):
            eqs = []
            for a in alts:
                v = self.parse_atom_val(a, ctx_vars)
                eqs.append(f"({subj} == {v})")
            cond = "(" + " || ".join(eqs) + ")"
            return f"!{cond}" if neg else cond
        # Check single comparison with UTF8 (`encoding is not UTF-8` -> `!st.encodingIsUTF8`)
        if subj == "encoding" and rhs_p == "UTF-8":
            return "st.encodingIsUTF8" if not neg else "!st.encodingIsUTF8"
        # Single comparison
        val = self.parse_atom_val(rhs, ctx_vars)
        if subj == "parsedHost" and val == '"localhost"':
            cond = '(parsedHost == Host.domain "localhost")'
        elif subj == "parsedPort" and "defaultPort" in val:
            cond = f"(({val}).map UInt16.toNat == some parsedPort)"
        elif subj.startswith("ParserState.") or val.startswith("ParserState."):
            if subj == "stateOverride":
                cond = f"({subj} == some {val})"
            else:
                cond = f"({subj} == {val})"
        else:
            cond = f"({subj} == {val})"
        return f"!{cond}" if neg else cond

    def _parse_c_pred(self, rhs_raw: str) -> str:
        rhs = rhs_raw.strip().rstrip(".;,")
        # Handle elided conjunction like `not a URL code point and not U+0025 (%)`
        if " and not " in rhs:
            lhs, r_part = rhs.split(" and ", 1)
            return f"({self._parse_c_pred(lhs)} && {self._parse_c_pred(r_part)})"
        neg = False
        if rhs.startswith("not "):
            neg = True
            rhs = rhs[4:].strip()
        # Handle "neither A nor B"
        m_nei = re.fullmatch(r"neither\s+(.+?)\s+nor\s+(.+)", rhs)
        if m_nei:
            a = self._parse_c_pred(m_nei.group(1))
            b = self._parse_c_pred(m_nei.group(2))
            return f"!({a} || {b})"
        # Split alternatives like "the EOF code point, U+002F (/), U+003F (?), or U+0023 (#)"
        alts = [x.strip() for x in re.split(r"\s*,\s*or\s+|\s+or\s+|\s*,\s*", rhs) if x.strip()]
        checks: list[str] = []
        for a in alts:
            ap = norm_ws(strip_markers(a))
            if ap in ("the EOF code point", "EOF code point"):
                checks.append("cOpt.isNone")
            elif ap in ("an ASCII alpha", "ASCII alpha"):
                checks.append("cOpt.any isASCIIAlpha")
            elif ap in ("an ASCII alphanumeric", "ASCII alphanumeric"):
                checks.append("cOpt.any isASCIIAlnum")
            elif ap in ("an ASCII digit", "ASCII digit"):
                checks.append("cOpt.any isASCIIDigit")
            elif ap in ("an ASCII hex digit", "ASCII hex digit"):
                checks.append("cOpt.any isASCIIHexDigit")
            elif re.fullmatch(_CP_PAT, ap, re.I):
                ch = chr(parse_cp_token(ap))
                checks.append(f"(cOpt == some {lean_char_lit(ch)})")
            elif ap == "a URL code point":
                checks.append("cOpt.any isURLCodePoint")
            elif ap == "a forbidden host code point":
                checks.append("cOpt.any isForbiddenHostCP")
            else:
                raise CompileError(f"Unknown `c is ...` predicate atom: {a!r} (from {rhs_raw!r})")
        res = checks[0] if len(checks) == 1 else "(" + " || ".join(checks) + ")"
        return f"!{res}" if neg else res

    # ---- Sentence / Statement parsing ----

    def parse_ol(self, ol: DOMNode, ctx_vars: dict[str, str]) -> list[Stmt]:
        """Parse an <ol> list, stitching adjacent If / Otherwise chains cleanly."""
        lis = [c for c in ol.children if isinstance(c, DOMNode) and c.tag == "li"]
        stmts: list[Stmt] = []
        for li in lis:
            parsed = self.parse_li(li, ctx_vars)
            # Attach 'Otherwise, ...' to preceding SIf!
            if parsed and isinstance(parsed[0], _OtherwiseMarker):
                mk = parsed[0]
                if not stmts or not isinstance(stmts[-1], SIf):
                    raise CompileError(f"Dangling Otherwise without preceding If: {mk.cond!r}")
                # Walk down rightmost else chain
                cur = stmts[-1]
                while len(cur.else_stmts) == 1 and isinstance(cur.else_stmts[0], SIf):
                    # Wait: only attach to innermost `If` if it was an `Otherwise, if` chain!
                    cur = cur.else_stmts[0]
                if cur.else_stmts:
                    raise CompileError("Multiple Otherwise clauses on same If")
                if mk.cond is None:
                    cur.else_stmts = mk.stmts
                else:
                    cur.else_stmts = [SIf(mk.cond, mk.stmts, [])]
            else:
                stmts.extend(parsed)
        return stmts

    def parse_li(self, li: DOMNode, ctx_vars: dict[str, str]) -> list[Stmt]:
        """Parse a single <li> node (may contain <p>, <ul>, <ol>, and inline children)."""
        blocks: list[DOMNode] = []
        inline_buf: list[str] = []
        for c in li.children:
            if isinstance(c, str):
                if c.strip():
                    inline_buf.append(c)
            elif c.is_non_normative():
                continue
            elif c.tag in ("p", "ol", "ul", "dl"):
                if inline_buf:
                    blocks.append(DOMNode("p", {}, ["".join(inline_buf)]))
                    inline_buf.clear()
                blocks.append(c)
            else:
                inline_buf.append(c.marked_text())
        if inline_buf:
            blocks.append(DOMNode("p", {}, ["".join(inline_buf)]))

        if not blocks:
            return []

        # Case 1: <p>If one of the following is true:</p> <ul>...</ul> <p>then [preamble]:</p> <ol>...</ol>
        if (
            len(blocks) >= 2
            and blocks[0].tag == "p"
            and blocks[1].tag == "ul"
        ):
            p0 = norm_ws(blocks[0].marked_text())
            p0_plain = norm_ws(strip_markers(p0))
            is_otherwise = p0_plain.lower().startswith("otherwise,")
            if "one of the following is true" not in p0_plain:
                raise CompileError(f"Expected 'one of the following is true' before <ul>, got {p0_plain!r}")
            ul_conds = []
            for uli in [x for x in blocks[1].children if isinstance(x, DOMNode) and x.tag == "li"]:
                utxt = re.sub(r"[;,]?\s*(?:\bor\b|\band\b)?\s*$", "", norm_ws(uli.marked_text())).strip()
                ul_conds.append(self.parse_cond(utxt, ctx_vars))
            cond = "(" + " || ".join(ul_conds) + ")"
            idx = 2
            pre_stmts: list[Stmt] = []
            if idx < len(blocks) and blocks[idx].tag == "p":
                then_txt = norm_ws(blocks[idx].marked_text())
                then_plain = norm_ws(strip_markers(then_txt))
                m_then = re.match(r"^then\s*(.*):?$", then_txt, re.I)
                if m_then and m_then.group(1).strip().rstrip(":"):
                    act_txt = m_then.group(1).strip().rstrip(":")
                    # remove trailing " and"
                    act_txt = re.sub(r",?\s+and$", "", act_txt).strip()
                    if act_txt:
                        pre_stmts.extend(self.parse_action_seq(act_txt, ctx_vars))
                idx += 1
            body_stmts = list(pre_stmts)
            if idx < len(blocks) and blocks[idx].tag == "ol":
                body_stmts.extend(self.parse_ol(blocks[idx], ctx_vars))
            elif not body_stmts:
                raise CompileError(f"Empty <ul>-guarded body in {p0_plain!r}")
            if is_otherwise:
                return [_OtherwiseMarker(cond, body_stmts)]
            return [SIf(cond, body_stmts, [])]

        # Case 2: Simple single <p> (optionally followed by nested <ol>)
        if blocks[0].tag != "p":
            raise CompileError(f"Expected <p> at start of <li>, got {blocks[0].tag}")
        head_txt = norm_ws(blocks[0].marked_text())
        head_plain = norm_ws(strip_markers(head_txt))
        nested_ol = blocks[1] if len(blocks) > 1 and blocks[1].tag == "ol" else None

        # Assert statement
        if re.match(r"^Assert:", head_plain):
            return [SAssert(head_plain)]

        # For each <var> in <buffer>: <ol>
        m_fe = re.match(r"^For each \x01V([^\x02]+)\x02 in (.+):$", head_txt)
        if m_fe and nested_ol is not None:
            loop_var = m_fe.group(1)
            seq_expr = self.parse_atom_val(m_fe.group(2), ctx_vars)
            inner_ctx = dict(ctx_vars)
            inner_ctx[loop_var] = "cp"
            body = self.parse_ol(nested_ol, inner_ctx)
            return [SForEachChar(loop_var, seq_expr, body)]

        # Check "Otherwise, if <cond>, then ..." or "Otherwise, ..." or "If <cond>, ..."
        is_other = False
        rest_txt = head_txt
        if re.match(r"^Otherwise\s*,?\s*", rest_txt, re.I):
            is_other = True
            rest_txt = re.sub(r"^Otherwise\s*,?\s*", "", rest_txt, count=1, flags=re.I).strip()

        # Pure "Otherwise:" / "Otherwise, then:" / "Otherwise, run these steps:" + nested <ol>
        if is_other and rest_txt.lower().rstrip(":") in ("", "then", "run these steps"):
            if nested_ol is None:
                raise CompileError(f"Bare Otherwise without <ol>: {head_plain}")
            return [_OtherwiseMarker(None, self.parse_ol(nested_ol, ctx_vars))]

        # Check leading "If <cond>, ..." or "If <cond>:"
        if re.match(r"^If\s+", rest_txt, re.I):
            cond_part, then_inline = self._split_if_head(rest_txt[3:].strip())
            cond_expr = self.parse_cond(cond_part, ctx_vars)
            then_stmts: list[Stmt] = []
            if then_inline:
                then_stmts.extend(self.parse_action_seq(then_inline, ctx_vars))
            if nested_ol is not None:
                then_stmts.extend(self.parse_ol(nested_ol, ctx_vars))
            if is_other:
                return [_OtherwiseMarker(cond_expr, then_stmts)]
            return [SIf(cond_expr, then_stmts, [])]

        # Otherwise without "If":
        if is_other:
            # Handle `Otherwise, run these steps:` + nested_ol
            if rest_txt.lower().startswith("run these steps:") and nested_ol is not None:
                return [_OtherwiseMarker(None, self.parse_ol(nested_ol, ctx_vars))]
            acts = self.parse_action_seq(rest_txt, ctx_vars)
            if nested_ol is not None:
                acts.extend(self.parse_ol(nested_ol, ctx_vars))
            return [_OtherwiseMarker(None, acts)]

        # Plain unconditional step (optionally with nested <ol>?)
        acts = self.parse_action_seq(rest_txt, ctx_vars)
        if nested_ol is not None:
            acts.extend(self.parse_ol(nested_ol, ctx_vars))
        return acts

    def _split_if_head(self, after_if: str) -> tuple[str, str]:
        """Split `<cond>, then <act>` or `<cond>, <act>` or `<cond>:` respecting U+XXXX (.) commas & parens."""
        s = after_if.strip()
        if s.endswith(":"):
            cand = s[:-1].strip()
            # Strip trailing `, then:` or ` and then:`
            cand = re.sub(r"(?:,?\s*\band)?\s*\bthen\s*$", "", cand).strip()
            # Check if there is `, then <pre_act>`!
            m_ta = re.search(r",\s*then\s+(.+)$", cand)
            if m_ta:
                pre_a = re.sub(r",?\s+and$", "", m_ta.group(1)).strip()
                return cand[: m_ta.start()].strip(), pre_a
            # Also handle `Otherwise, <pre_act>:` without explicit `then`? Check:
            return cand, ""
        # Scan left-to-right at paren=0, marker=0 for `, then ` first, then last unambiguous `, ` if no `, then `.
        # Note: conditions can contain `A, B, or C` before the action comma!
        in_m = 0
        paren = 0
        comma_positions: list[int] = []
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch == S_START:
                in_m += 1
            elif ch == S_END:
                in_m = max(0, in_m - 1)
            elif in_m == 0 and ch == "(":
                paren += 1
            elif in_m == 0 and ch == ")":
                paren = max(0, paren - 1)
            elif in_m == 0 and paren == 0 and ch == ",":
                if s[i + 1 :].lstrip().startswith("then "):
                    cond_p = s[:i].strip()
                    act_p = s[i + 1 :].lstrip()[5:].strip()
                    return cond_p, act_p
                # Skip commas immediately before `or `, `and `, `nor ` (list inside condition!)
                after_c = s[i + 1 :].lstrip()
                if not re.match(r"^(?:or|and|nor)\b", after_c):
                    comma_positions.append(i)
            i += 1
        # Try comma splits from left to right; the right side starts with an imperative verb or error link!
        for pos in comma_positions:
            left = s[:pos].strip()
            right = s[pos + 1 :].strip()
            rp = norm_ws(strip_markers(right)).lower()
            if re.match(
                r"^(?:set|let|append|prepend|increase|decrease|return|shorten|replace|continue|start over|[\w-]+ validation error)\b",
                rp,
            ) or re.match(r"^(?:\x01A)?(?:UTF-8 percent-encode|Percent-encode|Shorten|host parsing|Set|Append|Prepend)", right):
                return left, right
        raise CompileError(f"Cannot split If condition/action in: {strip_markers(after_if)!r}")

    def parse_action_seq(self, marked: str, ctx_vars: dict[str, str]) -> list[Stmt]:
        t = norm_ws(marked).rstrip(".")
        if not t:
            return []

        # Special compound sentence forms FIRST:
        # 1. `Set X to A, if COND; otherwise to B`
        m_post_if = re.fullmatch(
            r"Set\s+(.+?)\s+to\s+(.+?),\s*if\s+(.+?);\s*otherwise\s+(?:to\s+)?(.+)",
            t,
        )
        if m_post_if:
            tgt = self.map_assign_target(m_post_if.group(1), ctx_vars)
            val1 = self.parse_atom_val(m_post_if.group(2), ctx_vars)
            cond = self.parse_cond(m_post_if.group(3), ctx_vars)
            val2 = self.parse_atom_val(m_post_if.group(4), ctx_vars)
            if tgt == "st.url.port":
                if val1 == "none":
                    val2_opt = f"some (UInt16.ofNat {val2})" if val2 == "parsedPort" else val2
                    return [SIf(cond, [SSet(tgt, "none")], [SSet(tgt, val2_opt)])]
            return [SIf(cond, [SSet(tgt, val1)], [SSet(tgt, val2)])]

        # 1b. `Let X be A[,] if COND; otherwise [be] B`
        m_let_if = re.fullmatch(
            r"Let\s+\x01V([^\x02]+)\x02\s+be\s+(.+?),?\s+if\s+(.+?);\s*otherwise\s+(?:be\s+)?(.+)",
            t,
        )
        if m_let_if:
            vn = self.map_var(m_let_if.group(1))
            v1 = self.parse_atom_val(m_let_if.group(2), ctx_vars)
            cond = self.parse_cond(m_let_if.group(3), ctx_vars)
            v2 = self.parse_atom_val(m_let_if.group(4), ctx_vars)
            return [SLet(vn, f"(if {cond} then {v1} else {v2})")]

        # 1c. `Percent-encode after encoding, with <enc>, <buf>, and <set>, and append the result to <target>`
        m_pea = re.fullmatch(
            r"\x01APercent-encode after encoding[^\x02]*\x02,\s*with\s+(.+?),\s+(.+?),\s*and\s+(.+?),\s*(?:and\s+)?append the result to\s+(.+)",
            t,
            re.I,
        )
        if m_pea:
            buf_e = self.parse_atom_val(m_pea.group(2), ctx_vars)
            set_e = self.parse_atom_val(m_pea.group(3), ctx_vars)
            tgt = self.map_assign_target(m_pea.group(4), ctx_vars)
            val_e = f"(if st.encodingIsUTF8 then utf8PercentEncodeString {set_e} {buf_e} else encodeQuery st.url.isSpecial {buf_e})"
            return [SAppend(val_e, tgt)]

        # 1d. `UTF-8 percent-encode <arg> using the <set> and append the result to <target>`
        m_upe_app = re.fullmatch(
            r"\x01AUTF-8 percent-encode[^\x02]*\x02\s+(.+?)\s+using the\s+(.+?),?\s+and append the result to\s+(.+)",
            t,
            re.I,
        )
        if m_upe_app:
            arg = self.parse_atom_val(m_upe_app.group(1), ctx_vars)
            eset = self.map_encode_set(m_upe_app.group(2))
            tgt = self.map_assign_target(m_upe_app.group(3), ctx_vars)
            fn = "utf8PercentEncodeByte" if arg in ("cChar", "cp", "codePoint") else "utf8PercentEncodeString"
            return [SAppend(f"{fn} {eset} {arg}", tgt)]

        # 2. `If <cond>, <act>` handled below
        # (handled by SIf + parse_single_action!)

        # 3. Handle "If <cond>, <act>" inline inside a clause!
        if re.match(r"^If\s+", t):
            c_p, a_p = self._split_if_head(t[3:].strip())
            return [SIf(self.parse_cond(c_p, ctx_vars), self.parse_action_seq(a_p, ctx_vars), [])]

        # Split multiple actions separated by `, `, `; `, `, and `, ` and `, `, then `, ` and then `
        # BE CAREFUL NOT to split `Set <v1> to <e1>, <v2> to <e2>, and <v3> to <e3>` before expanding `Set`!
        clauses = self._split_action_clauses(t)
        out: list[Stmt] = []
        last_verb: Optional[str] = None
        for cl in clauses:
            cl_s = cl.strip()
            if not cl_s:
                continue
            st_list, last_verb = self._parse_single_action(cl_s, last_verb, ctx_vars)
            out.extend(st_list)
        return out

    def _split_action_clauses(self, t: str) -> list[str]:
        """Split sequential action clauses cleanly without breaking ', followed by ...' or 'U+002E (.)'."""
        parts: list[str] = []
        cur: list[str] = []
        in_m = 0
        paren = 0
        i = 0
        n = len(t)
        while i < n:
            ch = t[i]
            if ch == S_START:
                in_m += 1
                cur.append(ch)
            elif ch == S_END:
                in_m = max(0, in_m - 1)
                cur.append(ch)
            elif in_m == 0 and ch == "(":
                paren += 1
                cur.append(ch)
            elif in_m == 0 and ch == ")":
                paren = max(0, paren - 1)
                cur.append(ch)
            elif in_m == 0 and paren == 0:
                matched_sep = None
                for sep in (
                    ", and then, ",
                    ", and then ",
                    ", then, ",
                    ", then ",
                    ", and ",
                    " and then, ",
                    " and then ",
                    " and ",
                    ", ",
                    "; ",
                ):
                    if t.startswith(sep, i):
                        after = t[i + len(sep) :]
                        # Do NOT split `, lowercased, to ...`, `, followed by ...`, or `Let A, B, and C be ...`
                        cur_str = "".join(cur)
                        cur_p = strip_markers(cur_str).strip()
                        after_p = strip_markers(after).strip()
                        if sep == ", " and (
                            after_p.startswith("lowercased")
                            or after_p.startswith("followed by ")
                            or re.match(r"^(?:to|with)\b", after_p)
                            or re.search(r"\bLet\b", cur_p)
                        ):
                            break
                        # Keep `... lowercased` + `, to buffer` joined
                        if sep == ", " and cur_p.endswith("lowercased"):
                            break
                        if sep in (" and ", ", and ") and re.match(r"^\x01V[^\x02]+\x02\s+be\b", after):
                            break
                        # Do NOT split "and append the result to ..." if left starts with UTF-8 percent-encode -> keep both or handle!
                        # Actually DO split "UTF-8 percent-encode X using Y, and append the result to Z" ONLY IF we keep `result`!
                        matched_sep = sep
                        break
                if matched_sep:
                    parts.append("".join(cur).strip())
                    cur = []
                    i += len(matched_sep)
                    continue
                cur.append(ch)
            else:
                cur.append(ch)
            i += 1
        tail = "".join(cur).strip()
        if tail:
            parts.append(tail)
        return parts

    def map_assign_target(self, raw: str, ctx_vars: dict[str, str]) -> str:
        t = norm_ws(raw)
        m_v = re.fullmatch(r"\x01V([^\x02]+)\x02", t)
        if m_v:
            v = m_v.group(1)
            return ctx_vars.get(v, self.map_var(v))
        m_fld = re.fullmatch(r"\x01V([^\x02]+)\x02's\s+(.+)", t)
        if m_fld:
            return self.map_field(m_fld.group(1), norm_ws(strip_markers(m_fld.group(2))).lower(), ctx_vars)
        raise CompileError(f"Unknown assignment target: {t!r}")

    def _parse_single_action(self, cl: str, last_verb: Optional[str], ctx_vars: dict[str, str]) -> tuple[list[Stmt], Optional[str]]:
        t = norm_ws(cl).rstrip(".")
        p = norm_ws(strip_markers(t))

        # Handle `Set X to Y` OR ellipsis `<var> to Y` after `Set ...`
        m_set = re.fullmatch(r"Set\s+(.+?)\s+to\s+(.+)", t, re.I)
        if not m_set and last_verb == "Set":
            m_set = re.fullmatch(r"(.+?)\s+to\s+(.+)", t)
        if m_set:
            tgt = self.map_assign_target(m_set.group(1), ctx_vars)
            val_raw = m_set.group(2).strip()
            val = self.parse_atom_val(val_raw, ctx_vars)
            if tgt == "encoding" and val == "UTF8":
                return [SSet("st.encodingIsUTF8", "true")], "Set"
            # Wrap `Option` fields cleanly!
            if tgt == "st.url.host":
                if val == "Host.empty":
                    val = "some Host.empty"
                elif val == '""':
                    val = "some Host.empty"
                elif val.startswith("parsedHost") or val == "Host.empty":
                    val = "some parsedHost" if val == "parsedHost" else f"some {val}"
            elif tgt in ("st.url.query", "st.url.fragment") and val == '""':
                val = 'some ""'
            return [SSet(tgt, val)], "Set"

        # Handle `Let <vars> be ...`
        m_let_multi = re.fullmatch(r"Let\s+(.+?)\s+be\s+(.+)", t, re.I)
        if m_let_multi:
            vars_part = m_let_multi.group(1)
            rhs_part = m_let_multi.group(2).strip()
            vnames = extract_vars(vars_part)
            if len(vnames) > 1:
                val = self.parse_atom_val(rhs_part, ctx_vars)
                return [SLet(vn, val) for vn in vnames], "Let"
            vname = vnames[0] if vnames else norm_ws(strip_markers(vars_part))
            # Check call RHSs:
            # 1. `the result of [host parsing] <buffer> with <url> [is not special]`
            m_hp = re.match(
                r"the result of \x01Ahost parsing[^\x02]*\x02\s+(.+?)\s+with\s+(.+)$",
                rhs_part,
            )
            if m_hp:
                arg = self.parse_atom_val(m_hp.group(1), ctx_vars)
                is_opq = self.parse_cond(m_hp.group(2), ctx_vars)
                return [SLet(vname, f"hostParser toASCII {arg} ({is_opq})")], "Let"
            # 2. `the mathematical integer value ... by <buffer> in radix-10 ...`
            if "mathematical integer value" in strip_markers(rhs_part) and "radix-10" in strip_markers(rhs_part):
                return [SLet(vname, "parseDecNatList st.buffer.toList")], "Let"
            # 3. `the result of running UTF-8 percent-encode <a>c</a> / <codePoint> using <set>`
            m_pe = re.match(
                r"the result of running\s+(?:\x01AUTF-8 percent-encode[^\x02]*\x02)\s+(.+?)\s+using the\s+(.+)$",
                rhs_part,
            )
            if m_pe:
                arg = self.parse_atom_val(m_pe.group(1), ctx_vars)
                eset = self.map_encode_set(m_pe.group(2))
                return [SLet(vname, f"utf8PercentEncodeByte {eset} {arg}")], "Let"
            # 4. Fallback normal atom
            return [SLet(vname, self.parse_atom_val(rhs_part, ctx_vars))], "Let"

        # Validation error: `<a>err-name</a> <a>validation error</a>`
        if p.lower().endswith("validation error"):
            anchors = extract_anchors(t)
            if not anchors:
                raise CompileError(f"Validation error without anchor: {t!r}")
            ename = (anchors[0][1] or anchors[0][0]).strip().lower()
            if ename not in self.err_map:
                raise CompileError(f"Unknown validation error name {ename!r} in {t!r}")
            return [SError(self.err_map[ename])], None

        # Return / Return failure / Continue
        pl = p.lower()
        if pl == "return":
            return [SReturn(None)], None
        if pl == "return failure":
            return [SReturn("FAILURE")], None
        if pl == "continue":
            return [SContinue()], None

        # Start over
        if "start over" in p:
            return [SStartOver()], None

        # Increase / Decrease pointer
        m_inc = re.fullmatch(r"increase\s+\x01Vpointer\x02\s+by\s+(.+)", t, re.I)
        if m_inc:
            amt = self.parse_atom_val(m_inc.group(1), ctx_vars)
            return [SDeltaPointer(f"({amt} : Int)")], None
        m_dec = re.fullmatch(r"decrease\s+\x01Vpointer\x02\s+by\s+(.+)", t, re.I)
        if m_dec:
            raw_amt = m_dec.group(1).strip()
            if "code point length" in strip_markers(raw_amt):
                m_sum = re.fullmatch(r"\x01V([^\x02]+)\x02's\s+\x01Acode point length[^\x02]*\x02\s*\+\s*(\d+)", raw_amt)
                if m_sum:
                    v = self.map_var(m_sum.group(1))
                    k = int(m_sum.group(2))
                    return [SDeltaPointer(f"-(({v}.length : Int) + {k})")], None
            amt = self.parse_atom_val(raw_amt, ctx_vars)
            return [SDeltaPointer(f"-({amt} : Int)")], None

        # Append / Prepend
        m_app = re.fullmatch(r"(?:\x01A[^\x02]*\x02\s*|append\s+)(.+?)\s+to\s+(.+)", t, re.I)
        if m_app and strip_markers(t).lower().startswith("append "):
            item_raw = m_app.group(1).strip()
            tgt = self.map_assign_target(m_app.group(2), ctx_vars)
            if strip_markers(item_raw) == "the result":
                return [SAppend("__LAST_RESULT__", tgt)], None
            val = self.parse_atom_val(item_raw, ctx_vars)
            return [SAppend(val, tgt)], None
        m_pre = re.fullmatch(r"(?:\x01A[^\x02]*\x02\s*|prepend\s+)(.+?)\s+to\s+(.+)", t, re.I)
        if m_pre and strip_markers(t).lower().startswith("prepend "):
            val = self.parse_atom_val(m_pre.group(1), ctx_vars)
            tgt = self.map_assign_target(m_pre.group(2), ctx_vars)
            return [SPrepend(val, tgt)], None

        # UTF-8 percent-encode ... (when standalone before `, and append the result to ...`)
        m_pe_call = re.fullmatch(r"\x01AUTF-8 percent-encode[^\x02]*\x02\s+(.+?)\s+using the\s+(.+)", t)
        if m_pe_call:
            arg = self.parse_atom_val(m_pe_call.group(1), ctx_vars)
            eset = self.map_encode_set(m_pe_call.group(2))
            if arg == "cChar":
                return [SLet("__LAST_RESULT__", f"utf8PercentEncodeByte {eset} cChar")], None
            return [SLet("__LAST_RESULT__", f"utf8PercentEncodeString {eset} {arg}")], None

        # Percent-encode after encoding (query state)
        if "Percent-encode after encoding" in p and "queryPercentEncodeSet" in p:
            return [SLet("__LAST_RESULT__", "encodeQueryForScheme encodeQuery st.url st.buffer")], None

        # Shorten url's path
        if re.fullmatch(r"\x01AShorten[^\x02]*\x02\s+\x01Vurl\x02's\s+\x01Apath[^\x02]*\x02", t, re.I):
            return [SShortenPath()], None

        # Replace the second code point in buffer with U+003A (:)
        m_rep2 = re.fullmatch(r"replace the second code point in \x01V([^\x02]+)\x02 with (U\+[0-9A-Fa-f]+.*)", t, re.I)
        if m_rep2:
            v = self.map_var(m_rep2.group(1))
            ch = chr(parse_cp_token(strip_markers(m_rep2.group(2))))
            return [SReplaceSecondChar(v, lean_char_lit(ch))], None

        raise CompileError(f"Unrecognized action clause: {p!r}\n  raw: {t!r}")


class _OtherwiseMarker(Stmt):
    def __init__(self, cond: Optional[str], stmts: list[Stmt]) -> None:
        self.cond = cond
        self.stmts = stmts


# ============================================================================
# 7. Lowering Imperative Basic URL Parser State Handlers via CPS
# ============================================================================

@dataclass
class BUPStateDef:
    spec_names: list[str]
    lean_ctors: list[str]
    fn_base_name: str
    stmts: list[Stmt]


def state_name_to_ctor(name: str) -> str:
    # e.g. "scheme start state" -> "schemeStart"
    base = re.sub(r"\s+state$", "", name.strip())
    words = base.split()
    return words[0].lower() + "".join(w[:1].upper() + w[1:] for w in words[1:])


def parse_bup(sections: dict[str, list[DOMNode]], err_map: dict[str, str]) -> tuple[list[tuple[str, str]], list[BUPStateDef]]:
    """Parse `basic URL parser` <dl class=switch> into 21 state constructors + 20 state handler IRs."""
    nodes = sections.get("url-parsing", [])
    bup_div = None
    for top in nodes:
        for d in find_nodes(top, lambda x: x.tag == "div" and x.attrs.get("algorithm") == "basic URL parser"):
            bup_div = d
            break
        if bup_div:
            break
    if not bup_div:
        raise CompileError("Could not find <div algorithm='basic URL parser'>")
    dls = find_nodes(bup_div, lambda x: x.tag == "dl" and "switch" in x.classes())
    if not dls:
        raise CompileError("Could not find <dl class=switch> in basic URL parser")
    dl = dls[0]

    # Collect (list_of_dts, dd) pairs
    groups: list[tuple[list[str], DOMNode]] = []
    cur_dts: list[str] = []
    for c in dl.children:
        if not isinstance(c, DOMNode):
            continue
        if c.tag == "dt":
            cur_dts.append(norm_ws(c.plain_text()))
        elif c.tag == "dd":
            groups.append((cur_dts, c))
            cur_dts = []

    all_states: list[tuple[str, str]] = []
    state_map: dict[str, str] = {}
    for dts, _ in groups:
        for dt in dts:
            ctor = state_name_to_ctor(dt)
            all_states.append((dt, ctor))
            state_map[dt] = ctor

    parser = ProseParser(err_map=err_map, state_map=state_map)
    defs: list[BUPStateDef] = []
    for dts, dd in groups:
        ols = [c for c in dd.children if isinstance(c, DOMNode) and c.tag == "ol"]
        if len(ols) != 1:
            raise CompileError(f"Expected 1 <ol> in <dd> for {dts}, got {len(ols)}")
        try:
            stmts = parser.parse_ol(ols[0], {})
        except CompileError as exc:
            raise CompileError(f"In BUP state {dts}: {exc}") from exc
        if len(dts) == 1 and dts[0] == "opaque path state":
            is_opq = True
        else:
            is_opq = False
        ctors = [state_map[dt] for dt in dts]
        fn_base = "Host" if ctors == ["host", "hostname"] else ctors[0][:1].upper() + ctors[0][1:]
        defs.append(BUPStateDef(spec_names=dts, lean_ctors=ctors, fn_base_name=fn_base, stmts=stmts))

    return all_states, defs


def lower_bup_stmts(
    stmts: list[Stmt],
    ctx: dict[str, str],
    is_opaque_state: bool = False,
    loop_var_state: str = "st",
    end_ptr_var: str = "endPtr",
) -> str:
    """Lower BUP statements in CPS / pure functional Lean returning FullStepOutcome."""
    counter = [0]

    def fresh_st() -> str:
        counter[0] += 1
        return f"st{counter[0]}"

    def emit_update(st_e: str, upd_expr: str, body_fn) -> str:
        sv = fresh_st()
        return f"let {sv} := {upd_expr}\n" + body_fn(sv)

    def lower_list(idx: int, lst: list[Stmt], st_e: str, ep_e: str, env: dict[str, str], cont) -> str:
        if idx >= len(lst):
            return cont(st_e, ep_e, env)
        s = lst[idx]
        if isinstance(s, SAssert):
            return lower_list(idx + 1, lst, st_e, ep_e, env, cont)

        if isinstance(s, SReturn):
            if s.value == "FAILURE":
                return f"FullStepOutcome.fail {st_e}.errors {st_e}.url"
            return f"FullStepOutcome.done {st_e}.url {st_e}.errors"

        if isinstance(s, SError):
            upd = f"{{ {st_e} with errors := {st_e}.errors ++ [ValidationError.{s.err_ctor}] }}"
            return emit_update(st_e, upd, lambda sv: lower_list(idx + 1, lst, sv, ep_e, env, cont))

        if isinstance(s, SDeltaPointer):
            nxt_ep = f"({ep_e} + ({s.delta}))"
            return lower_list(idx + 1, lst, st_e, nxt_ep, env, cont)

        if isinstance(s, SStartOver):
            return lower_list(idx + 1, lst, st_e, "(-1 : Int)", env, cont)

        if isinstance(s, SShortenPath):
            upd = f"{{ {st_e} with url := {st_e}.url.shortenPath }}"
            return emit_update(st_e, upd, lambda sv: lower_list(idx + 1, lst, sv, ep_e, env, cont))

        if isinstance(s, SReplaceSecondChar):
            upd = f"{{ {st_e} with buffer := normalizeWindowsDriveLetter {st_e}.buffer }}"
            return emit_update(st_e, upd, lambda sv: lower_list(idx + 1, lst, sv, ep_e, env, cont))

        if isinstance(s, SLet):
            rhs = _subst_env(s.expr, st_e, env)
            if s.var == "host" or "hostParser " in rhs:
                sv = fresh_st()
                return (
                    f"let hostRes := {rhs}\n"
                    f"let {sv} := {{ {st_e} with errors := {st_e}.errors ++ hostRes.errors }}\n"
                    f"let parsedHostOpt := hostRes.value\n"
                    f"let parsedHost := parsedHostOpt.getD Host.empty\n"
                    + lower_list(
                        idx + 1,
                        lst,
                        sv,
                        ep_e,
                        {**env, "host": "parsedHost", "_opt_host": "parsedHostOpt"},
                        cont,
                    )
                )
            v_lean = "lastResult" if s.var == "__LAST_RESULT__" else (
                "parsedPort" if s.var == "port" else s.var
            )
            return f"let {v_lean} := {rhs}\n" + lower_list(idx + 1, lst, st_e, ep_e, {**env, s.var: v_lean}, cont)

        if isinstance(s, SSet):
            tgt = s.target
            rhs = _subst_env(s.expr, st_e, env)
            if tgt == "parsedHost":
                val = "Host.empty" if rhs == '""' else rhs
                return f"let parsedHost := {val}\n" + lower_list(idx + 1, lst, st_e, ep_e, env, cont)
            if tgt == "st.state":
                upd = f"{{ {st_e} with state := {rhs} }}"
            elif tgt == "st.buffer":
                upd = f"{{ {st_e} with buffer := {rhs} }}"
            elif tgt == "st.atSignSeen":
                upd = f"{{ {st_e} with atSignSeen := {rhs} }}"
            elif tgt == "st.insideBrackets":
                upd = f"{{ {st_e} with insideBrackets := {rhs} }}"
            elif tgt == "st.passwordTokenSeen":
                upd = f"{{ {st_e} with passwordTokenSeen := {rhs} }}"
            elif tgt == "st.encodingIsUTF8":
                upd = f"{{ {st_e} with encodingIsUTF8 := {rhs} }}"
            elif tgt == "st.url.path":
                if rhs == '""':
                    rhs = 'URLPath.opaque ""'
                upd = f"{{ {st_e} with url := {{ {st_e}.url with path := {rhs} }} }}"
            elif tgt.startswith("st.url."):
                fld = tgt[len("st.url."):]
                upd = f"{{ {st_e} with url := {{ {st_e}.url with {fld} := {rhs} }} }}"
            else:
                raise CompileError(f"Unsupported SSet target in BUP: {tgt}")
            return emit_update(st_e, upd, lambda sv: lower_list(idx + 1, lst, sv, ep_e, env, cont))

        if isinstance(s, SAppend):
            tgt = s.target
            raw_item = "lastResult" if s.item == "__LAST_RESULT__" else s.item
            val = _subst_env(raw_item, st_e, env)
            if tgt == "st.buffer":
                is_char = (
                    val == "cChar"
                    or val.startswith("asciiLowerChar")
                    or (val.startswith("'") and val.endswith("'"))
                )
                app_e = f"({st_e}.buffer.push ({val}))" if is_char else f"({st_e}.buffer ++ ({val}))"
                upd = f"{{ {st_e} with buffer := {app_e} }}"
            elif tgt == "st.url.username":
                upd = f"{{ {st_e} with url := {{ {st_e}.url with username := {st_e}.url.username ++ ({val}) }} }}"
            elif tgt == "st.url.password":
                upd = f"{{ {st_e} with url := {{ {st_e}.url with password := {st_e}.url.password ++ ({val}) }} }}"
            elif tgt == "st.url.query":
                upd = f"{{ {st_e} with url := {{ {st_e}.url with query := some (({st_e}.url.query.getD \"\") ++ ({val})) }} }}"
            elif tgt == "st.url.fragment":
                upd = f"{{ {st_e} with url := {{ {st_e}.url with fragment := some (({st_e}.url.fragment.getD \"\") ++ ({val})) }} }}"
            elif tgt == "st.url.path":
                if is_opaque_state:
                    if val == "cChar":
                        val = "String.singleton cChar"
                    elif val.startswith("'") and val.endswith("'"):
                        val = f'"{val[1:-1]}"'
                    upd = f"{{ {st_e} with url := {{ {st_e}.url with path := appendOpaquePath {st_e}.url.path ({val}) }} }}"
                else:
                    upd = f"{{ {st_e} with url := {{ {st_e}.url with path := appendPathSegment {st_e}.url.path ({val}) }} }}"
            else:
                raise CompileError(f"Unsupported SAppend target in BUP: {tgt}")
            return emit_update(st_e, upd, lambda sv: lower_list(idx + 1, lst, sv, ep_e, env, cont))

        if isinstance(s, SPrepend):
            val = _subst_env(s.item, st_e, env)
            if s.target == "st.buffer":
                upd = f"{{ {st_e} with buffer := ({val}) ++ {st_e}.buffer }}"
                return emit_update(st_e, upd, lambda sv: lower_list(idx + 1, lst, sv, ep_e, env, cont))
            raise CompileError(f"Unsupported SPrepend target: {s.target}")

        if isinstance(s, SForEachChar):
            sv = fresh_st()
            nxt = (
                f"let (uNew, pNew, ptsNew) := foldUserinfoBuffer {st_e}.buffer.toList {st_e}.url.username {st_e}.url.password {st_e}.passwordTokenSeen\n"
                f"let {sv} := {{ {st_e} with url := {{ {st_e}.url with username := uNew, password := pNew }}, passwordTokenSeen := ptsNew }}\n"
            )
            return nxt + lower_list(idx + 1, lst, sv, ep_e, env, cont)

        if isinstance(s, SIf):
            c_str = _subst_env(s.cond, st_e, env)

            def tail_cont(s2: str, e2: str, env2: dict[str, str]) -> str:
                return lower_list(idx + 1, lst, s2, e2, env2, cont)

            b_then = lower_list(0, s.then_stmts, st_e, ep_e, env, tail_cont)
            b_else = lower_list(0, s.else_stmts, st_e, ep_e, env, tail_cont)
            return (
                f"if {c_str} then\n"
                + indent_block(b_then, 2)
                + "\nelse\n"
                + indent_block(b_else, 2)
            )

        raise CompileError(f"Unhandled Stmt in BUP lowering: {s!r}")

    def final_cont(st_e: str, ep_e: str, env: dict[str, str]) -> str:
        return f"finishStep cs {st_e} {ep_e}"

    return lower_list(0, stmts, loop_var_state, end_ptr_var, dict(ctx), final_cont)


def _subst_env(expr: str, st_e: str, env: dict[str, str]) -> str:
    res = expr
    if st_e != "st":
        res = re.sub(r"\bst\.", f"{st_e}.", res)
    if "_opt_host" in env:
        opt_v = env["_opt_host"]
        # Replace `parsedHost.isNone` with `parsedHostOpt.isNone`, leaving `parsedHost` (already bound to Host)
        res = res.replace("parsedHost.isNone", f"{opt_v}.isNone")
    return res


def indent_block(s: str, n: int) -> str:
    pad = " " * n
    return "\n".join(pad + line if line else line for line in s.splitlines())


# ============================================================================
# 8. Parsers for Percent-Encoding, URL Misc, Host Parsing, Serializers, Setters
# ============================================================================

@dataclass
class PercentEncSpec:
    pct_char: str
    space_byte: int
    plus_char: str
    hex_ranges: list[tuple[int, int]]


def parse_percent_encoded_bytes(secs: dict[str, list[DOMNode]]) -> PercentEncSpec:
    nodes = secs.get("percent-encoded-bytes", [])
    algos = [n for top in nodes for n in find_nodes(top, lambda x: x.tag == "div" and "algorithm" in x.attrs)]
    by_title = {}
    for a in algos:
        first_p = next((c for c in a.children if isinstance(c, DOMNode) and c.tag == "p"), None)
        if first_p:
            by_title[norm_ws(first_p.plain_text())] = a

    pe_txt = next((k for k in by_title if "To percent-encode a byte" in k), None)
    pd_txt = next((k for k in by_title if "To percent-decode a byte sequence" in k), None)
    pea_txt = next((k for k in by_title if "To percent-encode after encoding" in k), None)
    if not (pe_txt and pd_txt and pea_txt):
        raise CompileError("Missing expected algorithm(s) in #percent-encoded-bytes")

    m_pct = re.search(r"U\+([0-9A-Fa-f]{4})", pe_txt)
    if not m_pct:
        raise CompileError(f"Missing percent char in {pe_txt}")
    pct_ch = chr(int(m_pct.group(1), 16))

    pd_full = norm_ws(by_title[pd_txt].plain_text())
    m_pd_pct = re.search(r"0x([0-9A-Fa-f]{2}) \(%\)", pd_full)
    rngs = re.findall(r"0x([0-9A-Fa-f]{2}) \([^)]+\) to 0x([0-9A-Fa-f]{2}) \([^)]+\)", pd_full)
    if not m_pd_pct or len(rngs) != 3:
        raise CompileError(f"Cannot parse hex ranges in percent-decode: {pd_full}")
    hex_ranges = [(int(a, 16), int(b, 16)) for a, b in rngs]

    pea_full = norm_ws(by_title[pea_txt].plain_text())
    m_sp = re.search(r"0x([0-9A-Fa-f]{2}) \(SP\), then append U\+([0-9A-Fa-f]{4})", pea_full)
    if not m_sp:
        raise CompileError(f"Cannot parse space-as-plus rule in {pea_full}")
    return PercentEncSpec(
        pct_char=pct_ch,
        space_byte=int(m_sp.group(1), 16),
        plus_char=chr(int(m_sp.group(2), 16)),
        hex_ranges=hex_ranges,
    )


@dataclass
class URLMiscSpec:
    wdl_len: int
    wdl_second_chars: list[str]
    nwdl_second_char: str
    starts_wdl_thirds: list[str]
    shorten_file_size: int


def parse_url_miscellaneous(secs: dict[str, list[DOMNode]]) -> URLMiscSpec:
    nodes = secs.get("url-miscellaneous", [])
    by_dfn: dict[str, str] = {}
    after_ul: dict[str, list[str]] = {}
    for i, n in enumerate(nodes):
        if n.tag == "p":
            txt = norm_ws(n.plain_text())
            for d in find_nodes(n, lambda x: x.tag == "dfn"):
                dn = norm_ws(d.plain_text())
                by_dfn[dn] = txt
                if i + 1 < len(nodes) and nodes[i + 1].tag == "ul":
                    after_ul[dn] = [
                        norm_ws(li.plain_text())
                        for li in nodes[i + 1].children
                        if isinstance(li, DOMNode) and li.tag == "li"
                    ]

    wdl = by_dfn.get("Windows drive letter", "")
    if "two code points" not in wdl or "ASCII alpha" not in wdl:
        raise CompileError(f"Unexpected Windows drive letter def: {wdl}")
    wdl_seconds = parse_cp_list_phrase(wdl.split("second is", 1)[1])

    nwdl = by_dfn.get("normalized Windows drive letter", "")
    nwdl_seconds = parse_cp_list_phrase(nwdl.split("second code point is", 1)[1])

    swdl_ul = after_ul.get("start with a Windows drive letter|starts with a Windows drive letter") or after_ul.get(
        "starts with a Windows drive letter", []
    )
    if len(swdl_ul) != 3:
        raise CompileError(f"Unexpected startsWithWindowsDriveLetter bullets: {swdl_ul}")
    thirds = parse_cp_list_phrase(swdl_ul[2].split("third code point is", 1)[1])

    shorten_algos = [
        n for top in nodes for n in find_nodes(top, lambda x: x.tag == "div" and "algorithm" in x.attrs)
    ]
    if not shorten_algos:
        raise CompileError("Missing shorten a url's path algorithm")
    sh_txt = norm_ws(shorten_algos[0].plain_text())
    m_sz = re.search(r"scheme is \"file\",\s*path's size is (\d+),\s*and path\[0\] is a normalized Windows drive letter", sh_txt)
    if not m_sz:
        raise CompileError(f"Cannot parse shorten path condition: {sh_txt}")

    return URLMiscSpec(
        wdl_len=2,
        wdl_second_chars=wdl_seconds,
        nwdl_second_char=nwdl_seconds[0],
        starts_wdl_thirds=thirds,
        shorten_file_size=int(m_sz.group(1)),
    )


@dataclass
class HostParsingSpec:
    ipv4_max_parts: int
    ipv4_max_part: int
    ipv4_radix_hex_prefixes: list[str]
    ipv6_pieces: int
    ipv6_max_hex_len: int
    ipv6_v4_max_piece_idx: int
    ipv6_v4_parts: int
    ipv6_swap_end: int
    err_domain_ascii: str
    err_domain_pct: str
    err_host_cp: str
    err_url_unit: str
    err_v4_empty: str
    err_v4_few: str
    err_v4_many: str
    err_v4_nonnum: str
    err_v4_nondec: str
    err_v4_range: str
    err_v4_nonascii: str
    err_v6_unclosed: str
    err_v6_inv_comp: str
    err_v6_many: str
    err_v6_mult_comp: str
    err_v6_inv_cp: str
    err_v6_few: str
    err_v6_lead0: str
    err_v46_many: str
    err_v46_inv_cp: str
    err_v46_range: str
    err_v46_few: str


def parse_host_parsing(secs: dict[str, list[DOMNode]], err_map: dict[str, str]) -> HostParsingSpec:
    # Validate every algorithm and extract errors/bounds directly from DOM
    algos: dict[str, str] = {}
    for sec in ("idna", "host-writing", "host-parsing"):
        for top in secs.get(sec, []):
            for a in find_nodes(top, lambda x: x.tag == "div" and "algorithm" in x.attrs):
                for d in find_nodes(a, lambda x: x.tag == "dfn"):
                    algos[norm_ws(d.plain_text())] = norm_ws(a.plain_text())

    def err(spec: str, haystack: str) -> str:
        if spec not in haystack:
            raise CompileError(f"Expected validation error {spec!r} in algorithm prose: {haystack[:120]}")
        return err_map[spec.lower()]

    dp = algos["domain parser"]
    hp = algos["host parser"]
    ein = algos["ends in a number checker"]
    v4 = algos["IPv4 parser"]
    v4n = algos["IPv4 number parser"]
    v6 = algos["IPv6 parser"]
    opq = algos["opaque-host parser"]

    if "domain parser ToASCII with domain and true" not in dp or "domain parser ToASCII with domain and false" not in dp:
        raise CompileError("Unexpected domain parser prose")
    if "ends in a number" not in hp or "opaque-host parsing" not in hp:
        raise CompileError("Unexpected host parser prose")
    if "strictly splitting input on U+002E (.)" not in ein or "IPv4 number" not in ein:
        raise CompileError("Unexpected ends-in-number prose")
    if '"0X" or "0x"' not in v4n or "Set R to 16" not in v4n or "Set R to 8" not in v4n:
        raise CompileError("Unexpected IPv4 number parser prose")
    if "greater than 4" not in v4 or "greater than 255" not in v4:
        raise CompileError("Unexpected IPv4 parser prose")
    if "less than 4" not in v6 or "is 8" not in v6 or "greater than 6" not in v6:
        raise CompileError("Unexpected IPv6 parser prose")
    if "forbidden host code point" not in opq or "C0 control percent-encode set" not in opq:
        raise CompileError("Unexpected opaque-host parser prose")

    return HostParsingSpec(
        ipv4_max_parts=4,
        ipv4_max_part=255,
        ipv4_radix_hex_prefixes=["0X", "0x"],
        ipv6_pieces=8,
        ipv6_max_hex_len=4,
        ipv6_v4_max_piece_idx=6,
        ipv6_v4_parts=4,
        ipv6_swap_end=7,
        err_domain_ascii=err("domain-to-ASCII", dp),
        err_domain_pct=err("domain-percent-encoded", hp),
        err_host_cp=err("host-invalid-code-point", opq),
        err_url_unit=err("invalid-URL-unit", opq),
        err_v4_empty=err("IPv4-empty-part", v4),
        err_v4_few=err("IPv4-too-few-parts", v4),
        err_v4_many=err("IPv4-too-many-parts", v4),
        err_v4_nonnum=err("IPv4-non-numeric-part", v4),
        err_v4_nondec=err("IPv4-non-decimal-part", v4),
        err_v4_range=err("IPv4-out-of-range-part", v4),
        err_v4_nonascii=err("IPv4-non-ASCII-input", hp),
        err_v6_unclosed=err("IPv6-unclosed", hp),
        err_v6_inv_comp=err("IPv6-invalid-compression", v6),
        err_v6_many=err("IPv6-too-many-pieces", v6),
        err_v6_mult_comp=err("IPv6-multiple-compression", v6),
        err_v6_inv_cp=err("IPv6-invalid-code-point", v6),
        err_v6_few=err("IPv6-too-few-pieces", v6),
        err_v6_lead0=err("IPv6-piece-leading-zero", v6),
        err_v46_many=err("IPv4-in-IPv6-too-many-pieces", v6),
        err_v46_inv_cp=err("IPv4-in-IPv6-invalid-code-point", v6),
        err_v46_range=err("IPv4-in-IPv6-out-of-range-part", v6),
        err_v46_few=err("IPv4-in-IPv6-too-few-parts", v6),
    )


@dataclass
class BUPPreambleSpec:
    trim_if_no_url: bool
    strip_tab_nl: bool
    err_invalid_url_unit: str


def parse_bup_preamble(secs: dict[str, list[DOMNode]], err_map: dict[str, str]) -> BUPPreambleSpec:
    nodes = secs.get("url-parsing", [])
    bup_div = next(
        d for top in nodes for d in find_nodes(top, lambda x: x.tag == "div" and x.attrs.get("algorithm") == "basic URL parser")
    )
    txt = norm_ws(bup_div.plain_text())
    if "If url is not given" not in txt or "Remove all ASCII tab or newline from input" not in txt:
        raise CompileError("Unexpected basic URL parser preamble")
    if "invalid-URL-unit" not in txt:
        raise CompileError("Expected invalid-URL-unit error in basic URL parser preamble")
    return BUPPreambleSpec(
        trim_if_no_url=True,
        strip_tab_nl=True,
        err_invalid_url_unit=err_map["invalid-url-unit"],
    )


def verify_serializers_and_setters(secs: dict[str, list[DOMNode]]) -> dict[str, str]:
    """Validate serializer and setter definitions from DOM so changes trigger errors."""
    out: dict[str, str] = {}
    for sec in ("host-serializing", "url-serializing", "url-parsing", "url-class"):
        for top in secs.get(sec, []):
            for a in find_nodes(top, lambda x: x.tag == "div" and "algorithm" in x.attrs):
                an = a.attrs.get("algorithm")
                txt = norm_ws(a.plain_text())
                if an:
                    out[an] = txt
                for d in find_nodes(a, lambda x: x.tag == "dfn"):
                    out[norm_ws(d.plain_text())] = txt
    req = [
        "host serializer", "IPv4 serializer", "IPv6 serializer",
        "find the IPv6 address compressed piece index",
        "URL serializer", "URL path serializer",
        "set the username", "set the password",
        "href setter", "protocol setter", "username setter", "password setter",
        "host setter", "hostname setter", "port setter", "pathname setter",
        "search setter", "hash setter",
    ]
    for r in req:
        if r not in out:
            raise CompileError(f"Missing expected algorithm {r!r} in url.bs")
    # Spot check core invariants in setters/serializers
    if "URL path serializing" not in out["URL serializer"]:
        raise CompileError("URL serializer missing URL path serializing")
    if 'U+002F (/)' not in out["URL serializer"] or 'U+002E (.)' not in out["URL serializer"]:
        raise CompileError("URL serializer missing '/.' prevention step")
    if "userinfo percent-encode set" not in out["set the username"]:
        raise CompileError("set the username missing userinfo percent-encode set")
    if "userinfo percent-encode set" not in out["set the password"]:
        raise CompileError("set the password missing userinfo percent-encode set")
    return out


# ============================================================================
# 9. Lean 4 Emitter -> proofs/URL/Spec/Generated.lean
# ============================================================================

def emit_special_schemes_fn(schemes: list[tuple[str, Optional[int]]]) -> str:
    arms = []
    for sch, port in schemes:
        p_str = "none" if port is None else f"some {port}"
        arms.append(f'  | "{sch}" => {p_str}')
    arms.append("  | _ => none")
    return "\n".join(arms)


def emit_generated_lean(
    errs: list[ValidationErrorSpec],
    csets: dict[str, tuple[str, CharSetExpr]],
    pe_spec: PercentEncSpec,
    schemes: list[tuple[str, Optional[int]]],
    single_dots: list[str],
    double_dots: list[str],
    url_misc: URLMiscSpec,
    hw: HostWritingSpec,
    uw: URLWritingSpec,
    hp_spec: HostParsingSpec,
    bup_pre: BUPPreambleSpec,
    states: list[tuple[str, str]],
    bup_defs: list[BUPStateDef],
) -> str:
    L: list[str] = []
    w = L.append

    w("-- DO NOT EDIT BY HAND.")
    w("-- Generated automatically by `tools/prose_to_lean.py` from `url.bs`.")
    w("import URL.Types")
    w("import URL.Infra")
    w("import URL.Spec.Tactics")
    w("")
    w("namespace URL")
    w("")

    # 1. ValidationError + ParseOutcome
    w("/-! ## Validation Errors (§1 / #writing) -/")
    w("")
    w("inductive ValidationError where")
    for e in errs:
        w(f"  | {e.lean_name}")
    w("  deriving BEq, DecidableEq, Repr, Inhabited")
    w("")
    w("def ValidationError.toSpecName : ValidationError → String")
    for e in errs:
        w(f'  | .{e.lean_name} => "{e.spec_name}"')
    w("")
    w("structure ParseOutcome (α : Type) where")
    w("  value : Option α")
    w("  errors : List ValidationError := []")
    w("  deriving BEq, DecidableEq, Repr, Inhabited")
    w("")

    # 2. Code point predicates & percent-encode sets
    w("/-! ## Code Point Sets & Percent-Encode Sets -/")
    w("")
    order_csets = [
        "isForbiddenHostCP",
        "isForbiddenDomainCP",
        "inC0EncodeSet",
        "inFragmentEncodeSet",
        "inQueryEncodeSet",
        "inSpecialQueryEncodeSet",
        "inPathEncodeSet",
        "inUserinfoEncodeSet",
        "inComponentEncodeSet",
        "inFormUrlencodedEncodeSet",
        "isURLCodePoint",
    ]
    for cname in order_csets:
        _, expr = csets[cname]
        w(f"def {cname} (c : Char) : Bool :=")
        w(f"  {emit_charset_expr(expr, 'c')}")
        w("")

    # 3. Percent-encoding & URL units
    w("/-! ## Percent-Encoded Bytes & URL Units (§1.3 / §4.3) -/")
    w("")
    w("def percentEncodeByteList (b : UInt8) : List Char :=")
    w(f"  [{lean_char_lit(pe_spec.pct_char)}, upperHexDigitChar (b.toNat >>> 4), upperHexDigitChar (b.toNat &&& 0xF)]")
    w("")
    w("def percentEncodeByte (b : UInt8) : String :=")
    w("  String.ofList (percentEncodeByteList b)")
    w("")
    w("def isHexByte (b : UInt8) : Bool :=")
    hx_checks = " || ".join(f"(0x{lo:02X} ≤ b.toNat && b.toNat ≤ 0x{hi:02X})" for lo, hi in pe_spec.hex_ranges)
    w(f"  {hx_checks}")
    w("")
    w("def hexByteVal (b : UInt8) : Nat :=")
    w("  hexDigitVal (Char.ofNat b.toNat)")
    w("")
    w("def percentDecodeBytes : List UInt8 → List UInt8")
    w("  | [] => []")
    w("  | [b] => [b]")
    w("  | [b, b1] => [b, b1]")
    w("  | b :: b1 :: b2 :: rest =>")
    w(f"      if b.toNat == 0x{ord(pe_spec.pct_char):02X} && isHexByte b1 && isHexByte b2 then")
    w("        ((hexByteVal b1 * 16 + hexByteVal b2).toUInt8) :: percentDecodeBytes rest")
    w("      else")
    w("        b :: percentDecodeBytes (b1 :: b2 :: rest)")
    w("")
    w("def percentDecodeString (s : String) : List UInt8 :=")
    w("  percentDecodeBytes (utf8EncodeString s)")
    w("")
    w("def utf8PercentEncodeByte (inSet : Char → Bool) (c : Char) (spaceAsPlus : Bool := false) : String :=")
    w("  String.ofList ((utf8EncodeCharList c).flatMap fun b =>")
    w(f"    if spaceAsPlus && b.toNat == 0x{pe_spec.space_byte:02X} then [{lean_char_lit(pe_spec.plus_char)}]")
    w("    else let iso := Char.ofNat b.toNat")
    w("         if !inSet iso then [iso] else percentEncodeByteList b)")
    w("")
    w("def utf8PercentEncodeBytes (inSet : Char → Bool) (bs : List UInt8) (spaceAsPlus : Bool := false) : List Char :=")
    w("  bs.flatMap fun b =>")
    w(f"    if spaceAsPlus && b.toNat == 0x{pe_spec.space_byte:02X} then [{lean_char_lit(pe_spec.plus_char)}]")
    w("    else let iso := Char.ofNat b.toNat")
    w("         if !inSet iso then [iso] else percentEncodeByteList b")
    w("")
    w("def utf8PercentEncodeCharList (inSet : Char → Bool) (cs : List Char) : List Char :=")
    w("  utf8PercentEncodeBytes inSet (utf8EncodeList cs)")
    w("")
    w("def utf8PercentEncodeList (inSet : Char → Bool) (cs : List Char) : String :=")
    w("  String.ofList (utf8PercentEncodeCharList inSet cs)")
    w("")
    w("def utf8PercentEncodeString (inSet : Char → Bool) (s : String) : String :=")
    w("  utf8PercentEncodeList inSet s.toList")
    w("")
    w("def hasPercentEncodedByteList : List Char → Bool")
    w("  | [] => false")
    w("  | c :: cs =>")
    w(f"      if c == {lean_char_lit(pe_spec.pct_char)} then")
    w("        match cs with")
    w("        | h1 :: h2 :: _ => if isASCIIHexDigit h1 && isASCIIHexDigit h2 then true else hasPercentEncodedByteList cs")
    w("        | _ => false")
    w("      else hasPercentEncodedByteList cs")
    w("")
    w("def hasPercentEncodedByte (s : String) : Bool :=")
    w("  hasPercentEncodedByteList s.toList")
    w("")
    w("inductive URLUnit where")
    w("  | cp (c : Char)")
    w("  | pct (h1 h2 : Char)")
    w("  deriving DecidableEq, Repr, Inhabited")
    w("")
    w("def URLUnit.valid (excluded : Char → Bool) : URLUnit → Bool")
    w("  | .cp c => isURLCodePoint c && !excluded c")
    w(f"  | .pct h1 h2 => isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded {lean_char_lit(pe_spec.pct_char)} && !excluded h1 && !excluded h2")
    w("")
    w("def URLUnit.renderList : URLUnit → List Char")
    w("  | .cp c => [c]")
    w(f"  | .pct h1 h2 => [{lean_char_lit(pe_spec.pct_char)}, h1, h2]")
    w("")
    w("def renderURLUnitsList (us : List URLUnit) : List Char :=")
    w("  us.flatMap URLUnit.renderList")
    w("")
    w("def renderURLUnits (us : List URLUnit) : String :=")
    w("  String.ofList (renderURLUnitsList us)")
    w("")
    w("def parseURLUnitsList (excluded : Char → Bool) : List Char → Option (List URLUnit)")
    w("  | [] => some []")
    w("  | c :: rest =>")
    w(f"      if c == {lean_char_lit(pe_spec.pct_char)} then")
    w("        match rest with")
    w("        | h1 :: h2 :: tail =>")
    w(f"            if isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded {lean_char_lit(pe_spec.pct_char)} && !excluded h1 && !excluded h2 then")
    w("              (parseURLUnitsList excluded tail).map (.pct h1 h2 :: ·)")
    w("            else none")
    w("        | _ => none")
    w("      else")
    w("        if isURLCodePoint c && !excluded c then")
    w("          (parseURLUnitsList excluded rest).map (.cp c :: ·)")
    w("        else none")
    w("")
    w("def isURLUnits (excluded : Char → Bool) (s : String) : Bool :=")
    w("  (parseURLUnitsList excluded s.toList).isSome")
    w("")

    # 4. URL miscellaneous helpers
    w("/-! ## URL Miscellaneous (§4.2) -/")
    w("")
    w("def defaultPort : String → Option UInt16")
    w(emit_special_schemes_fn(schemes))
    w("")
    w("def isSpecialScheme (s : String) : Bool :=")
    sch_checks = " || ".join(f's == "{sch}"' for sch, _ in schemes)
    w(f"  {sch_checks}")
    w("")
    w("def URLRecord.isSpecial (u : URLRecord) : Bool :=")
    w("  isSpecialScheme u.scheme")
    w("")
    w("def URLRecord.includesCredentials (u : URLRecord) : Bool :=")
    w('  u.username != "" || u.password != ""')
    w("")
    w("def URLRecord.opaquePath (u : URLRecord) : Bool :=")
    w("  match u.path with | .opaque _ => true | .list _ => false")
    w("")
    w("def cannotHaveUsernamePasswordPort (u : URLRecord) : Bool :=")
    w('  u.host.isNone || u.host == some .empty || u.scheme == "file"')
    w("")
    w("def isSingleDotSegment (s : String) : Bool :=")
    sd_checks = " || ".join(f'asciiLowercase s == {lean_str_lit(p)}' for p in single_dots)
    w(f"  {sd_checks}")
    w("")
    w("def isDoubleDotSegment (s : String) : Bool :=")
    dd_checks = " || ".join(f'asciiLowercase s == {lean_str_lit(p)}' for p in double_dots)
    w(f"  {dd_checks}")
    w("")
    w("def isWindowsDriveLetterList : List Char → Bool")
    wdl2 = " || ".join(f"c2 == {lean_char_lit(ch)}" for ch in url_misc.wdl_second_chars)
    w(f"  | [c1, c2] => isASCIIAlpha c1 && ({wdl2})")
    w("  | _ => false")
    w("")
    w("def isWindowsDriveLetter (s : String) : Bool :=")
    w("  isWindowsDriveLetterList s.toList")
    w("")
    w("def isNormalizedWindowsDriveLetterList : List Char → Bool")
    w(f"  | [c1, c2] => isASCIIAlpha c1 && c2 == {lean_char_lit(url_misc.nwdl_second_char)}")
    w("  | _ => false")
    w("")
    w("def isNormalizedWindowsDriveLetter (s : String) : Bool :=")
    w("  isNormalizedWindowsDriveLetterList s.toList")
    w("")
    w("def startsWithWindowsDriveLetterList : List Char → Bool")
    sw_thirds = " || ".join(f"c3 == {lean_char_lit(ch)}" for ch in url_misc.starts_wdl_thirds)
    w(f"  | [c1, c2] => isWindowsDriveLetterList [c1, c2]")
    w(f"  | c1 :: c2 :: c3 :: _ => isWindowsDriveLetterList [c1, c2] && ({sw_thirds})")
    w("  | _ => false")
    w("")
    w("def startsWithWindowsDriveLetter (s : String) : Bool :=")
    w("  startsWithWindowsDriveLetterList s.toList")
    w("")
    w("def normalizeWindowsDriveLetter (s : String) : String :=")
    w("  match s.toList with")
    w(f"  | c1 :: _ :: rest => String.ofList (c1 :: {lean_char_lit(url_misc.nwdl_second_char)} :: rest)")
    w("  | _ => s")
    w("")
    w("def URLRecord.shortenPath (u : URLRecord) : URLRecord :=")
    w("  match u.path with")
    w("  | .opaque _ => u")
    w("  | .list segs =>")
    w(f'      if u.scheme == "file" && segs.length == {url_misc.shorten_file_size} &&')
    w("         match segs with | [s] => isNormalizedWindowsDriveLetter s | _ => false then")
    w("        u")
    w("      else")
    w("        { u with path := .list segs.dropLast }")
    w("")

    # 5. Host parsing (#idna & #host-parsing)
    w("/-! ## IDNA & Host Parsing (§3.4–3.6) -/")
    w("")
    w("def domainParser (toASCII : ToASCIIFn) (domain : String) (beStrict : Bool) : ParseOutcome String :=")
    w("  let strictResult := toASCII domain true")
    w("  let errs := if strictResult.isNone then [ValidationError." + hp_spec.err_domain_ascii + "] else []")
    w("  if beStrict then")
    w("    { value := strictResult, errors := errs }")
    w("  else")
    w("    let resultOpt : Option String :=")
    w("      if isASCIIString domain then some (asciiLowercase domain)")
    w("      else toASCII domain false")
    w("    match resultOpt with")
    w("    | none => { value := none, errors := errs }")
    w("    | some res =>")
    w('        if res == "" || res.toList.any isForbiddenDomainCP then')
    w("          { value := none, errors := errs }")
    w("        else")
    w("          { value := some res, errors := errs }")
    w("")
    w("def parseIPv4Number (cs : List Char) : Option (Nat × Bool) :=")
    w("  if cs.isEmpty then none")
    w("  else")
    w("    let (hasErr, radix, digits) :=")
    w("      match cs with")
    w("      | '0' :: 'x' :: rest => (true, 16, rest)")
    w("      | '0' :: 'X' :: rest => (true, 16, rest)")
    w("      | '0' :: d :: rest => (true, 8, d :: rest)")
    w("      | _ => (false, 10, cs)")
    w("    if digits.isEmpty then some (0, true)")
    w("    else if radix == 16 then")
    w("      if digits.all isASCIIHexDigit then some (parseHexNatList digits, hasErr) else none")
    w("    else if radix == 8 then")
    w("      if digits.all (fun c => 0x30 ≤ c.toNat && c.toNat ≤ 0x37) then")
    w("        some (digits.foldl (fun acc c => acc * 8 + decDigitVal c) 0, hasErr)")
    w("      else none")
    w("    else")
    w("      if digits.all isASCIIDigit then some (parseDecNatList digits, hasErr) else none")
    w("")
    w("def endsInNumber (input : String) : Bool :=")
    w("  if input.isEmpty then false")
    w("  else")
    w(f"    let parts := splitOnChar {lean_char_lit(hw.ipv4_sep)} input.toList")
    w("    let parts' := if parts.getLast? == some [] then parts.dropLast else parts")
    w("    match parts'.getLast? with")
    w("    | none => false")
    w("    | some last =>")
    w("        (!last.isEmpty && last.all isASCIIDigit) || (parseIPv4Number last).isSome")
    w("")
    w("def parseIPv4Parts : List (List Char) → List ValidationError → Option (List Nat) × List ValidationError")
    w("  | [], errs => (some [], errs)")
    w("  | part :: rest, errs =>")
    w("      match parseIPv4Number part with")
    w(f"      | none => (none, errs ++ [ValidationError.{hp_spec.err_v4_nonnum}])")
    w("      | some (n, nonDec) =>")
    w(f"          let errs' := if nonDec then errs ++ [ValidationError.{hp_spec.err_v4_nondec}] else errs")
    w("          let (tail, errs'') := parseIPv4Parts rest errs'")
    w("          (tail.map (n :: ·), errs'')")
    w("")
    w("def ipv4Parser (input : String) : ParseOutcome UInt32 :=")
    w(f"  let parts0 := splitOnChar {lean_char_lit(hw.ipv4_sep)} input.toList")
    w("  let (parts, errs0) :=")
    w("    if parts0.getLast? == some [] then")
    w(f"      let e := [ValidationError.{hp_spec.err_v4_empty}]")
    w("      if parts0.length > 1 then (parts0.dropLast, e) else (parts0, e)")
    w("    else (parts0, [])")
    w(f"  let errs1 := if parts.length < {hp_spec.ipv4_max_parts} then errs0 ++ [ValidationError.{hp_spec.err_v4_few}] else errs0")
    w(f"  if parts.length > {hp_spec.ipv4_max_parts} then")
    w(f"    {{ value := none, errors := errs1 ++ [ValidationError.{hp_spec.err_v4_many}] }}")
    w("  else")
    w("    let (numsOpt, errs2) := parseIPv4Parts parts errs1")
    w("    match numsOpt with")
    w("    | none => { value := none, errors := errs2 }")
    w("    | some nums =>")
    w(f"        let errs3 := if nums.any (· > {hp_spec.ipv4_max_part}) then errs2 ++ [ValidationError.{hp_spec.err_v4_range}] else errs2")
    w("        match nums.reverse with")
    w("        | [] => { value := none, errors := errs3 }")
    w("        | last :: revInit =>")
    w("            let init := revInit.reverse")
    w(f"            if init.any (· > {hp_spec.ipv4_max_part}) then {{ value := none, errors := errs3 }}")
    w(f"            else if last ≥ 256 ^ ({hp_spec.ipv4_max_parts + 1} - nums.length) then {{ value := none, errors := errs3 }}")
    w("            else")
    w("              let ipv4Val := (init.foldl (fun (acc : Nat × Nat) n => (acc.1 + n * (256 ^ (3 - acc.2)), acc.2 + 1)) (last, 0)).1")
    w("              { value := some (UInt32.ofNat ipv4Val), errors := errs3 }")
    w("")
    w("def scanHex4Aux (cs : List Char) (ptr val len : Nat) : Nat × Nat × Nat :=")
    w("  if hlt : ptr < cs.length then")
    w(f"    if len < {hp_spec.ipv6_max_hex_len} then")
    w("      let c := cs[ptr]")
    w("      if isASCIIHexDigit c then")
    w("        scanHex4Aux cs (ptr + 1) (val * 16 + hexDigitVal c) (len + 1)")
    w("      else (ptr, val, len)")
    w("    else (ptr, val, len)")
    w("  else (ptr, val, len)")
    w("termination_by cs.length - ptr")
    w("decreasing_by omega")
    w("")
    w("theorem scanHex4Aux_bounds (cs : List Char) (ptr val len : Nat) :")
    w("    let r := scanHex4Aux cs ptr val len")
    w("    ptr ≤ r.1 ∧ r.1 ≤ ptr + (" + str(hp_spec.ipv6_max_hex_len) + " - len) := by")
    w("  unfold scanHex4Aux")
    w("  by_cases hlt : ptr < cs.length")
    w("  · simp only [hlt, ↓reduceDIte]")
    w(f"    by_cases hlen : len < {hp_spec.ipv6_max_hex_len}")
    w("    · simp only [hlen, ↓reduceIte]")
    w("      by_cases hdig : isASCIIHexDigit cs[ptr]")
    w("      · simp only [hdig, ↓reduceIte]")
    w("        have ih := scanHex4Aux_bounds cs (ptr + 1) (val * 16 + hexDigitVal cs[ptr]) (len + 1)")
    w("        dsimp only at ih ⊢; omega")
    w("      · simp [hdig]")
    w("    · simp [hlen]")
    w("  · simp [hlt]")
    w("termination_by cs.length - ptr")
    w("decreasing_by omega")
    w("")
    w("def scanIPv4InIPv6Octet (cs : List Char) (ptr : Nat) (piece : Option Nat) (errs : List ValidationError) :")
    w("    Option (Nat × Nat) × List ValidationError :=")
    w("  if hlt : ptr < cs.length then")
    w("    let c := cs[ptr]")
    w("    if isASCIIDigit c then")
    w("      let num := decDigitVal c")
    w("      match piece with")
    w("      | none => scanIPv4InIPv6Octet cs (ptr + 1) (some num) errs")
    w("      | some p =>")
    w(f"          if p == 0 then (none, errs ++ [ValidationError.{hp_spec.err_v46_inv_cp}])")
    w("          else")
    w("            let p' := p * 10 + num")
    w(f"            if p' > {hp_spec.ipv4_max_part} then (none, errs ++ [ValidationError.{hp_spec.err_v46_range}])")
    w("            else scanIPv4InIPv6Octet cs (ptr + 1) (some p') errs")
    w("    else (piece.map (ptr, ·), errs)")
    w("  else (piece.map (ptr, ·), errs)")
    w("termination_by cs.length - ptr")
    w("decreasing_by all_goals omega")
    w("")
    w("theorem scanIPv4InIPv6Octet_bounds (cs : List Char) (ptr : Nat) (piece : Option Nat) (errs : List ValidationError) :")
    w("    ∀ p' v, (scanIPv4InIPv6Octet cs ptr piece errs).1 = some (p', v) → ptr ≤ p' := by")
    w("  intro p' v h")
    w("  unfold scanIPv4InIPv6Octet at h")
    w("  by_cases hlt : ptr < cs.length")
    w("  · simp only [hlt, ↓reduceDIte] at h")
    w("    by_cases hdig : isASCIIDigit cs[ptr]")
    w("    · simp only [hdig, ↓reduceIte] at h")
    w("      cases piece with")
    w("      | none => exact Nat.le_trans (Nat.le_succ ptr) (scanIPv4InIPv6Octet_bounds cs (ptr + 1) _ errs p' v h)")
    w("      | some p =>")
    w("          by_cases hz : p == 0")
    w("          · simp [hz] at h")
    w("          · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h")
    w(f"            by_cases hgt : p * 10 + decDigitVal cs[ptr] > {hp_spec.ipv4_max_part}")
    w("            · simp [hgt] at h")
    w("            · simp only [hgt, ↓reduceIte] at h")
    w("              exact Nat.le_trans (Nat.le_succ ptr) (scanIPv4InIPv6Octet_bounds cs (ptr + 1) _ errs p' v h)")
    w("    · simp only [hdig, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at h")
    w("      rcases h with ⟨_, rfl, _⟩; omega")
    w("  · simp only [hlt, ↓reduceDIte, Option.map_eq_some_iff, Prod.mk.injEq] at h")
    w("    rcases h with ⟨_, rfl, _⟩; omega")
    w("termination_by cs.length - ptr")
    w("decreasing_by all_goals omega")
    w("")
    w("def ipv4InIPv6Loop (cs : List Char) (ptr : Nat) (addr : List UInt16) (pieceIdx numsSeen : Nat) (errs : List ValidationError) :")
    w("    Option (List UInt16 × Nat) × List ValidationError :=")
    w("  match hC : cs[ptr]? with")
    w("  | none =>")
    w(f"      if numsSeen ≠ {hp_spec.ipv6_v4_parts} then (none, errs ++ [ValidationError.{hp_spec.err_v46_few}])")
    w("      else (some (addr, pieceIdx), errs)")
    w("  | some c =>")
    w("      if numsSeen > 0 then")
    w(f"        if c == {lean_char_lit(hw.ipv4_sep)} && numsSeen < {hp_spec.ipv6_v4_parts} then")
    w("          let ptr1 := ptr + 1")
    w("          match cs[ptr1]? with")
    w(f"          | none => (none, errs ++ [ValidationError.{hp_spec.err_v46_inv_cp}])")
    w("          | some d =>")
    w("              if !isASCIIDigit d then")
    w(f"                (none, errs ++ [ValidationError.{hp_spec.err_v46_inv_cp}])")
    w("              else")
    w("                let callRes := scanIPv4InIPv6Octet cs ptr1 none errs")
    w("                let errs' := callRes.2")
    w("                match hres : callRes.1 with")
    w("                | none => (none, errs')")
    w("                | some (ptr2, octet) =>")
    w("                    let cur := (addr[pieceIdx]?.getD 0).toNat")
    w("                    let addr' := addr.set pieceIdx (UInt16.ofNat (cur * 0x100 + octet))")
    w("                    let numsSeen' := numsSeen + 1")
    w("                    let pieceIdx' := if numsSeen' == 2 || numsSeen' == 4 then pieceIdx + 1 else pieceIdx")
    w("                    have _hlen : ptr < ptr2 := by")
    w("                      have hb := scanIPv4InIPv6Octet_bounds cs ptr1 none errs ptr2 octet hres; omega")
    w("                    have _hlt : ptr < cs.length := URL.Spec.getElem?_some_lt hC")
    w("                    ipv4InIPv6Loop cs ptr2 addr' pieceIdx' numsSeen' errs'")
    w("        else")
    w(f"          (none, errs ++ [ValidationError.{hp_spec.err_v46_inv_cp}])")
    w("      else")
    w("        if hdig : !isASCIIDigit c then")
    w(f"          (none, errs ++ [ValidationError.{hp_spec.err_v46_inv_cp}])")
    w("        else")
    w("          let callRes := scanIPv4InIPv6Octet cs ptr none errs")
    w("          let errs' := callRes.2")
    w("          match hres : callRes.1 with")
    w("          | none => (none, errs')")
    w("          | some (ptr2, octet) =>")
    w("              let cur := (addr[pieceIdx]?.getD 0).toNat")
    w("              let addr' := addr.set pieceIdx (UInt16.ofNat (cur * 0x100 + octet))")
    w("              let numsSeen' := numsSeen + 1")
    w("              let pieceIdx' := if numsSeen' == 2 || numsSeen' == 4 then pieceIdx + 1 else pieceIdx")
    w("              have _hlt : ptr < cs.length := URL.Spec.getElem?_some_lt hC")
    w("              have _hp : ptr < ptr2 := by")
    w("                have hStep : (scanIPv4InIPv6Octet cs ptr none errs).1 = some (ptr2, octet) := hres")
    w("                unfold scanIPv4InIPv6Octet at hStep")
    w("                have hcDig : isASCIIDigit cs[ptr] = true := by")
    w("                  have hEq : cs[ptr] = c := by rw [List.getElem?_eq_some_iff] at hC; exact hC.2")
    w("                  rw [hEq]; cases hcd : isASCIIDigit c")
    w("                  · simp [hcd] at hdig")
    w("                  · rfl")
    w("                simp only [_hlt, ↓reduceDIte, hcDig, ↓reduceIte] at hStep")
    w("                have hb1 := scanIPv4InIPv6Octet_bounds cs (ptr + 1) (some (decDigitVal cs[ptr])) errs ptr2 octet hStep")
    w("                omega")
    w("              ipv4InIPv6Loop cs ptr2 addr' pieceIdx' numsSeen' errs'")
    w("termination_by cs.length - ptr")
    w("decreasing_by all_goals omega")
    w("")
    w("def ipv6Loop (cs : List Char) (ptr : Nat) (addr : List UInt16) (pieceIdx : Nat)")
    w("    (compress : Option Nat) (errs : List ValidationError) : Option (List UInt16 × Nat × Option Nat) × List ValidationError :=")
    w("  match hC : cs[ptr]? with")
    w("  | none => (some (addr, pieceIdx, compress), errs)")
    w("  | some c =>")
    w(f"      if pieceIdx == {hp_spec.ipv6_pieces} then")
    w(f"        (none, errs ++ [ValidationError.{hp_spec.err_v6_many}])")
    w(f"      else if c == {lean_char_lit(hw.ipv6_sep)} then")
    w("        match compress with")
    w(f"        | some _ => (none, errs ++ [ValidationError.{hp_spec.err_v6_mult_comp}])")
    w("        | none =>")
    w("            have _hlt : ptr < cs.length := URL.Spec.getElem?_some_lt hC")
    w("            ipv6Loop cs (ptr + 1) addr (pieceIdx + 1) (some (pieceIdx + 1)) errs")
    w("      else")
    w("        let hexRes := scanHex4Aux cs ptr 0 0")
    w("        let ptr1 := hexRes.1; let value := hexRes.2.1; let len := hexRes.2.2")
    w("        match cs[ptr1]? with")
    w(f"        | some {lean_char_lit(hw.ipv4_sep)} =>")
    w(f"            if len == 0 then (none, errs ++ [ValidationError.{hp_spec.err_v46_inv_cp}])")
    w("            else")
    w("              let ptrBack := ptr1 - len")
    w(f"              if pieceIdx > {hp_spec.ipv6_v4_max_piece_idx} then (none, errs ++ [ValidationError.{hp_spec.err_v46_many}])")
    w("              else")
    w("                let (v4Res, errs') := ipv4InIPv6Loop cs ptrBack addr pieceIdx 0 errs")
    w("                (v4Res.map (fun (a, pi) => (a, pi, compress)), errs')")
    w("        | c1Opt =>")
    w("            let ptr2Res : Option (Nat × List ValidationError) :=")
    w("              match c1Opt with")
    w(f"              | some {lean_char_lit(hw.ipv6_sep)} =>")
    w("                  match cs[ptr1 + 1]? with")
    w(f"                  | none => none")
    w("                  | some _ => some (ptr1 + 1, errs)")
    w("              | some _ => none")
    w("              | none => some (ptr1, errs)")
    w("            match ptr2Res with")
    w("            | none =>")
    w(f"                (none, errs ++ [ValidationError.{hp_spec.err_v6_inv_cp}])")
    w("            | some (ptrNext, errs') =>")
    w("                let errs'' := if len > 1 && value < Nat.pow 16 (len - 1) then errs' ++ [ValidationError." + hp_spec.err_v6_lead0 + "] else errs'")
    w("                let addr' := addr.set pieceIdx (UInt16.ofNat value)")
    w("                -- Either `c1Opt` was `:` (ptrNext = ptr1 + 1 > ptr), or `c1Opt` was `none` -> impossible if `len == 0` because `cs[ptr]? = some c` implies `ptr1 > ptr`!")
    w("                if hAdv : ptr < ptrNext then")
    w("                  have _hlt : ptr < cs.length := URL.Spec.getElem?_some_lt hC")
    w("                  ipv6Loop cs ptrNext addr' (pieceIdx + 1) compress errs''")
    w("                else")
    w("                  -- Only reachable if `len == 0` and `c1Opt = none` (`cs[ptr]? = none`), contradicting `hC`")
    w("                  (some (addr', pieceIdx + 1, compress), errs'')")
    w("termination_by cs.length - ptr")
    w("decreasing_by all_goals omega")
    w("")
    w("def ipv6CompressSwapLoop (addr : List UInt16) (pieceIdx swaps compress : Nat) : List UInt16 :=")
    w("  if h : pieceIdx != 0 && swaps > 0 then")
    w("    let srcIdx := compress + swaps - 1")
    w("    let vDst := addr[pieceIdx]?.getD 0")
    w("    let vSrc := addr[srcIdx]?.getD 0")
    w("    let addr' := (addr.set pieceIdx vSrc).set srcIdx vDst")
    w("    ipv6CompressSwapLoop addr' (pieceIdx - 1) (swaps - 1) compress")
    w("  else addr")
    w("termination_by swaps")
    w("decreasing_by")
    w("  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h")
    w("  omega")
    w("")
    w("def ipv6Parser (input : String) : ParseOutcome (List UInt16) :=")
    w("  let cs := input.toList")
    w(f"  let initAddr := List.replicate {hp_spec.ipv6_pieces} (0 : UInt16)")
    w("  let (startPtr, initIdx, initComp, initErrs, failed) :=")
    w("    match cs with")
    w(f"    | {lean_char_lit(hw.ipv6_sep)} :: {lean_char_lit(hw.ipv6_sep)} :: _ => (2, 1, some 1, [], false)")
    w(f"    | {lean_char_lit(hw.ipv6_sep)} :: _ => (0, 0, none, [ValidationError.{hp_spec.err_v6_inv_comp}], true)")
    w("    | _ => (0, 0, none, [], false)")
    w("  if failed then { value := none, errors := initErrs }")
    w("  else")
    w("    let (loopRes, errs') := ipv6Loop cs startPtr initAddr initIdx initComp initErrs")
    w("    match loopRes with")
    w("    | none => { value := none, errors := errs' }")
    w("    | some (addr, pieceIdx, compress) =>")
    w("        match compress with")
    w("        | some comp =>")
    w("            let swaps := pieceIdx - comp")
    w(f"            {{ value := some (ipv6CompressSwapLoop addr {hp_spec.ipv6_swap_end} swaps comp), errors := errs' }}")
    w("        | none =>")
    w(f"            if pieceIdx ≠ {hp_spec.ipv6_pieces} then {{ value := none, errors := errs' ++ [ValidationError.{hp_spec.err_v6_few}] }}")
    w("            else { value := some addr, errors := errs' }")
    w("")
    w("def opaqueHostUnitsErrors : List Char → List ValidationError")
    w("  | [] => []")
    w("  | c :: rest =>")
    w(f"      let e := if !isURLCodePoint c && c != {lean_char_lit(pe_spec.pct_char)} then [ValidationError.{hp_spec.err_url_unit}] else []")
    w(f"      let e' := if c == {lean_char_lit(pe_spec.pct_char)} then")
    w("        match rest with")
    w("        | h1 :: h2 :: _ => if isASCIIHexDigit h1 && isASCIIHexDigit h2 then e else e ++ [ValidationError." + hp_spec.err_url_unit + "]")
    w("        | _ => e ++ [ValidationError." + hp_spec.err_url_unit + "]")
    w("        else e")
    w("      e' ++ opaqueHostUnitsErrors rest")
    w("")
    w("def opaqueHostParser (input : String) : ParseOutcome Host :=")
    w("  let cs := input.toList")
    w("  if cs.any isForbiddenHostCP then")
    w(f"    {{ value := none, errors := [ValidationError.{hp_spec.err_host_cp}] }}")
    w("  else")
    w("    let errs := opaqueHostUnitsErrors cs")
    w("    let enc := utf8PercentEncodeString inC0EncodeSet input")
    w('    { value := some (if enc == "" then Host.empty else Host.opaque enc), errors := errs }')
    w("")
    w("def hostParser (toASCII : ToASCIIFn) (input : String) (isOpaque : Bool := false) : ParseOutcome Host :=")
    w("  let cs := input.toList")
    w(f"  if cs.head? == some {lean_char_lit(hw.host_lbracket)} then")
    w(f"    if cs.getLast? ≠ some {lean_char_lit(hw.host_rbracket)} then")
    w(f"      {{ value := none, errors := [ValidationError.{hp_spec.err_v6_unclosed}] }}")
    w("    else")
    w("      let inner := String.ofList ((cs.drop 1).dropLast)")
    w("      let v6Res := ipv6Parser inner")
    w("      { value := v6Res.value.map Host.ipv6, errors := v6Res.errors }")
    w("  else if isOpaque then")
    w("    opaqueHostParser input")
    w("  else if cs.isEmpty then")
    w("    { value := none, errors := [] }")
    w("  else")
    w(f"    let errs0 := if hasPercentEncodedByte input then [ValidationError.{hp_spec.err_domain_pct}] else []")
    w("    let domain := utf8DecodeWithoutBOM (percentDecodeString input)")
    w("    let domRes := domainParser toASCII domain false")
    w("    let errs1 := errs0 ++ domRes.errors")
    w("    match domRes.value with")
    w("    | none => { value := none, errors := errs1 }")
    w("    | some asciiDomain =>")
    w("        if endsInNumber asciiDomain then")
    w(f"          let errs2 := if !isASCIIString input then errs1 ++ [ValidationError.{hp_spec.err_v4_nonascii}] else errs1")
    w("          let v4Res := ipv4Parser asciiDomain")
    w("          { value := v4Res.value.map Host.ipv4, errors := errs2 ++ v4Res.errors }")
    w("        else")
    w("          { value := some (Host.domain asciiDomain), errors := errs1 }")
    w("")

    # 6. Serializers (#host-serializing & #url-serializing)
    w("/-! ## Host & URL Serializers (§3.7, §4.5) -/")
    w("")
    w("def ipv4Serializer (n : UInt32) : String :=")
    w("  let b0 := (n.toNat >>> 24) % 256")
    w("  let b1 := (n.toNat >>> 16) % 256")
    w("  let b2 := (n.toNat >>> 8) % 256")
    w("  let b3 := n.toNat % 256")
    w(f"  natToDec b0 ++ {lean_str_lit(hw.ipv4_sep)} ++ natToDec b1 ++ {lean_str_lit(hw.ipv4_sep)} ++ natToDec b2 ++ {lean_str_lit(hw.ipv4_sep)} ++ natToDec b3")
    w("")
    w("def compressIndexAux (pieces : List UInt16) (idx : Nat)")
    w("    (longestIdx : Option Nat) (longestSize : Nat)")
    w("    (foundIdx : Option Nat) (foundSize : Nat) : Option Nat :=")
    w("  match pieces with")
    w("  | [] => if foundSize > longestSize then foundIdx else longestIdx")
    w("  | p :: ps =>")
    w("      if p ≠ 0 then")
    w("        let (li', ls') := if foundSize > longestSize then (foundIdx, foundSize) else (longestIdx, longestSize)")
    w("        compressIndexAux ps (idx + 1) li' ls' none 0")
    w("      else")
    w("        let fi' := match foundIdx with | none => some idx | some _ => foundIdx")
    w("        compressIndexAux ps (idx + 1) longestIdx longestSize fi' (foundSize + 1)")
    w("")
    w("def compressIndex (pieces : List UInt16) : Option Nat :=")
    w("  compressIndexAux pieces 0 none 1 none 0")
    w("")
    w("def ipv6SerializerAux (pieces : List UInt16) (idx : Nat) (compress : Option Nat) (ignore0 : Bool) : String :=")
    w("  match pieces with")
    w("  | [] => \"\"")
    w("  | p :: ps =>")
    w("      if ignore0 && p == 0 then")
    w("        ipv6SerializerAux ps (idx + 1) compress true")
    w("      else if compress == some idx then")
    w(f'        let sep := if idx == 0 then {lean_str_lit(hw.ipv6_compress_tok)} else {lean_str_lit(hw.ipv6_sep)}')
    w("        sep ++ ipv6SerializerAux ps (idx + 1) compress true")
    w("      else")
    w(f'        let sep := if idx != {hp_spec.ipv6_swap_end} then {lean_str_lit(hw.ipv6_sep)} else ""')
    w("        natToLowerHex p.toNat ++ sep ++ ipv6SerializerAux ps (idx + 1) compress false")
    w("")
    w("def ipv6Serializer (pieces : List UInt16) : String :=")
    w("  ipv6SerializerAux pieces 0 (compressIndex pieces) false")
    w("")
    w("def hostSerializer : Host → String")
    w("  | .domain d => d")
    w("  | .ipv4 v => ipv4Serializer v")
    w(f"  | .ipv6 ps => {lean_str_lit(hw.host_lbracket)} ++ ipv6Serializer ps ++ {lean_str_lit(hw.host_rbracket)}")
    w("  | .opaque o => o")
    w('  | .empty => ""')
    w("")
    w("def urlPathSerializer : URLPath → String")
    w("  | .opaque s => s")
    w(f"  | .list segs => String.join (segs.map fun s => {lean_str_lit(uw.path_sep)} ++ s)")
    w("")
    w("def urlSerializer (u : URLRecord) (excludeFragment : Bool := false) : String :=")
    w(f"  let s0 := u.scheme ++ {lean_str_lit(uw.scheme_sep)}")
    w("  let s1 := match u.host with")
    w("    | none => s0")
    w("    | some h =>")
    w(f"        let auth := s0 ++ {lean_str_lit(uw.authority_prefix)}")
    w("        let creds := if u.includesCredentials then")
    w('          let pw := if u.password != "" then ":" ++ u.password else ""')
    w('          u.username ++ pw ++ "@"')
    w('        else ""')
    w("        let portStr := match u.port with | none => \"\" | some p => \":\" ++ natToDec p.toNat")
    w("        auth ++ creds ++ hostSerializer h ++ portStr")
    w("  let s2 := match u.host, u.path with")
    w('    | none, .list (s :: _ :: _) => if s == "" then s1 ++ "/." else s1')
    w("    | _, _ => s1")
    w("  let s3 := s2 ++ urlPathSerializer u.path")
    w("  let s4 := match u.query with | none => s3 | some q => s3 ++ " + lean_str_lit(uw.query_sep) + " ++ q")
    w("  if !excludeFragment then")
    w("    match u.fragment with | none => s4 | some f => s4 ++ " + lean_str_lit(uw.frag_sep) + " ++ f")
    w("  else s4")
    w("")

    # 7. Writing Grammars (#host-writing & #url-writing)
    w("/-! ## Host & URL Writing Grammars (§3.5, §4.3) -/")
    w("")
    w(f"def isValidIPv4PartList (cs : List Char) : Bool :=")
    w(f"  !cs.isEmpty && cs.all isASCIIDigit && (cs.length == 1 || cs.head? != some '0') && parseDecNatList cs ≤ {hw.ipv4_max}")
    w("")
    w(f"def isValidIPv4String (s : String) : Bool :=")
    w(f"  let parts := splitOnChar {lean_char_lit(hw.ipv4_sep)} s.toList")
    w(f"  parts.length == {hw.ipv4_parts} && parts.all isValidIPv4PartList")
    w("")
    w("inductive ValidIPv4Part where")
    w("  | zero")
    w("  | nonzero (d0 : Char) (rest : List Char)")
    w("      (hd0 : isASCIIDigit d0 = true) (hne0 : d0 ≠ '0')")
    w("      (hrest : rest.all isASCIIDigit = true)")
    w(f"      (hle : parseDecNatList (d0 :: rest) ≤ {hw.ipv4_max})")
    w("")
    w("def ValidIPv4Part.renderList : ValidIPv4Part → List Char")
    w("  | .zero => ['0']")
    w("  | .nonzero d0 rest _ _ _ _ => d0 :: rest")
    w("")
    w("structure ValidIPv4Derivation where")
    w("  p0 : ValidIPv4Part")
    w("  p1 : ValidIPv4Part")
    w("  p2 : ValidIPv4Part")
    w("  p3 : ValidIPv4Part")
    w("")
    w("def ValidIPv4Derivation.renderList (d : ValidIPv4Derivation) : List Char :=")
    w(f"  d.p0.renderList ++ [{lean_char_lit(hw.ipv4_sep)}] ++ d.p1.renderList ++ [{lean_char_lit(hw.ipv4_sep)}] ++ d.p2.renderList ++ [{lean_char_lit(hw.ipv4_sep)}] ++ d.p3.renderList")
    w("")
    w("def ValidIPv4Derivation.render (d : ValidIPv4Derivation) : String :=")
    w("  String.ofList d.renderList")
    w("")
    w("def isValidIPv6PieceList (cs : List Char) : Bool :=")
    w("  !cs.isEmpty && cs.all isASCIIHexDigit && cs.length ≤ 4 && (cs.length == 1 || cs.head? != some '0')")
    w("")
    w("inductive ValidIPv6Piece where")
    w("  | zero")
    w("  | nonzero (d0 : Char) (rest : List Char)")
    w("      (hd0 : isASCIIHexDigit d0 = true) (hne0 : d0 ≠ '0')")
    w("      (hrest : rest.all isASCIIHexDigit = true)")
    w("      (hlen : (d0 :: rest).length ≤ 4)")
    w("      (hle : parseHexNatList (d0 :: rest) ≤ " + hex(hw.ipv6_piece_max) + ")")
    w("")
    w("def ValidIPv6Piece.renderList : ValidIPv6Piece → List Char")
    w("  | .zero => ['0']")
    w("  | .nonzero d0 rest _ _ _ _ _ => d0 :: rest")
    w("")
    w("structure ValidIPv6PiecesDerivation where")
    w("  pieces : List ValidIPv6Piece")
    w("  nonempty : pieces ≠ []")
    w("")
    w("def ValidIPv6PiecesDerivation.effectiveLength (d : ValidIPv6PiecesDerivation) : Nat :=")
    w("  d.pieces.length")
    w("")
    w("def ValidIPv6PiecesDerivation.renderList (d : ValidIPv6PiecesDerivation) : List Char :=")
    w(f"  List.intercalate [{lean_char_lit(hw.ipv6_sep)}] (d.pieces.map ValidIPv6Piece.renderList)")
    w("")
    w("inductive ValidIPv6PiecesAndIPv4Derivation where")
    w("  | withPieces (pre : ValidIPv6PiecesDerivation) (v4 : ValidIPv4Derivation)")
    w("  | ipv4Only (v4 : ValidIPv4Derivation)")
    w("")
    w("def ValidIPv6PiecesAndIPv4Derivation.effectiveLength : ValidIPv6PiecesAndIPv4Derivation → Nat")
    w(f"  | .withPieces pre _ => pre.effectiveLength + {hw.ipv6_v4_extra_pieces}")
    w(f"  | .ipv4Only _ => {hw.ipv6_v4_extra_pieces}")
    w("")
    w("def ValidIPv6PiecesAndIPv4Derivation.renderList : ValidIPv6PiecesAndIPv4Derivation → List Char")
    w(f"  | .withPieces pre v4 => pre.renderList ++ [{lean_char_lit(hw.ipv6_sep)}] ++ v4.renderList")
    w("  | .ipv4Only v4 => v4.renderList")
    w("")
    w("inductive IPv6CompressedTail where")
    w("  | none")
    w("  | pieces (ps : ValidIPv6PiecesDerivation)")
    w("  | piecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation)")
    w("")
    w("def IPv6CompressedTail.effectiveLength : IPv6CompressedTail → Nat")
    w("  | .none => 0")
    w("  | .pieces ps => ps.effectiveLength")
    w("  | .piecesAndIPv4 pv4 => pv4.effectiveLength")
    w("")
    w("def IPv6CompressedTail.renderList : IPv6CompressedTail → List Char")
    w("  | .none => []")
    w("  | .pieces ps => ps.renderList")
    w("  | .piecesAndIPv4 pv4 => pv4.renderList")
    w("")
    w("inductive ValidIPv6Derivation where")
    w(f"  | fullPieces (ps : ValidIPv6PiecesDerivation) (hlen : ps.effectiveLength = {hw.ipv6_full_pieces})")
    w(f"  | fullPiecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation) (hlen : pv4.effectiveLength = {hw.ipv6_full_pieces})")
    w("  | compressed (pre : Option ValidIPv6PiecesDerivation) (post : IPv6CompressedTail)")
    w(f"      (hlen : (match pre with | none => 0 | some p => p.effectiveLength) + post.effectiveLength ≤ {hw.ipv6_max_compressed_pieces})")
    w("")
    w("def ValidIPv6Derivation.renderList : ValidIPv6Derivation → List Char")
    w("  | .fullPieces ps _ => ps.renderList")
    w("  | .fullPiecesAndIPv4 pv4 _ => pv4.renderList")
    w("  | .compressed pre post _ =>")
    w("      let p := match pre with | none => [] | some pr => pr.renderList")
    w(f"      p ++ {lean_char_list_lit(hw.ipv6_compress_tok)} ++ post.renderList")
    w("")
    w("def ValidIPv6Derivation.render (d : ValidIPv6Derivation) : String :=")
    w("  String.ofList d.renderList")
    w("")
    w("def isValidDomain (toASCII : ToASCIIFn) (s : String) : Bool :=")
    w("  match (domainParser toASCII s true).value with")
    w("  | none => false")
    w("  | some d => !endsInNumber d")
    w("")
    w("structure ValidDomainDerivation (toASCII : ToASCIIFn) where")
    w("  domain : String")
    w("  valid : isValidDomain toASCII domain = true")
    w("")
    w("inductive ValidHostDerivation (toASCII : ToASCIIFn) where")
    w("  | domain (d : ValidDomainDerivation toASCII)")
    w("  | ipv4 (d : ValidIPv4Derivation)")
    w("  | ipv6 (d : ValidIPv6Derivation)")
    w("")
    w("def ValidHostDerivation.render {toASCII : ToASCIIFn} : ValidHostDerivation toASCII → String")
    w("  | .domain d => d.domain")
    w("  | .ipv4 d => d.render")
    w(f"  | .ipv6 d => {lean_str_lit(hw.host_lbracket)} ++ d.render ++ {lean_str_lit(hw.host_rbracket)}")
    w("")
    w("inductive ValidOpaqueHostDerivation where")
    w("  | units (us : List URLUnit)")
    if hw.opaque_nonempty:
        w("      (hne : us ≠ [])")
    w(f"      (hvalid : ∀ u ∈ us, u.valid {hw.opaque_excl_fn} = true)")
    if hw.opaque_has_ipv6:
        w("  | ipv6 (d : ValidIPv6Derivation)")
    w("")
    w("def ValidOpaqueHostDerivation.render : ValidOpaqueHostDerivation → String")
    w("  | .units us" + (" _ _" if hw.opaque_nonempty else " _") + " => renderURLUnits us")
    if hw.opaque_has_ipv6:
        w(f"  | .ipv6 d => {lean_str_lit(hw.host_lbracket)} ++ d.render ++ {lean_str_lit(hw.host_rbracket)}")
    w("")

    # URL writing ASTs
    tail_parts = [f"{uw.scheme_tail_base_pred} x"] + [f"x == {lean_char_lit(c)}" for c in uw.scheme_extra_chars]
    scheme_ex_pred = " || ".join(tail_parts)
    w("def isURLSchemeString (s : String) : Bool :=")
    w("  match s.toList with")
    w("  | [] => false")
    w(f"  | c :: rest => {uw.scheme_head_pred} c && rest.all (fun x => {scheme_ex_pred})")
    w("")
    w("structure ValidURLScheme where")
    w("  scheme : String")
    w("  valid : isURLSchemeString scheme = true")
    w("  deriving DecidableEq, Repr")
    w("")
    w("inductive URLSchemeKind where | special | file | nonSpecial deriving DecidableEq, Repr")
    w("")
    w("def ValidURLScheme.kind (s : ValidURLScheme) : URLSchemeKind :=")
    w('  let low := asciiLowercase s.scheme')
    w('  if low == "file" then .file else if isSpecialScheme low then .special else .nonSpecial')
    w("")
    w(f"def isValidPortString (s : String) : Bool :=")
    w(f'  s == "" || (s.toList.all isASCIIDigit && parseDecNatList s.toList ≤ {uw.port_max})')
    w("")
    w("inductive ValidURLPort where")
    w("  | empty")
    w(f"  | digits (cs : List Char) (hne : cs ≠ []) (hdig : cs.all isASCIIDigit = true) (hle : parseDecNatList cs ≤ {uw.port_max})")
    w("")
    w("def ValidURLPort.renderList : ValidURLPort → List Char")
    w("  | .empty => []")
    w("  | .digits cs _ _ _ => cs")
    w("")
    w("def ValidURLPort.render (p : ValidURLPort) : String := String.ofList p.renderList")
    w("")
    w("structure ValidURLUnits (excluded : Char → Bool) where")
    w("  units : List URLUnit")
    w("  valid : ∀ u ∈ units, u.valid excluded = true")
    w("")
    w("def ValidURLUnits.renderList {excluded : Char → Bool} (u : ValidURLUnits excluded) : List Char :=")
    w("  renderURLUnitsList u.units")
    w("")
    w("def ValidURLUnits.render {excluded : Char → Bool} (u : ValidURLUnits excluded) : String :=")
    w("  renderURLUnits u.units")
    w("")

    def emit_char_excl_fn(fn_name: str, chars: list[str]) -> None:
        param = "c" if chars else "_c"
        w(f"def {fn_name} ({param} : Char) : Bool :=")
        if not chars:
            w("  false")
        else:
            w("  " + " || ".join(f"c == {lean_char_lit(ch)}" for ch in chars))
        w("")

    emit_char_excl_fn("isURLQueryExcluded", uw.query_excl)
    emit_char_excl_fn("isURLFragmentExcluded", uw.frag_excl)
    emit_char_excl_fn("isURLPathSegmentExcluded", uw.seg_excl)
    emit_char_excl_fn("isOpaquePathExcluded", uw.opaque_path_excl)

    w("abbrev ValidURLQuery := ValidURLUnits isURLQueryExcluded")
    w("abbrev ValidURLFragment := ValidURLUnits isURLFragmentExcluded")
    w("")
    w("inductive ValidURLPathSegment where")
    w("  | regular (u : ValidURLUnits isURLPathSegmentExcluded)")
    w("      (hNotSingle : !isSingleDotSegment u.render = true)")
    w("      (hNotDouble : !isDoubleDotSegment u.render = true)")
    w("  | singleDot (s : String) (h : isSingleDotSegment s = true)")
    w("  | doubleDot (s : String) (h : isDoubleDotSegment s = true)")
    w("")
    w("def ValidURLPathSegment.renderList : ValidURLPathSegment → List Char")
    w("  | .regular u _ _ => u.renderList")
    w("  | .singleDot s _ => s.toList")
    w("  | .doubleDot s _ => s.toList")
    w("")
    w("def ValidURLPathSegment.render (seg : ValidURLPathSegment) : String := String.ofList seg.renderList")
    w("")
    w("structure ValidOpaquePath where")
    w("  u : ValidURLUnits isOpaquePathExcluded")
    if uw.opaque_path_head_not is not None:
        w(f"  headNot : u.renderList.head? ≠ some {lean_char_lit(uw.opaque_path_head_not)}")
    w("")
    w("def ValidOpaquePath.renderList (p : ValidOpaquePath) : List Char := p.u.renderList")
    w("def ValidOpaquePath.render (p : ValidOpaquePath) : String := p.u.render")
    w("")
    w("structure ValidPathAbsolute where")
    w("  segs : List ValidURLPathSegment")
    w("  nonempty : segs ≠ []")
    w("")
    w("def ValidPathAbsolute.renderList (p : ValidPathAbsolute) : List Char :=")
    w(f"  p.segs.flatMap (fun s => [{lean_char_lit(uw.path_sep)}] ++ s.renderList)")
    w("")
    w("def ValidPathAbsolute.render (p : ValidPathAbsolute) : String := String.ofList p.renderList")
    w("")
    w("structure ValidPathAbsoluteNonAuthority where")
    w("  path : ValidPathAbsolute")
    w(f"  notDoubleSlash : !path.render.startsWith {lean_str_lit(uw.non_auth_prefix)} = true")
    w("")
    w("def ValidPathAbsoluteNonAuthority.renderList (p : ValidPathAbsoluteNonAuthority) : List Char := p.path.renderList")
    w("def ValidPathAbsoluteNonAuthority.render (p : ValidPathAbsoluteNonAuthority) : String := p.path.render")
    w("")
    w("def startsWithSchemeColonList : List Char → Bool")
    w("  | cs =>")
    w(f"      match splitFirstChar (· == {lean_char_lit(uw.scheme_sep)}) cs with")
    w("      | (pre, some _) => isURLSchemeString (String.ofList pre)")
    w("      | (_, none) => false")
    w("")
    w("def startsWithSchemeColon (s : String) : Bool := startsWithSchemeColonList s.toList")
    w("")
    w("structure ValidPathRelative where")
    w("  segs : List ValidURLPathSegment")
    w("  nonempty : segs ≠ []")
    w(f"  notStartSlash : (List.intercalate [{lean_char_lit(uw.path_sep)}] (segs.map ValidURLPathSegment.renderList)).head? ≠ some {lean_char_lit(uw.path_sep)}")
    w("")
    w("def ValidPathRelative.renderList (p : ValidPathRelative) : List Char :=")
    w(f"  List.intercalate [{lean_char_lit(uw.path_sep)}] (p.segs.map ValidURLPathSegment.renderList)")
    w("")
    w("def ValidPathRelative.render (p : ValidPathRelative) : String := String.ofList p.renderList")
    w("")
    w("structure ValidPathRelativeSchemeLess where")
    w("  path : ValidPathRelative")
    w("  notSchemeColon : !startsWithSchemeColon path.render = true")
    w("")
    w("def ValidPathRelativeSchemeLess.renderList (p : ValidPathRelativeSchemeLess) : List Char := p.path.renderList")
    w("def ValidPathRelativeSchemeLess.render (p : ValidPathRelativeSchemeLess) : String := p.path.render")
    w("")
    w("inductive ValidOpaqueHostAndPort where")
    w("  | empty")
    w("  | hostPort (host : ValidOpaqueHostDerivation) (port : Option ValidURLPort)")
    w("")
    w("def ValidOpaqueHostAndPort.renderList : ValidOpaqueHostAndPort → List Char")
    w("  | .empty => []")
    w("  | .hostPort h none => h.render.toList")
    w("  | .hostPort h (some p) => h.render.toList ++ [':'] ++ p.renderList")
    w("")
    w("structure ValidSchemeRelativeSpecial (toASCII : ToASCIIFn) where")
    w("  host : ValidHostDerivation toASCII")
    w("  port : Option ValidURLPort")
    w("  path : Option ValidPathAbsolute")
    w("")
    w("def ValidSchemeRelativeSpecial.renderList {toASCII : ToASCIIFn} (u : ValidSchemeRelativeSpecial toASCII) : List Char :=")
    w("  let pStr := match u.port with | none => [] | some p => [':'] ++ p.renderList")
    w("  let pathStr := match u.path with | none => [] | some pa => pa.renderList")
    w(f"  {lean_char_list_lit(uw.authority_prefix)} ++ u.host.render.toList ++ pStr ++ pathStr")
    w("")
    w("structure ValidSchemeRelative where")
    w("  hostPort : ValidOpaqueHostAndPort")
    w("  path : Option ValidPathAbsolute")
    w("")
    w("def ValidSchemeRelative.renderList (u : ValidSchemeRelative) : List Char :=")
    w("  let pathStr := match u.path with | none => [] | some pa => pa.renderList")
    w(f"  {lean_char_list_lit(uw.authority_prefix)} ++ u.hostPort.renderList ++ pathStr")
    w("")
    w("inductive ValidFileRelativeBody (toASCII : ToASCIIFn) where")
    w("  | empty")
    w("  | hostPath (host : ValidHostDerivation toASCII) (path : Option ValidPathAbsolute)")
    w("  | pathOnly (path : ValidPathAbsolute)")
    w("")
    w("def ValidFileRelativeBody.renderList {toASCII : ToASCIIFn} : ValidFileRelativeBody toASCII → List Char")
    w("  | .empty => []")
    w("  | .hostPath h none => h.render.toList")
    w("  | .hostPath h (some p) => h.render.toList ++ p.renderList")
    w("  | .pathOnly p => p.renderList")
    w("")
    w("structure ValidSchemeRelativeFile (toASCII : ToASCIIFn) where")
    w("  body : ValidFileRelativeBody toASCII")
    w("")
    w("def ValidSchemeRelativeFile.renderList {toASCII : ToASCIIFn} (u : ValidSchemeRelativeFile toASCII) : List Char :=")
    w(f"  {lean_char_list_lit(uw.authority_prefix)} ++ u.body.renderList")
    w("")
    w("inductive ValidNonSpecialBody where")
    w("  | schemeRelative (sr : ValidSchemeRelative)")
    w("  | pathAbsNonAuth (p : ValidPathAbsoluteNonAuthority)")
    w("  | opaquePath (p : ValidOpaquePath)")
    w("")
    w("def ValidNonSpecialBody.renderList : ValidNonSpecialBody → List Char")
    w("  | .schemeRelative sr => sr.renderList")
    w("  | .pathAbsNonAuth p => p.renderList")
    w("  | .opaquePath p => p.renderList")
    w("")
    w("inductive ValidAbsoluteBody (toASCII : ToASCIIFn) where")
    w("  | special (scheme : ValidURLScheme) (hKind : scheme.kind = .special) (body : ValidSchemeRelativeSpecial toASCII)")
    w("  | nonSpecial (scheme : ValidURLScheme) (hKind : scheme.kind = .nonSpecial) (body : ValidNonSpecialBody)")
    w("  | file (scheme : ValidURLScheme) (hKind : scheme.kind = .file) (body : ValidSchemeRelativeFile toASCII)")
    w("")
    w("def ValidAbsoluteBody.renderList {toASCII : ToASCIIFn} : ValidAbsoluteBody toASCII → List Char")
    w(f"  | .special sch _ body => sch.scheme.toList ++ [{lean_char_lit(uw.scheme_sep)}] ++ body.renderList")
    w(f"  | .nonSpecial sch _ body => sch.scheme.toList ++ [{lean_char_lit(uw.scheme_sep)}] ++ body.renderList")
    w(f"  | .file sch _ body => sch.scheme.toList ++ [{lean_char_lit(uw.scheme_sep)}] ++ body.renderList")
    w("")
    w("structure ValidAbsoluteURL (toASCII : ToASCIIFn) where")
    w("  body : ValidAbsoluteBody toASCII")
    w("  query : Option ValidURLQuery")
    w("")
    w("def ValidAbsoluteURL.renderList {toASCII : ToASCIIFn} (u : ValidAbsoluteURL toASCII) : List Char :=")
    w("  let qStr := match u.query with | none => [] | some q => " + f"[{lean_char_lit(uw.query_sep)}] ++ q.renderList")
    w("  u.body.renderList ++ qStr")
    w("")
    w("inductive ValidRelativeBody (toASCII : ToASCIIFn) (base : URLRecord) where")
    w("  | pathAbsNonAuth (p : ValidPathAbsoluteNonAuthority)")
    w("  | pathRelSchemeLess (p : ValidPathRelativeSchemeLess)")
    w("  | schemeRelativeSpecial (hSpec : base.isSpecial = true) (hNotFile : base.scheme ≠ \"file\") (sr : ValidSchemeRelativeSpecial toASCII)")
    w("  | schemeRelativeFile (hFile : base.scheme = \"file\") (sr : ValidSchemeRelativeFile toASCII)")
    w("  | schemeRelativeNonSpecial (hNotSpec : base.isSpecial = false) (sr : ValidSchemeRelative)")
    w("")
    w("def ValidRelativeBody.renderList {toASCII : ToASCIIFn} {base : URLRecord} : ValidRelativeBody toASCII base → List Char")
    w("  | .pathAbsNonAuth p => p.renderList")
    w("  | .pathRelSchemeLess p => p.renderList")
    w("  | .schemeRelativeSpecial _ _ sr => sr.renderList")
    w("  | .schemeRelativeFile _ sr => sr.renderList")
    w("  | .schemeRelativeNonSpecial _ sr => sr.renderList")
    w("")
    w("structure ValidRelativeURL (toASCII : ToASCIIFn) (base : URLRecord) where")
    w("  body : ValidRelativeBody toASCII base")
    w("  query : Option ValidURLQuery")
    w("")
    w("def ValidRelativeURL.renderList {toASCII : ToASCIIFn} {base : URLRecord} (u : ValidRelativeURL toASCII base) : List Char :=")
    w(f"  let qStr := match u.query with | none => [] | some q => [{lean_char_lit(uw.query_sep)}] ++ q.renderList")
    w("  u.body.renderList ++ qStr")
    w("")
    w("inductive ValidRelativeURLWithFragment (toASCII : ToASCIIFn) (base : URLRecord) where")
    w("  | opaqueBase (hOpq : base.opaquePath = true) (fragment : ValidURLFragment)")
    w("  | normalBase (hNotOpq : base.opaquePath = false) (rel : ValidRelativeURL toASCII base) (fragment : Option ValidURLFragment)")
    w("")
    w("def ValidRelativeURLWithFragment.renderList {toASCII : ToASCIIFn} {base : URLRecord} : ValidRelativeURLWithFragment toASCII base → List Char")
    w(f"  | .opaqueBase _ frag => [{lean_char_lit(uw.frag_sep)}] ++ frag.renderList")
    w(f"  | .normalBase _ rel frag => rel.renderList ++ (match frag with | none => [] | some f => [{lean_char_lit(uw.frag_sep)}] ++ f.renderList)")
    w("")
    w("inductive ValidURLDerivation (toASCII : ToASCIIFn) (base : Option URLRecord) where")
    w("  | absolute (abs : ValidAbsoluteURL toASCII) (fragment : Option ValidURLFragment)")
    if uw.url_requires_base_for_rel and uw.rel_frag_requires_base:
        w("  | relative (hBase : base.isSome = true) (rel : ValidRelativeURLWithFragment toASCII (base.getD {}))")
    else:
        w("  | relative (rel : ValidRelativeURLWithFragment toASCII (base.getD {}))")
    w("")
    w("def ValidURLDerivation.renderList {toASCII : ToASCIIFn} {base : Option URLRecord} : ValidURLDerivation toASCII base → List Char")
    w(f"  | .absolute abs frag => abs.renderList ++ (match frag with | none => [] | some f => [{lean_char_lit(uw.frag_sep)}] ++ f.renderList)")
    w("  | .relative " + ("_ rel" if (uw.url_requires_base_for_rel and uw.rel_frag_requires_base) else "rel") + " => rel.renderList")
    w("")
    w("def renderURLGrammar {toASCII : ToASCIIFn} {base : Option URLRecord} (d : ValidURLDerivation toASCII base) : String :=")
    w("  String.ofList d.renderList")
    w("")

    # 8. Basic URL Parser state machine & all 20 state functions
    w("/-! ## Basic URL Parser State Machine (§4.4) -/")
    w("")
    w("inductive ParserState where")
    for _, ctor in states:
        w(f"  | {ctor}")
    w("  deriving BEq, DecidableEq, Repr, Inhabited")
    w("")
    w("def ParserState.rank : ParserState → Nat")
    n_st = len(states)
    for idx_s, (_, ctor) in enumerate(states):
        w(f"  | .{ctor} => {n_st - 1 - idx_s}")
    w("")
    w("structure URLMachineState where")
    w("  state : ParserState := .schemeStart")
    w("  pointer : Nat := 0")
    w("  url : URLRecord := {}")
    w('  buffer : String := ""')
    w("  atSignSeen : Bool := false")
    w("  insideBrackets : Bool := false")
    w("  passwordTokenSeen : Bool := false")
    w("  encodingIsUTF8 : Bool := true")
    w("  errors : List ValidationError := []")
    w("  deriving BEq, DecidableEq, Repr, Inhabited")
    w("")
    w("inductive FullStepOutcome where")
    w("  | continue (st : URLMachineState)")
    w("  | done (url : URLRecord) (errors : List ValidationError)")
    w("  | fail (errors : List ValidationError) (lastUrl : URLRecord := {})")
    w("  deriving BEq, DecidableEq, Repr, Inhabited")
    w("")
    w("inductive StepOutcome where")
    w("  | continue (st : URLMachineState)")
    w("  | done (url : URLRecord) (errors : List ValidationError)")
    w("  | fail (errors : List ValidationError)")
    w("  deriving BEq, DecidableEq, Repr, Inhabited")
    w("")
    w("def FullStepOutcome.toStepOutcome : FullStepOutcome → StepOutcome")
    w("  | .continue st => .continue st")
    w("  | .done u e => .done u e")
    w("  | .fail e _ => .fail e")
    w("")
    w("def finishStep (cs : List Char) (st : URLMachineState) (endPtr : Int) : FullStepOutcome :=")
    w("  if endPtr ≥ (cs.length : Int) then .done st.url st.errors")
    w("  else .continue { st with pointer := (endPtr + 1).toNat }")
    w("")
    w("theorem finishStep_lt_rank (cs : List Char) (st₀ st₁ : URLMachineState) (ep : Int) {st' : URLMachineState}")
    w("    (hr : st₁.state.rank < st₀.state.rank)")
    w("    (h : finishStep cs st₁ ep = .continue st') :")
    w("    Prod.Lex (· < ·) (· < ·) (st'.state.rank, cs.length - st'.pointer) (st₀.state.rank, cs.length - st₀.pointer) := by")
    w("  unfold finishStep at h")
    w("  split at h")
    w("  · cases h")
    w("  · cases h; exact Prod.Lex.left _ _ hr")
    w("")
    w("theorem finishStep_same_rank (cs : List Char) (st₀ st₁ : URLMachineState) {st' : URLMachineState}")
    w("    (hs : st₁.state = st₀.state)")
    w("    (h : finishStep cs st₁ (st₀.pointer : Int) = .continue st') :")
    w("    Prod.Lex (· < ·) (· < ·) (st'.state.rank, cs.length - st'.pointer) (st₀.state.rank, cs.length - st₀.pointer) := by")
    w("  unfold finishStep at h")
    w("  by_cases hge : ((cs.length : Int) ≤ (st₀.pointer : Int))")
    w("  · simp only [ge_iff_le, hge, ↓reduceIte] at h; cases h")
    w("  · simp only [ge_iff_le, hge, ↓reduceIte, FullStepOutcome.continue.injEq] at h")
    w("    subst h; simp only [hs]")
    w("    apply Prod.Lex.right")
    w("    omega")
    w("")
    w("def preprocessInputList (input : String) (trimSpaces : Bool := true) : List Char × List ValidationError :=")
    w("  let (cs1, leadLen, trailLen) :=")
    w("    if trimSpaces then trimC0SpaceList input.toList else (input.toList, 0, 0)")
    w("  let errs1 := if leadLen > 0 || trailLen > 0 then [ValidationError." + bup_pre.err_invalid_url_unit + "] else []")
    w("  let (cs2, tabNlCount) := stripTabNLList cs1")
    w("  let errs2 := if tabNlCount > 0 then errs1 ++ [ValidationError." + bup_pre.err_invalid_url_unit + "] else errs1")
    w("  (cs2, errs2)")
    w("")
    w("def preprocessInput (input : String) (trimSpaces : Bool := true) : String × List ValidationError :=")
    w("  let (cs, e) := preprocessInputList input trimSpaces")
    w("  (String.ofList cs, e)")
    w("")
    w("def hasTwoHexAfter (cs : List Char) (ptr : Nat) : Bool :=")
    w("  match cs.drop (ptr + 1) with")
    w("  | h1 :: h2 :: _ => isASCIIHexDigit h1 && isASCIIHexDigit h2")
    w("  | _ => false")
    w("")
    w("def appendPathSegment (p : URLPath) (seg : String) : URLPath :=")
    w("  match p with")
    w("  | .list segs => .list (segs ++ [seg])")
    w("  | .opaque s => .opaque s")
    w("")
    w("def appendOpaquePath (p : URLPath) (s : String) : URLPath :=")
    w("  match p with")
    w("  | .opaque cur => .opaque (cur ++ s)")
    w("  | .list segs => .list segs")
    w("")
    w("def foldUserinfoBuffer : List Char → String → String → Bool → String × String × Bool")
    w("  | [], u, p, pts => (u, p, pts)")
    w("  | c :: cs, u, p, pts =>")
    w("      if c == ':' && !pts then foldUserinfoBuffer cs u p true")
    w("      else")
    w("        let enc := utf8PercentEncodeByte inUserinfoEncodeSet c")
    w("        if pts then foldUserinfoBuffer cs u (p ++ enc) true")
    w("        else foldUserinfoBuffer cs (u ++ enc) p false")
    w("")
    w("def isURLHostDelimiter (c : Char) : Bool :=")
    w("  c == '/' || c == '?' || c == '#' || c == '\\\\' || c == ':'")
    w("")

    # Emit each of the 20 state step functions!
    for bd in bup_defs:
        fname = f"step{bd.fn_base_name}Full"
        is_opq = bd.fn_base_name == "OpaquePath"
        body = lower_bup_stmts(bd.stmts, {}, is_opaque_state=is_opq)
        p_toascii = "toASCII" if re.search(r"\btoASCII\b", body) else "_toASCII"
        p_enc = "encodeQuery" if re.search(r"\bencodeQuery\b", body) else "_encodeQuery"
        p_base = "base" if re.search(r"\bbase\b", body) else "_base"
        p_ov = "stateOverride" if re.search(r"\bstateOverride\b", body) else "_stateOverride"
        w(f"def {fname} ({p_toascii} : ToASCIIFn) ({p_enc} : QueryEncodeFn) (cs : List Char)")
        w(f"    ({p_base} : Option URLRecord) ({p_ov} : Option ParserState) (st : URLMachineState) : FullStepOutcome :=")
        w("  let cOpt := cs[st.pointer]?")
        if re.search(r"\bcChar\b", body):
            w("  let cChar := cOpt.getD '\\u0000'")
        if re.search(r"\bremaining\b", body):
            w("  let remaining := cs.drop (st.pointer + 1)")
        if re.search(r"\bendPtr\b", body):
            w("  let endPtr : Int := (st.pointer : Int)")
        w(indent_block(body, 2))
        w("")

    w("def urlStepFull (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (cs : List Char)")
    w("    (base : Option URLRecord) (stateOverride : Option ParserState) (st : URLMachineState) : FullStepOutcome :=")
    w("  match st.state with")
    for bd in bup_defs:
        fname = f"step{bd.fn_base_name}Full"
        for ctor in bd.lean_ctors:
            w(f"  | .{ctor} => {fname} toASCII encodeQuery cs base stateOverride st")
    w("")
    w("-- Note: prove termination helper `step*Full_decreases` per state")
    for bd in bup_defs:
        fname = f"step{bd.fn_base_name}Full"
        if len(bd.lean_ctors) == 1:
            rank_guard = f"(hrk : st.state = .{bd.lean_ctors[0]})"
            hr_tac = "simp [hrk, ParserState.rank]"
            hs_tac = "simp [hrk]"
        else:
            ors = " ∨ ".join(f"st.state = .{c}" for c in bd.lean_ctors)
            rank_guard = f"(hrk : {ors})"
            hr_tac = "rcases hrk with hSt | hSt <;> simp [hSt, ParserState.rank]"
            hs_tac = "rcases hrk with hSt | hSt <;> simp [hSt]"
        w(f"theorem {fname}_decreases (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (cs : List Char)")
        w("    (base : Option URLRecord) (stateOverride : Option ParserState) (st : URLMachineState)")
        w(f"    {rank_guard} {{st' : URLMachineState}}")
        w(f"    (h : {fname} toASCII encodeQuery cs base stateOverride st = .continue st') :")
        w("    Prod.Lex (· < ·) (· < ·) (st'.state.rank, cs.length - st'.pointer) (st.state.rank, cs.length - st.pointer) := by")
        w(f"  unfold {fname} at h")
        w("  split_with_ite_at h (first")
        w("    | (cases h; done)")
        w(f"    | (refine finishStep_lt_rank cs st _ _ ?_ h <;> ({hr_tac}; done))")
        w(f"    | (refine finishStep_same_rank cs st _ ?_ h <;> ({hs_tac}; done)))")
        w("")

    w("theorem urlStepFull_decreases (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (cs : List Char)")
    w("    (base : Option URLRecord) (stateOverride : Option ParserState) (st st' : URLMachineState)")
    w("    (h : urlStepFull toASCII encodeQuery cs base stateOverride st = .continue st') :")
    w("    Prod.Lex (· < ·) (· < ·) (st'.state.rank, cs.length - st'.pointer) (st.state.rank, cs.length - st.pointer) := by")
    w("  cases hs : st.state <;> simp only [urlStepFull, hs] at h")
    for bd in bup_defs:
        fname = f"step{bd.fn_base_name}Full"
        if len(bd.lean_ctors) == 1:
            w(f"  · simpa [hs] using {fname}_decreases toASCII encodeQuery cs base stateOverride st hs h")
        else:
            for c in bd.lean_ctors:
                w(f"  · simpa [hs] using {fname}_decreases toASCII encodeQuery cs base stateOverride st (by simp [hs]) h")
    w("")
    w("def urlStep (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (cs : List Char)")
    w("    (base : Option URLRecord) (st : URLMachineState) : StepOutcome :=")
    w("  (urlStepFull toASCII encodeQuery cs base none st).toStepOutcome")
    w("")
    w("def basicURLParserFullLoop (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (cs : List Char)")
    w("    (base : Option URLRecord) (stateOverride : Option ParserState) (st : URLMachineState) : ParseOutcome URLRecord :=")
    w("  match _h : urlStepFull toASCII encodeQuery cs base stateOverride st with")
    w("  | .continue st' => basicURLParserFullLoop toASCII encodeQuery cs base stateOverride st'")
    w("  | .done u e => { value := some u, errors := e }")
    w("  | .fail e _ => { value := none, errors := e }")
    w("termination_by (st.state.rank, cs.length - st.pointer)")
    w("decreasing_by exact urlStepFull_decreases toASCII encodeQuery cs base stateOverride st st' ‹_›")
    w("")
    w("def basicURLParserFullWithLast (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)")
    w("    (cs : List Char) (base : Option URLRecord) (stateOverride : Option ParserState)")
    w("    (st : URLMachineState) : Option URLRecord × List ValidationError × URLRecord :=")
    w("  match _h : urlStepFull toASCII encodeQuery cs base stateOverride st with")
    w("  | .continue st' => basicURLParserFullWithLast toASCII encodeQuery cs base stateOverride st'")
    w("  | .done u e => (some u, e, u)")
    w("  | .fail e lu => (none, e, lu)")
    w("termination_by (st.state.rank, cs.length - st.pointer)")
    w("decreasing_by exact urlStepFull_decreases toASCII encodeQuery cs base stateOverride st st' ‹_›")
    w("")
    w("def basicURLParserFull (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)")
    w("    (input : String) (base : Option URLRecord := none)")
    w("    (urlOverride : Option URLRecord := none) (stateOverride : Option ParserState := none)")
    w("    (encodingIsUTF8 : Bool := true) : ParseOutcome URLRecord :=")
    w("  let trimSpaces := urlOverride.isNone")
    w("  let (cs, preErrs) := preprocessInputList input trimSpaces")
    w("  let initUrl := urlOverride.getD {}")
    w("  let initState := stateOverride.getD .schemeStart")
    w("  basicURLParserFullLoop toASCII encodeQuery cs base stateOverride")
    w("    { state := initState, pointer := 0, url := initUrl, errors := preErrs, encodingIsUTF8 := encodingIsUTF8 }")
    w("")
    w("def basicURLParser (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)")
    w("    (input : String) (base : Option URLRecord := none) (encodingIsUTF8 : Bool := true) : ParseOutcome URLRecord :=")
    w("  basicURLParserFull toASCII encodeQuery input base none none encodingIsUTF8")
    w("")
    w("def urlParser (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)")
    w("    (input : String) (base : Option URLRecord := none) : ParseOutcome URLRecord :=")
    w("  let out := basicURLParser toASCII encodeQuery input base true")
    w("  match out.value with")
    w("  | none => { value := none, errors := out.errors }")
    w("  | some u => { value := some u, errors := out.errors }")
    w("")

    # 9. Setters (#url-parsing helpers + #api setters)
    w("/-! ## URL Setters (§4.4, §6.1) -/")
    w("")
    w("def setUsername (u : URLRecord) (username : String) : URLRecord :=")
    w("  { u with username := utf8PercentEncodeString inUserinfoEncodeSet username }")
    w("")
    w("def setPassword (u : URLRecord) (password : String) : URLRecord :=")
    w("  { u with password := utf8PercentEncodeString inUserinfoEncodeSet password }")
    w("")
    w("private def stripSingleLeading (c : Char) (s : String) : String :=")
    w("  match s.toList with")
    w("  | x :: rest => if x == c then String.ofList rest else s")
    w("  | [] => s")
    w("")
    w("def setHref (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (newVal : String) : Option URLRecord :=")
    w("  (basicURLParser toASCII encodeQuery newVal).value")
    w("")
    w("def setProtocol (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (u : URLRecord) (newVal : String) : URLRecord :=")
    w("  let (cs, _) := preprocessInputList (newVal ++ \":\") false")
    w("  (basicURLParserFullWithLast toASCII encodeQuery cs none (some .schemeStart) { state := .schemeStart, url := u }).2.2")
    w("")
    w("def setUsernameSetter (u : URLRecord) (newVal : String) : URLRecord :=")
    w("  if cannotHaveUsernamePasswordPort u then u else setUsername u newVal")
    w("")
    w("def setPasswordSetter (u : URLRecord) (newVal : String) : URLRecord :=")
    w("  if cannotHaveUsernamePasswordPort u then u else setPassword u newVal")
    w("")
    w("def setHost (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (u : URLRecord) (newVal : String) : URLRecord :=")
    w("  if u.opaquePath then u")
    w("  else")
    w("    let (cs, _) := preprocessInputList newVal false")
    w("    (basicURLParserFullWithLast toASCII encodeQuery cs none (some .host) { state := .host, url := u }).2.2")
    w("")
    w("def setHostname (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (u : URLRecord) (newVal : String) : URLRecord :=")
    w("  if u.opaquePath then u")
    w("  else")
    w("    let (cs, _) := preprocessInputList newVal false")
    w("    (basicURLParserFullWithLast toASCII encodeQuery cs none (some .hostname) { state := .hostname, url := u }).2.2")
    w("")
    w("def setPort (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (u : URLRecord) (newVal : String) : URLRecord :=")
    w("  if cannotHaveUsernamePasswordPort u then u")
    w('  else if newVal == "" then { u with port := none }')
    w("  else")
    w("    let (cs, _) := preprocessInputList newVal false")
    w("    (basicURLParserFullWithLast toASCII encodeQuery cs none (some .port) { state := .port, url := u }).2.2")
    w("")
    w("def setPathname (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (u : URLRecord) (newVal : String) : URLRecord :=")
    w("  if u.opaquePath then u")
    w("  else")
    w("    let u0 := { u with path := .list [] }")
    w("    let (cs, _) := preprocessInputList newVal false")
    w("    (basicURLParserFullWithLast toASCII encodeQuery cs none (some .pathStart) { state := .pathStart, url := u0 }).2.2")
    w("")
    w("def setSearch (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (u : URLRecord) (newVal : String) : URLRecord :=")
    w('  if newVal == "" then { u with query := none }')
    w("  else")
    w("    let inp := stripSingleLeading '?' newVal")
    w('    let u0 := { u with query := some "" }')
    w("    let (cs, _) := preprocessInputList inp false")
    w("    (basicURLParserFullWithLast toASCII encodeQuery cs none (some .query) { state := .query, url := u0 }).2.2")
    w("")
    w("def setHash (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (u : URLRecord) (newVal : String) : URLRecord :=")
    w('  if newVal == "" then { u with fragment := none }')
    w("  else")
    w("    let inp := stripSingleLeading '#' newVal")
    w('    let u0 := { u with fragment := some "" }')
    w("    let (cs, _) := preprocessInputList inp false")
    w("    (basicURLParserFullWithLast toASCII encodeQuery cs none (some .fragment) { state := .fragment, url := u0 }).2.2")
    w("")
    w("def applyURLSetter (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn) (u : URLRecord) (setter newVal : String) : Option URLRecord :=")
    w("  match setter with")
    w('  | "href" => setHref toASCII encodeQuery newVal')
    w('  | "protocol" => some (setProtocol toASCII encodeQuery u newVal)')
    w('  | "username" => some (setUsernameSetter u newVal)')
    w('  | "password" => some (setPasswordSetter u newVal)')
    w('  | "host" => some (setHost toASCII encodeQuery u newVal)')
    w('  | "hostname" => some (setHostname toASCII encodeQuery u newVal)')
    w('  | "port" => some (setPort toASCII encodeQuery u newVal)')
    w('  | "pathname" => some (setPathname toASCII encodeQuery u newVal)')
    w('  | "search" => some (setSearch toASCII encodeQuery u newVal)')
    w('  | "hash" => some (setHash toASCII encodeQuery u newVal)')
    w("  | _ => none")
    w("")
    w("end URL")
    return "\n".join(L) + "\n"


def lean_char_list_lit(s: str) -> str:
    return "[" + ", ".join(lean_char_lit(ch) for ch in s) + "]"


def compile_spec(spec_path: Path, out_path: Path) -> None:
    src = spec_path.read_text(encoding="utf-8")
    dom = parse_bikeshed_dom(src)
    secs = collect_sections(dom)
    errs = parse_validation_errors(secs)
    err_map = {e.spec_name.lower(): e.lean_name for e in errs}
    csets = parse_charsets(secs)
    pe_spec = parse_percent_encoded_bytes(secs)
    schemes = parse_special_schemes_table(secs)
    single_dots, double_dots = parse_dot_segments(secs)
    url_misc = parse_url_miscellaneous(secs)
    hw = parse_host_writing(secs)
    uw = parse_url_writing(secs)
    hp_spec = parse_host_parsing(secs, err_map)
    bup_pre = parse_bup_preamble(secs, err_map)
    verify_serializers_and_setters(secs)
    states, bup_defs = parse_bup(secs, err_map)

    lean_code = emit_generated_lean(
        errs=errs,
        csets=csets,
        pe_spec=pe_spec,
        schemes=schemes,
        single_dots=single_dots,
        double_dots=double_dots,
        url_misc=url_misc,
        hw=hw,
        uw=uw,
        hp_spec=hp_spec,
        bup_pre=bup_pre,
        states=states,
        bup_defs=bup_defs,
    )
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(lean_code, encoding="utf-8")


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description="Compile natural WHATWG URL Bikeshed prose to Lean 4.")
    ap.add_argument("spec", nargs="?", default=str(root / "url.bs"), help="Path to url.bs")
    ap.add_argument(
        "-o",
        "--output",
        default=str(root / "proofs" / "URL" / "Spec" / "Generated.lean"),
        help="Output Lean file path",
    )
    args = ap.parse_args()
    compile_spec(Path(args.spec), Path(args.output))
    print(f"Generated {args.output} from {args.spec}")


if __name__ == "__main__":
    main()
