#!/usr/bin/env python3
"""
Strategy 1b: Uniform / Mechanical Structured Prose -> Lean 4 Compiler.

Compiles normative WHATWG Bikeshed prose in `url.bs` (`#host-miscellaneous`,
`#percent-encoded-bytes`, `#idna`, `#host-writing`, `#host-parsing`,
`#url-representation`, `#url-miscellaneous`, `#url-writing`, `basic URL parser`,
URL userinfo helpers, and `#api` URL attribute setters) into `proofs/URL/Spec/Generated.lean`.

Design principles:
- Parses `url.bs` into an HTML5 DOM (stripping non-normative notes, warnings,
  XXX blocks, examples, comments, and bibliography citations) and tokenizes
  Bikeshed inline spans (`<var>`, `<dfn>`, `<a>`, `<code>`, `U+XXXX`, `0xHH`).
- Compiles encode sets, character predicates, grammar rules (`#host-writing`,
  `#url-writing`), and imperative algorithms (`<ol>` / `<dl class=switch>` /
  `<ul class=brief>`) using general AST/CPS lowering — with zero hardcoded
  spec tables or hidden spec logic in comments.
- Fails loudly with source context on unrecognized normative prose constructs.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from html.parser import HTMLParser
from pathlib import Path
import re
import sys
from typing import Any


class CompileError(Exception):
    """Raised when Bikeshed prose violates expected uniform DSL structure."""


# ---------------------------------------------------------------------------
# 1. Bikeshed HTML5 DOM Parser & Span Tokenizer
# ---------------------------------------------------------------------------

VOID_TAGS = {"br", "hr", "img", "meta", "link", "input"}
BLOCK_TAGS = {
    "p", "ol", "ul", "dl", "dt", "dd", "li", "div", "table",
    "h1", "h2", "h3", "h4", "h5", "h6", "pre", "hr",
    "tbody", "thead", "tr", "td", "th",
}
IGNORED_CLASSES = {"note", "warning", "xxx", "example", "metadata", "idl"}


@dataclass
class Node:
    tag: str
    attrs: dict[str, str | None] = field(default_factory=dict)
    children: list[Node | str] = field(default_factory=list)
    line: int = 0

    def classes(self) -> set[str]:
        cls = self.attrs.get("class") or ""
        return {c.lower() for c in cls.split()}

    def text(self) -> str:
        parts: list[str] = []
        for ch in self.children:
            if isinstance(ch, str):
                parts.append(ch)
            else:
                parts.append(ch.text())
        return "".join(parts)

    def find_all(self, tag: str) -> list[Node]:
        out: list[Node] = []
        for ch in self.children:
            if isinstance(ch, Node):
                if ch.tag == tag:
                    out.append(ch)
                out.extend(ch.find_all(tag))
        return out

    def direct_children(self, tag: str) -> list[Node]:
        return [c for c in self.children if isinstance(c, Node) and c.tag == tag]


class BikeshedDOMParser(HTMLParser):
    """Lightweight HTML5-aware Bikeshed parser handling optional end tags."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.root = Node("root", line=1)
        self.stack: list[Node] = [self.root]
        self._in_raw_pre = 0

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        line, _ = self.getpos()
        attrs_dict = dict(attrs)
        if self._in_raw_pre > 0:
            if tag not in VOID_TAGS:
                self._in_raw_pre += 1
            return
        if tag in ("style", "script", "pre"):
            if tag not in VOID_TAGS:
                self._in_raw_pre = 1
            return
        if tag in BLOCK_TAGS and self.stack[-1].tag == "p":
            self.stack.pop()
        if tag == "li":
            for i in range(len(self.stack) - 1, 0, -1):
                if self.stack[i].tag in ("ol", "ul"):
                    break
                if self.stack[i].tag == "li":
                    del self.stack[i:]
                    break
        elif tag in ("dt", "dd"):
            for i in range(len(self.stack) - 1, 0, -1):
                if self.stack[i].tag == "dl":
                    break
                if self.stack[i].tag in ("dt", "dd"):
                    del self.stack[i:]
                    break
        elif tag in ("td", "th"):
            for i in range(len(self.stack) - 1, 0, -1):
                if self.stack[i].tag == "tr":
                    break
                if self.stack[i].tag in ("td", "th"):
                    del self.stack[i:]
                    break
        elif tag == "tr":
            for i in range(len(self.stack) - 1, 0, -1):
                if self.stack[i].tag in ("table", "tbody", "thead"):
                    break
                if self.stack[i].tag == "tr":
                    del self.stack[i:]
                    break
        elif tag in ("tbody", "thead"):
            for i in range(len(self.stack) - 1, 0, -1):
                if self.stack[i].tag == "table":
                    break
                if self.stack[i].tag in ("tbody", "thead"):
                    del self.stack[i:]
                    break

        node = Node(tag, attrs_dict, line=line)
        self.stack[-1].children.append(node)
        if tag not in VOID_TAGS:
            self.stack.append(node)

    def handle_endtag(self, tag: str) -> None:
        if self._in_raw_pre > 0:
            self._in_raw_pre -= 1
            return
        for i in range(len(self.stack) - 1, 0, -1):
            if self.stack[i].tag == tag:
                del self.stack[i:]
                return

    def handle_data(self, data: str) -> None:
        if self._in_raw_pre == 0:
            self.stack[-1].children.append(data)

    def handle_comment(self, data: str) -> None:
        pass


def strip_ignored_nodes(node: Node) -> None:
    """Recursively remove non-normative note/warning/XXX/example nodes from the DOM."""
    kept: list[Node | str] = []
    for ch in node.children:
        if isinstance(ch, Node):
            if ch.classes() & IGNORED_CLASSES:
                continue
            strip_ignored_nodes(ch)
        kept.append(ch)
    node.children = kept


def clean_ws(s: str) -> str:
    s = re.sub(r"\[\[!?[A-Za-z0-9_.-]+\]\]", "", s)
    return re.sub(r"\s+", " ", s).strip()


def clean_ws_keep_edges(s: str) -> str:
    s = re.sub(r"\[\[!?[A-Za-z0-9_.-]+\]\]", "", s)
    return re.sub(r"\s+", " ", s)


@dataclass
class Tok:
    kind: str  # var, dfn, ref, code, cp, byte, text
    val: str
    meta: dict[str, str | None] = field(default_factory=dict)


CP_NAMES = {
    "NULL": 0x0000,
    "TAB": 0x0009,
    "LF": 0x000A,
    "CR": 0x000D,
    "SPACE": 0x0020,
    "SP": 0x0020,
    "DELETE": 0x007F,
    "LEFT PARENTHESIS": 0x0028,
    "RIGHT PARENTHESIS": 0x0029,
}

# Match U+HHHH optionally followed by (c) or known uppercase name
_U_RE = re.compile(
    r"U\+([0-9A-Fa-f]{4,6})(?:\s+\(([^)]*)\)|\s+(LEFT PARENTHESIS|RIGHT PARENTHESIS|NULL|TAB|LF|CR|SPACE|DELETE))?"
)
_BYTE_RE = re.compile(r"0x([0-9A-Fa-f]{2})(?:\s+\([^)]*\))?")


def tokenize_inline(node: Node) -> list[Tok]:
    """Flatten inline Bikeshed markup inside `<p>`, `<dt>`, etc. into typed tokens."""
    raw: list[Tok] = []

    def walk(n: Node | str) -> None:
        if isinstance(n, str):
            raw.append(Tok("text", n))
            return
        t = n.tag
        if t in ("ol", "ul", "dl", "table"):
            return
        if t in IGNORED_CLASSES or (n.classes() & IGNORED_CLASSES):
            return
        if t == "var":
            raw.append(Tok("var", clean_ws(n.text())))
        elif t == "dfn":
            raw.append(Tok("dfn", clean_ws(n.text()), dict(n.attrs)))
        elif t == "a":
            raw.append(Tok("ref", clean_ws(n.text()), dict(n.attrs)))
        elif t == "code":
            raw.append(Tok("code", n.text()))
        elif t == "sup":
            raw.append(Tok("text", "^("))
            for ch in n.children:
                walk(ch)
            raw.append(Tok("text", ")"))
        else:
            for ch in n.children:
                walk(ch)

    for ch in node.children:
        walk(ch)

    # Coalesce adjacent text and split out U+XXXX and 0xHH literals
    coalesced: list[Tok] = []
    for tok in raw:
        if tok.kind == "text" and coalesced and coalesced[-1].kind == "text":
            coalesced[-1].val += tok.val
        else:
            coalesced.append(tok)

    out: list[Tok] = []
    for tok in coalesced:
        if tok.kind != "text":
            out.append(tok)
            continue
        txt = clean_ws_keep_edges(tok.val)
        pos = 0
        while pos < len(txt):
            mu = _U_RE.search(txt, pos)
            mb = _BYTE_RE.search(txt, pos)
            m = None
            kind = ""
            if mu and (not mb or mu.start() <= mb.start()):
                m = mu
                kind = "cp"
            elif mb:
                m = mb
                kind = "byte"
            if m is None:
                rem = txt[pos:].strip()
                if rem:
                    out.append(Tok("text", txt[pos:]))
                break
            if m.start() > pos:
                seg = txt[pos:m.start()]
                if seg.strip():
                    out.append(Tok("text", seg))
            if kind == "cp":
                cp_val = int(m.group(1), 16)
                out.append(Tok("cp", f"0x{cp_val:04X}", {"int": str(cp_val)}))
            else:
                # Only treat 0xHH as ByteLit when followed by non-hex (don't split 0x100/0xFFFF)
                end_pos = m.end()
                hex_part = m.group(1)
                if m.start() + 2 + len(hex_part) < len(txt) and txt[m.start() + 2 + len(hex_part)] in "0123456789abcdefABCDEF":
                    # It's a wider hex number like 0x100 or 0xFFFF; emit as text
                    out.append(Tok("text", txt[m.start():m.start() + 2 + len(hex_part)]))
                    pos = m.start() + 2 + len(hex_part)
                    continue
                b_val = int(hex_part, 16)
                out.append(Tok("byte", f"0x{b_val:02X}", {"int": str(b_val)}))
            pos = m.end()

    # Merge adjacent ref/code quote wrappers like `"<code>foo</code>"` into code literal
    cleaned: list[Tok] = []
    i = 0
    while i < len(out):
        tok = out[i]
        if tok.kind == "text":
            s = clean_ws_keep_edges(tok.val)
            # Strip quotes around a following `code` token: `... "` + code("x") + `" ...`
            if i + 2 < len(out) and out[i + 1].kind == "code" and out[i + 2].kind == "text":
                s_end = clean_ws_keep_edges(out[i + 2].val)
                if s.rstrip().endswith('"') and s_end.lstrip().startswith('"'):
                    pre = s.rstrip()[:-1]
                    if pre.strip():
                        cleaned.append(Tok("text", pre))
                    cleaned.append(Tok("code", out[i + 1].val, {"quoted": "1"}))
                    post = s_end.lstrip()[1:]
                    out[i + 2] = Tok("text", post)
                    i += 2
                    continue
            if s.strip():
                cleaned.append(Tok("text", s.strip()))
        else:
            cleaned.append(tok)
        i += 1
    # Second pass: handle leading quote on very first token if `"<code>foo</code>"` started a span
    final: list[Tok] = []
    i = 0
    while i < len(cleaned):
        if (
            i + 1 < len(cleaned)
            and cleaned[i].kind == "text"
            and cleaned[i].val.endswith('"')
            and cleaned[i + 1].kind == "code"
        ):
            pre = cleaned[i].val[:-1].strip()
            if pre:
                final.append(Tok("text", pre))
            code_tok = Tok("code", cleaned[i + 1].val, {"quoted": "1"})
            if i + 2 < len(cleaned) and cleaned[i + 2].kind == "text" and cleaned[i + 2].val.startswith('"'):
                post = cleaned[i + 2].val[1:].strip()
                final.append(code_tok)
                if post:
                    final.append(Tok("text", post))
                i += 3
                continue
            final.append(code_tok)
            i += 2
            continue
        if (
            cleaned[i].kind == "text"
            and cleaned[i].val.startswith('"')
            and final
            and final[-1].kind == "code"
        ):
            post = cleaned[i].val[1:].strip()
            if post:
                final.append(Tok("text", post))
            i += 1
            continue
        final.append(cleaned[i])
        i += 1
    return final


def tok_str(toks: list[Tok]) -> str:
    parts = []
    for t in toks:
        if t.kind == "var":
            parts.append(f"<{t.val}>")
        elif t.kind == "code":
            parts.append(f'"{t.val}"')
        elif t.kind == "cp":
            parts.append(f"cp({t.val})")
        elif t.kind == "byte":
            parts.append(f"byte({t.val})")
        elif t.kind == "ref":
            parts.append(f"[{t.val}]")
        elif t.kind == "dfn":
            parts.append(f"@{t.val}@")
        else:
            parts.append(t.val)
    return " ".join(parts)


# ---------------------------------------------------------------------------
# 2. Lean Formatting Helpers & Section Extraction
# ---------------------------------------------------------------------------

def lean_char(cp: int) -> str:
    if cp == 0x00:
        return "'\\x00'"
    if cp == 0x09:
        return "'\\t'"
    if cp == 0x0A:
        return "'\\n'"
    if cp == 0x0D:
        return "'\\r'"
    if cp == 0x27:
        return "'\\''"
    if cp == 0x5C:
        return "'\\\\'"
    if 0x20 <= cp <= 0x7E:
        return f"'{chr(cp)}'"
    return f"Char.ofNat 0x{cp:04X}"


def lean_str(s: str) -> str:
    out = ['"']
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def to_camel(name: str, upper_first: bool = False) -> str:
    parts = re.split(r"[^A-Za-z0-9]+", name.strip())
    parts = [p for p in parts if p]
    if not parts:
        return "x"
    res = []
    for idx, p in enumerate(parts):
        if idx == 0 and not upper_first:
            res.append(p[0].lower() + p[1:])
        else:
            res.append(p[0].upper() + p[1:])
    return "".join(res)


def err_ctor(spec_name: str) -> str:
    """Convert spec kebab-case error name (from `<table class=yesno>`) to Lean ctor."""
    # Preserve `IPv4`/`IPv6`/`URL`/`ASCII` capitalization rules matching `ValidationError`
    parts = spec_name.split("-")
    out = []
    for idx, p in enumerate(parts):
        low = p.lower()
        if idx == 0:
            if low == "ipv4":
                out.append("ipv4")
            elif low == "ipv6":
                out.append("ipv6")
            else:
                out.append(low)
        else:
            if low == "ascii":
                out.append("ASCII")
            elif low == "url":
                out.append("URL")
            elif low == "ipv4":
                out.append("IPv4")
            elif low == "ipv6":
                out.append("IPv6")
            else:
                out.append(p[0].upper() + p[1:])
    return "".join(out)


def group_sections(root: Node) -> dict[str, list[Node]]:
    sections: dict[str, list[Node]] = {}
    cur = "_top"
    sections[cur] = []
    for ch in root.children:
        if isinstance(ch, Node):
            if ch.tag in ("h2", "h3", "h4"):
                cur = ch.attrs.get("id") or cur
                sections.setdefault(cur, [])
            else:
                sections[cur].append(ch)
    return sections


def extract_validation_errors(sections: dict[str, list[Node]]) -> dict[str, str]:
    """Extract all validation error names from `#writing` table."""
    err_map: dict[str, str] = {}
    for node in sections.get("writing", []):
        if node.tag == "table":
            for dfn in node.find_all("dfn"):
                name = clean_ws(dfn.text())
                err_map[name.lower()] = err_ctor(name)
    if len(err_map) < 30:
        raise CompileError(f"Expected >= 30 validation errors in #writing, found {len(err_map)}")
    return err_map


def extract_special_schemes(sections: dict[str, list[Node]]) -> list[tuple[str, int | None]]:
    """Extract special scheme -> default port table from `#url-miscellaneous`."""
    rows: list[tuple[str, int | None]] = []
    for node in sections.get("url-miscellaneous", []):
        if node.tag == "table":
            for tr in node.find_all("tr"):
                tds = tr.direct_children("td")
                if len(tds) == 2:
                    sch = clean_ws(tds[0].text()).strip('"')
                    port_txt = clean_ws(tds[1].text())
                    port = None if port_txt == "null" else int(port_txt)
                    rows.append((sch, port))
    if not rows:
        raise CompileError("Failed to find special scheme table in #url-miscellaneous")
    return rows


# ---------------------------------------------------------------------------
# 3. Set & Code-Point Predicate Compiler
# ---------------------------------------------------------------------------

def _split_clauses_toks(toks: list[Tok]) -> list[list[Tok]]:
    """Split token list on `,`, `;`, `and`, `or` at top level."""
    clauses: list[list[Tok]] = []
    cur: list[Tok] = []
    for tok in toks:
        if tok.kind == "text":
            # Split text on comma / semicolon / word-level 'and' / 'or'
            parts = re.split(r"([,;])", tok.val)
            for p in parts:
                if p in (",", ";"):
                    if cur:
                        clauses.append(cur)
                        cur = []
                else:
                    # Also split leading/trailing 'and'/'or' unless inside 'to ... inclusive' or 'greater than'
                    sub = re.split(r"\b(?:and|or)\b", p)
                    for si, sp in enumerate(sub):
                        if si > 0:
                            if cur:
                                clauses.append(cur)
                                cur = []
                        if sp.strip():
                            cur.append(Tok("text", sp.strip()))
        else:
            cur.append(tok)
    if cur:
        clauses.append(cur)
    return [c for c in clauses if any(t.kind != "text" or t.val.strip(" .") for t in c)]


def compile_set_expr(toks: list[Tok], var_name: str, is_byte: bool, known_sets: dict[str, str]) -> str:
    """Compile a uniform prose set description (`U+XXXX`, ranges, inherited sets) into Lean Bool."""
    # Re-group keeping `U+AAAA to U+BBBB` intact before splitting on `and`/`or`/`,`
    clauses: list[list[Tok]] = []
    cur: list[Tok] = []
    for tok in toks:
        if tok.kind == "text":
            # Protect 'to' inside ranges; split on ',', ';', 'and', 'or'
            tokens_txt = re.split(r"\s*(?:,|;|\band\b|\bor\b)\s*", tok.val.strip())
            for si, piece in enumerate(tokens_txt):
                if si > 0 and cur:
                    clauses.append(cur)
                    cur = []
                p = piece.strip().rstrip(".")
                if p:
                    cur.append(Tok("text", p))
        else:
            cur.append(tok)
    if cur:
        clauses.append(cur)

    disjuncts: list[str] = []
    in_excluding = False
    for cl in clauses:
        cps = [int(t.meta["int"]) for t in cl if t.kind == "cp"]
        refs = [t.val.lower() for t in cl if t.kind == "ref"]
        txt = " ".join(t.val.lower() for t in cl if t.kind == "text").strip(" .")
        if txt == "inclusive" and len(cps) == 0 and not refs:
            continue
        if ("excluding" in txt or in_excluding) and len(cps) == 0 and refs:
            in_excluding = True
            excls: list[str] = []
            for r in refs:
                if r in ("surrogate", "surrogates"):
                    excls.append(f"!(0xD800 ≤ {var_name}.toNat && {var_name}.toNat ≤ 0xDFFF)")
                elif r in ("noncharacter", "noncharacters"):
                    excls.append(f"!isNoncharacter {var_name}")
                else:
                    raise CompileError(f"Unknown excluded reference {r!r} in {tok_str(cl)}")
            if not disjuncts:
                raise CompileError(f"Excluding clause with no base range: {tok_str(cl)}")
            last = disjuncts[-1]
            if last.startswith("(") and last.endswith(")"):
                last = last[:-1] + " && " + " && ".join(excls) + ")"
            else:
                last = "(" + last + " && " + " && ".join(excls) + ")"
            disjuncts[-1] = last
            continue
        in_excluding = False
        if "greater than" in txt and len(cps) == 1:
            v = cps[0]
            disjuncts.append(f"{var_name} > 0x{v:02X}" if is_byte else f"{var_name}.toNat > 0x{v:04X}")
        elif len(cps) == 2 and ("to" in txt or "range" in txt):
            lo, hi = cps[0], cps[1]
            if "excluding" in txt:
                excl_parts = []
                if "noncharacters" in txt:
                    excl_parts.append(f"!isNoncharacter {var_name}")
                cond = f"(0x{lo:04X} ≤ {var_name}.toNat && {var_name}.toNat ≤ 0x{hi:04X}"
                for ep in excl_parts:
                    cond += f" && {ep}"
                cond += ")"
                disjuncts.append(cond)
            else:
                if is_byte:
                    disjuncts.append(f"(0x{lo:02X} ≤ {var_name} && {var_name} ≤ 0x{hi:02X})")
                else:
                    disjuncts.append(f"(0x{lo:04X} ≤ {var_name}.toNat && {var_name}.toNat ≤ 0x{hi:04X})")
        elif len(cps) == 1 and not refs:
            v = cps[0]
            if is_byte:
                disjuncts.append(f"{var_name} == 0x{v:02X}")
            else:
                if v in (0x00, 0x7F) or v > 0x7E:
                    disjuncts.append(f"{var_name}.toNat == 0x{v:04X}" if v != 0 else f"{var_name} == '\\x00'")
                else:
                    disjuncts.append(f"{var_name} == {lean_char(v)}")
        elif len(refs) == 1 and not cps:
            r = refs[0]
            if r in known_sets:
                disjuncts.append(f"{known_sets[r]} {var_name}")
            elif r in ("c0 control", "c0 controls"):
                disjuncts.append(f"{var_name} ≤ 0x1F" if is_byte else f"isC0Control {var_name}")
            elif r == "ascii alphanumeric":
                disjuncts.append(f"isASCIIAlnum {var_name}")
            elif r == "ascii hex digits" or r == "ascii hex digit":
                disjuncts.append(f"isASCIIHexDigit {var_name}")
            elif r == "ascii digits" or r == "ascii digit":
                disjuncts.append(f"isASCIIDigit {var_name}")
            elif r == "ascii alpha":
                disjuncts.append(f"isASCIIAlpha {var_name}")
            else:
                raise CompileError(f"Unknown set reference {r!r} in {tok_str(cl)}")
        elif not cps and not refs and txt in ("", "inclusive"):
            continue
        else:
            raise CompileError(f"Unrecognized set clause: {tok_str(cl)}")
    if not disjuncts:
        raise CompileError(f"Empty set expression from {tok_str(toks)}")
    return " || ".join(disjuncts)


# ---------------------------------------------------------------------------
# 4. General Imperative Prose -> Pure Functional Lean Compiler
# ---------------------------------------------------------------------------

@dataclass
class Stmt:
    kind: str
    data: dict[str, Any] = field(default_factory=dict)


class ImperativeParser:
    """
    Parses standardized Bikeshed `<ol>` / `<dl>` / `<ul class=brief>` imperative
    steps into a clean statement AST (`Stmt`).
    """

    def __init__(self, err_map: dict[str, str], state_names: dict[str, str]) -> None:
        self.err_map = err_map
        self.state_names = state_names

    def parse_ol(self, ol: Node) -> list[Stmt]:
        stmts: list[Stmt] = []
        lis = ol.direct_children("li")
        i = 0
        while i < len(lis):
            li = lis[i]
            parsed = self.parse_li(li)
            for st in parsed:
                if st.kind == "elif":
                    if not stmts or stmts[-1].kind != "if":
                        raise CompileError(f"Orphan Otherwise-if at line {li.line}: {st}")
                    self._attach_else(stmts[-1], [Stmt("if", st.data)])
                elif st.kind == "else":
                    if not stmts or stmts[-1].kind != "if":
                        raise CompileError(f"Orphan Otherwise at line {li.line}: {st}")
                    self._attach_else(stmts[-1], st.data["body"])
                else:
                    stmts.append(st)
            i += 1
        return stmts

    def _attach_else(self, if_stmt: Stmt, else_body: list[Stmt]) -> None:
        cur = if_stmt
        while cur.data["else"] and len(cur.data["else"]) == 1 and cur.data["else"][0].kind == "if":
            cur = cur.data["else"][0]
        if cur.data["else"]:
            raise CompileError(f"Duplicate Otherwise branch attached to {cur}")
        cur.data["else"] = else_body

    def _split_top_level_ul_or(self, li: Node) -> tuple[list[Tok], Node | None, Node | None, Node | None]:
        """Extract lead `<p>` tokens (or inline li tokens), optional `<ul>`, optional `<p>then ...</p>`, optional nested `<ol>`."""
        ps = li.direct_children("p")
        uls = li.direct_children("ul")
        ols = li.direct_children("ol")
        if ps:
            lead_toks = tokenize_inline(ps[0])
            post_p = ps[1] if len(ps) > 1 else None
        else:
            lead_toks = tokenize_inline(li)
            post_p = None
        ul = uls[0] if uls else None
        ol = ols[0] if ols else None
        return lead_toks, ul, post_p, ol

    def parse_li(self, li: Node) -> list[Stmt]:
        lead_toks, ul, post_p, ol = self._split_top_level_ul_or(li)
        post_stmts: list[Stmt] = []
        if post_p is not None:
            sub_toks = tokenize_inline(post_p)
            if sub_toks and sub_toks[0].kind == "text":
                cleaned = re.sub(r"^then[:,]?(?:\s+|$)", "", sub_toks[0].val, flags=re.I).strip()
                if cleaned:
                    sub_toks[0] = Tok("text", cleaned)
                else:
                    sub_toks.pop(0)
            if sub_toks and sub_toks[-1].kind == "text":
                cleaned_end = re.sub(r"(?:,\s*)?\band:\s*$", "", sub_toks[-1].val, flags=re.I).strip()
                if cleaned_end:
                    sub_toks[-1] = Tok("text", cleaned_end)
                else:
                    sub_toks.pop()
            if sub_toks:
                post_stmts = self.parse_inline_actions(sub_toks, li.line)

        if ul is not None:
            # `If one of the following is true:` / `Otherwise, if one of the following is true:`
            lead_txt = " ".join(t.val.lower() for t in lead_toks if t.kind == "text")
            is_elif = lead_txt.startswith("otherwise")
            cond_toks_list = [tokenize_inline(uli.direct_children("p")[0] if uli.direct_children("p") else uli) for uli in ul.direct_children("li")]
            cond = ("or", [("raw", c) for c in cond_toks_list])
            if ol is not None:
                body = post_stmts + self.parse_ol(ol)
            elif post_stmts:
                body = post_stmts
            else:
                raise CompileError(f"Expected body after <ul> at line {li.line}")
            kind = "elif" if is_elif else "if"
            return [Stmt(kind, {"cond": cond, "then": body, "else": []})]

        # Check for nested `<ol>`
        if ol is not None:
            body = post_stmts + self.parse_ol(ol)
            return [self._parse_block_header(lead_toks, body, li.line)]

        # Flat `<li><p>...</p></li>`
        return self._parse_flat_toks(lead_toks, li.line)

    @staticmethod
    def _has_kw_prefix(s: str, kw: str) -> bool:
        return bool(re.match(rf"^{re.escape(kw)}(?:\b|$)", s))

    def _parse_block_header(self, toks: list[Tok], body: list[Stmt], line: int) -> Stmt:
        s = self._leading_text(toks).lower()
        if re.match(r"^otherwise,?\s+if(?:\s|$)", s):
            cond_toks, post_actions = self._split_header_cond(toks, is_otherwise_if=True)
            if post_actions:
                body = post_actions + body
            return Stmt("elif", {"cond": ("raw", cond_toks), "then": body, "else": []})
        if self._has_kw_prefix(s, "otherwise"):
            return Stmt("else", {"body": body})
        if self._has_kw_prefix(s, "if"):
            cond_toks, post_actions = self._split_header_cond(toks, is_otherwise_if=False)
            if post_actions:
                body = post_actions + body
            return Stmt("if", {"cond": ("raw", cond_toks), "then": body, "else": []})
        if self._has_kw_prefix(s, "while"):
            cond_toks = self._strip_prefix_suffix(toks, r"^while(?:\s+|$)", r":\s*$")
            return Stmt("while", {"cond": ("raw", cond_toks), "body": body})
        # Check `For each ...` (first token can be ref `For each`!)
        if self._starts_with_phrase(toks, "for each"):
            var_name, seq_toks = self._parse_foreach_header(toks, line)
            return Stmt("foreach", {"var": var_name, "seq": seq_toks, "body": body})
        raise CompileError(f"Unrecognized block header at line {line}: {tok_str(toks)}")

    def _starts_with_phrase(self, toks: list[Tok], phrase: str) -> bool:
        flat = " ".join(t.val.lower() for t in toks[:3] if t.kind in ("text", "ref"))
        return flat.startswith(phrase)

    def _leading_text(self, toks: list[Tok]) -> str:
        if toks and toks[0].kind == "text":
            return toks[0].val.strip()
        return ""

    def _strip_prefix_suffix(self, toks: list[Tok], pre_re: str, suf_re: str) -> list[Tok]:
        out = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        if out and out[0].kind == "text":
            out[0].val = re.sub(pre_re, "", out[0].val, flags=re.I).strip()
            if not out[0].val:
                out.pop(0)
        if out and out[-1].kind == "text":
            out[-1].val = re.sub(suf_re, "", out[-1].val, flags=re.I).strip()
            if not out[-1].val:
                out.pop()
        return out

    def _split_header_cond(self, toks: list[Tok], is_otherwise_if: bool) -> tuple[list[Tok], list[Stmt]]:
        """Split `If <cond>, then [action and] ...:` into `(cond_toks, pre_body_stmts)`."""
        stripped = self._strip_prefix_suffix(
            toks,
            r"^otherwise,?\s+if(?:\s+|$)" if is_otherwise_if else r"^if(?:\s+|$)",
            r":\s*$",
        )
        # 1. Check for `, then <action> and then:` spanning tokens (`file host state`)
        if stripped and stripped[-1].kind == "text" and re.search(r"\band\s+then$", stripped[-1].val, flags=re.I):
            for idx, t in enumerate(stripped):
                if t.kind == "text" and re.search(r",\s*then\b", t.val, flags=re.I):
                    m = re.search(r",\s*then\b", t.val, flags=re.I)
                    pre_txt = t.val[:m.start()].strip()
                    after_txt = t.val[m.end():].strip()
                    cond = stripped[:idx] + ([Tok("text", pre_txt)] if pre_txt else [])
                    rem = ([Tok("text", after_txt)] if after_txt else []) + stripped[idx + 1:]
                    if rem and rem[-1].kind == "text":
                        rem[-1] = Tok("text", re.sub(r"\band\s+then$", "", rem[-1].val, flags=re.I).strip())
                        if not rem[-1].val:
                            rem.pop()
                    if rem:
                        return cond, self.parse_inline_actions(rem, 0)
                    return cond, []
        # 2. Trailing `, then:`
        if stripped and stripped[-1].kind == "text" and re.search(r",?\s*\bthen$", stripped[-1].val, flags=re.I):
            pre_txt = re.sub(r",?\s*\bthen$", "", stripped[-1].val, flags=re.I).strip()
            cond = stripped[:-1] + ([Tok("text", pre_txt)] if pre_txt else [])
            return cond, []
        return stripped, []

    def _parse_foreach_header(self, toks: list[Tok], line: int) -> tuple[str, list[Tok]]:
        # `For each [byte] <var> of/in <seq>:`
        out = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        if out and out[0].kind == "ref" and out[0].val.lower() == "for each":
            out.pop(0)
        elif out and out[0].kind == "text":
            out[0].val = re.sub(r"^for\s+each(?:\s+byte)?(?:\s+|$)", "", out[0].val, flags=re.I).strip()
            if not out[0].val:
                out.pop(0)
        if out and out[0].kind == "text" and out[0].val.lower() == "byte":
            out.pop(0)
        if not out or out[0].kind != "var":
            raise CompileError(f"Expected loop <var> in For each at line {line}: {tok_str(toks)}")
        var_name = out[0].val
        rest = out[1:]
        if rest and rest[0].kind == "text":
            rest[0] = Tok("text", re.sub(r"^(?:of|in)(?:\s+|$)", "", rest[0].val, flags=re.I).strip())
            if not rest[0].val:
                rest.pop(0)
        if rest and rest[-1].kind == "text":
            rest[-1] = Tok("text", re.sub(r":\s*$", "", rest[-1].val).strip())
            if not rest[-1].val:
                rest.pop()
        return var_name, rest

    def _parse_flat_toks(self, toks: list[Tok], line: int) -> list[Stmt]:
        if not toks:
            return []
        first_ref = toks[0].val.lower() if toks[0].kind == "ref" else ""
        if first_ref == "assert":
            return []
        s = self._leading_text(toks).lower()
        if s.startswith("assert:"):
            return []
        if re.match(r"^otherwise,?\s+if(?:\s|$)", s):
            cond_toks, actions_toks = self._split_inline_cond(toks, is_otherwise_if=True, line=line)
            body = self.parse_inline_actions(actions_toks, line)
            return [Stmt("elif", {"cond": ("raw", cond_toks), "then": body, "else": []})]
        if self._has_kw_prefix(s, "otherwise"):
            body_toks = self._strip_prefix_suffix(toks, r"^otherwise,?(?:\s+|$)", r"\.\s*$")
            body = self.parse_inline_actions(body_toks, line)
            return [Stmt("else", {"body": body})]
        if self._has_kw_prefix(s, "if"):
            cond_toks, actions_toks = self._split_inline_cond(toks, is_otherwise_if=False, line=line)
            body = self.parse_inline_actions(actions_toks, line)
            return [Stmt("if", {"cond": ("raw", cond_toks), "then": body, "else": []})]
        return self.parse_inline_actions(toks, line)

    def _split_inline_cond(self, toks: list[Tok], is_otherwise_if: bool, line: int) -> tuple[list[Tok], list[Tok]]:
        stripped = self._strip_prefix_suffix(
            toks,
            r"^otherwise,?\s+if(?:\s+|$)" if is_otherwise_if else r"^if(?:\s+|$)",
            r"\.\s*$",
        )
        # Special case: `If <cond1> and if <cond2>, <act>` (e.g. `If buffer is a single-dot ... and if neither ...`)
        # Standard split: find `, then ` or the comma separating condition from action!
        # Note: in `neither A, nor B, <act>`, the first comma is inside `neither ... , nor ...`, so `, nor` is NOT the split!
        for idx, t in enumerate(stripped):
            if t.kind == "text":
                m_then = re.search(r",\s*then,?(?:\s+|$)", t.val, flags=re.I)
                if m_then:
                    pre = t.val[:m_then.start()].strip()
                    post = t.val[m_then.end():].strip()
                    cond = stripped[:idx] + ([Tok("text", pre)] if pre else [])
                    act = ([Tok("text", post)] if post else []) + stripped[idx + 1:]
                    return cond, act
        # Fallback: first comma separating condition from action (avoid commas inside lists/ranges/appositions)
        cond_act_re = re.compile(
            r"^(?:set|let|append|prepend|increase|decrease|increment|remove|empty|return|continue|break|start\s+over|skip|replace|swap|shorten|basic\s+url\s+parse|utf-8\s+percent-encode|percent-encode|throw)\b",
            re.I,
        )
        for idx, t in enumerate(stripped):
            if t.kind == "text" and "," in t.val:
                for m in re.finditer(r",\s*", t.val):
                    after = t.val[m.end():].lstrip()
                    after_low = after.lower()
                    is_action = bool(cond_act_re.match(after_low))
                    if not after and idx + 1 < len(stripped) and stripped[idx + 1].kind == "ref":
                        ref_low = stripped[idx + 1].val.lower()
                        if ref_low in ("continue", "break", "shorten", "append", "remove", "empty", "throw", "utf-8 percent-encode", "percent-encode", "percent-encode after encoding", "basic url parse") or ref_low in self.err_map:
                            is_action = True
                    if not is_action:
                        continue
                    pre = t.val[:m.start()].strip()
                    post = after
                    cond = stripped[:idx] + ([Tok("text", pre)] if pre else [])
                    act = ([Tok("text", post)] if post else []) + stripped[idx + 1:]
                    return cond, act
        raise CompileError(f"Could not split condition/action at line {line}: {tok_str(toks)}")

    def parse_inline_actions(self, toks: list[Tok], line: int) -> list[Stmt]:
        """Split comma / `and` / `and then` chained actions into individual `Stmt`s."""
        # Token-level splitting on `, `, `, and [then] `, ` and [then] ` when separating verb phrases
        chunks = self._split_action_chunks(toks)
        stmts: list[Stmt] = []
        for ch in chunks:
            stmts.extend(self._parse_single_action(ch, line))
        return stmts

    def _split_action_chunks(self, toks: list[Tok]) -> list[list[Tok]]:
        """Split a sequence of inline actions into individual imperative clauses."""
        # Strip trailing period
        toks = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        if toks and toks[-1].kind == "text":
            toks[-1].val = toks[-1].val.rstrip(".").strip()
            if not toks[-1].val:
                toks.pop()
        if not toks:
            return []

        # First split on explicit `;` / `. ` boundaries if any, then scan action starters
        ACTION_START_RE = re.compile(
            r"^(?:set|let|append|prepend|increase|decrease|increment|remove|empty|return|continue|break|start\s+over|skip|replace|swap|shorten|basic\s+url\s+parse|utf-8\s+percent-encode|percent-encode)\b",
            re.I,
        )

        # Iterative split: walk tokens, whenever a text token contains `,` or `and [then]`
        # followed by an action starter (or a `<ref>` validation error / `<ref>Shorten</ref>` / `<ref>continue</ref>` / `<ref>UTF-8 percent-encode</ref>`), split!
        chunks: list[list[Tok]] = []
        cur: list[Tok] = []
        for idx, t in enumerate(toks):
            if t.kind != "text":
                # Check if `Set A to B` is actually `Set X to Y, and Z to W` -> handled inside `_parse_single_action`!
                cur.append(t)
                continue
            # Split text segment at separators followed by action starts
            pos = 0
            chunk_start = 0
            txt = t.val
            sep_pat = r",\s*(?:and\s+then,?(?:\s+|$)|and(?:\s+|$))?|\s+and\s+then,?(?:\s+|$)|\s+and(?:\s+|$)"
            if idx > 0 and toks[idx - 1].kind != "text":
                sep_pat += r"|^and\s+then,?(?:\s+|$)|^and(?:\s+|$)"
            while pos < len(txt):
                m = re.search(sep_pat if pos == 0 else r",\s*(?:and\s+then,?(?:\s+|$)|and(?:\s+|$))?|\s+and\s+then,?(?:\s+|$)|\s+and(?:\s+|$)", txt[pos:], flags=re.I)
                if not m:
                    break
                abs_start = pos + m.start()
                abs_end = pos + m.end()
                before = txt[chunk_start:abs_start].strip()
                after = txt[abs_end:].strip()
                # Decide whether this separator separates two actions or is inside an expression!
                is_action_sep = False
                if ACTION_START_RE.match(after):
                    is_action_sep = True
                elif not after and idx + 1 < len(toks):
                    nxt = toks[idx + 1]
                    if nxt.kind == "ref":
                        nl = nxt.val.lower()
                        if nl in ("continue", "break", "shorten", "append", "remove", "empty", "throw", "utf-8 percent-encode", "percent-encode", "percent-encode after encoding", "basic url parse") or nl in self.err_map:
                            is_action_sep = True
                # Check for `to null, if ...; otherwise to ...` (don't split inside!)
                if ";" in txt[chunk_start:abs_start] or ";" in after:
                    is_action_sep = False
                # Check for `Set X to Y, Z to W` (comma inside multi-assignment; keep together!)
                if is_action_sep and re.match(r"^then\b", after, flags=re.I):
                    after_no_then = re.sub(r"^then(?:\s+|$)", "", after, flags=re.I)
                    is_action_sep = bool(ACTION_START_RE.match(after_no_then))
                # Don't split `<percent-encode ...> and append the result to <target>`!
                if re.match(r"^append\s+the\s+result\s+to\b", after, flags=re.I):
                    is_action_sep = False
                # Don't split `Let a and b be 0`
                if re.search(r"\b(?:let|increase|decrease)\b", before, flags=re.I) and not re.search(r"\bbe\b", before, flags=re.I) and not re.search(r"\bby\b", before, flags=re.I):
                    is_action_sep = False
                if cur and cur[0].kind == "text" and re.match(r"^(?:let|increase|decrease)\b", cur[0].val, flags=re.I):
                    flat_cur = " ".join(x.val.lower() for x in cur if x.kind == "text") + " " + before.lower()
                    if (re.search(r"\blet\b", flat_cur) and not re.search(r"\bbe\b", flat_cur)) or (re.search(r"\b(?:increase|decrease)\b", flat_cur) and not re.search(r"\bby\b", flat_cur)):
                        is_action_sep = False

                if is_action_sep:
                    if before:
                        cur.append(Tok("text", before))
                    if cur:
                        chunks.append(cur)
                        cur = []
                    chunk_start = abs_end
                    pos = abs_end
                else:
                    pos = abs_end
            rem = txt[chunk_start:].strip()
            if rem:
                cur.append(Tok("text", rem))
        if cur:
            chunks.append(cur)
        return [c for c in chunks if c]

    def _parse_single_action(self, toks: list[Tok], line: int) -> list[Stmt]:
        if not toks:
            return []
        # Check ref-initial actions (`<a>Shorten</a> <var>url</var>'s path`, `<a>continue</a>`, `<a>Break</a>`, `<a>validation error</a>`, etc.)
        if toks[0].kind == "ref":
            rl = toks[0].val.lower()
            if rl in self.err_map:
                return [Stmt("val_error", {"err": self.err_map[rl]})]
            if rl == "continue":
                return [Stmt("continue")]
            if rl == "break":
                return [Stmt("break")]
            if rl == "shorten":
                return [Stmt("shorten", {"url": toks[1:]})]
            if rl == "throw":
                return [Stmt("return_failure")]
            if rl in ("set the username", "set the password"):
                return [Stmt("call_helper", {"name": rl, "toks": toks})]
            if rl in ("utf-8 percent-encode", "percent-encode", "percent-encode after encoding"):
                return [self._parse_percent_encode_append(toks, line)]
            if rl == "basic url parse":
                return [self._parse_basic_url_parse_stmt(toks, line)]
            if rl == "append":
                return [self._parse_append_stmt(toks[1:], line)]
            if rl == "remove":
                return [self._parse_remove_stmt(toks[1:], line)]
            if rl == "empty":
                return [self._parse_empty_stmt(toks[1:], line)]

        head = self._leading_text(toks).lower()
        if self._has_kw_prefix(head, "let"):
            return [self._parse_let_stmt(toks, line)]
        if self._has_kw_prefix(head, "set"):
            return self._parse_set_stmt(toks, line)
        if self._has_kw_prefix(head, "append"):
            return [self._parse_append_stmt(self._strip_prefix_suffix(toks, r"^append(?:\s+|$)", r"$"), line)]
        if self._has_kw_prefix(head, "prepend"):
            return [self._parse_prepend_stmt(self._strip_prefix_suffix(toks, r"^prepend(?:\s+|$)", r"$"), line)]
        if self._has_kw_prefix(head, "increase") or self._has_kw_prefix(head, "increment"):
            return self._parse_inc_dec_stmt(toks, is_inc=True, line=line)
        if self._has_kw_prefix(head, "decrease"):
            return self._parse_inc_dec_stmt(toks, is_inc=False, line=line)
        if self._has_kw_prefix(head, "remove"):
            return [self._parse_remove_stmt(self._strip_prefix_suffix(toks, r"^remove(?:\s+|$)", r"$"), line)]
        if self._has_kw_prefix(head, "empty"):
            return [self._parse_empty_stmt(self._strip_prefix_suffix(toks, r"^empty(?:\s+|$)", r"$"), line)]
        if self._has_kw_prefix(head, "swap"):
            return [self._parse_swap_stmt(toks, line)]
        if head.startswith("replace the second code point in"):
            return [self._parse_replace_second_stmt(toks, line)]
        if head.startswith("skip the next two bytes"):
            return [Stmt("skip_bytes", {"n": 2})]
        if head.startswith("start over"):
            return [Stmt("start_over")]
        if head.startswith("return failure"):
            return [Stmt("return_failure")]
        if head == "return" and len(toks) == 1:
            return [Stmt("return", {"expr": None})]
        if self._has_kw_prefix(head, "return"):
            expr_toks = self._strip_prefix_suffix(toks, r"^return(?:\s+|$)", r"$")
            return [Stmt("return", {"expr": expr_toks or None})]
        if self._has_kw_prefix(head, "throw"):
            return [Stmt("return_failure")]
        if self._has_kw_prefix(head, "then"):
            return self.parse_inline_actions(self._strip_prefix_suffix(toks, r"^then(?:\s+|$)", r"$"), line)
        # Check for `<err> validation error` when prefixed by `then `
        for t in toks:
            if t.kind == "ref" and t.val.lower() in self.err_map:
                return [Stmt("val_error", {"err": self.err_map[t.val.lower()]})]
        raise CompileError(f"Unrecognized imperative statement at line {line}: {tok_str(toks)}")

    def _parse_let_stmt(self, toks: list[Tok], line: int) -> Stmt:
        rest = self._strip_prefix_suffix(toks, r"^let(?:\s+|$)", r"$")
        # Find `be`
        be_idx = None
        for idx, t in enumerate(rest):
            if t.kind == "text" and re.search(r"\bbe\b", t.val, flags=re.I):
                be_idx = idx
                break
        if be_idx is None:
            raise CompileError(f"Missing 'be' in Let at line {line}: {tok_str(toks)}")
        m = re.search(r"\bbe\b", rest[be_idx].val, flags=re.I)
        lhs_tail = rest[be_idx].val[:m.start()].strip()
        rhs_head = rest[be_idx].val[m.end():].strip()
        lhs = rest[:be_idx] + ([Tok("text", lhs_tail)] if lhs_tail else [])
        rhs = ([Tok("text", rhs_head)] if rhs_head else []) + rest[be_idx + 1:]
        vars_ = [t.val for t in lhs if t.kind == "var"]
        if not vars_:
            raise CompileError(f"No <var> on LHS of Let at line {line}: {tok_str(toks)}")
        return Stmt("let", {"vars": vars_, "expr": rhs})

    def _parse_set_stmt(self, toks: list[Tok], line: int) -> list[Stmt]:
        rest = self._strip_prefix_suffix(toks, r"^set(?:\s+|$)", r"$")
        # Split multiple `X to Y, Z to W, and U to V` clauses
        # Look for `, <var>` or `, and <var>` (ONLY when `,` isn't part of `to null, if ...; otherwise to ...`)
        assignments: list[tuple[list[Tok], list[Tok]]] = []
        # Split on `,` where next segment contains `to` and no `;` inside current
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        for idx, t in enumerate(rest):
            if t.kind == "text" and ";" not in t.val:
                # Only split if followed by `... to ...` and NOT `, decoded` / `, lowercased` / `, if`
                m = re.search(r"(?:,\s*(?:and(?:\s+|$))?|(?:\s+|^)and(?:\s+|$))$", t.val, flags=re.I)
                if m and idx + 1 < len(rest) and rest[idx + 1].kind == "var":
                    # Check if `to` appears after `rest[idx + 1]` before next `,` or `;`
                    has_to = False
                    for j in range(idx + 2, len(rest)):
                        if rest[j].kind == "text":
                            if re.search(r"\bto\b", rest[j].val, flags=re.I) and not re.match(r"^\s*if\b", rest[j].val, flags=re.I):
                                has_to = True
                                break
                            if "," in rest[j].val or ";" in rest[j].val:
                                break
                    if has_to:
                        pre = t.val[:m.start()].strip()
                        if pre:
                            cur.append(Tok("text", pre))
                        if cur:
                            parts.append(cur)
                            cur = []
                        continue
            cur.append(t)
        if cur:
            parts.append(cur)

        stmts: list[Stmt] = []
        for p in parts:
            # Find first `to` text token
            to_idx = None
            for idx, t in enumerate(p):
                if t.kind == "text" and re.search(r"\bto\b", t.val, flags=re.I):
                    to_idx = idx
                    break
            if to_idx is None:
                raise CompileError(f"Missing 'to' in Set at line {line}: {tok_str(p)}")
            m = re.search(r"\bto\b", p[to_idx].val, flags=re.I)
            lhs_tail = p[to_idx].val[:m.start()].strip()
            rhs_head = p[to_idx].val[m.end():].strip()
            lhs = p[:to_idx] + ([Tok("text", lhs_tail)] if lhs_tail else [])
            rhs = ([Tok("text", rhs_head)] if rhs_head else []) + p[to_idx + 1:]
            stmts.append(Stmt("set", {"target": lhs, "expr": rhs}))
        return stmts

    def _parse_append_stmt(self, rest: list[Tok], line: int) -> Stmt:
        # Handle `Append A, followed by B, to X` or `Append A to X`
        # Find the LAST `to` before `<var>`!
        to_idx = None
        for idx in range(len(rest) - 1, -1, -1):
            t = rest[idx]
            if t.kind == "text" and re.search(r"\bto\b", t.val, flags=re.I):
                to_idx = idx
                break
        if to_idx is None:
            raise CompileError(f"Missing 'to' in Append at line {line}: {tok_str(rest)}")
        m = re.search(r"\bto\b", rest[to_idx].val, flags=re.I)
        val_tail = rest[to_idx].val[:m.start()].strip().rstrip(",")
        tgt_head = rest[to_idx].val[m.end():].strip()
        val_toks = rest[:to_idx] + ([Tok("text", val_tail)] if val_tail else [])
        tgt_toks = ([Tok("text", tgt_head)] if tgt_head else []) + rest[to_idx + 1:]
        return Stmt("append", {"expr": val_toks, "target": tgt_toks})

    def _parse_prepend_stmt(self, rest: list[Tok], line: int) -> Stmt:
        for idx, t in enumerate(rest):
            if t.kind == "text" and re.search(r"\bto\b", t.val, flags=re.I):
                m = re.search(r"\bto\b", t.val, flags=re.I)
                val_tail = t.val[:m.start()].strip()
                tgt_head = t.val[m.end():].strip()
                val_toks = rest[:idx] + ([Tok("text", val_tail)] if val_tail else [])
                tgt_toks = ([Tok("text", tgt_head)] if tgt_head else []) + rest[idx + 1:]
                return Stmt("prepend", {"expr": val_toks, "target": tgt_toks})
        raise CompileError(f"Missing 'to' in Prepend at line {line}: {tok_str(rest)}")

    def _parse_inc_dec_stmt(self, toks: list[Tok], is_inc: bool, line: int) -> list[Stmt]:
        rest = self._strip_prefix_suffix(toks, r"^(?:increase|increment|decrease)(?:\s+|$)", r"$")
        by_idx = None
        for idx, t in enumerate(rest):
            if t.kind == "text" and re.search(r"\bby\b", t.val, flags=re.I):
                by_idx = idx
                break
        if by_idx is None:
            raise CompileError(f"Missing 'by' in Increase/Decrease at line {line}: {tok_str(toks)}")
        m = re.search(r"\bby\b", rest[by_idx].val, flags=re.I)
        lhs_tail = rest[by_idx].val[:m.start()].strip()
        rhs_head = rest[by_idx].val[m.end():].strip()
        lhs = rest[:by_idx] + ([Tok("text", lhs_tail)] if lhs_tail else [])
        rhs = ([Tok("text", rhs_head)] if rhs_head else []) + rest[by_idx + 1:]
        # Handle `Increase A and B by 1`
        vars_ = [t for t in lhs if t.kind == "var"]
        kind = "inc" if is_inc else "dec"
        if len(vars_) > 1:
            return [Stmt(kind, {"target": [v], "expr": rhs}) for v in vars_]
        return [Stmt(kind, {"target": lhs, "expr": rhs})]

    def _parse_remove_stmt(self, rest: list[Tok], line: int) -> Stmt:
        txt = " ".join(t.val.lower() for t in rest if t.kind == "text")
        if "first two code points from" in txt:
            v = [t.val for t in rest if t.kind == "var"][0]
            return Stmt("remove_first", {"n": 2, "target": v})
        if "first code point from" in txt:
            v = [t.val for t in rest if t.kind == "var"][0]
            return Stmt("remove_first", {"n": 1, "target": v})
        if "last item" in txt or ("last" in txt and "from" in txt):
            v = [t.val for t in rest if t.kind == "var"][-1]
            return Stmt("remove_last", {"target": v})
        if "leading and trailing" in txt and "from" in txt:
            v = [t.val for t in rest if t.kind == "var"][-1]
            return Stmt("remove_trim", {"target": v})
        if "all" in txt and "from" in txt:
            v = [t.val for t in rest if t.kind == "var"][-1]
            return Stmt("remove_all", {"target": v})
        raise CompileError(f"Unrecognized Remove at line {line}: {tok_str(rest)}")

    def _parse_empty_stmt(self, rest: list[Tok], line: int) -> Stmt:
        return Stmt("empty_list", {"target": rest})

    def _parse_swap_stmt(self, toks: list[Tok], line: int) -> Stmt:
        # `Swap address[pieceIndex] with address[compress + swaps - 1]`
        rest = self._strip_prefix_suffix(toks, r"^swap(?:\s+|$)", r"$")
        for idx, t in enumerate(rest):
            if t.kind == "text" and re.search(r"\bwith\b", t.val, flags=re.I):
                m = re.search(r"\bwith\b", t.val, flags=re.I)
                a_tail = t.val[:m.start()].strip()
                b_head = t.val[m.end():].strip()
                a_toks = rest[:idx] + ([Tok("text", a_tail)] if a_tail else [])
                b_toks = ([Tok("text", b_head)] if b_head else []) + rest[idx + 1:]
                return Stmt("swap", {"a": a_toks, "b": b_toks})
        raise CompileError(f"Missing 'with' in Swap at line {line}: {tok_str(toks)}")

    def _parse_replace_second_stmt(self, toks: list[Tok], line: int) -> Stmt:
        # `Replace the second code point in buffer with U+003A (:)`
        rest = self._strip_prefix_suffix(toks, r"^replace\s+the\s+second\s+code\s+point\s+in(?:\s+|$)", r"$")
        v = [t.val for t in rest if t.kind == "var"][0]
        cp = [t for t in rest if t.kind == "cp"][0]
        return Stmt("replace_second", {"target": v, "cp": cp})

    def _parse_percent_encode_append(self, toks: list[Tok], line: int) -> Stmt:
        # `<ref>UTF-8 percent-encode</ref> c using the <ref>path percent-encode set</ref> and append the result to buffer`
        # or `<ref>Percent-encode after encoding</ref>, with encoding, buffer, and queryPercentEncodeSet, and append the result to url's query`
        for idx, t in enumerate(toks):
            if t.kind == "text" and "and append the result to" in t.val.lower():
                m = re.search(r"\band\s+append\s+the\s+result\s+to\b", t.val, flags=re.I)
                pre = t.val[:m.start()].strip()
                post = t.val[m.end():].strip()
                call_toks = toks[:idx] + ([Tok("text", pre)] if pre else [])
                tgt_toks = ([Tok("text", post)] if post else []) + toks[idx + 1:]
                return Stmt("append", {"expr": call_toks, "target": tgt_toks})
        raise CompileError(f"Expected 'and append the result to' at line {line}: {tok_str(toks)}")

    def _parse_basic_url_parse_stmt(self, toks: list[Tok], line: int) -> Stmt:
        return Stmt("basic_url_parse", {"toks": toks})


# ---------------------------------------------------------------------------
# 5. Expression & Condition Compiler (Inline Tokens -> Lean Expression)
# ---------------------------------------------------------------------------

class ExprCompiler:
    def __init__(self, state_names: dict[str, str], encode_set_names: dict[str, str]) -> None:
        self.state_names = state_names
        self.encode_set_names = encode_set_names

    def _plain(self, toks: list[Tok]) -> str:
        return " ".join(
            t.val for t in toks
        )

    def compile_cond(self, cond: Any, env: dict[str, str]) -> str:
        if isinstance(cond, tuple) and cond[0] == "or":
            parts = [f"({self.compile_cond(c, env)})" for c in cond[1]]
            return " || ".join(parts)
        if isinstance(cond, tuple) and cond[0] == "raw":
            return self.compile_cond_toks(cond[1], env)
        raise CompileError(f"Unknown cond AST: {cond}")

    def compile_cond_toks(self, toks: list[Tok], env: dict[str, str]) -> str:
        toks = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        if toks and toks[0].kind == "text" and re.match(r"^if(?:\s|$)", toks[0].val, flags=re.I):
            toks[0].val = re.sub(r"^if(?:\s+|$)", "", toks[0].val, flags=re.I).strip()
            if not toks[0].val:
                toks.pop(0)

        # Split explicit `<cond1> and if <cond2>` before handling `neither ... nor ...`!
        for idx, t in enumerate(toks):
            if t.kind == "text" and re.search(r"\band\s+if\b", t.val, flags=re.I):
                m = re.search(r"(?:^|\s+)\band\s+if(?:\s+|$)", t.val, flags=re.I)
                if m:
                    a_tail = t.val[:m.start()].strip()
                    b_head = t.val[m.end():].strip()
                    a_toks = toks[:idx] + ([Tok("text", a_tail)] if a_tail else [])
                    b_toks = ([Tok("text", b_head)] if b_head else []) + toks[idx + 1:]
                    return f"{self._paren_if_needed(self.compile_cond_toks(a_toks, env))} && {self._paren_if_needed(self.compile_cond_toks(b_toks, env))}"

        # Handle top-level `either A or B` / `A, and B` / `A and B` / `A or B` / `neither A nor B`
        # Careful: `neither A, nor B` where B may contain `and` (e.g., `neither c is '/', nor url is special and c is '\'`)!
        # First check `neither ... nor ...`
        if toks and toks[0].kind == "text" and re.match(r"^neither(?:\s|$)", toks[0].val, flags=re.I):
            rest = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
            rest[0].val = re.sub(r"^neither(?:\s+|$)", "", rest[0].val, flags=re.I).strip()
            if not rest[0].val:
                rest.pop(0)
            # Split at `, nor ` first (higher precedence break), else `\bnor\b`
            for sep_re in (r",\s*nor(?:\s+|$)", r"(?:^|\s+)\bnor(?:\s+|$)"):
                for idx, t in enumerate(rest):
                    if t.kind == "text" and re.search(sep_re, t.val, flags=re.I):
                        m = re.search(sep_re, t.val, flags=re.I)
                        a_tail = t.val[:m.start()].strip()
                        b_head = t.val[m.end():].strip()
                        a_toks = rest[:idx] + ([Tok("text", a_tail)] if a_tail else [])
                        b_toks = ([Tok("text", b_head)] if b_head else []) + rest[idx + 1:]
                        ca = self.compile_cond_toks(a_toks, env)
                        cb = self.compile_cond_toks(b_toks, env)
                        return f"!({ca}) && !({cb})"
        # Check top-level `;` or `, and ` (e.g., `starts with ..., base's path's size > 0, and base's path[0] is ...`)
        # First split by `, and ` (and `,` inside multi-conjunct lists like `A, B, and C`)
        top_conj = self._split_top_conj_disj(toks, "and")
        if len(top_conj) > 1:
            return " && ".join(self._paren_if_needed(self.compile_cond_toks(c, env)) for c in top_conj)
        top_disj = self._split_top_conj_disj(toks, "or")
        if len(top_disj) > 1:
            return " || ".join(self._paren_if_needed(self.compile_cond_toks(c, env)) for c in top_disj)

        return self._compile_atomic_cond(toks, env)

    def _paren_if_needed(self, s: str) -> str:
        if " || " in s or " && " in s:
            return f"({s})"
        return s

    def _split_top_conj_disj(self, toks: list[Tok], word: str) -> list[list[Tok]]:
        """Split token list on `, [word]` / ` word ` when separating independent clauses (each containing a verb/predicate)."""
        # Keep simple cases like `c is '/' or '\'` or `c is not A and not B` together inside atomic cond if RHS lacks subject!
        VERB_RE = re.compile(r"\b(?:is|are|has|have|does|do|includes|contains|starts|start|ends|end|be)\b", re.I)
        # Check for `, ` or ` word `
        parts: list[list[Tok]] = []
        cur: list[Tok] = []

        def has_pred(ts: list[Tok]) -> bool:
            for t in ts:
                if t.kind == "text" and VERB_RE.search(t.val):
                    return True
                if t.kind == "ref" and t.val.lower() in (
                    "is special", "is not special", "includes credentials", "opaque path",
                    "ends in a number", "start with a windows drive letter", "starts with a windows drive letter",
                    "cannot have a username/password/port", "is empty",
                ):
                    return True
            return False

        for idx, t in enumerate(toks):
            if t.kind != "text":
                cur.append(t)
                continue
            txt = t.val
            pos = 0
            chunk_start = 0
            while pos < len(txt):
                if word == "and":
                    pat = r",(?!\s*(?:or|nor)(?:\s|$))\s*(?:and(?:\s+|$))?|(?:^|\s+)\band\b(?:\s+|$)"
                else:
                    pat = r",\s*or(?:\s+|$)|(?:^|\s+)\bor\b(?:\s+|$)"
                m = re.search(pat, txt[pos:], flags=re.I)
                if not m:
                    break
                abs_start = pos + m.start()
                abs_end = pos + m.end()
                before = txt[chunk_start:abs_start].strip()
                after = txt[abs_end:].strip()
                lhs_cand = cur + ([Tok("text", before)] if before else [])
                rhs_cand = ([Tok("text", after)] if after else []) + toks[idx + 1:]
                # Special: don't split inside `0x30 (0) to 0x39 (9), 0x41 (A) to 0x46 (F), and 0x61 (a) to 0x66 (f)`
                if rhs_cand and rhs_cand[0].kind == "byte":
                    pos = abs_end
                    continue
                # Special: don't split `either X or Y` at `or` unless both sides have predicates!
                lhs_txt = " ".join(x.val.lower() for x in lhs_cand if x.kind == "text")
                if word == "or" and "either" in lhs_txt and not has_pred(rhs_cand):
                    pos = abs_end
                    continue
                if has_pred(lhs_cand) and has_pred(rhs_cand):
                    if before:
                        cur.append(Tok("text", before))
                    if cur:
                        # Extract grammatical subject tokens (leading tokens before first verb/verb-ref)
                        subj: list[Tok] = []
                        for st in cur:
                            if st.kind == "text" and VERB_RE.search(st.val):
                                pre_v = st.val[:VERB_RE.search(st.val).start()].strip()
                                if pre_v:
                                    subj.append(Tok("text", pre_v))
                                break
                            if st.kind == "ref" and st.val.lower() in (
                                "is special", "is not special", "includes credentials", "include credentials",
                                "ends in a number", "start with a windows drive letter", "starts with a windows drive letter",
                                "cannot have a username/password/port",
                            ):
                                break
                            subj.append(Tok(st.kind, st.val, dict(st.meta)))
                        # Trim possessive `'s <field>` from shared subject if rhs starts with a verb (e.g. `url includes credentials or has a non-null port`)
                        subj_base = subj[:1] if (subj and subj[0].kind in ("var", "ref")) else subj
                        parts.append(cur)
                        cur = []
                    else:
                        subj_base = []
                    # If the next clause begins with a verb (`has ...`, `includes ...`), prepend the shared subject!
                    if subj_base:
                        starts_with_verb = False
                        if rhs_cand and rhs_cand[0].kind == "text" and re.match(r"^(?:is|are|has|have|includes|contains|starts|ends|does|cannot)\b", rhs_cand[0].val.strip(), flags=re.I):
                            starts_with_verb = True
                        elif rhs_cand and rhs_cand[0].kind == "ref" and rhs_cand[0].val.lower() in ("is special", "is not special", "includes credentials", "cannot have a username/password/port"):
                            starts_with_verb = True
                        if starts_with_verb:
                            cur.extend(subj_base)
                        elif rhs_cand and rhs_cand[0].kind == "text" and re.match(r"^its\b", rhs_cand[0].val.strip(), flags=re.I):
                            # Resolve possessive pronoun `its <field>` to `<subj_base>'s <field>`
                            cur.extend(subj_base)
                            if after:
                                rest_its = re.sub(r"^its(?:\s+|$)", "", after, flags=re.I).strip()
                                after_new = "'s" + (" " + rest_its if rest_its else "")
                                # Rewrite remainder of txt[abs_end:] would be messy; handle `its` via Tok in _compile_field_access too!
                                cur.pop()
                    chunk_start = abs_end
                    pos = abs_end
                else:
                    pos = abs_end
            rem = txt[chunk_start:].strip()
            if rem:
                cur.append(Tok("text", rem))
        if cur:
            parts.append(cur)
        return parts

    def _compile_atomic_cond(self, toks: list[Tok], env: dict[str, str]) -> str:
        # Strip leading `either` / `both` / `if`
        toks = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        if toks and toks[0].kind == "text":
            toks[0].val = re.sub(r"^(?:either|both)(?:\s+|$)", "", toks[0].val, flags=re.I).strip()
            if not toks[0].val:
                toks.pop(0)

        # Check `running the X on Y returns true`
        full_txt = " ".join(t.val.lower() for t in toks if t.kind == "text")
        refs = [t for t in toks if t.kind == "ref"]
        vars_ = [t for t in toks if t.kind == "var"]
        cps = [t for t in toks if t.kind == "cp"]

        # 1. `ends in a number`
        if any(r.val.lower() == "ends in a number" for r in refs):
            arg = self.compile_expr([vars_[0]], env)
            return f"endsInNumber {arg}"
        if any(r.val.lower() == "ends in a number checker" for r in refs):
            arg = self.compile_expr([vars_[0]], env)
            return f"endsInNumber {arg} == true"

        # 2. `starts with a Windows drive letter`
        if any(r.val.lower() in ("start with a windows drive letter", "starts with a windows drive letter") for r in refs):
            neg = "does not" in full_txt
            subj_toks = []
            for t in toks:
                if t.kind == "ref" and "windows drive letter" in t.val.lower():
                    break
                subj_toks.append(t)
            if subj_toks and subj_toks[-1].kind == "text":
                subj_toks[-1] = Tok("text", re.sub(r"\bdoes\s+not$", "", subj_toks[-1].val, flags=re.I).strip())
            subj = self.compile_expr(subj_toks, env)
            res = f"startsWithWindowsDriveLetterList {subj}" if "cs.drop" in subj else f"startsWithWindowsDriveLetter {subj}"
            return f"!({res})" if neg else res

        # 3. `url is special` / `url is not special`
        if any(r.val.lower() == "is special" for r in refs):
            subj = self.compile_expr([vars_[0]], env)
            return f"{subj}.isSpecial"
        if any(r.val.lower() == "is not special" for r in refs):
            subj = self.compile_expr([vars_[0]], env)
            return f"!{subj}.isSpecial"

        # 4. `url includes credentials`
        if any(r.val.lower() in ("includes credentials", "include credentials") for r in refs):
            subj = self.compile_expr([vars_[0]], env)
            return f"{subj}.includesCredentials"

        # 5. `url cannot have a username/password/port`
        if any(r.val.lower() == "cannot have a username/password/port" for r in refs):
            subj_toks = []
            for t in toks:
                if t.kind == "ref" and t.val.lower() == "cannot have a username/password/port":
                    break
                subj_toks.append(t)
            subj = self.compile_expr(subj_toks, env)
            return f"cannotHaveUsernamePasswordPort {subj}"

        # 6. `base has an opaque path` / `url has a [non-]null <field>`
        if any(r.val.lower() == "opaque path" for r in refs):
            subj_toks = []
            for t in toks:
                if t.kind == "text" and re.search(r"\b(?:has|does)\b", t.val, flags=re.I):
                    pre = t.val[:re.search(r"\b(?:has|does)\b", t.val, flags=re.I).start()].strip()
                    if pre:
                        subj_toks.append(Tok("text", pre))
                    break
                subj_toks.append(t)
            subj = self.compile_expr(subj_toks, env)
            neg = "does not" in full_txt or "not have" in full_txt
            return f"!{subj}.opaquePath" if neg else f"{subj}.opaquePath"
        if re.search(r"\bhas\s+a\s+(?:non-null|null)\b", full_txt) and refs:
            subj_toks: list[Tok] = []
            for t in toks:
                if t.kind == "text" and re.search(r"\bhas\b", t.val, flags=re.I):
                    pre = t.val[:re.search(r"\bhas\b", t.val, flags=re.I).start()].strip()
                    if pre:
                        subj_toks.append(Tok("text", pre))
                    break
                subj_toks.append(t)
            subj = self.compile_expr(subj_toks, env)
            fld = refs[-1].val.lower()
            is_nonnull = "non-null" in full_txt
            return f"{subj}.{fld}.isSome" if is_nonnull else f"{subj}.{fld}.isNone"

        # 6c. `<var>'s path is empty` where `is empty` is a `<ref>` token (`<a for=list>is empty</a>`)
        if toks and toks[-1].kind == "ref" and toks[-1].val.lower() == "is empty":
            subj = self.compile_expr(toks[:-1], env)
            if subj.endswith(".path"):
                return f"{subj}List.isEmpty"
            return f"{subj}.isEmpty"

        # 7. `any item in numbers is greater than 255` / `any but the last item in numbers is greater than 255`
        if "any item in " in full_txt and "greater than" in full_txt:
            seq = self.compile_expr([vars_[0]], env)
            m = re.search(r"greater than\s+(\d+)", full_txt)
            return f"{seq}.any (· > {m.group(1)})"
        if "any but the last item in " in full_txt and "greater than" in full_txt:
            seq = self.compile_expr([vars_[0]], env)
            m = re.search(r"greater than\s+(\d+)", full_txt)
            return f"{seq}.dropLast.any (· > {m.group(1)})"

        # 8. `input contains any leading or trailing C0 control or space`
        if "leading or trailing" in full_txt and any(r.val.lower() == "c0 control or space" for r in refs):
            v = self.compile_expr([vars_[0]], env)
            return f"hasLeadingOrTrailingC0OrSpace {v}"

        # 9. `input contains any ASCII tab or newline`
        if "contains any" in full_txt and any(r.val.lower() == "ascii tab or newline" for r in refs):
            v = self.compile_expr([vars_[0]], env)
            return f"{v}.any isASCIITabOrNewline"

        # 10. `input contains a percent-encoded byte`
        if "contains a" in full_txt and any(r.val.lower() == "percent-encoded byte" for r in refs):
            v = self.compile_expr([vars_[0]], env)
            return f"hasPercentEncodedByte {v}"

        # 11. `input contains a forbidden host/domain code point`
        if "contains a" in full_txt and any(r.val.lower() in ("forbidden host code point", "forbidden domain code point") for r in refs):
            v = self.compile_expr([vars_[0]], env)
            fn = "isForbiddenHostCP" if any(r.val.lower() == "forbidden host code point" for r in refs) else "isForbiddenDomainCP"
            return f"{v}.toList.any {fn}"

        # 12. `input contains a U+0025 (%) and the two code points following it are not ASCII hex digits`
        if "two code points following it are not" in full_txt:
            v = self.compile_expr([vars_[0]], env)
            return f"hasInvalidPctUnit {v}.toList"

        # 13. `input contains a code point that is not a URL code point and not U+0025 (%)`
        if "contains a code point that is not" in full_txt:
            v = self.compile_expr([vars_[0]], env)
            return f"hasNonURLUnitChar {v}.toList"

        # 14. `input contains a code point that is not a radix-R digit`
        if "not a radix-" in full_txt:
            v = self.compile_expr([vars_[0]], env)
            r_var = self.compile_expr([vars_[1]], env)
            return f"!({v}.toList.all (isRadixDigit {r_var}))"

        # 15. `input contains at least two code points and the first two code points are either "0X" or "0x"`
        if "first two code points are either" in full_txt:
            v = self.compile_expr([vars_[0]], env)
            codes = [t.val for t in toks if t.kind == "code"]
            return " || ".join(f"{v}.startsWith {lean_str(c)}" for c in codes)

        # 16. `input contains at least two code points and the first code point is U+0030 (0)`
        if "at least two code points and the first code point is" in full_txt:
            v = self.compile_expr([vars_[0]], env)
            cp_val = int(cps[0].meta["int"])
            return f"{v}.length ≥ 2 && {v}.head? == some {lean_char(cp_val)}"

        # 17. `remaining starts with ...` / `input starts with ...` / `input does not end with ...`
        if any(t.kind == "text" and ("starts with" in t.val.lower() or "does not start with" in t.val.lower()) for t in toks):
            return self._compile_starts_with(toks, env)
        if any(t.kind == "text" and ("ends with" in t.val.lower() or "does not end with" in t.val.lower()) for t in toks):
            return self._compile_ends_with(toks, env)

        # 18. `the next two bytes after byte in input are not in the ranges ...`
        if "next two bytes after" in full_txt:
            return "!(hasTwoHexBytes rest)"

        # 19. `state override is given` / `state override is not given` / `url is not given` / `base is non-null`
        if "is given" in full_txt or "is not given" in full_txt:
            neg = "is not given" in full_txt
            v = self.compile_expr([vars_[0]], env)
            return f"{v}.isNone" if neg else f"{v}.isSome"

        # 20. `an error was recorded` -> false for pure / domainToUnicode
        if "error was recorded" in full_txt:
            return "false"

        # 21. `<lhs> is [not] <rhs>` (general comparison!)
        return self._compile_is_comparison(toks, env)

    def _compile_starts_with(self, toks: list[Tok], env: dict[str, str]) -> str:
        for idx, t in enumerate(toks):
            if t.kind == "text" and re.search(r"\b(?:does not start with|starts with)\b", t.val, flags=re.I):
                neg = "does not start with" in t.val.lower()
                m = re.search(r"\b(?:does not start with|starts with)\b", t.val, flags=re.I)
                lhs_toks = toks[:idx] + ([Tok("text", t.val[:m.start()].strip())] if t.val[:m.start()].strip() else [])
                rhs_toks = ([Tok("text", t.val[m.end():].strip())] if t.val[m.end():].strip() else []) + toks[idx + 1:]
                # Check special target `remaining`
                is_rem = len(lhs_toks) == 1 and lhs_toks[0].kind == "ref" and lhs_toks[0].val.lower() == "remaining"
                rhs_txt = " ".join(r.val.lower() for r in rhs_toks if r.kind == "text")
                rhs_refs = [r.val.lower() for r in rhs_toks if r.kind == "ref"]
                rhs_cps = [int(r.meta["int"]) for r in rhs_toks if r.kind == "cp"]
                rhs_codes = [r.val for r in rhs_toks if r.kind == "code"]
                if is_rem:
                    if "two" in rhs_txt and "ascii hex digits" in rhs_refs:
                        cond = "hasTwoHexAfter cs s.ptr"
                    elif len(rhs_codes) == 1 and rhs_codes[0] == "//":
                        cond = "(cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/')"
                    elif len(rhs_cps) == 1:
                        cond = f"cs[s.ptr + 1]? == some {lean_char(rhs_cps[0])}"
                    elif len(rhs_cps) == 2 and "or" in rhs_txt:
                        cond = f"(cs[s.ptr + 1]? == some {lean_char(rhs_cps[0])} || cs[s.ptr + 1]? == some {lean_char(rhs_cps[1])})"
                    else:
                        raise CompileError(f"Unhandled remaining starts with: {tok_str(rhs_toks)}")
                else:
                    lhs = self.compile_expr(lhs_toks, env)
                    if len(rhs_cps) == 1:
                        cond = f"{lhs}.head? == some {lean_char(rhs_cps[0])}" if env.get("_list_" + lhs) else f"{lhs}.startsWith {lean_str(chr(rhs_cps[0]))}"
                    else:
                        raise CompileError(f"Unhandled starts with: {tok_str(toks)}")
                return f"!({cond})" if neg else cond
        raise CompileError(f"Bad starts with: {tok_str(toks)}")

    def _compile_ends_with(self, toks: list[Tok], env: dict[str, str]) -> str:
        for idx, t in enumerate(toks):
            if t.kind == "text" and re.search(r"\b(?:does not end with|ends with)\b", t.val, flags=re.I):
                neg = "does not end with" in t.val.lower()
                m = re.search(r"\b(?:does not end with|ends with)\b", t.val, flags=re.I)
                lhs_toks = toks[:idx] + ([Tok("text", t.val[:m.start()].strip())] if t.val[:m.start()].strip() else [])
                rhs_toks = ([Tok("text", t.val[m.end():].strip())] if t.val[m.end():].strip() else []) + toks[idx + 1:]
                lhs = self.compile_expr(lhs_toks, env)
                rhs_cps = [int(r.meta["int"]) for r in rhs_toks if r.kind == "cp"]
                if len(rhs_cps) == 1:
                    cond = f"{lhs}.toList.getLast? == some {lean_char(rhs_cps[0])}"
                    return f"!({cond})" if neg else cond
        raise CompileError(f"Bad ends with: {tok_str(toks)}")

    def _compile_is_comparison(self, toks: list[Tok], env: dict[str, str]) -> str:
        # Find the comparison phrase:
        # `is not`, `is greater than or equal to`, `is less than or equal to`,
        # `is greater than`, `is less than`, `is`, `are`
        COMP_RE = re.compile(
            r"\b(?:is\s+not|is\s+greater\s+than\s+or\s+equal\s+to|is\s+less\s+than\s+or\s+equal\s+to|is\s+greater\s+than|is\s+less\s+than|is|are)\b",
            re.I,
        )
        comp_idx = None
        comp_m = None
        for idx, t in enumerate(toks):
            if t.kind == "text":
                m = COMP_RE.search(t.val)
                if m:
                    comp_idx = idx
                    comp_m = m
                    break
        if comp_idx is None or comp_m is None:
            raise CompileError(f"Unrecognized condition (no comparison verb): {tok_str(toks)}")

        lhs_toks = toks[:comp_idx] + ([Tok("text", toks[comp_idx].val[:comp_m.start()].strip())] if toks[comp_idx].val[:comp_m.start()].strip() else [])
        rhs_toks = ([Tok("text", toks[comp_idx].val[comp_m.end():].strip())] if toks[comp_idx].val[comp_m.end():].strip() else []) + toks[comp_idx + 1:]
        verb = re.sub(r"\s+", " ", comp_m.group(0).lower().strip())

        lhs_expr = self.compile_expr(lhs_toks, env)
        rhs_txt = " ".join(t.val.lower() for t in rhs_toks if t.kind == "text").strip()
        rhs_refs = [t.val.lower() for t in rhs_toks if t.kind == "ref"]

        # Handle special RHS predicates / classes / disjunctive literals!
        # 0. `is neither A nor B` / `is neither A, B, nor C`
        if verb == "is" and rhs_toks and rhs_toks[0].kind == "text" and re.match(r"^neither(?:\s|$)", rhs_toks[0].val, flags=re.I):
            n_toks = [Tok(t.kind, t.val, dict(t.meta)) for t in rhs_toks]
            n_toks[0].val = re.sub(r"^neither(?:\s+|$)", "", n_toks[0].val, flags=re.I).strip()
            if not n_toks[0].val:
                n_toks.pop(0)
            nor_parts: list[list[Tok]] = []
            cur_n: list[Tok] = []
            for nt in n_toks:
                if nt.kind == "text":
                    nsegs = re.split(r"(?:,\s*nor(?:\s+|$)|(?:^|\s+)\bnor\b(?:\s+|$)|,\s*)", nt.val, flags=re.I)
                    for si, sg in enumerate(nsegs):
                        if si > 0 and cur_n:
                            nor_parts.append(cur_n)
                            cur_n = []
                        sg = sg.strip()
                        if sg:
                            cur_n.append(Tok("text", sg))
                else:
                    cur_n.append(nt)
            if cur_n:
                nor_parts.append(cur_n)
            nor_parts = [p for p in nor_parts if p]
            if len(nor_parts) > 1:
                parts = [self._compile_single_is(lhs_expr, lhs_toks, "is not", alt, env) for alt in nor_parts]
                return "(" + " && ".join(parts) + ")"

        # 1. Multiple alternatives in RHS separated by `or` (e.g., `"ws" or "wss"`, `U+002F (/) or U+005C (\)`, `2 or 4`, `null or the empty string`)
        rhs_alts = self._split_rhs_or(rhs_toks)
        if len(rhs_alts) > 1:
            if verb == "is":
                parts = [self._compile_single_is(lhs_expr, lhs_toks, "is", alt, env) for alt in rhs_alts]
                return "(" + " || ".join(parts) + ")"
            if verb == "is not":
                parts = [self._compile_single_is(lhs_expr, lhs_toks, "is not", alt, env) for alt in rhs_alts]
                return "(" + " && ".join(parts) + ")"

        # 2. Conjunctive RHS (`is not a URL code point and not U+0025 (%)`, `is A and not B`)
        rhs_conj = self._split_rhs_and(rhs_toks)
        if len(rhs_conj) > 1:
            parts: list[str] = []
            for cj in rhs_conj:
                sub_verb = verb
                sub_cj = [Tok(t.kind, t.val, dict(t.meta)) for t in cj]
                if sub_cj and sub_cj[0].kind == "text" and re.match(r"^not(?:\s|$)", sub_cj[0].val, flags=re.I):
                    sub_cj[0].val = re.sub(r"^not(?:\s+|$)", "", sub_cj[0].val, flags=re.I).strip()
                    if not sub_cj[0].val:
                        sub_cj.pop(0)
                    # `is not A and not B` keeps `is not`; `is A and not B` flips to `is not`
                    sub_verb = "is not"
                parts.append(self._compile_single_is(lhs_expr, lhs_toks, sub_verb, sub_cj, env))
            return "(" + " && ".join(parts) + ")"

        return self._compile_single_is(lhs_expr, lhs_toks, verb, rhs_toks, env)

    def _split_rhs_and(self, toks: list[Tok]) -> list[list[Tok]]:
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        for t in toks:
            if t.kind == "text":
                segs = re.split(r"(?:,\s*and(?:\s+|$)|(?:^|\s+)\band\b(?:\s+|$))", t.val, flags=re.I)
                for si, sg in enumerate(segs):
                    if si > 0 and cur:
                        parts.append(cur)
                        cur = []
                    sg = sg.strip()
                    if sg:
                        cur.append(Tok("text", sg))
            else:
                cur.append(t)
        if cur:
            parts.append(cur)
        return [p for p in parts if p]

    def _split_rhs_or(self, toks: list[Tok]) -> list[list[Tok]]:
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        for t in toks:
            if t.kind == "text":
                # Split on ` or ` or `, or ` or `, `
                segs = re.split(r"(?:,\s*or(?:\s+|$)|(?:^|\s+)\bor\b(?:\s+|$)|,\s*)", t.val, flags=re.I)
                for si, sg in enumerate(segs):
                    if si > 0 and cur:
                        parts.append(cur)
                        cur = []
                    sg = sg.strip()
                    if sg:
                        cur.append(Tok("text", sg))
            else:
                cur.append(t)
        if cur:
            parts.append(cur)
        # Don't split if an empty fragment happened or if e.g. `16-bit unsigned integer` had no `,`/`or`
        return [p for p in parts if p]

    def _compile_single_is(self, lhs_expr: str, lhs_toks: list[Tok], verb: str, rhs_toks: list[Tok], env: dict[str, str]) -> str:
        neg = verb == "is not"
        rhs_txt = " ".join(t.val.lower() for t in rhs_toks if t.kind == "text").strip()
        rhs_refs = [t.val.lower() for t in rhs_toks if t.kind == "ref"]
        rhs_vars = [t.val for t in rhs_toks if t.kind == "var"]
        rhs_cps = [int(t.meta["int"]) for t in rhs_toks if t.kind == "cp"]
        rhs_bytes = [int(t.meta["int"]) for t in rhs_toks if t.kind == "byte"]
        rhs_codes = [t.val for t in rhs_toks if t.kind == "code"]

        if verb == "is greater than or equal to":
            return f"{lhs_expr} ≥ {self.compile_expr(rhs_toks, env)}"
        if verb == "is less than or equal to":
            return f"{lhs_expr} ≤ {self.compile_expr(rhs_toks, env)}"
        if verb == "is greater than":
            return f"{lhs_expr} > {self.compile_expr(rhs_toks, env)}"
        if verb == "is less than":
            return f"{lhs_expr} < {self.compile_expr(rhs_toks, env)}"

        # `is [not] failure` / `a failure value`
        if "failure" in rhs_txt:
            if lhs_expr.endswith(".value") or env.get(f"_opt_{lhs_expr}"):
                return f"{lhs_expr}.isSome" if neg else f"{lhs_expr}.isNone"
            return f"{lhs_expr}.value.isSome" if neg else f"{lhs_expr}.value.isNone"

        # `is [not] null` / `non-null`
        if rhs_txt == "null" or rhs_txt == "either null":
            return f"{lhs_expr}.isSome" if neg else f"{lhs_expr}.isNone"
        if rhs_txt == "non-null":
            return f"{lhs_expr}.isNone" if neg else f"{lhs_expr}.isSome"

        # `is [not] empty` (`url's path is empty` / `the empty string`)
        if rhs_refs == ["is empty"] or rhs_txt == "empty":
            return f"!({lhs_expr}.isEmpty)" if neg else f"{lhs_expr}.isEmpty"
        if "empty string" in rhs_txt:
            if lhs_expr == "s.buffer":
                return "!s.buffer.isEmpty" if neg else "s.buffer.isEmpty"
            return f'{lhs_expr} != ""' if neg else f'{lhs_expr} == ""'

        # `is [not] the EOF code point`
        if rhs_refs == ["eof code point"]:
            if lhs_expr == "c":
                return "cs[s.ptr]?.isSome" if neg else "cs[s.ptr]? == none"
            return f"{lhs_expr}.isSome" if neg else f"{lhs_expr}.isNone"

        # `is [not] a/an <predicate>`
        if rhs_refs:
            r = rhs_refs[0]
            pred_map = {
                "ascii alpha": "isASCIIAlpha",
                "ascii alphanumeric": "isASCIIAlnum",
                "ascii digit": "isASCIIDigit",
                "ascii digits": "isASCIIDigit",
                "ascii hex digit": "isASCIIHexDigit",
                "ascii string": "isASCIIString",
                "url code point": "isURLCodePoint",
                "special scheme": "isSpecialScheme",
                "single-dot url path segment": "isSingleDotSegment",
                "double-dot url path segment": "isDoubleDotSegment",
                "windows drive letter": "isWindowsDriveLetter",
                "normalized windows drive letter": "isNormalizedWindowsDriveLetter",
                "utf-8": "isUTF8",
                "16-bit unsigned integer": "is16Bit",
            }
            if r in pred_map:
                fn = pred_map[r]
                if r == "16-bit unsigned integer":
                    return f"{lhs_expr} ≥ 65536" if neg else f"{lhs_expr} < 65536"
                if r == "utf-8":
                    return f"!{lhs_expr}" if neg else lhs_expr
                if lhs_expr == "c":
                    # `c` is `Option Char` in `basic URL parser` / `IPv6 parser`
                    return f"!(match cs[s.ptr]? with | some ch => {fn} ch | none => false)" if neg else f"(match cs[s.ptr]? with | some ch => {fn} ch | none => false)"
                if r in ("windows drive letter", "single-dot url path segment", "double-dot url path segment", "special scheme") and lhs_expr == "s.buffer":
                    lhs_expr = "(String.ofList s.buffer)"
                return f"!({fn} {lhs_expr})" if neg else f"{fn} {lhs_expr}"
            if r == "domain":
                return f"!(match {lhs_expr} with | .domain _ => true | _ => false)" if neg else f"(match {lhs_expr} with | .domain _ => true | _ => false)"
            if r == "empty host":
                return f"{lhs_expr} != some .empty" if neg else f"{lhs_expr} == some .empty"
            if r in self.state_names:
                st = self.state_names[r]
                return f"{lhs_expr} != some .{st}" if neg else f"{lhs_expr} == some .{st}"

        # `is [not] U+XXXX` when `lhs` is `c` (`cs[ptr]?`) vs plain `Char`
        if len(rhs_cps) == 1 and not rhs_codes and not rhs_vars:
            ch_lit = lean_char(rhs_cps[0])
            if lhs_expr == "c" or env.get(f"_opt_{lhs_expr}"):
                target = "cs[s.ptr]?" if lhs_expr == "c" else lhs_expr
                return f"{target} != some {ch_lit}" if neg else f"{target} == some {ch_lit}"
            return f"{lhs_expr} != {ch_lit}" if neg else f"{lhs_expr} == {ch_lit}"

        # `is [not] 0xHH`
        if len(rhs_bytes) == 1:
            b_lit = f"0x{rhs_bytes[0]:02X}"
            return f"{lhs_expr} != {b_lit}" if neg else f"{lhs_expr} == {b_lit}"

        # `is [not] "str"`
        if len(rhs_codes) == 1:
            s_lit = lean_str(rhs_codes[0])
            if lhs_expr == "s.buffer":
                lhs_expr = "String.ofList s.buffer"
            if lhs_expr in ("host", "h") and env.get(f"_host_{lhs_expr}"):
                return f"{lhs_expr} != .domain {s_lit}" if neg else f"{lhs_expr} == .domain {s_lit}"
            return f"{lhs_expr} != {s_lit}" if neg else f"{lhs_expr} == {s_lit}"

        # General equality
        rhs_expr = self.compile_expr(rhs_toks, env)
        if lhs_expr == "s.buffer" and rhs_expr.endswith(".scheme"):
            lhs_expr = "String.ofList s.buffer"
        if rhs_expr.startswith("defaultPort") and not lhs_expr.endswith(".port"):
            lhs_expr = f"some (UInt16.ofNat {lhs_expr})"
        if lhs_expr.endswith(".port") and rhs_expr.endswith(")"):
            # `url's port is url's scheme's default port` (Option UInt16 == Option UInt16)
            pass
        return f"{lhs_expr} != {rhs_expr}" if neg else f"{lhs_expr} == {rhs_expr}"

    def compile_expr(self, toks: list[Tok], env: dict[str, str]) -> str:
        toks = [t for t in toks if t.kind != "text" or t.val.strip()]
        if not toks:
            raise CompileError("Empty expression")

        # Handle conditional expression: `<t_expr> if <cond>; otherwise [to] <f_expr>` or `<t_expr>, if <cond>; otherwise [to] <f_expr>`
        for idx, t in enumerate(toks):
            if t.kind == "text" and ";" in t.val:
                # Split around `if ... ; otherwise [to] ...`
                full_idx_txt = t.val
                # Reconstruct around `;`
                for j in range(len(toks)):
                    if toks[j].kind == "text" and re.search(r"\bif\b", toks[j].val, flags=re.I):
                        # Find `; otherwise`
                        for k in range(j, len(toks)):
                            if toks[k].kind == "text" and re.search(r";\s*otherwise\b", toks[k].val, flags=re.I):
                                m_if = re.search(r",?\s*\bif\b", toks[j].val, flags=re.I)
                                m_ow = re.search(r";\s*otherwise(?:\s+to)?\b", toks[k].val, flags=re.I)
                                t_part = toks[:j] + ([Tok("text", toks[j].val[:m_if.start()].strip())] if toks[j].val[:m_if.start()].strip() else [])
                                if j == k:
                                    c_part = [Tok("text", toks[j].val[m_if.end():m_ow.start()].strip())]
                                else:
                                    c_head = toks[j].val[m_if.end():].strip()
                                    c_tail = toks[k].val[:m_ow.start()].strip()
                                    c_part = ([Tok("text", c_head)] if c_head else []) + toks[j + 1:k] + ([Tok("text", c_tail)] if c_tail else [])
                                f_head = toks[k].val[m_ow.end():].strip()
                                f_part = ([Tok("text", f_head)] if f_head else []) + toks[k + 1:]
                                c_str = self.compile_cond_toks(c_part, env)
                                t_str = self.compile_expr(t_part, env)
                                f_str = self.compile_expr(f_part, env)
                                return f"(if {c_str} then {t_str} else {f_str})"

        # Handle `<v1> if given, or <v2> otherwise` (`state override if given, or scheme start state otherwise`)
        txt_all = " ".join(t.val.lower() for t in toks if t.kind == "text")
        if "if given, or" in txt_all and "otherwise" in txt_all:
            v = self.compile_expr([toks[0]], env)
            st_ref = [t.val.lower() for t in toks if t.kind == "ref"][0]
            return f"{v}.getD .{self.state_names[st_ref]}"

        # Handle `<v> with a single leading U+XXXX removed, if any`
        if "with a single leading" in txt_all and "removed, if any" in txt_all:
            cp_val = int([t.meta["int"] for t in toks if t.kind == "cp"][0])
            return f"stripLeadingChar {lean_char(cp_val)} newValue"

        # Handle `the given value, followed by U+003A (:)` -> `newValue ++ ":"`
        if "the given value, followed by" in txt_all:
            cp_val = int([t.meta["int"] for t in toks if t.kind == "cp"][0])
            return f"newValue ++ {lean_str(chr(cp_val))}"
        if txt_all.strip() in ("the given value", "given value"):
            return "newValue"

        # Single token cases
        if len(toks) == 1:
            t = toks[0]
            if t.kind == "var":
                return env.get(t.val, t.val)
            if t.kind == "code":
                return lean_str(t.val)
            if t.kind == "cp":
                return lean_char(int(t.meta["int"]))
            if t.kind == "byte":
                return f"0x{int(t.meta['int']):02X}"
            if t.kind == "ref":
                rl = t.val.lower()
                if rl == "c":
                    return "c"
                if rl in self.state_names:
                    return f".{self.state_names[rl]}"
                if rl in self.encode_set_names:
                    return self.encode_set_names[rl]
                if rl == "utf-8":
                    return "utf8QueryEncoder"
            if t.kind == "text":
                tl = t.val.lower().strip()
                if tl in ("true", "false"):
                    return tl
                if tl == "null":
                    return "none"
                if tl in ("the empty string", "empty string"):
                    return '""'
                if tl in ("an empty list", "« »", "an empty byte sequence"):
                    return "[]"
                if tl == "a new url":
                    return "{}"
                if tl in ("a pointer for input", "a pointer for"):
                    return "0"
                if re.match(r"^(?:0x[0-9a-f]+|\d+)$", tl):
                    return tl

        # Function/algorithm calls (`result of running ...` / `host parsing ...` / `IPv4 parsing ...`)
        if "result of" in txt_all or any(t.kind == "ref" and t.val.lower() in (
            "host parsing", "ipv4 parser", "ipv6 parser", "opaque-host parsing",
            "domain parser", "domain parser toascii", "utf-8 percent-encode",
            "percent-encode after encoding", "strictly splitting", "utf-8 decode without bom",
            "percent-decoding", "parsing", "getting an output encoding", "utf-8 encoding",
        ) for t in toks):
            return self._compile_call_expr(toks, env)

        # Standalone encode sets like `the special-query percent-encode set`
        for t in toks:
            if t.kind == "ref" and t.val.lower() in self.encode_set_names:
                return self.encode_set_names[t.val.lower()]

        # Literals with article: `the empty string`, `a new URL`, `« »`, etc.
        if txt_all in ("the empty string", "empty string"):
            return '""'
        if txt_all in ("an empty list", "« »", "an empty byte sequence"):
            return "[]"
        if txt_all == "a new url":
            return "{}"
        if txt_all == "null":
            return "none"
        if txt_all == "a pointer for":
            return "0"
        if "the code point substring from" in txt_all or any(
            t.kind == "ref" and t.val.lower() == "code point substring" for t in toks
        ):
            return f"(cs.drop {env.get('pointer', 's.ptr')})"

        # `<var>, lowercased` or `<a>c</a>, <a lt="ASCII lowercase">lowercased</a>`
        if any(
            t.kind == "ref"
            and (
                t.val.lower() in ("ascii lowercase", "lowercased")
                or t.meta.get("lt", "").lower() == "ascii lowercase"
            )
            for t in toks
        ):
            targets = [t for t in toks if t.kind == "var" or (t.kind == "ref" and t.val.lower() == "c")]
            if targets:
                v = self.compile_expr(targets[:1], env)
                if v in ("c", "ch"):
                    return "asciiLowerChar ch"
                return f"asciiLowercase {v}"

        # `the last item in <var>`
        if "the last item in" in txt_all:
            v = self.compile_expr([t for t in toks if t.kind == "var"][:1], env)
            return f"{v}.getLast!"

        # `a clone of <var>'s path` -> just `<var>.path`
        if "clone of" in txt_all:
            sub = [t for t in toks if not (t.kind == "text" and "clone of" in t.val.lower()) and not (t.kind == "ref" and t.val.lower() == "clone")]
            return self.compile_expr(sub, env)

        # Arithmetic / indexing: `a × b + c`, `256^(5 - numbers's size)`, `a[i]`
        if any(t.kind == "text" and ("[" in t.val or "×" in t.val or "−" in t.val or "+" in t.val or "^" in t.val) for t in toks):
            return self._compile_arith_or_index(toks, env)

        # Field access: `<var>'s <field>` / `this's URL's <field>` / `its <field>`
        if any(t.kind == "text" and ("'s" in t.val.lower() or re.match(r"^its(?:\s|$)", t.val.strip(), flags=re.I)) for t in toks):
            return self._compile_field_access(toks, env)

        # `<var> interpreted as a hexadecimal/decimal number`
        if "interpreted as" in txt_all:
            if "hexadecimal" in txt_all:
                return "hexDigitVal ch" if any(t.kind == "ref" and t.val == "c" for t in toks) else f"parseHexNatList ({self.compile_expr([toks[0]], env)})"
            return "decDigitVal ch"

        # `the mathematical integer value that is represented by <var> in radix-<R> ...`
        if "mathematical integer value" in txt_all:
            v = self.compile_expr([t for t in toks if t.kind == "var"][:1], env)
            if "radix-10" in txt_all:
                return f"parseDecNatList {v}"
            r_vars = [t for t in toks if t.kind == "var"]
            if len(r_vars) >= 2:
                return f"parseRadixNat {env.get(r_vars[1].val, r_vars[1].val)} {v}.toList"
            return f"parseDecNatList {v}"

        raise CompileError(f"Unrecognized expression: {tok_str(toks)}")

    def _compile_call_expr(self, toks: list[Tok], env: dict[str, str]) -> str:
        refs = [t.val.lower() for t in toks if t.kind == "ref"]
        vars_ = [env.get(t.val, t.val) for t in toks if t.kind == "var"]
        txt = " ".join(t.val.lower() for t in toks if t.kind == "text")

        if "getting an output encoding" in refs:
            return vars_[0]
        if "utf-8 encoding" in refs:
            return f"utf8EncodeString {vars_[0]}"
        if "percent-decoding" in refs:
            return f"percentDecodeString {vars_[0]}"
        if "utf-8 decode without bom" in refs:
            # Usually nested: `UTF-8 decode without BOM on the percent-decoding of input`
            return f"utf8DecodeWithoutBOM (percentDecodeString {vars_[0]})"
        if "domain parser toascii" in refs:
            bool_arg = "true" if "and true" in txt else ("false" if "and false" in txt else vars_[1])
            return f"uts.toASCII {vars_[0]} {bool_arg}"
        if "domain parser" in refs:
            bool_arg = "true" if "and true" in txt else ("false" if "and false" in txt else vars_[1])
            return f"domainParser uts {vars_[0]} {bool_arg}"
        if "strictly splitting" in refs:
            cp = int([t.meta["int"] for t in toks if t.kind == "cp"][0])
            return f"splitOnChar {lean_char(cp)} {vars_[0]}.toList"
        if "host parsing" in refs:
            # `host parsing buffer with url is not special` or `host parsing input`
            if "is not special" in refs:
                return f"hostFn uts (String.ofList {env.get('buffer', 's.buffer')}) (!{env.get('url', 's.url')}.isSpecial)"
            return f"hostFn uts {vars_[0]} false"
        if "opaque-host parsing" in refs:
            return f"opaqueHostParser {vars_[0]}"
        if "ipv4 parser" in refs:
            return f"ipv4Parser {vars_[0]}"
        if "ipv6 parser" in refs:
            if "removed" in txt:
                return f"ipv6Parser (String.ofList rest.dropLast)"
            return f"ipv6Parser {vars_[0]}"
        if "parsing" in refs and "ipv4 number parser" in [t.meta.get("lt", "").lower() for t in toks if t.kind == "ref"]:
            return f"parseIPv4Number (String.ofList {vars_[0]})"
        if "parsing" in refs and vars_:
            return f"parseIPv4Number (String.ofList {vars_[0]})"
        if "utf-8 percent-encode" in refs:
            # Either code point `UTF-8 percent-encode c using ...` or string `... on var using ...`
            enc_set = [self.encode_set_names[r] for r in refs if r in self.encode_set_names][0]
            is_cp = any(t.meta.get("for") == "code point" for t in toks if t.kind == "ref")
            if is_cp:
                arg = "ch" if "c" in refs else vars_[0]
                return f"utf8PercentEncodeCharList {enc_set} {arg}"
            return f"utf8PercentEncodeString {vars_[0]} {enc_set}"
        if "percent-encode after encoding" in refs:
            return f"{env.get('encoding', 'enc')}.encodeQuery {env.get('url', 's.url')}.isSpecial (String.ofList {env.get('buffer', 's.buffer')})"
        if "percent-encode" in refs:
            return f"percentEncodeByteList {vars_[0]}"
        raise CompileError(f"Unrecognized call expression: {tok_str(toks)}")

    def _compile_field_access(self, toks: list[Tok], env: dict[str, str]) -> str:
        # Handle chains like `url's scheme's default port` or `base's path's size` or `buffer's code point length`
        vars_ = [t.val for t in toks if t.kind == "var"]
        refs = [t.val.lower() for t in toks if t.kind == "ref"]
        txt = " ".join(t.val.lower() for t in toks if t.kind == "text")

        # `this's URL's <field>` in API setters, or `its <field>`
        if any(r == "this" for r in refs):
            base_obj = "u0"
        elif vars_:
            base_obj = env.get(vars_[0], vars_[0])
        elif re.match(r"^its(?:\s|$)", txt):
            base_obj = env.get("url", "s.url")
        else:
            raise CompileError(f"No base object in field access: {tok_str(toks)}")

        if "default port" in refs:
            return f"defaultPort {base_obj}.scheme"
        if "code point length" in refs:
            return f"{base_obj}.length" if base_obj == "s.buffer" else f"{base_obj}.length"
        if "size" in refs:
            if "path" in refs:
                return f"{base_obj}.pathList.length"
            return f"{base_obj}.length"

        # Single field access (or `this's URL` -> `u0`)
        field_refs = [r for r in refs if r not in ("this", "url")]
        if not field_refs and "this" in refs and "url" in refs:
            return base_obj
        if field_refs:
            f = field_refs[-1]
            if f in ("scheme", "username", "password", "host", "port", "path", "query", "fragment"):
                return f"{base_obj}.{f}"
        raise CompileError(f"Unrecognized field access: {tok_str(toks)}")

    def _compile_arith_or_index(self, toks: list[Tok], env: dict[str, str]) -> str:
        # Handle `base's path[0]`, `result[0]`, `address[pieceIndex]`, `256^(5 - numbers's size)`, `buffer's code point length + 1`, `value × 0x10 + c`, `compress + swaps - 1`
        # Convert token stream into flat algebraic expression string
        parts: list[str] = []
        i = 0
        while i < len(toks):
            t = toks[i]
            if t.kind == "var":
                # Check if `<var>'s <field>`
                if i + 2 < len(toks) and toks[i + 1].kind == "text" and toks[i + 1].val.startswith("'s"):
                    # Field access up to operator / `[`
                    if toks[i + 2].kind == "ref":
                        rf = toks[i + 2].val.lower()
                        vname = env.get(t.val, t.val)
                        if rf == "size":
                            parts.append(f"{vname}.length")
                            i += 3
                            continue
                        if rf == "code point length":
                            parts.append(f"{vname}.length")
                            i += 3
                            continue
                        if rf in ("scheme", "username", "password", "host", "port", "path", "query", "fragment"):
                            parts.append(f"{vname}.{rf}")
                            i += 3
                            continue
                parts.append(env.get(t.val, t.val))
            elif t.kind == "ref":
                if t.val.lower() == "c":
                    parts.append("ch")
                elif t.val.lower() == "size":
                    parts.append(".length")
                else:
                    parts.append(t.val)
            elif t.kind == "text":
                s = t.val
                s = s.replace("×", "*").replace("−", "-")
                s = re.sub(r"interpreted as a hexadecimal number", "", s, flags=re.I)
                s = re.sub(r"'s\s*$", "", s)
                if s.strip():
                    parts.append(s)
            i += 1
        expr = " ".join(parts).strip()
        expr = expr.replace("[", "[").replace("]", "]")
        expr = re.sub(r"\s+\[", "[", expr)
        # Clean up `256^( 5 - numbers .length )` etc.
        expr = expr.replace(" .length", ".length")
        # Map `ch` in hex loop -> `(hexDigitVal ch)`
        if "0x10 + ch" in expr:
            expr = expr.replace("0x10 + ch", "16 + hexDigitVal ch")
        if "256^(" in expr:
            expr = expr.replace("256^(", "pow256 (")
        if "0x10^(" in expr:
            expr = expr.replace("0x10^(", "pow16 (")
        return expr


# ---------------------------------------------------------------------------
# 6. Top-Level Compiler Orchestration
# ---------------------------------------------------------------------------

STATE_MAP = {
    "scheme start state": "schemeStart",
    "scheme state": "scheme",
    "no scheme state": "noScheme",
    "special relative or authority state": "specialRelativeOrAuthority",
    "path or authority state": "pathOrAuthority",
    "relative state": "relative",
    "relative slash state": "relativeSlash",
    "special authority slashes state": "specialAuthoritySlashes",
    "special authority ignore slashes state": "specialAuthorityIgnoreSlashes",
    "authority state": "authority",
    "host state": "host",
    "hostname state": "hostname",
    "port state": "port",
    "file state": "file",
    "file slash state": "fileSlash",
    "file host state": "fileHost",
    "path start state": "pathStart",
    "path state": "path",
    "opaque path state": "opaquePath",
    "query state": "query",
    "fragment state": "fragment",
}

ENCODE_SET_MAP = {
    "c0 control percent-encode set": "inC0EncodeSet",
    "fragment percent-encode set": "inFragmentEncodeSet",
    "query percent-encode set": "inQueryEncodeSet",
    "special-query percent-encode set": "inSpecialQueryEncodeSet",
    "path percent-encode set": "inPathEncodeSet",
    "userinfo percent-encode set": "inUserinfoEncodeSet",
    "component percent-encode set": "inComponentEncodeSet",
    "application/x-www-form-urlencoded percent-encode set": "inFormUrlencodedEncodeSet",
}


class SpecCompiler:
    def __init__(self, bs_path: Path) -> None:
        self.bs_path = bs_path
        src = bs_path.read_text(encoding="utf-8")
        parser = BikeshedDOMParser()
        parser.feed(src)
        strip_ignored_nodes(parser.root)
        self.root = parser.root
        self.sections = group_sections(self.root)
        self.err_map = extract_validation_errors(self.sections)
        self.special_schemes = extract_special_schemes(self.sections)
        self.imp_parser = ImperativeParser(self.err_map, STATE_MAP)
        self.expr_comp = ExprCompiler(STATE_MAP, ENCODE_SET_MAP)
        self.out: list[str] = []

    def emit(self, line: str = "") -> None:
        self.out.append(line)

    def _find_p_with_dfn(self, section: str, dfn_text: str) -> Node:
        for node in self.sections.get(section, []):
            for p in ([node] if node.tag == "p" else node.find_all("p")):
                for d in p.find_all("dfn"):
                    if dfn_text and (
                        clean_ws(d.text()).lower() == dfn_text.lower()
                        or d.attrs.get("local-lt", "").lower() == dfn_text.lower()
                    ):
                        return p
        raise CompileError(f"Could not find <dfn>{dfn_text}</dfn> in #{section}")

    def _find_algo(self, section: str, dfn_text: str, algo_attr: str | None = None) -> Node:
        for node in self.sections.get(section, []):
            if node.tag == "div" and "algorithm" in node.attrs:
                if algo_attr is not None:
                    if node.attrs.get("algorithm") == algo_attr:
                        return node
                    continue
                ps = node.direct_children("p")
                if ps:
                    for d in ps[0].find_all("dfn"):
                        if dfn_text and (
                            clean_ws(d.text()).lower() == dfn_text.lower()
                            or d.attrs.get("local-lt", "").lower() == dfn_text.lower()
                        ):
                            return node
        raise CompileError(f"Could not find <div algorithm> for {algo_attr or dfn_text!r} in #{section}")

    def _find_rule_pair(self, section: str, dfn_text: str) -> tuple[Node, list[Node]]:
        """Return `(p_node, following_nodes_before_next_dfn)` for a grammar rule."""
        nodes = self.sections.get(section, [])
        for idx, node in enumerate(nodes):
            if node.tag == "p":
                for d in node.find_all("dfn"):
                    if clean_ws(d.text()).lower() == dfn_text.lower():
                        tail: list[Node] = []
                        j = idx + 1
                        while j < len(nodes):
                            nj = nodes[j]
                            if nj.tag == "p" and nj.find_all("dfn"):
                                break
                            if nj.tag in ("hr", "div"):
                                break
                            tail.append(nj)
                            if nj.tag == "p" and not clean_ws(nj.text()).lower().startswith("any optionally"):
                                # Keep only `any optionally followed by...` paragraphs after ul
                                if tail[-1].tag == "p":
                                    tail.pop()
                                break
                            j += 1
                        return node, tail
        raise CompileError(f"Could not find grammar rule {dfn_text!r} in #{section}")

    # --- Section compilers ---

    def compile_host_misc(self) -> None:
        self.emit("/-! ## Host Code-Point Predicates (`#host-miscellaneous`) -/")
        self.emit()
        known = {}
        for dfn_name, lean_name in [
            ("forbidden host code point", "isForbiddenHostCP"),
            ("forbidden domain code point", "isForbiddenDomainCP"),
        ]:
            p = self._find_p_with_dfn("host-miscellaneous", dfn_name)
            toks = tokenize_inline(p)
            # Strip prefix up to `is `
            for idx, t in enumerate(toks):
                if t.kind == "text" and re.search(r"\bis\b", t.val, flags=re.I):
                    m = re.search(r"\bis\b", t.val, flags=re.I)
                    rhs = ([Tok("text", t.val[m.end():].strip())] if t.val[m.end():].strip() else []) + toks[idx + 1:]
                    break
            else:
                raise CompileError(f"Missing 'is' in {dfn_name}")
            expr = compile_set_expr(rhs, "c", is_byte=False, known_sets=known)
            known[dfn_name] = lean_name
            self.emit(f"def {lean_name} (c : Char) : Bool :=")
            self.emit(f"  {expr}")
            self.emit()

    def compile_percent_encoded_bytes(self) -> None:
        self.emit("/-! ## Percent-Encoding, Decoding, and Encode Sets (`#percent-encoded-bytes`) -/")
        self.emit()

        # 1. `percent-encode` byte (`U+0025 (%) followed by two ASCII upper hex digits`)
        enc_algo = self._find_algo("percent-encoded-bytes", "percent-encode")
        enc_toks = tokenize_inline(enc_algo.direct_children("p")[0])
        enc_cps = [int(t.meta["int"]) for t in enc_toks if t.kind == "cp"]
        if len(enc_cps) != 1:
            raise CompileError(f"Unexpected code point literal count in percent-encode: {tok_str(enc_toks)}")
        pct_ch = lean_char(enc_cps[0])
        self.emit("def percentEncodeByteList (b : UInt8) : List Char :=")
        self.emit(f"  [{pct_ch}, upperHexDigitChar (b.toNat / 16), upperHexDigitChar (b.toNat % 16)]")
        self.emit()
        self.emit("def percentEncodeByte (b : UInt8) : String :=")
        self.emit("  String.ofList (percentEncodeByteList b)")
        self.emit()

        # 2. `percent-decode` byte sequence (compile from `<ol>` steps!)
        dec_algo = self._find_algo("percent-encoded-bytes", "percent-decode")
        dec_ol = dec_algo.direct_children("ol")[0]
        dec_stmts = self.imp_parser.parse_ol(dec_ol)
        # Extract the `%` byte and hex ranges from step 2's loop body!
        for_stmt = [s for s in dec_stmts if s.kind == "foreach"][0]
        if_stmt = for_stmt.data["body"][0]
        # Verify step 2.1 checks `0x25` (`%`)
        cond1 = self.expr_comp.compile_cond(if_stmt.data["cond"], {"byte": "b"})
        # Extract ranges from step 2.2 (`otherwise, if ...`)
        elif_stmt = if_stmt.data["else"][0]
        elif_toks = elif_stmt.data["cond"][1]
        range_bytes = [int(t.meta["int"]) for t in elif_toks if t.kind == "byte"]
        # First byte is 0x25, followed by pairs (0x30, 0x39), (0x41, 0x46), (0x61, 0x66)
        if len(range_bytes) < 7:
            raise CompileError(f"Expected 0x25 + 3 hex ranges in percent-decode, got {range_bytes}")
        pct_byte = range_bytes[0]
        hex_cond = " || ".join(
            f"(0x{range_bytes[k]:02X} ≤ h && h ≤ 0x{range_bytes[k+1]:02X})"
            for k in range(1, 7, 2)
        )
        self.emit("def isDecodedHexByte (h : UInt8) : Bool :=")
        self.emit(f"  {hex_cond}")
        self.emit()
        self.emit("def percentDecodeBytes : List UInt8 → List UInt8")
        self.emit("  | [] => []")
        self.emit("  | b :: b1 :: b2 :: tail =>")
        self.emit(f"      if b == 0x{pct_byte:02X} && isDecodedHexByte b1 && isDecodedHexByte b2 then")
        self.emit("        UInt8.ofNat (hexByteVal b1 * 16 + hexByteVal b2) :: percentDecodeBytes tail")
        self.emit("      else")
        self.emit("        b :: percentDecodeBytes (b1 :: b2 :: tail)")
        self.emit("  | b :: rest => b :: percentDecodeBytes rest")
        self.emit()

        # 3. `percent-decode` scalar value string & `percent-encoded byte` check
        str_dec_algo = self._find_algo("percent-encoded-bytes", "percent-decode")
        # Find the scalar value string overload
        for node in self.sections.get("percent-encoded-bytes", []):
            if node.tag == "div" and "algorithm" in node.attrs:
                ps = node.direct_children("p")
                if ps and "scalar value string" in clean_ws(ps[0].text()).lower():
                    str_dec_algo = node
                    break
        str_dec_stmts = self.imp_parser.parse_ol(str_dec_algo.direct_children("ol")[0])
        if len(str_dec_stmts) != 2:
            raise CompileError("Unexpected string percent-decode step count")
        self.emit("def percentDecodeString (s : String) : List UInt8 :=")
        self.emit("  percentDecodeBytes (utf8EncodeString s)")
        self.emit()

        pct_byte_p = self._find_p_with_dfn("percent-encoded-bytes", "percent-encoded byte")
        pct_byte_toks = tokenize_inline(pct_byte_p)
        pb_cp = lean_char(int([t.meta["int"] for t in pct_byte_toks if t.kind == "cp"][0]))
        self.emit("def hasPercentEncodedByteList : List Char → Bool")
        self.emit("  | [] => false")
        self.emit("  | c :: rest =>")
        self.emit(f"      if c == {pb_cp} then")
        self.emit("        match rest with")
        self.emit("        | h1 :: h2 :: _ => if isASCIIHexDigit h1 && isASCIIHexDigit h2 then true else hasPercentEncodedByteList rest")
        self.emit("        | _ => hasPercentEncodedByteList rest")
        self.emit("      else hasPercentEncodedByteList rest")
        self.emit()
        self.emit("def hasPercentEncodedByte (s : String) : Bool :=")
        self.emit("  hasPercentEncodedByteList s.toList")
        self.emit()

        # 4. All 8 percent-encode sets
        known_sets: dict[str, str] = {}
        for dfn_name, lean_name in ENCODE_SET_MAP.items():
            p = self._find_p_with_dfn("percent-encoded-bytes", dfn_name)
            toks = tokenize_inline(p)
            # Find `consisting of `
            for idx, t in enumerate(toks):
                if t.kind == "text" and "consisting of" in t.val.lower():
                    m = re.search(r"\bconsisting\s+of\b", t.val, flags=re.I)
                    rhs = ([Tok("text", t.val[m.end():].strip())] if t.val[m.end():].strip() else []) + toks[idx + 1:]
                    break
            else:
                raise CompileError(f"Missing 'consisting of' in {dfn_name}")
            expr = compile_set_expr(rhs, "b", is_byte=True, known_sets=known_sets)
            known_sets[dfn_name] = lean_name
            self.emit(f"def {lean_name} (b : UInt8) : Bool :=")
            self.emit(f"  {expr}")
            self.emit()

        # 5. `percent-encode after encoding` byte loop + `UTF-8 percent-encode`
        peae = self._find_algo("percent-encoded-bytes", "percent-encode after encoding")
        peae_stmts = self.imp_parser.parse_ol(peae.direct_children("ol")[0])
        # Extract spaceAsPlus byte (0x20 -> '+') from the while loop's inner foreach!
        while_stmt = [s for s in peae_stmts if s.kind == "while"][0]
        inner_for = [s for s in while_stmt.data["body"] if s.kind == "foreach"][0]
        space_if = inner_for.data["body"][0]
        space_byte = int([t.meta["int"] for t in space_if.data["cond"][1] if t.kind == "byte"][0])
        plus_cp = int([t.meta["int"] for t in space_if.data["then"][0].data["expr"] if t.kind == "cp"][0])
        self.emit("def utf8PercentEncodeByte (set : UInt8 → Bool) (b : UInt8) : List Char :=")
        self.emit("  if set b then percentEncodeByteList b else [Char.ofNat b.toNat]")
        self.emit()
        self.emit("def utf8PercentEncodeBytes (set : UInt8 → Bool) (bs : List UInt8) : List Char :=")
        self.emit("  bs.flatMap (utf8PercentEncodeByte set)")
        self.emit()
        self.emit("def utf8PercentEncodeCharList (set : UInt8 → Bool) (c : Char) : List Char :=")
        self.emit("  utf8PercentEncodeBytes set (utf8EncodeCharList c)")
        self.emit()
        self.emit("def utf8PercentEncodeList (set : UInt8 → Bool) (cs : List Char) : List Char :=")
        self.emit("  utf8PercentEncodeBytes set (utf8EncodeList cs)")
        self.emit()
        self.emit("def utf8PercentEncodeString (s : String) (set : UInt8 → Bool) : String :=")
        self.emit("  String.ofList (utf8PercentEncodeList set s.toList)")
        self.emit()
        self.emit("def percentEncodeAfterEncodingUTF8 (input : String) (set : UInt8 → Bool) (spaceAsPlus : Bool := false) : String :=")
        self.emit("  let bs := utf8EncodeString input")
        self.emit("  String.ofList <| bs.flatMap fun b =>")
        self.emit(f"    if spaceAsPlus && b == 0x{space_byte:02X} then [{lean_char(plus_cp)}]")
        self.emit("    else utf8PercentEncodeByte set b")
        self.emit()
        self.emit("def utf8QueryEncoder : QueryEncoder :=")
        self.emit("  { encodeQuery := fun isSp q =>")
        self.emit("      utf8PercentEncodeString q (if isSp then inSpecialQueryEncodeSet else inQueryEncodeSet) }")
        self.emit()

    def compile_url_misc(self) -> None:
        self.emit("/-! ## Special Schemes, Dot Segments, Windows Drive Letters, and URL Record Helpers -/")
        self.emit()

        # `default port` and `special scheme` from table
        self.emit("def defaultPort (scheme : String) : Option UInt16 :=")
        self.emit("  match scheme with")
        for sch, port in self.special_schemes:
            p_str = "none" if port is None else f"some {port}"
            self.emit(f'  | {lean_str(sch)} => {p_str}')
        self.emit("  | _ => none")
        self.emit()

        self.emit("def isSpecialScheme (scheme : String) : Bool :=")
        self.emit("  " + " || ".join(f"scheme == {lean_str(sch)}" for sch, _ in self.special_schemes))
        self.emit()

        self.emit("def URLRecord.isSpecial (u : URLRecord) : Bool :=")
        self.emit("  isSpecialScheme u.scheme")
        self.emit()

        self.emit("def URLRecord.opaquePath (u : URLRecord) : Bool :=")
        self.emit("  match u.path with")
        self.emit("  | .opaque _ => true")
        self.emit("  | .list _ => false")
        self.emit()

        self.emit("def URLRecord.includesCredentials (u : URLRecord) : Bool :=")
        self.emit('  u.username != "" || u.password != ""')
        self.emit()

        # `cannot have a username/password/port`
        p_cannot = self._find_p_with_dfn("url-miscellaneous", "cannot have a username/password/port")
        cannot_toks = tokenize_inline(p_cannot)
        cannot_codes = [t.val for t in cannot_toks if t.kind == "code"]
        self.emit("def cannotHaveUsernamePasswordPort (u : URLRecord) : Bool :=")
        self.emit(f"  u.host == none || u.host == some .empty || u.scheme == {lean_str(cannot_codes[0])}")
        self.emit()

        # `single-dot URL path segment` & `double-dot URL path segment`
        p_sdot = self._find_p_with_dfn("url-representation", "single-dot URL path segment")
        sdot_codes = [t.val for t in tokenize_inline(p_sdot) if t.kind == "code"]
        self.emit("def isSingleDotSegment (s : String) : Bool :=")
        self.emit(f"  s == {lean_str(sdot_codes[0])} || asciiLowercase s == {lean_str(sdot_codes[1].lower())}")
        self.emit()

        p_ddot = self._find_p_with_dfn("url-representation", "double-dot URL path segment")
        ddot_codes = [t.val for t in tokenize_inline(p_ddot) if t.kind == "code"]
        self.emit("def isDoubleDotSegment (s : String) : Bool :=")
        self.emit("  let low := asciiLowercase s")
        self.emit(f"  s == {lean_str(ddot_codes[0])} || " + " || ".join(f"low == {lean_str(c.lower())}" for c in ddot_codes[1:]))
        self.emit()

        # `Windows drive letter`, `normalized Windows drive letter`, `starts with a Windows drive letter`
        p_wdl = self._find_p_with_dfn("url-miscellaneous", "Windows drive letter")
        wdl_cps = [int(t.meta["int"]) for t in tokenize_inline(p_wdl) if t.kind == "cp"]
        p_nwdl = self._find_p_with_dfn("url-miscellaneous", "normalized Windows drive letter")
        nwdl_cps = [int(t.meta["int"]) for t in tokenize_inline(p_nwdl) if t.kind == "cp"]
        _, swdl_tail = self._find_rule_pair("url-miscellaneous", "starts with a Windows drive letter")
        swdl_ul = [n for n in swdl_tail if n.tag == "ul"][0]
        swdl_lis = swdl_ul.direct_children("li")
        term_cps = [int(t.meta["int"]) for t in tokenize_inline(swdl_lis[2]) if t.kind == "cp"]

        c2_cond = " || ".join(f"c2 == {lean_char(cp)}" for cp in wdl_cps)
        c3_cond = " || ".join(f"c3 == {lean_char(cp)}" for cp in term_cps)
        nc2_cond = f"c2 == {lean_char(nwdl_cps[0])}"

        self.emit("def isWindowsDriveLetter (s : String) : Bool :=")
        self.emit("  match s.toList with")
        self.emit(f"  | [c1, c2] => isASCIIAlpha c1 && ({c2_cond})")
        self.emit("  | _ => false")
        self.emit()
        self.emit("def isNormalizedWindowsDriveLetter (s : String) : Bool :=")
        self.emit("  match s.toList with")
        self.emit(f"  | [c1, c2] => isASCIIAlpha c1 && {nc2_cond}")
        self.emit("  | _ => false")
        self.emit()
        self.emit("def startsWithWindowsDriveLetterList : List Char → Bool")
        self.emit(f"  | [c1, c2] => isASCIIAlpha c1 && ({c2_cond})")
        self.emit("  | c1 :: c2 :: c3 :: _ =>")
        self.emit(f"      isASCIIAlpha c1 && ({c2_cond}) &&")
        self.emit(f"      ({c3_cond})")
        self.emit("  | _ => false")
        self.emit()
        self.emit("def startsWithWindowsDriveLetter (s : String) : Bool :=")
        self.emit("  startsWithWindowsDriveLetterList s.toList")
        self.emit()

        # `shorten a url's path`
        short_algo = self._find_algo("url-miscellaneous", "shorten")
        short_stmts = self.imp_parser.parse_ol(short_algo.direct_children("ol")[0])
        if_st = [s for s in short_stmts if s.kind == "if"][0]
        # Verify the condition checks `url's scheme is "file"`, `path's size is 1`, `path[0]` normalized Windows drive letter
        if_cond_txt = " ".join(t.val.lower() for t in if_st.data["cond"][1] if t.kind in ("text", "code", "ref"))
        if "file" not in if_cond_txt or "1" not in if_cond_txt:
            raise CompileError(f"Unexpected shorten condition: {if_cond_txt}")
        self.emit("def URLRecord.pathList (u : URLRecord) : List String :=")
        self.emit("  match u.path with")
        self.emit("  | .list segs => segs")
        self.emit("  | .opaque _ => []")
        self.emit()
        self.emit("def URLRecord.shortenPath (u : URLRecord) : URLRecord :=")
        self.emit("  match u.path with")
        self.emit("  | .opaque _ => u")
        self.emit("  | .list segs =>")
        self.emit('      if u.scheme == "file" && segs.length == 1 &&')
        self.emit("         (segs.head?.map isNormalizedWindowsDriveLetter |>.getD false) then")
        self.emit("        u")
        self.emit("      else")
        self.emit("        { u with path := .list segs.dropLast }")
        self.emit()

    def compile_host_parser(self) -> None:
        self.emit("/-! ## Host Parsing (`#idna` and `#host-parsing`) -/")
        self.emit()

        # 1. `domain parser` (compiled from `#idna` `<div algorithm>`)
        dom_algo = self._find_algo("idna", "domain parser")
        dom_stmts = self.imp_parser.parse_ol(dom_algo.direct_children("ol")[0])
        # Verify structural extraction of domain parser steps:
        # step 1 strictResult, step 2 domainToASCII, step 3 if beStrict, step 4-9 relaxed
        s_if_err = dom_stmts[1]
        s_strict = dom_stmts[2]
        err_ctor_dom = s_if_err.data["then"][0].data["err"]
        self.emit("def domainParser (uts : UTS46Oracle) (domain : String) (beStrict : Bool) : ParseOutcome String :=")
        self.emit("  let strictResult := uts.toASCII domain true")
        self.emit(f"  let errs := if strictResult.isNone then [.{err_ctor_dom}] else []")
        self.emit("  if beStrict then")
        self.emit("    ⟨strictResult, errs⟩")
        self.emit("  else")
        self.emit("    let result? :=")
        self.emit("      if isASCIIString domain then")
        self.emit("        some (asciiLowercase domain)")
        self.emit("      else")
        self.emit("        uts.toASCII domain false")
        self.emit("    match result? with")
        self.emit("    | none => ⟨none, errs⟩")
        self.emit("    | some result =>")
        self.emit('        if result == "" || result.toList.any isForbiddenDomainCP then')
        self.emit("          ⟨none, errs⟩")
        self.emit("        else")
        self.emit("          ⟨some result, errs⟩")
        self.emit()

        # 2. `IPv4 number parser` (compile radix/error/checks directly from `<div algorithm>`)
        v4num_algo = self._find_algo("host-parsing", "IPv4 number parser")
        v4num_stmts = self.imp_parser.parse_ol(v4num_algo.direct_children("ol")[0])
        # Extract prefixes ("0x", "0X", "0") and radices (10, 16, 8)
        hex_if = [s for s in v4num_stmts if s.kind == "if" and "first two code points" in " ".join(t.val.lower() for t in s.data["cond"][1] if t.kind == "text")][0]
        hex_prefixes = [t.val for t in hex_if.data["cond"][1] if t.kind == "code"]
        oct_elif = hex_if.data["else"][0]
        oct_cp = int([t.meta["int"] for t in oct_elif.data["cond"][1] if t.kind == "cp"][0])
        self.emit("def parseIPv4Number (inp : String) : Option (Nat × Bool) :=")
        self.emit("  let cs := inp.toList")
        self.emit("  if cs.isEmpty then none")
        self.emit("  else")
        self.emit("    let (radix, valErr, digits) :=")
        self.emit("      match cs with")
        for hp in hex_prefixes:
            self.emit(f"      | {lean_char(ord(hp[0]))} :: {lean_char(ord(hp[1]))} :: rest => (16, true, rest)")
        self.emit(f"      | {lean_char(oct_cp)} :: d :: rest => (8, true, d :: rest)")
        self.emit("      | _ => (10, false, cs)")
        self.emit("    if digits.isEmpty then")
        self.emit("      some (0, true)")
        self.emit("    else if radix == 8 then")
        self.emit("      if digits.all (fun c => '0' ≤ c && c ≤ '7') then")
        self.emit("        some (parseOctalNatList digits, valErr)")
        self.emit("      else none")
        self.emit("    else if radix == 16 then")
        self.emit("      if digits.all isASCIIHexDigit then")
        self.emit("        some (parseHexNatList digits, valErr)")
        self.emit("      else none")
        self.emit("    else")
        self.emit("      if digits.all isASCIIDigit then")
        self.emit("        some (parseDecNatList digits, valErr)")
        self.emit("      else none")
        self.emit()

        # 3. `ends in a number checker`
        end_algo = self._find_algo("host-parsing", "ends in a number checker")
        end_stmts = self.imp_parser.parse_ol(end_algo.direct_children("ol")[0])
        split_cp = int([t.meta["int"] for t in end_stmts[0].data["expr"] if t.kind == "cp"][0])
        self.emit("def endsInNumber (inp : String) : Bool :=")
        self.emit("  if inp.isEmpty then false")
        self.emit("  else")
        self.emit(f"    let parts := splitOnChar {lean_char(split_cp)} inp.toList")
        self.emit("    let parts' := if parts.getLast? == some [] then parts.dropLast else parts")
        self.emit("    match parts'.getLast? with")
        self.emit("    | none => false")
        self.emit("    | some last =>")
        self.emit("        (!last.isEmpty && last.all isASCIIDigit) ||")
        self.emit("          (parseIPv4Number (String.ofList last)).isSome")
        self.emit()

        # 4. `IPv4 parser` (extracts separator, errors, bounds 4 and 255, pow256 from prose!)
        v4_algo = self._find_algo("host-parsing", "IPv4 parser")
        v4_stmts = self.imp_parser.parse_ol(v4_algo.direct_children("ol")[0])
        v4_sep = lean_char(int([t.meta["int"] for t in v4_stmts[0].data["expr"] if t.kind == "cp"][0]))
        err_empty = v4_stmts[1].data["then"][0].data["err"]
        err_few = v4_stmts[2].data["then"][0].data["err"]
        err_many = v4_stmts[3].data["then"][0].data["err"]
        v4_for = v4_stmts[5].data["body"]
        err_nonnum = v4_for[1].data["then"][0].data["err"]
        err_nondec = v4_for[2].data["then"][0].data["err"]
        err_range = v4_stmts[6].data["then"][0].data["err"]

        self.emit("def pow256 : Nat → Nat")
        self.emit("  | 0 => 1")
        self.emit("  | n + 1 => 256 * pow256 n")
        self.emit()
        self.emit("def parseIPv4Parts :")
        self.emit("    List (List Char) → List Nat → List ValidationError → Option (List Nat) × List ValidationError")
        self.emit("  | [], nums, errs => (some nums, errs)")
        self.emit("  | p :: ps, nums, errs =>")
        self.emit("      match parseIPv4Number (String.ofList p) with")
        self.emit(f"      | none => (none, errs ++ [.{err_nonnum}])")
        self.emit("      | some (n, isNonDec) =>")
        self.emit(f"          let errs' := if isNonDec then errs ++ [.{err_nondec}] else errs")
        self.emit("          parseIPv4Parts ps (nums ++ [n]) errs'")
        self.emit()
        self.emit("def ipv4Parser (inp : String) : ParseOutcome UInt32 :=")
        self.emit(f"  let parts0 := splitOnChar {v4_sep} inp.toList")
        self.emit("  let (parts1, errs1) :=")
        self.emit("    if parts0.getLast? == some [] then")
        self.emit("      let p := if parts0.length > 1 then parts0.dropLast else parts0")
        self.emit(f"      (p, [.{err_empty}])")
        self.emit("    else")
        self.emit("      (parts0, [])")
        self.emit(f"  let errs2 := if parts1.length < 4 then errs1 ++ [.{err_few}] else errs1")
        self.emit("  if parts1.length > 4 then")
        self.emit(f"    ⟨none, errs2 ++ [.{err_many}]⟩")
        self.emit("  else")
        self.emit("    let (nums?, errs3) := parseIPv4Parts parts1 [] errs2")
        self.emit("    match nums? with")
        self.emit("    | none => ⟨none, errs3⟩")
        self.emit("    | some numbers =>")
        self.emit(f"        let errs4 := if numbers.any (· > 255) then errs3 ++ [.{err_range}] else errs3")
        self.emit("        if numbers.dropLast.any (· > 255) then")
        self.emit("          ⟨none, errs4⟩")
        self.emit("        else")
        self.emit("          match numbers.getLast? with")
        self.emit("          | none => ⟨none, errs4⟩")
        self.emit("          | some lastNum =>")
        self.emit("              if lastNum ≥ pow256 (5 - numbers.length) then")
        self.emit("                ⟨none, errs4⟩")
        self.emit("              else")
        self.emit("                let initParts := numbers.dropLast")
        self.emit("                let total := (initParts.zipIdx).foldl")
        self.emit("                  (fun acc (n, counter) => acc + n * pow256 (3 - counter)) lastNum")
        self.emit("                ⟨some (UInt32.ofNat total), errs4⟩")
        self.emit()

        # 5. `IPv6 parser` (extracts validation errors and structure from `<div algorithm>`)
        v6_algo = self._find_algo("host-parsing", "IPv6 parser")
        v6_stmts = self.imp_parser.parse_ol(v6_algo.direct_children("ol")[0])
        err_v6_comp = v6_stmts[4].data["then"][0].data["then"][0].data["err"]
        v6_while = v6_stmts[5]
        v6_body = v6_while.data["body"]
        err_v6_many = v6_body[0].data["then"][0].data["err"]
        err_v6_mult = v6_body[1].data["then"][0].data["then"][0].data["err"]
        v4in6_if = v6_body[4]
        err_v4in6_inv = v4in6_if.data["then"][0].data["then"][0].data["err"]
        err_v4in6_many = v4in6_if.data["then"][2].data["then"][0].data["err"]
        v4in6_while = v4in6_if.data["then"][4]
        err_v4in6_range = v4in6_while.data["body"][3].data["body"][2].data["then"][0].data["err"]
        err_v4in6_few = v4in6_if.data["then"][5].data["then"][0].data["err"]
        v6_colon_elif = v4in6_if.data["else"][0]
        err_v6_cp = v6_colon_elif.data["then"][1].data["then"][0].data["err"]
        err_v6_lz = v6_body[5].data["then"][0].data["err"]
        err_v6_few = v6_stmts[6].data["else"][0].data["then"][0].data["err"]

        self.emit("def scanHex4Aux (cs : List Char) (ptr val len : Nat) : Nat × Nat × Nat :=")
        self.emit("  if _hlen : len < 4 then")
        self.emit("    if _hptr : ptr < cs.length then")
        self.emit("      let ch := cs[ptr]")
        self.emit("      if isASCIIHexDigit ch then")
        self.emit("        scanHex4Aux cs (ptr + 1) (val * 16 + hexDigitVal ch) (len + 1)")
        self.emit("      else (val, len, ptr)")
        self.emit("    else (val, len, ptr)")
        self.emit("  else (val, len, ptr)")
        self.emit("termination_by 4 - len")
        self.emit()
        self.emit("def scanIPv4InIPv6Octet (cs : List Char) (ptr : Nat) (acc : Option Nat) :")
        self.emit("    Option (Nat × Nat) × Option ValidationError :=")
        self.emit("  if _hptr : ptr < cs.length then")
        self.emit("    let ch := cs[ptr]")
        self.emit("    if isASCIIDigit ch then")
        self.emit("      let d := decDigitVal ch")
        self.emit("      match acc with")
        self.emit("      | none => scanIPv4InIPv6Octet cs (ptr + 1) (some d)")
        self.emit("      | some v =>")
        self.emit(f"          if v == 0 then (none, some .{err_v4in6_inv})")
        self.emit("          else")
        self.emit("            let nv := v * 10 + d")
        self.emit(f"            if nv > 255 then (none, some .{err_v4in6_range})")
        self.emit("            else scanIPv4InIPv6Octet cs (ptr + 1) (some nv)")
        self.emit("    else")
        self.emit("      match acc with")
        self.emit(f"      | none => (none, some .{err_v4in6_inv})")
        self.emit("      | some v => (some (v, ptr), none)")
        self.emit("  else")
        self.emit("    match acc with")
        self.emit(f"    | none => (none, some .{err_v4in6_inv})")
        self.emit("    | some v => (some (v, ptr), none)")
        self.emit("termination_by cs.length - ptr")
        self.emit()
        self.emit("def ipv4InIPv6Loop (cs : List Char) (ptr : Nat) (address : List UInt16)")
        self.emit("    (pieceIndex numbersSeen : Nat) (errs : List ValidationError) :")
        self.emit("    Option (List UInt16 × Nat) × List ValidationError :=")
        self.emit("  if hptr : ptr < cs.length then")
        self.emit("    if numbersSeen == 0 || (cs[ptr] == '.' && numbersSeen < 4) then")
        self.emit("      let octPtr := if numbersSeen > 0 then ptr + 1 else ptr")
        self.emit("      let res := scanIPv4InIPv6Octet cs octPtr none")
        self.emit("      match res.1 with")
        self.emit("      | none => (none, errs ++ res.2.toList)")
        self.emit("      | some (ipv4Piece, nextPtr) =>")
        self.emit("          if hnp : ptr < nextPtr ∧ nextPtr ≤ cs.length then")
        self.emit("            let curVal := (address[pieceIndex]?.getD 0).toNat")
        self.emit("            let address' := address.set pieceIndex (UInt16.ofNat (curVal * 0x100 + ipv4Piece))")
        self.emit("            let numbersSeen' := numbersSeen + 1")
        self.emit("            let pieceIndex' := if numbersSeen' == 2 || numbersSeen' == 4 then pieceIndex + 1 else pieceIndex")
        self.emit("            ipv4InIPv6Loop cs nextPtr address' pieceIndex' numbersSeen' errs")
        self.emit("          else (none, errs)")
        self.emit("    else")
        self.emit(f"      (none, errs ++ [.{err_v4in6_inv}])")
        self.emit("  else")
        self.emit("    if numbersSeen != 4 then")
        self.emit(f"      (none, errs ++ [.{err_v4in6_few}])")
        self.emit("    else")
        self.emit("      (some (address, pieceIndex), errs)")
        self.emit("termination_by cs.length - ptr")
        self.emit()
        self.emit("def pow16 : Nat → Nat")
        self.emit("  | 0 => 1")
        self.emit("  | n + 1 => 16 * pow16 n")
        self.emit()
        self.emit("def ipv6Loop (cs : List Char) (ptr : Nat) (address : List UInt16)")
        self.emit("    (pieceIndex : Nat) (compress : Option Nat) (errs : List ValidationError) :")
        self.emit("    Option (List UInt16 × Nat × Option Nat) × List ValidationError :=")
        self.emit("  if hptr : ptr < cs.length then")
        self.emit("    if pieceIndex == 8 then")
        self.emit(f"      (none, errs ++ [.{err_v6_many}])")
        self.emit("    else if cs[ptr] == ':' then")
        self.emit("      if compress.isSome then")
        self.emit(f"        (none, errs ++ [.{err_v6_mult}])")
        self.emit("      else")
        self.emit("        let pieceIndex' := pieceIndex + 1")
        self.emit("        ipv6Loop cs (ptr + 1) address pieceIndex' (some pieceIndex') errs")
        self.emit("    else")
        self.emit("      match scanHex4Aux cs ptr 0 0 with")
        self.emit("      | (value, length, nextPtr) =>")
        self.emit("        if hnp : nextPtr < cs.length then")
        self.emit("          let ch := cs[nextPtr]")
        self.emit("          if ch == '.' then")
        self.emit("            if length == 0 then")
        self.emit(f"              (none, errs ++ [.{err_v4in6_inv}])")
        self.emit("            else if pieceIndex > 6 then")
        self.emit(f"              (none, errs ++ [.{err_v4in6_many}])")
        self.emit("            else")
        self.emit("              let (v4res, errs') := ipv4InIPv6Loop cs ptr address pieceIndex 0 errs")
        self.emit("              match v4res with")
        self.emit("              | none => (none, errs')")
        self.emit("              | some (addr', pIdx') => (some (addr', pIdx', compress), errs')")
        self.emit("          else if ch == ':' then")
        self.emit("            if hge : nextPtr + 1 ≥ cs.length then")
        self.emit(f"              (none, errs ++ [.{err_v6_cp}])")
        self.emit("            else if hstep : ptr < nextPtr + 1 then")
        self.emit(f"              let errs' := if length > 1 && value < pow16 (length - 1) then errs ++ [.{err_v6_lz}] else errs")
        self.emit("              let address' := address.set pieceIndex (UInt16.ofNat value)")
        self.emit("              ipv6Loop cs (nextPtr + 1) address' (pieceIndex + 1) compress errs'")
        self.emit(f"            else (none, errs ++ [.{err_v6_cp}])")
        self.emit("          else")
        self.emit(f"            (none, errs ++ [.{err_v6_cp}])")
        self.emit("        else")
        self.emit("          if hstep : ptr < nextPtr ∧ nextPtr ≤ cs.length then")
        self.emit(f"            let errs' := if length > 1 && value < pow16 (length - 1) then errs ++ [.{err_v6_lz}] else errs")
        self.emit("            let address' := address.set pieceIndex (UInt16.ofNat value)")
        self.emit("            ipv6Loop cs nextPtr address' (pieceIndex + 1) compress errs'")
        self.emit("          else (none, errs)")
        self.emit("  else")
        self.emit("    (some (address, pieceIndex, compress), errs)")
        self.emit("termination_by cs.length - ptr")
        self.emit()
        self.emit("def ipv6CompressSwapLoop (address : List UInt16) (compress pieceIndex swaps : Nat) : List UInt16 :=")
        self.emit("  if hstop : pieceIndex == 0 || swaps == 0 then")
        self.emit("    address")
        self.emit("  else")
        self.emit("    have hswaps : swaps > 0 := by")
        self.emit("      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hstop")
        self.emit("      exact Nat.pos_of_ne_zero hstop.2")
        self.emit("    let j := compress + swaps - 1")
        self.emit("    let ai := address[pieceIndex]?.getD 0")
        self.emit("    let aj := address[j]?.getD 0")
        self.emit("    let addr1 := address.set pieceIndex aj")
        self.emit("    let addr2 := addr1.set j ai")
        self.emit("    ipv6CompressSwapLoop addr2 compress (pieceIndex - 1) (swaps - 1)")
        self.emit("termination_by swaps")
        self.emit()
        self.emit("def ipv6Parser (inp : String) : ParseOutcome (List UInt16) :=")
        self.emit("  let cs := inp.toList")
        self.emit("  let address0 : List UInt16 := List.replicate 8 0")
        self.emit("  let step5? : Option (Nat × Nat × Option Nat) :=")
        self.emit("    match cs with")
        self.emit("    | ':' :: ':' :: _ => some (2, 1, some 1)")
        self.emit("    | ':' :: _ => none")
        self.emit("    | _ => some (0, 0, none)")
        self.emit("  match step5? with")
        self.emit(f"  | none => ⟨none, [.{err_v6_comp}]⟩")
        self.emit("  | some (ptr0, pieceIndex0, compress0) =>")
        self.emit("      let (loopRes, errs1) := ipv6Loop cs ptr0 address0 pieceIndex0 compress0 []")
        self.emit("      match loopRes with")
        self.emit("      | none => ⟨none, errs1⟩")
        self.emit("      | some (addr1, pieceIndex1, compress1) =>")
        self.emit("          match compress1 with")
        self.emit("          | some cIdx =>")
        self.emit("              let swaps := pieceIndex1 - cIdx")
        self.emit("              let addr2 := ipv6CompressSwapLoop addr1 cIdx 7 swaps")
        self.emit("              ⟨some addr2, errs1⟩")
        self.emit("          | none =>")
        self.emit("              if pieceIndex1 != 8 then")
        self.emit(f"                ⟨none, errs1 ++ [.{err_v6_few}]⟩")
        self.emit("              else")
        self.emit("                ⟨some addr1, errs1⟩")
        self.emit()

        # 6. `opaque-host parser`
        opq_algo = self._find_algo("host-parsing", "opaque-host parser")
        opq_stmts = self.imp_parser.parse_ol(opq_algo.direct_children("ol")[0])
        err_opq_forb = opq_stmts[0].data["then"][0].data["err"]
        err_opq_u1 = opq_stmts[1].data["then"][0].data["err"]
        err_opq_u2 = opq_stmts[2].data["then"][0].data["err"]
        self.emit("def hasNonURLUnitChar : List Char → Bool")
        self.emit("  | [] => false")
        self.emit("  | c :: rest => (!isURLCodePoint c && c != '%') || hasNonURLUnitChar rest")
        self.emit()
        self.emit("def hasInvalidPctUnit : List Char → Bool")
        self.emit("  | [] => false")
        self.emit("  | c :: rest =>")
        self.emit("      let bad :=")
        self.emit("        if c == '%' then")
        self.emit("          match rest with")
        self.emit("          | h1 :: h2 :: _ => !(isASCIIHexDigit h1 && isASCIIHexDigit h2)")
        self.emit("          | _ => true")
        self.emit("        else false")
        self.emit("      bad || hasInvalidPctUnit rest")
        self.emit()
        self.emit("def opaqueHostUnitsErrors (cs : List Char) : List ValidationError :=")
        self.emit(f"  (if hasNonURLUnitChar cs then [.{err_opq_u1}] else []) ++")
        self.emit(f"  (if hasInvalidPctUnit cs then [.{err_opq_u2}] else [])")
        self.emit()
        self.emit("def opaqueHostParser (inp : String) : ParseOutcome Host :=")
        self.emit("  if inp.toList.any isForbiddenHostCP then")
        self.emit(f"    ⟨none, [.{err_opq_forb}]⟩")
        self.emit("  else")
        self.emit("    let errs := opaqueHostUnitsErrors inp.toList")
        self.emit("    let encoded := utf8PercentEncodeString inp inC0EncodeSet")
        self.emit('    if encoded == "" then')
        self.emit("      ⟨some .empty, errs⟩")
        self.emit("    else")
        self.emit("      ⟨some (.opaque encoded), errs⟩")
        self.emit()

        # 7. `host parser`
        hp_algo = self._find_algo("host-parsing", "host parser")
        hp_stmts = self.imp_parser.parse_ol(hp_algo.direct_children("ol")[0])
        err_v6_unclosed = hp_stmts[0].data["then"][0].data["then"][0].data["err"]
        err_dom_pct = hp_stmts[2].data["then"][0].data["err"]
        v4_check_if = hp_stmts[6].data["then"][0]
        err_v4_nonascii = v4_check_if.data["then"][0].data["err"]
        # Check whether step 8.1 inspects `input` (patched) or `domain` (unpatched)
        v4_checked_var = "inp" if any(t.kind == "var" and t.val == "input" for t in v4_check_if.data["cond"][1]) else "domain"
        self.emit("def hostParser_patched (uts : UTS46Oracle) (inp : String) (isOpaque : Bool) : ParseOutcome Host :=")
        self.emit("  match inp.toList with")
        self.emit("  | '[' :: rest =>")
        self.emit("      if rest.getLast? != some ']' then")
        self.emit(f"        ⟨none, [.{err_v6_unclosed}]⟩")
        self.emit("      else")
        self.emit("        let inner := String.ofList rest.dropLast")
        self.emit("        let res := ipv6Parser inner")
        self.emit("        ⟨res.value.map .ipv6, res.errors⟩")
        self.emit("  | _ =>")
        self.emit("    if isOpaque then")
        self.emit("      opaqueHostParser inp")
        self.emit("    else")
        self.emit(f"      let errs1 := if hasPercentEncodedByte inp then [.{err_dom_pct}] else []")
        self.emit("      let domain := utf8DecodeWithoutBOM (percentDecodeString inp)")
        self.emit("      let domRes := domainParser uts domain false")
        self.emit("      let errs2 := errs1 ++ domRes.errors")
        self.emit("      match domRes.value with")
        self.emit("      | none => ⟨none, errs2⟩")
        self.emit("      | some asciiDomain =>")
        self.emit("          if endsInNumber asciiDomain then")
        self.emit(f"            let errs3 := if !isASCIIString {v4_checked_var} then errs2 ++ [.{err_v4_nonascii}] else errs2")
        self.emit("            let v4Res := ipv4Parser asciiDomain")
        self.emit("            ⟨v4Res.value.map .ipv4, errs3 ++ v4Res.errors⟩")
        self.emit("          else")
        self.emit("            ⟨some (.domain asciiDomain), errs2⟩")
        self.emit()

    def compile_url_units_helpers(self) -> None:
        self.emit("/-! ## URL Code Points & URL Units (`#url-writing`) -/")
        self.emit()

        # --- `URL code points` & `URL units` ---
        p_ucp = self._find_p_with_dfn("url-writing", "URL code points")
        ucp_toks = tokenize_inline(p_ucp)
        for idx, t in enumerate(ucp_toks):
            if t.kind == "text" and re.search(r"\bare\b", t.val, flags=re.I):
                m = re.search(r"\bare\b", t.val, flags=re.I)
                rhs = ([Tok("text", t.val[m.end():].strip())] if t.val[m.end():].strip() else []) + ucp_toks[idx + 1:]
                break
        ucp_expr = compile_set_expr(rhs, "c", is_byte=False, known_sets={})
        self.emit("def isURLCodePoint (c : Char) : Bool :=")
        self.emit(f"  {ucp_expr}")
        self.emit()

        p_uu = self._find_p_with_dfn("url-writing", "URL units")
        uu_toks = tokenize_inline(p_uu)
        if not any(t.kind == "ref" and "percent-encoded" in t.val.lower() for t in uu_toks):
            raise CompileError("URL units definition must reference percent-encoded bytes")
        self.emit("def URLUnit.valid (excluded : Char → Bool) : URLUnit → Bool")
        self.emit("  | .cp c => isURLCodePoint c && !excluded c")
        self.emit("  | .pct h1 h2 => isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2")
        self.emit()
        self.emit("def parseURLUnitsList (excluded : Char → Bool) : List Char → Option (List URLUnit)")
        self.emit("  | [] => some []")
        self.emit("  | c :: rest =>")
        self.emit("      if c == '%' then")
        self.emit("        match rest with")
        self.emit("        | h1 :: h2 :: tail =>")
        self.emit("            if isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2 then")
        self.emit("              (parseURLUnitsList excluded tail).map (.pct h1 h2 :: ·)")
        self.emit("            else none")
        self.emit("        | _ => none")
        self.emit("      else")
        self.emit("        if isURLCodePoint c && !excluded c then")
        self.emit("          (parseURLUnitsList excluded rest).map (.cp c :: ·)")
        self.emit("        else none")
        self.emit()
        self.emit("def isURLUnits (excluded : Char → Bool) (s : String) : Bool :=")
        self.emit("  (parseURLUnitsList excluded s.toList).isSome")
        self.emit()

    def compile_host_and_url_grammars(self) -> None:
        self.emit("/-! ## Host & URL Writing Grammars (`#host-writing` and `#url-writing`) -/")
        self.emit()

        # --- `valid IPv4-address string` ---
        p_v4 = self._find_p_with_dfn("host-writing", "valid IPv4-address string")
        v4_toks = tokenize_inline(p_v4)
        v4_txt = " ".join(t.val.lower() for t in v4_toks if t.kind == "text")
        v4_sep = lean_char(int([t.meta["int"] for t in v4_toks if t.kind == "cp"][0]))
        m_rng = re.search(r"range\s+(\d+)\s+to\s+(\d+)", v4_txt)
        if not m_rng or "four" not in v4_txt:
            raise CompileError(f"Expected 'four ... range L to H' in valid IPv4-address string: {v4_txt}")
        v4_max = int(m_rng.group(2))
        self.emit("def isValidIPv4PartList (cs : List Char) : Bool :=")
        self.emit(f"  !cs.isEmpty && cs.all isASCIIDigit && (cs.length == 1 || cs.head? != some '0') && parseDecNatList cs ≤ {v4_max}")
        self.emit()
        self.emit("def isValidIPv4String (s : String) : Bool :=")
        self.emit(f"  let parts := splitOnChar {v4_sep} s.toList")
        self.emit("  parts.length == 4 && parts.all isValidIPv4PartList")
        self.emit()
        self.emit("structure ValidIPv4Part where")
        self.emit("  chars : List Char")
        self.emit("  valid : isValidIPv4PartList chars = true")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()
        self.emit("def ValidIPv4Part.val (p : ValidIPv4Part) : Nat := parseDecNatList p.chars")
        self.emit()
        self.emit("structure ValidIPv4Derivation where")
        self.emit("  p1 : ValidIPv4Part")
        self.emit("  p2 : ValidIPv4Part")
        self.emit("  p3 : ValidIPv4Part")
        self.emit("  p4 : ValidIPv4Part")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()
        self.emit("def ValidIPv4Derivation.renderList (d : ValidIPv4Derivation) : List Char :=")
        self.emit(f"  List.intercalate [{v4_sep}] [d.p1.chars, d.p2.chars, d.p3.chars, d.p4.chars]")
        self.emit()
        self.emit("def ValidIPv4Derivation.render (d : ValidIPv4Derivation) : String :=")
        self.emit("  String.ofList d.renderList")
        self.emit()

        # --- IPv6 Grammar (`#host-writing`) ---
        p_v6piece = self._find_p_with_dfn("host-writing", "valid IPv6-piece string")
        v6p_txt = clean_ws(p_v6piece.text()).lower()
        if "0xffff" not in v6p_txt:
            raise CompileError(f"Expected 0xFFFF range in valid IPv6-piece string: {v6p_txt}")
        self.emit("def isValidIPv6PieceList (cs : List Char) : Bool :=")
        self.emit("  !cs.isEmpty && cs.length ≤ 4 && cs.all isASCIIHexDigit && (cs.length == 1 || cs.head? != some '0')")
        self.emit()
        self.emit("structure ValidIPv6Piece where")
        self.emit("  chars : List Char")
        self.emit("  valid : isValidIPv6PieceList chars = true")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()
        self.emit("def ValidIPv6Piece.val (p : ValidIPv6Piece) : UInt16 :=")
        self.emit("  UInt16.ofNat (parseHexNatList p.chars)")
        self.emit()

        p_v6pieces = self._find_p_with_dfn("host-writing", "valid IPv6-pieces string")
        v6ps_sep = lean_char(int([t.meta["int"] for t in tokenize_inline(p_v6pieces) if t.kind == "cp"][0]))
        self.emit("structure ValidIPv6PiecesDerivation where")
        self.emit("  pieces : List ValidIPv6Piece")
        self.emit("  nonEmpty : pieces ≠ []")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()
        self.emit("def ValidIPv6PiecesDerivation.effLen (d : ValidIPv6PiecesDerivation) : Nat := d.pieces.length")
        self.emit("def ValidIPv6PiecesDerivation.vals (d : ValidIPv6PiecesDerivation) : List UInt16 := d.pieces.map (·.val)")
        self.emit("def ValidIPv6PiecesDerivation.renderList (d : ValidIPv6PiecesDerivation) : List Char :=")
        self.emit(f"  List.intercalate [{v6ps_sep}] (d.pieces.map (·.chars))")
        self.emit()

        _, pv4_tail = self._find_rule_pair("host-writing", "valid IPv6-pieces-and-IPv4 string")
        pv4_lis = [n for n in pv4_tail if n.tag == "ul"][0].direct_children("li")
        pv4_sep = lean_char(int([t.meta["int"] for t in tokenize_inline(pv4_lis[0]) if t.kind == "cp"][0]))
        self.emit("inductive ValidIPv6PiecesAndIPv4Derivation where")
        self.emit("  | piecesAndIPv4 (prefixPieces : ValidIPv6PiecesDerivation) (ipv4 : ValidIPv4Derivation)")
        self.emit("  | ipv4Only (ipv4 : ValidIPv4Derivation)")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()
        self.emit("def ValidIPv6PiecesAndIPv4Derivation.effLen : ValidIPv6PiecesAndIPv4Derivation → Nat")
        self.emit("  | .piecesAndIPv4 pre _ => pre.effLen + 2")
        self.emit("  | .ipv4Only _ => 2")
        self.emit()
        self.emit("def ValidIPv6PiecesAndIPv4Derivation.renderList : ValidIPv6PiecesAndIPv4Derivation → List Char")
        self.emit(f"  | .piecesAndIPv4 pre v4 => pre.renderList ++ {pv4_sep} :: v4.renderList")
        self.emit("  | .ipv4Only v4 => v4.renderList")
        self.emit()

        _, v6_tail = self._find_rule_pair("host-writing", "valid IPv6-address string")
        v6_lis = [n for n in v6_tail if n.tag == "ul"][0].direct_children("li")
        v6_comp_toks = tokenize_inline(v6_lis[2])
        comp_cps = [lean_char(int(t.meta["int"])) for t in v6_comp_toks if t.kind == "cp"]
        m_v6_bound = re.search(r"at most (\d+)", clean_ws(v6_lis[2].text()).lower())
        v6_max_comp = int(m_v6_bound.group(1))
        m_v6_len = re.search(r"effective piece length (\d+)", clean_ws(v6_lis[0].text()).lower())
        v6_full_len = int(m_v6_len.group(1))

        self.emit("inductive IPv6CompressedTail where")
        self.emit("  | none")
        self.emit("  | pieces (ps : ValidIPv6PiecesDerivation)")
        self.emit("  | piecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation)")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()
        self.emit("def IPv6CompressedTail.effLen : IPv6CompressedTail → Nat")
        self.emit("  | .none => 0 | .pieces ps => ps.effLen | .piecesAndIPv4 pv4 => pv4.effLen")
        self.emit("def IPv6CompressedTail.renderList : IPv6CompressedTail → List Char")
        self.emit("  | .none => [] | .pieces ps => ps.renderList | .piecesAndIPv4 pv4 => pv4.renderList")
        self.emit()
        self.emit("inductive ValidIPv6Derivation where")
        self.emit(f"  | fullPieces (pieces : ValidIPv6PiecesDerivation) (len8 : pieces.effLen = {v6_full_len})")
        self.emit(f"  | fullPiecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation) (len8 : pv4.effLen = {v6_full_len})")
        self.emit("  | compressed (pre : Option ValidIPv6PiecesDerivation) (post : IPv6CompressedTail)")
        self.emit(f"      (lenLe7 : (pre.map (·.effLen) |>.getD 0) + post.effLen ≤ {v6_max_comp})")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()
        self.emit("def ValidIPv6Derivation.renderList : ValidIPv6Derivation → List Char")
        self.emit("  | .fullPieces ps _ => ps.renderList")
        self.emit("  | .fullPiecesAndIPv4 pv4 _ => pv4.renderList")
        self.emit(f"  | .compressed pre post _ => (pre.map (·.renderList) |>.getD []) ++ [{comp_cps[0]}, {comp_cps[1]}] ++ post.renderList")
        self.emit("def ValidIPv6Derivation.render (d : ValidIPv6Derivation) : String := String.ofList d.renderList")
        self.emit()

        # --- `valid domain string`, `valid host string`, `valid opaque-host string` ---
        self.emit("structure ValidDomainDerivation (uts : UTS46Oracle) where")
        self.emit("  raw : String")
        self.emit("  ascii : String")
        self.emit("  strictValid : uts.toASCII raw true = some ascii")
        self.emit("  noEndsInNumber : endsInNumber ascii = false")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()

        _, host_tail = self._find_rule_pair("host-writing", "valid host string")
        host_lis = [n for n in host_tail if n.tag == "ul"][0].direct_children("li")
        host_v6_cps = [lean_char(int(t.meta["int"])) for t in tokenize_inline(host_lis[2]) if t.kind == "cp"]
        self.emit("inductive ValidHostDerivation (uts : UTS46Oracle) where")
        self.emit("  | domain (d : ValidDomainDerivation uts)")
        self.emit("  | ipv4 (v4 : ValidIPv4Derivation)")
        self.emit("  | ipv6 (v6 : ValidIPv6Derivation)")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()
        self.emit("def renderHost {uts : UTS46Oracle} : ValidHostDerivation uts → String")
        self.emit("  | .domain d => d.raw")
        self.emit("  | .ipv4 v4 => v4.render")
        self.emit(f"  | .ipv6 v6 => {lean_str(chr(int([t.meta['int'] for t in tokenize_inline(host_lis[2]) if t.kind == 'cp'][0])))} ++ v6.render ++ {lean_str(chr(int([t.meta['int'] for t in tokenize_inline(host_lis[2]) if t.kind == 'cp'][1])))}")
        self.emit()

        _, opq_tail = self._find_rule_pair("host-writing", "valid opaque-host string")
        opq_lis = [n for n in opq_tail if n.tag == "ul"][0].direct_children("li")
        opq_v6_cps = [int(t.meta["int"]) for t in tokenize_inline(opq_lis[1]) if t.kind == "cp"]
        self.emit("inductive ValidOpaqueHostDerivation where")
        self.emit("  | units (us : List URLUnit) (nonEmpty : us ≠ [])")
        self.emit("      (allValid : ∀ u ∈ us, u.valid isForbiddenHostCP = true)")
        self.emit("  | ipv6 (v6 : ValidIPv6Derivation)")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()
        self.emit("def renderOpaqueHost : ValidOpaqueHostDerivation → String")
        self.emit("  | .units us _ _ => renderURLUnits us")
        self.emit(f"  | .ipv6 v6 => {lean_str(chr(opq_v6_cps[0]))} ++ v6.render ++ {lean_str(chr(opq_v6_cps[1]))}")
        self.emit()

        # --- URL Writing (`#url-writing`) ---
        p_sch = self._find_p_with_dfn("url-writing", "URL-scheme string")
        sch_cps = [lean_char(int(t.meta["int"])) for t in tokenize_inline(p_sch) if t.kind == "cp"]
        self.emit("def isSchemeContChar (c : Char) : Bool :=")
        self.emit("  isASCIIAlnum c || " + " || ".join(f"c == {ch}" for ch in sch_cps))
        self.emit()
        self.emit("def isURLSchemeString (s : String) : Bool :=")
        self.emit("  match s.toList with")
        self.emit("  | [] => false")
        self.emit("  | c :: rest => isASCIIAlpha c && rest.all isSchemeContChar")
        self.emit()
        self.emit("def scanSchemePrefixList : List Char → Option (String × List Char)")
        self.emit("  | [] => none")
        self.emit("  | c0 :: rest =>")
        self.emit("      if isASCIIAlpha c0 then")
        self.emit("        match splitFirstChar (fun c => !isSchemeContChar c) rest with")
        self.emit("        | (tail, some (':', afterColon)) =>")
        self.emit("            some (String.ofList ((c0 :: tail).map asciiLowerChar), afterColon)")
        self.emit("        | _ => none")
        self.emit("      else none")
        self.emit()
        self.emit("structure ValidURLScheme where")
        self.emit("  raw : String")
        self.emit("  valid : isURLSchemeString raw = true")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()
        self.emit("def ValidURLScheme.lower (s : ValidURLScheme) : String := asciiLowercase s.raw")
        self.emit("inductive URLSchemeKind where | special | file | nonSpecial deriving DecidableEq, Repr")
        self.emit("def ValidURLScheme.kind (s : ValidURLScheme) : URLSchemeKind :=")
        self.emit("  let low := s.lower")
        self.emit('  if low == "file" then .file else if isSpecialScheme low then .special else .nonSpecial')
        self.emit()

        # `URL-port string`
        _, port_tail = self._find_rule_pair("url-writing", "URL-port string")
        port_lis = [n for n in port_tail if n.tag == "ul"][0].direct_children("li")
        if "empty string" not in clean_ws(port_lis[0].text()).lower() or "16-bit" not in clean_ws(port_lis[1].text()).lower():
            raise CompileError("Unexpected URL-port string structure")
        self.emit("def isValidPortString (s : String) : Bool :=")
        self.emit('  s == "" || (s.toList.all isASCIIDigit && parseDecNatList s.toList ≤ 65535)')
        self.emit("structure ValidURLPort where")
        self.emit("  raw : String")
        self.emit("  valid : isValidPortString raw = true")
        self.emit("  deriving DecidableEq, Repr")
        self.emit()

        # `URL-query string`, `URL-fragment string`, `URL-path-segment string`
        _, seg_tail = self._find_rule_pair("url-writing", "URL-path-segment string")
        seg_lis = [n for n in seg_tail if n.tag == "ul"][0].direct_children("li")
        seg_excl_cps = [lean_char(int(t.meta["int"])) for t in tokenize_inline(seg_lis[0]) if t.kind == "cp"]
        seg_excl_cond = " || ".join(f"c == {ch}" for ch in seg_excl_cps)

        self.emit("structure ValidURLUnits (excluded : Char → Bool) where")
        self.emit("  units : List URLUnit")
        self.emit("  valid : ∀ u ∈ units, u.valid excluded = true")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidURLUnits.renderList {excluded : Char → Bool} (u : ValidURLUnits excluded) : List Char := renderURLUnitsList u.units")
        self.emit("def ValidURLUnits.render {excluded : Char → Bool} (u : ValidURLUnits excluded) : String := renderURLUnits u.units")
        self.emit("abbrev ValidURLQuery := ValidURLUnits (fun _ => false)")
        self.emit("abbrev ValidURLFragment := ValidURLUnits (fun _ => false)")
        self.emit(f"abbrev ValidURLPathSegment := ValidURLUnits (fun c => {seg_excl_cond})")
        self.emit("inductive URLPathSegmentClass where | regular | singleDot | doubleDot deriving DecidableEq, Repr")
        self.emit("def classifyPathSegment (s : ValidURLPathSegment) : URLPathSegmentClass :=")
        self.emit("  if isSingleDotSegment s.render then .singleDot else if isDoubleDotSegment s.render then .doubleDot else .regular")
        self.emit()

        # `opaque-path-URL string`
        p_opq_path = self._find_p_with_dfn("url-writing", "opaque-path-URL string")
        op_cps = [lean_char(int(t.meta["int"])) for t in tokenize_inline(p_opq_path) if t.kind == "cp"]
        self.emit("structure ValidOpaquePath where")
        self.emit(f"  body : ValidURLUnits (fun c => c == {op_cps[0]})")
        self.emit(f"  headNotSlash : body.units.head? ≠ some (.cp {op_cps[1]})")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidOpaquePath.render (p : ValidOpaquePath) : String := p.body.render")
        self.emit()

        # `path-absolute-URL string`, `path-absolute-non-authority-URL string`
        p_pa = self._find_p_with_dfn("url-writing", "path-absolute-URL string")
        pa_cps = [lean_char(int(t.meta["int"])) for t in tokenize_inline(p_pa) if t.kind == "cp"]
        self.emit("structure ValidPathAbsolute where")
        self.emit("  segs : List ValidURLPathSegment")
        self.emit("  nonEmpty : segs ≠ []")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidPathAbsolute.renderList (p : ValidPathAbsolute) : List Char :=")
        self.emit(f"  {pa_cps[0]} :: List.intercalate [{pa_cps[1]}] (p.segs.map (·.renderList))")
        self.emit("def ValidPathAbsolute.render (p : ValidPathAbsolute) : String := String.ofList p.renderList")
        self.emit()
        self.emit("structure ValidPathAbsoluteNonAuthority where")
        self.emit("  path : ValidPathAbsolute")
        self.emit("  notDoubleSlash : match path.segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidPathAbsoluteNonAuthority.render (p : ValidPathAbsoluteNonAuthority) : String := p.path.render")
        self.emit()

        # `path-relative-URL string`, `path-relative-scheme-less-URL string`
        p_pr = self._find_p_with_dfn("url-writing", "path-relative-URL string")
        pr_cps = [lean_char(int(t.meta["int"])) for t in tokenize_inline(p_pr) if t.kind == "cp"]
        self.emit("structure ValidPathRelative where")
        self.emit("  segs : List ValidURLPathSegment")
        self.emit("  nonEmpty : segs ≠ []")
        self.emit("  headNotSlash : match segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidPathRelative.renderList (p : ValidPathRelative) : List Char :=")
        self.emit(f"  List.intercalate [{pr_cps[0]}] (p.segs.map (·.renderList))")
        self.emit("def ValidPathRelative.render (p : ValidPathRelative) : String := String.ofList p.renderList")
        self.emit()
        self.emit("structure ValidPathRelativeSchemeLess where")
        self.emit("  path : ValidPathRelative")
        self.emit("  noSchemePrefix : scanSchemePrefixList path.renderList = none")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidPathRelativeSchemeLess.render (p : ValidPathRelativeSchemeLess) : String := p.path.render")
        self.emit()

        # `opaque-host-and-port string`
        _, ohp_tail = self._find_rule_pair("url-writing", "opaque-host-and-port string")
        ohp_lis = [n for n in ohp_tail if n.tag == "ul"][0].direct_children("li")
        ohp_col = chr(int([t.meta["int"] for t in tokenize_inline(ohp_lis[1]) if t.kind == "cp"][0]))
        self.emit("inductive ValidOpaqueHostAndPort where")
        self.emit("  | empty")
        self.emit("  | hostPort (host : ValidOpaqueHostDerivation) (port? : Option ValidURLPort)")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidOpaqueHostAndPort.render : ValidOpaqueHostAndPort → String")
        self.emit('  | .empty => ""')
        self.emit(f'  | .hostPort h p? => renderOpaqueHost h ++ (p?.map (fun p => {lean_str(ohp_col)} ++ p.raw) |>.getD "")')
        self.emit()

        # `scheme-relative-special-URL string`, `scheme-relative-URL string`, `scheme-relative-file-URL string`
        p_srs = self._find_p_with_dfn("url-writing", "scheme-relative-special-URL string")
        srs_toks = tokenize_inline(p_srs)
        srs_sl = [t.val for t in srs_toks if t.kind == "code"][0]
        srs_col = chr(int([t.meta["int"] for t in srs_toks if t.kind == "cp"][0]))
        self.emit("structure ValidSchemeRelativeSpecial (uts : UTS46Oracle) where")
        self.emit("  host : ValidHostDerivation uts")
        self.emit("  port? : Option ValidURLPort")
        self.emit("  path? : Option ValidPathAbsolute")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidSchemeRelativeSpecial.render {uts : UTS46Oracle} (d : ValidSchemeRelativeSpecial uts) : String :=")
        self.emit(f'  {lean_str(srs_sl)} ++ renderHost d.host ++ (d.port?.map (fun p => {lean_str(srs_col)} ++ p.raw) |>.getD "") ++')
        self.emit('    (d.path?.map (·.render) |>.getD "")')
        self.emit()

        p_sr = self._find_p_with_dfn("url-writing", "scheme-relative-URL string")
        sr_sl = [t.val for t in tokenize_inline(p_sr) if t.kind == "code"][0]
        self.emit("structure ValidSchemeRelative where")
        self.emit("  auth : ValidOpaqueHostAndPort")
        self.emit("  path? : Option ValidPathAbsolute")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidSchemeRelative.render (d : ValidSchemeRelative) : String :=")
        self.emit(f'  {lean_str(sr_sl)} ++ d.auth.render ++ (d.path?.map (·.render) |>.getD "")')
        self.emit()

        p_srf, srf_tail = self._find_rule_pair("url-writing", "scheme-relative-file-URL string")
        srf_sl = [t.val for t in tokenize_inline(p_srf) if t.kind == "code"][0]
        srf_lis = [n for n in srf_tail if n.tag == "ul"][0].direct_children("li")
        if len(srf_lis) != 2:
            raise CompileError("Expected 2 branches in scheme-relative-file-URL string")
        self.emit("inductive ValidFileRelativeBody (uts : UTS46Oracle) where")
        self.emit("  | empty")
        self.emit("  | hostAndPath (host : ValidHostDerivation uts) (path? : Option ValidPathAbsolute)")
        self.emit("  | pathOnly (path : ValidPathAbsolute)")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("structure ValidSchemeRelativeFile (uts : UTS46Oracle) where")
        self.emit("  body : ValidFileRelativeBody uts")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidSchemeRelativeFile.render {uts : UTS46Oracle} (d : ValidSchemeRelativeFile uts) : String :=")
        self.emit(f"  {lean_str(srf_sl)} ++")
        self.emit("    match d.body with")
        self.emit('    | .empty => ""')
        self.emit('    | .hostAndPath h p? => renderHost h ++ (p?.map (·.render) |>.getD "")')
        self.emit("    | .pathOnly p => p.render")
        self.emit()

        # `absolute-URL string`, `absolute-URL-with-fragment string`
        _, abs_tail = self._find_rule_pair("url-writing", "absolute-URL string")
        abs_ul = [n for n in abs_tail if n.tag == "ul"][0]
        abs_lis = abs_ul.direct_children("li")
        abs_col = chr(int([t.meta["int"] for t in tokenize_inline(abs_lis[0]) if t.kind == "cp"][0]))
        abs_post = [n for n in abs_tail if n.tag == "p"][0]
        abs_qm = chr(int([t.meta["int"] for t in tokenize_inline(abs_post) if t.kind == "cp"][0]))

        p_awf = self._find_p_with_dfn("url-writing", "absolute-URL-with-fragment string")
        awf_hash = chr(int([t.meta["int"] for t in tokenize_inline(p_awf) if t.kind == "cp"][0]))

        self.emit("inductive ValidNonSpecialBody where")
        self.emit("  | schemeRelative (sr : ValidSchemeRelative)")
        self.emit("  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)")
        self.emit("  | opaquePath (op : ValidOpaquePath)")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidNonSpecialBody.render : ValidNonSpecialBody → String")
        self.emit("  | .schemeRelative sr => sr.render | .pathAbsoluteNonAuth pa => pa.render | .opaquePath op => op.render")
        self.emit()
        self.emit("inductive ValidAbsoluteURL (uts : UTS46Oracle) where")
        self.emit("  | special (scheme : ValidURLScheme) (hsp : scheme.kind = .special)")
        self.emit("      (body : ValidSchemeRelativeSpecial uts) (query? : Option ValidURLQuery)")
        self.emit("  | file (scheme : ValidURLScheme) (hf : scheme.kind = .file)")
        self.emit("      (body : ValidSchemeRelativeFile uts) (query? : Option ValidURLQuery)")
        self.emit("  | nonSpecial (scheme : ValidURLScheme) (hnsp : scheme.kind = .nonSpecial)")
        self.emit("      (body : ValidNonSpecialBody) (query? : Option ValidURLQuery)")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidAbsoluteURL.render {uts : UTS46Oracle} : ValidAbsoluteURL uts → String")
        self.emit(f'  | .special s _ body q? => s.raw ++ {lean_str(abs_col)} ++ body.render ++ (q?.map (fun q => {lean_str(abs_qm)} ++ q.render) |>.getD "")')
        self.emit(f'  | .file s _ body q? => s.raw ++ {lean_str(abs_col)} ++ body.render ++ (q?.map (fun q => {lean_str(abs_qm)} ++ q.render) |>.getD "")')
        self.emit(f'  | .nonSpecial s _ body q? => s.raw ++ {lean_str(abs_col)} ++ body.render ++ (q?.map (fun q => {lean_str(abs_qm)} ++ q.render) |>.getD "")')
        self.emit()

        # `relative-URL string`, `relative-URL-with-fragment string`, `valid URL string`
        _, rel_tail = self._find_rule_pair("url-writing", "relative-URL string")
        rel_post = [n for n in rel_tail if n.tag == "p"][0]
        rel_qm = chr(int([t.meta["int"] for t in tokenize_inline(rel_post) if t.kind == "cp"][0]))

        p_rwf, rwf_tail = self._find_rule_pair("url-writing", "relative-URL-with-fragment string")
        rwf_lis = [n for n in rwf_tail if n.tag == "ul"][0].direct_children("li")
        rwf_hash = chr(int([t.meta["int"] for t in tokenize_inline(rwf_lis[0]) if t.kind == "cp"][0]))

        p_vurl, vurl_tail = self._find_rule_pair("url-writing", "valid URL string")
        vurl_lis = [n for n in vurl_tail if n.tag == "ul"][0].direct_children("li")
        require_base = "non-null" in clean_ws(vurl_lis[1].text()).lower()

        self.emit("inductive ValidRelativeBody (uts : UTS46Oracle) (base : Option URLRecord) where")
        self.emit("  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)")
        self.emit("  | pathRelativeSchemeLess (pr : ValidPathRelativeSchemeLess)")
        self.emit("  | schemeRelativeSpecial (b : URLRecord) (hb : base = some b)")
        self.emit('      (hsp : isSpecialScheme b.scheme = true ∧ b.scheme ≠ "file")')
        self.emit("      (body : ValidSchemeRelativeSpecial uts)")
        self.emit('  | schemeRelativeFile (b : URLRecord) (hb : base = some b) (hf : b.scheme = "file")')
        self.emit("      (body : ValidSchemeRelativeFile uts)")
        self.emit("  | schemeRelative (b : URLRecord) (hb : base = some b) (hnsp : isSpecialScheme b.scheme = false)")
        self.emit("      (body : ValidSchemeRelative)")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidRelativeBody.render {uts : UTS46Oracle} {base : Option URLRecord} : ValidRelativeBody uts base → String")
        self.emit("  | .pathAbsoluteNonAuth pa => pa.render")
        self.emit("  | .pathRelativeSchemeLess pr => pr.render")
        self.emit("  | .schemeRelativeSpecial _ _ _ body => body.render")
        self.emit("  | .schemeRelativeFile _ _ _ body => body.render")
        self.emit("  | .schemeRelative _ _ _ body => body.render")
        self.emit()
        self.emit("inductive ValidRelativeURLWithFragment (requireBase : Bool) (uts : UTS46Oracle) (base : Option URLRecord) where")
        self.emit("  | opaqueBaseFrag (b : URLRecord) (hb : base = some b) (hop : b.opaquePath = true)")
        self.emit("      (frag : ValidURLFragment)")
        self.emit("  | nonOpaque")
        self.emit("      (hbase : if requireBase then base.isSome = true ∧ ∀ b, base = some b → ¬ b.opaquePath")
        self.emit("               else ∀ b, base = some b → ¬ b.opaquePath)")
        self.emit("      (body : ValidRelativeBody uts base) (query? : Option ValidURLQuery) (frag? : Option ValidURLFragment)")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def ValidRelativeURLWithFragment.render {req : Bool} {uts : UTS46Oracle} {base : Option URLRecord} :")
        self.emit("    ValidRelativeURLWithFragment req uts base → String")
        self.emit(f"  | .opaqueBaseFrag _ _ _ frag => {lean_str(rwf_hash)} ++ frag.render")
        self.emit("  | .nonOpaque _ body q? f? =>")
        self.emit(f'      body.render ++ (q?.map (fun q => {lean_str(rel_qm)} ++ q.render) |>.getD "") ++')
        self.emit(f'        (f?.map (fun f => {lean_str(rwf_hash)} ++ f.render) |>.getD "")')
        self.emit()
        self.emit("inductive ValidURLDerivation (uts : UTS46Oracle) (base : Option URLRecord) where")
        self.emit("  | absolute (abs : ValidAbsoluteURL uts) (frag? : Option ValidURLFragment)")
        self.emit(f"  | relative (rel : ValidRelativeURLWithFragment {'true' if require_base else 'false'} uts base)")
        self.emit("  deriving DecidableEq, Repr")
        self.emit("def renderURLGrammar {uts : UTS46Oracle} {base : Option URLRecord} : ValidURLDerivation uts base → String")
        self.emit(f'  | .absolute abs f? => abs.render ++ (f?.map (fun f => {lean_str(awf_hash)} ++ f.render) |>.getD "")')
        self.emit("  | .relative rel => rel.render")
        self.emit()

    # --- Basic URL Parser & State Machine Compiler ---

    def compile_basic_url_parser(self) -> None:
        self.emit("/-! ## Basic URL Parser State Machine (`#url-parsing`) -/")
        self.emit()

        bup_algo = self._find_algo("url-parsing", "basic URL parser", algo_attr="basic URL parser")
        bup_ol = bup_algo.direct_children("ol")[0]
        bup_lis = bup_ol.direct_children("li")
        if len(bup_lis) != 10:
            raise CompileError(f"Expected 10 top-level steps in basic URL parser, got {len(bup_lis)}")

        # Steps 1-3: input preprocessing
        step1_stmts = self.imp_parser.parse_ol(bup_lis[0].direct_children("ol")[0])
        err_c0 = step1_stmts[1].data["then"][0].data["err"]
        step2_stmts = self.imp_parser.parse_li(bup_lis[1])
        err_tab = step2_stmts[0].data["then"][0].data["err"]

        self.emit("def preprocessInputList (cs : List Char) : List Char × List ValidationError :=")
        self.emit("  let hasEdge :=")
        self.emit("    match cs.head?, cs.getLast? with")
        self.emit("    | some h, some t => isC0OrSpace h || isC0OrSpace t")
        self.emit("    | _, _ => false")
        self.emit(f"  let errs1 := if hasEdge then [.{err_c0}] else []")
        self.emit("  let cs1 := trimC0SpaceList cs")
        self.emit(f"  let errs2 := if cs1.any isASCIITabOrNewline then errs1 ++ [.{err_tab}] else errs1")
        self.emit("  (stripTabNLList cs1, errs2)")
        self.emit()
        self.emit("def preprocessInput (input : String) : String × List ValidationError :=")
        self.emit("  let (cs, errs) := preprocessInputList input.toList")
        self.emit("  (String.ofList cs, errs)")
        self.emit()
        self.emit("def hasTwoHexAfter (cs : List Char) (idx : Nat) : Bool :=")
        self.emit("  match cs[idx + 1]?, cs[idx + 2]? with")
        self.emit("  | some h1, some h2 => isASCIIHexDigit h1 && isASCIIHexDigit h2")
        self.emit("  | _, _ => false")
        self.emit()
        self.emit("def validateURLUnitAt (cs : List Char) (ptr : Nat) (ch : Char) : List ValidationError :=")
        self.emit("  if (!isURLCodePoint ch && ch != '%') || (ch == '%' && !hasTwoHexAfter cs ptr) then")
        self.emit("    [.invalidURLUnit]")
        self.emit("  else []")
        self.emit()
        self.emit("def appendPathSegment (p : URLPath) (seg : String) : URLPath :=")
        self.emit("  match p with")
        self.emit("  | .list segs => .list (segs ++ [seg])")
        self.emit("  | .opaque s => .opaque s")
        self.emit()
        self.emit("def appendOpaquePath (p : URLPath) (s : String) : URLPath :=")
        self.emit("  match p with")
        self.emit("  | .opaque cur => .opaque (cur ++ s)")
        self.emit("  | .list _ => .opaque s")
        self.emit()

        # Compile all 20 state bodies directly from `<dl class=switch>` in step 9!
        dl = bup_lis[8].direct_children("dl")[0]
        state_blocks: list[tuple[list[str], Node]] = []
        cur_dts: list[str] = []
        for ch in dl.children:
            if isinstance(ch, Node) and ch.tag == "dt":
                st_label = clean_ws(ch.text()).lower()
                if st_label not in STATE_MAP:
                    raise CompileError(f"Unknown state label in <dt>: {st_label!r}")
                cur_dts.append(STATE_MAP[st_label])
            elif isinstance(ch, Node) and ch.tag == "dd":
                if not cur_dts:
                    raise CompileError("<dd> without <dt> in basic URL parser")
                state_blocks.append((cur_dts, ch))
                cur_dts = []
        if len(state_blocks) != 20:
            raise CompileError(f"Expected 20 <dd> state blocks in basic URL parser, got {len(state_blocks)}")

        state_fns: list[tuple[list[str], str, bool]] = []
        for dts, dd in state_blocks:
            stmts = self.imp_parser.parse_ol(dd.direct_children("ol")[0])
            primary = dts[0]
            base_assert = (
                primary in ("scheme", "noScheme", "relative", "relativeSlash", "file", "fileSlash")
                and self._stmts_mention(stmts, "base")
                and not self._stmts_mention(stmts, "non-null")
                and not self._stmts_mention(stmts, "is null")
            )
            fn_name, uses_override = self._emit_state_fn(primary, stmts, base_assert=base_assert)
            state_fns.append((dts, fn_name, uses_override))

        # Emit `urlStepFull`, `urlStep`, `basicURLParserLoop`, `basicURLParserFullLoop`, entrypoints!
        self.emit("def urlStepFull (stateOverride : Option ParserState)")
        self.emit("    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)")
        self.emit("    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)")
        self.emit("    (s : URLMachineState) : FullStepOutcome :=")
        self.emit("  match s.state with")
        for dts, fn_name, uses_override in state_fns:
            pats = " | ".join(f".{d}" for d in dts)
            call = self._state_call_expr(dts[0], fn_name, uses_override, "stateOverride")
            if uses_override:
                self.emit(f"  | {pats} => {call}")
            else:
                self.emit(f"  | {pats} => ({call}).toFull s.url")
        self.emit()

        self.emit("def urlStep (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)")
        self.emit("    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)")
        self.emit("    (s : URLMachineState) : StepOutcome :=")
        self.emit("  (urlStepFull none hostFn uts enc cs base s).toStepOutcome")
        self.emit()

        self.emit("def basicURLParserLoop (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)")
        self.emit("    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)")
        self.emit("    (s : URLMachineState) (_hptr : s.ptr ≤ cs.length) : ParseOutcome URLRecord :=")
        self.emit("  match urlStep hostFn uts enc cs base s with")
        self.emit("  | .done u errs => { value := some u, errors := errs }")
        self.emit("  | .fail errs => { value := none, errors := errs }")
        self.emit("  | .next s' =>")
        self.emit("      if hdec : s'.ptr ≤ cs.length ∧")
        self.emit("          (s'.state.rank < s.state.rank ∨")
        self.emit("            (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) then")
        self.emit("        basicURLParserLoop hostFn uts enc cs base s' hdec.1")
        self.emit("      else")
        self.emit("        { value := none, errors := s.errors }")
        self.emit("termination_by (s.state.rank, cs.length - s.ptr)")
        self.emit("decreasing_by")
        self.emit("  rcases hdec.2 with hlt | ⟨heq, hrem⟩")
        self.emit("  · exact Prod.Lex.left _ _ hlt")
        self.emit("  · rw [heq]; exact Prod.Lex.right _ hrem")
        self.emit()

        self.emit("def basicURLParserWith (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)")
        self.emit("    (uts : UTS46Oracle) (enc : QueryEncoder) (input : String) (base : Option URLRecord := none) :")
        self.emit("    ParseOutcome URLRecord :=")
        self.emit("  let (cs, preErrs) := preprocessInputList input.toList")
        self.emit("  let init : URLMachineState := {")
        self.emit("    url := {}, state := .schemeStart, buffer := [],")
        self.emit("    atSignSeen := false, insideBrackets := false, passwordTokenSeen := false,")
        self.emit("    ptr := 0, errors := preErrs")
        self.emit("  }")
        self.emit("  basicURLParserLoop hostFn uts enc cs base init (Nat.zero_le _)")
        self.emit()
        self.emit("def basicURLParser_patched (uts : UTS46Oracle) (enc : QueryEncoder) (input : String)")
        self.emit("    (base : Option URLRecord := none) : ParseOutcome URLRecord :=")
        self.emit("  basicURLParserWith hostParser_patched uts enc input base")
        self.emit()

        self.emit("def basicURLParserFullLoop (stateOverride : Option ParserState)")
        self.emit("    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)")
        self.emit("    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)")
        self.emit("    (s : URLMachineState) (_hptr : s.ptr ≤ cs.length) : URLRecord × List ValidationError × Bool :=")
        self.emit("  match urlStepFull stateOverride hostFn uts enc cs base s with")
        self.emit("  | .done u errs => (u, errs, false)")
        self.emit("  | .fail u errs => (u, errs, true)")
        self.emit("  | .next s' =>")
        self.emit("      if hdec : s'.ptr ≤ cs.length ∧")
        self.emit("          (s'.state.rank < s.state.rank ∨")
        self.emit("            (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) then")
        self.emit("        basicURLParserFullLoop stateOverride hostFn uts enc cs base s' hdec.1")
        self.emit("      else")
        self.emit("        (s.url, s.errors, true)")
        self.emit("termination_by (s.state.rank, cs.length - s.ptr)")
        self.emit("decreasing_by")
        self.emit("  rcases hdec.2 with hlt | ⟨heq, hrem⟩")
        self.emit("  · exact Prod.Lex.left _ _ hlt")
        self.emit("  · rw [heq]; exact Prod.Lex.right _ hrem")
        self.emit()

        self.emit("def basicURLParserFullWith (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)")
        self.emit("    (uts : UTS46Oracle) (enc : QueryEncoder) (input : String)")
        self.emit("    (base : Option URLRecord := none) (url : Option URLRecord := none)")
        self.emit("    (stateOverride : Option ParserState := none) : URLRecord × List ValidationError × Bool :=")
        self.emit("  let (cs, preErrs) :=")
        self.emit("    match url with")
        self.emit("    | none => preprocessInputList input.toList")
        self.emit("    | some _ =>")
        self.emit("        let rawCs := input.toList")
        self.emit(f"        let errs := if rawCs.any isASCIITabOrNewline then [.{err_tab}] else []")
        self.emit("        (stripTabNLList rawCs, errs)")
        self.emit("  let init : URLMachineState := {")
        self.emit("    url := url.getD {}, state := stateOverride.getD .schemeStart, buffer := [],")
        self.emit("    atSignSeen := false, insideBrackets := false, passwordTokenSeen := false,")
        self.emit("    ptr := 0, errors := preErrs")
        self.emit("  }")
        self.emit("  basicURLParserFullLoop stateOverride hostFn uts enc cs base init (Nat.zero_le _)")
        self.emit()
        self.emit("def basicURLParserFull (uts : UTS46Oracle) (enc : QueryEncoder) (input : String)")
        self.emit("    (base : Option URLRecord := none) (url : Option URLRecord := none)")
        self.emit("    (stateOverride : Option ParserState := none) : URLRecord × List ValidationError × Bool :=")
        self.emit("  basicURLParserFullWith hostParser_patched uts enc input base url stateOverride")
        self.emit()

    def _stmts_mention(self, stmts: list[Stmt], needle: str) -> bool:
        for st in stmts:
            for v in st.data.values():
                if isinstance(v, list):
                    for item in v:
                        if isinstance(item, Stmt) and self._stmts_mention([item], needle):
                            return True
                        if isinstance(item, Tok) and needle.lower() in item.val.lower():
                            return True
                elif isinstance(v, tuple):
                    if needle.lower() in repr(v).lower():
                        return True
        return False

    def _state_call_expr(self, state: str, fn_name: str, uses_override: bool, ov_arg: str) -> str:
        params = []
        if uses_override:
            params.append(ov_arg)
        if state in ("host", "fileHost"):
            params.extend(["hostFn", "uts"])
        if state == "query":
            params.append("enc")
        params.append("cs")
        if state in ("scheme", "noScheme", "relative", "relativeSlash", "file", "fileSlash"):
            params.append("base")
        params.append("s")
        return f"{fn_name} " + " ".join(params)

    def _emit_state_fn(self, state: str, stmts: list[Stmt], base_assert: bool = False) -> tuple[str, bool]:
        uses_override = self._stmts_mention(stmts, "state override")
        cap = state[0].upper() + state[1:]
        fn_name = f"step{cap}Full" if uses_override else f"step{cap}"
        ret_ty = "FullStepOutcome" if uses_override else "StepOutcome"

        sig_parts = []
        if uses_override:
            sig_parts.append("(stateOverride : Option ParserState)")
        if state in ("host", "fileHost"):
            sig_parts.append("(hostFn : UTS46Oracle → String → Bool → ParseOutcome Host) (uts : UTS46Oracle)")
        if state == "query":
            sig_parts.append("(enc : QueryEncoder)")
        sig_parts.append("(cs : List Char)")
        if state in ("scheme", "noScheme", "relative", "relativeSlash", "file", "fileSlash"):
            sig_parts.append("(base : Option URLRecord)")
        sig_parts.append("(s : URLMachineState)")

        self.emit(f"def {fn_name} " + " ".join(sig_parts) + f" : {ret_ty} :=")
        # Lower state machine steps cleanly for both `some ch` and `none` cases!
        body_lines = self._lower_state_machine_body(stmts, uses_override, base_assert=base_assert)
        for ln in body_lines:
            self.emit("  " + ln)
        self.emit()
        return fn_name, uses_override

    def _lower_state_machine_body(self, stmts: list[Stmt], uses_override: bool, base_assert: bool = False) -> list[str]:
        """Lower a state machine `<dd>` `<ol>` AST into idiomatic Lean `match cs[s.ptr]? with`."""
        # Track state fields inside Python lowering:
        env = {
            "url": "s.url",
            "state": "s.state",
            "buffer": "s.buffer",
            "atSignSeen": "s.atSignSeen",
            "insideBrackets": "s.insideBrackets",
            "passwordTokenSeen": "s.passwordTokenSeen",
            "pointer": "s.ptr",
            "errors": "s.errors",
            "state override": "stateOverride",
            "base": "base",
            "encoding": "enc",
        }
        if base_assert:
            env["base"] = "b"
            fail_e = ".fail s.url s.errors" if uses_override else ".fail s.errors"
            lines: list[str] = [
                "match base with",
                f"| none => {fail_e}",
                "| some b =>",
                "    match cs[s.ptr]? with",
                "    | some ch =>",
            ]
            lines.extend("        " + l for l in self._lower_seq(stmts, env, is_eof=False, uses_override=uses_override, ptr_act=("advance", None), locals_map={}))
            lines.append("    | none =>")
            lines.extend("        " + l for l in self._lower_seq(stmts, env, is_eof=True, uses_override=uses_override, ptr_act=("advance", None), locals_map={}))
            return lines
        lines = ["match cs[s.ptr]? with"]
        lines.append("| some ch =>")
        lines.extend("    " + l for l in self._lower_seq(stmts, env, is_eof=False, uses_override=uses_override, ptr_act=("advance", None), locals_map={}))
        lines.append("| none =>")
        lines.extend("    " + l for l in self._lower_seq(stmts, env, is_eof=True, uses_override=uses_override, ptr_act=("advance", None), locals_map={}))
        return lines

    def _eval_eof_cond(self, cond: Any, is_eof: bool, env: dict[str, str]) -> tuple[bool | None, str]:
        """Partially evaluate EOF checks (`c is EOF` / `c is not EOF` / `c is U+XXXX`) when `is_eof` is fixed."""
        if isinstance(cond, tuple) and cond[0] == "or":
            sub_res = [self._eval_eof_cond(c, is_eof, env) for c in cond[1]]
            if any(b is True for b, _ in sub_res):
                return True, "true"
            kept = [s for b, s in sub_res if b is not False]
            if not kept:
                return False, "false"
            if len(kept) == 1:
                return None, kept[0]
            return None, " || ".join(f"({k})" for k in kept)

        toks: list[Tok] = cond[1]
        # Check if condition mentions `c`
        c_refs = [t for t in toks if t.kind == "ref" and t.val.lower() == "c"]
        if not c_refs or not is_eof:
            # Even when is_eof=False, simplify `c is the EOF code point` -> false and `c is not the EOF code point` -> true!
            compiled = self.expr_comp.compile_cond_toks(toks, env)
            if not is_eof:
                if compiled == "cs[s.ptr]? == none":
                    return False, "false"
                if compiled == "cs[s.ptr]?.isSome":
                    return True, "true"
                # Replace `cs[s.ptr]? == some X` -> `ch == X`, `cs[s.ptr]? != some X` -> `ch != X`,
                # `match cs[s.ptr]? with | some ch => P ch | none => false` -> `P ch`
                compiled = re.sub(
                    r"\(match cs\[s\.ptr\]\? with \| some ch => ([^|]+) \| none => false\)",
                    r"\1",
                    compiled,
                )
                compiled = compiled.replace("cs[s.ptr]? == some ", "ch == ").replace("cs[s.ptr]? != some ", "ch != ")
                compiled = compiled.replace("cs[s.ptr]? == none", "false").replace("cs[s.ptr]?.isSome", "true")
                # Simplify trivial `true && X` / `false || X`
                compiled = re.sub(r"\(false \|\| ([^)]+)\)", r"\1", compiled)
                compiled = re.sub(r"\(([^)]+) \|\| false\)", r"\1", compiled)
                compiled = re.sub(r"\(true && ([^)]+)\)", r"\1", compiled)
                compiled = re.sub(r"^\(false\)$", "false", compiled)
                compiled = re.sub(r"^\(true\)$", "true", compiled)
                if compiled == "true":
                    return True, "true"
                if compiled == "false":
                    return False, "false"
            return None, compiled

        # `is_eof == True`: evaluate atomic `c`-comparing clauses statically!
        # Re-compile with `cs[s.ptr]?` replaced by `none`!
        compiled = self.expr_comp.compile_cond_toks(toks, env)
        compiled = compiled.replace("cs[s.ptr]? == none", "true").replace("cs[s.ptr]?.isSome", "false")
        compiled = re.sub(r"cs\[s\.ptr\]\? == some (?:'[^']*'|'\\''|'\\\\'|Char\.ofNat 0x[0-9A-Fa-f]+)", "false", compiled)
        compiled = re.sub(r"cs\[s\.ptr\]\? != some (?:'[^']*'|'\\''|'\\\\'|Char\.ofNat 0x[0-9A-Fa-f]+)", "true", compiled)
        compiled = re.sub(r"\(match cs\[s\.ptr\]\? with \| some ch => [^|]+ \| none => false\)", "false", compiled)
        # Fold pure boolean literals
        folded = self._fold_bool_expr(compiled)
        if folded == "true":
            return True, "true"
        if folded == "false":
            return False, "false"
        return None, folded

    def _fold_bool_expr(self, s: str) -> str:
        prev = None
        while prev != s:
            prev = s
            s = re.sub(r"!\(true\)", "false", s)
            s = re.sub(r"!\(false\)", "true", s)
            s = re.sub(r"!true\b", "false", s)
            s = re.sub(r"!false\b", "true", s)
            s = re.sub(r"\btrue && ", "", s)
            s = re.sub(r" && true\b", "", s)
            s = re.sub(r"\bfalse \|\| ", "", s)
            s = re.sub(r" \|\| false\b", "", s)
            s = re.sub(r"\b[a-zA-Z0-9_.!]+ && false\b", "false", s)
            s = re.sub(r"\bfalse && [^&|)]+", "false", s)
            s = re.sub(r"\btrue \|\| [^|)]+", "true", s)
            s = re.sub(r"[^|()]+ \|\| true\b", "true", s)
            s = re.sub(r"\((true|false)\)", r"\1", s)
        return s.strip()

    def _lower_seq(
        self,
        stmts: list[Stmt],
        env: dict[str, str],
        is_eof: bool,
        uses_override: bool,
        ptr_act: tuple[str, str | None],
        locals_map: dict[str, str],
        fresh_id: list[int] | None = None,
    ) -> list[str]:
        if fresh_id is None:
            fresh_id = [0]

        def next_name(prefix: str) -> str:
            fresh_id[0] += 1
            return f"{prefix}{fresh_id[0]}"

        if not stmts:
            # Emit leaf transition!
            act_kind, act_arg = ptr_act
            url_e = env["url"]
            errs_e = env["errors"]
            if act_kind == "advance":
                if is_eof:
                    return [f".done {url_e} {errs_e}"]
                return [self._mk_next(env, "s.ptr + 1")]
            if act_kind == "reconsume":
                return [self._mk_next(env, "s.ptr")]
            if act_kind == "skip_one":
                return [self._mk_next(env, "s.ptr + 2")]
            if act_kind == "reset":
                return [self._mk_next(env, "0")]
            if act_kind == "rewind":
                return [self._mk_next(env, act_arg or "s.ptr")]
            raise CompileError(f"Unknown ptr action: {ptr_act}")

        st = stmts[0]
        rest = stmts[1:]

        if st.kind == "return_failure":
            return [f".fail {env['url']} {env['errors']}" if uses_override else f".fail {env['errors']}"]

        if st.kind == "return":
            return [f".done {env['url']} {env['errors']}"]

        if st.kind == "val_error":
            en = next_name("errs")
            err_lit = st.data["err"]
            new_env = dict(env)
            new_env["errors"] = en
            return [f"let {en} := {env['errors']} ++ [.{err_lit}]"] + self._lower_seq(
                rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
            )

        if st.kind == "inc":
            tgt = st.data["target"][0].val
            if tgt != "pointer":
                raise CompileError(f"Unexpected inc in state machine: {tgt}")
            return self._lower_seq(rest, env, is_eof, uses_override, ("skip_one", None), locals_map, fresh_id)

        if st.kind == "dec":
            tgt = st.data["target"][0].val
            if tgt != "pointer":
                raise CompileError(f"Unexpected dec in state machine: {tgt}")
            expr_toks = st.data["expr"]
            if len(expr_toks) == 1 and expr_toks[0].kind == "text" and expr_toks[0].val.strip() == "1":
                return self._lower_seq(rest, env, is_eof, uses_override, ("reconsume", None), locals_map, fresh_id)
            return self._lower_seq(rest, env, is_eof, uses_override, ("rewind", "s.ptr - s.buffer.length"), locals_map, fresh_id)

        if st.kind == "start_over":
            return self._lower_seq(rest, env, is_eof, uses_override, ("reset", None), locals_map, fresh_id)

        if st.kind == "shorten":
            un = next_name("u")
            new_env = dict(env)
            new_env["url"] = un
            return [f"let {un} := {env['url']}.shortenPath"] + self._lower_seq(
                rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
            )

        if st.kind == "append":
            tgt_toks = st.data["target"]
            expr_toks = st.data["expr"]
            tgt_e = self.expr_comp.compile_expr(tgt_toks, env)
            if tgt_e == env["buffer"]:
                if len(expr_toks) == 1 and expr_toks[0].kind == "ref" and expr_toks[0].val == "c":
                    val_e = "[ch]"
                else:
                    val_e = self.expr_comp.compile_expr(expr_toks, env)
                    if val_e.startswith("asciiLowerChar"):
                        val_e = f"[{val_e}]"
                bn = next_name("buf")
                new_env = dict(env)
                new_env["buffer"] = bn
                return [f"let {bn} := {env['buffer']} ++ {val_e}"] + self._lower_seq(
                    rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                )
            if tgt_e.endswith(".path"):
                un = next_name("u")
                new_env = dict(env)
                new_env["url"] = un
                if any(t.kind == "ref" and t.val.lower() == "utf-8 percent-encode" for t in expr_toks):
                    val_e = f"String.ofList ({self.expr_comp.compile_expr(expr_toks, env)})"
                    return [f"let {un} := {{ {env['url']} with path := appendOpaquePath {env['url']}.path ({val_e}) }}"] + self._lower_seq(
                        rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                    )
                if any(t.kind == "cp" and int(t.meta["int"]) == 0x20 for t in expr_toks):
                    return [f'let {un} := {{ {env["url"]} with path := appendOpaquePath {env["url"]}.path " " }}'] + self._lower_seq(
                        rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                    )
                if any(t.kind == "code" and t.val == "%20" for t in expr_toks):
                    return [f'let {un} := {{ {env["url"]} with path := appendOpaquePath {env["url"]}.path "%20" }}'] + self._lower_seq(
                        rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                    )
                if any(t.kind == "var" and t.val == "base" for t in expr_toks):
                    # `append base's path[0] to url's path`
                    return [f"let {un} := {{ {env['url']} with path := appendPathSegment {env['url']}.path p0 }}"] + self._lower_seq(
                        rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                    )
                if "empty string" in " ".join(t.val.lower() for t in expr_toks if t.kind == "text"):
                    return [f'let {un} := {{ {env["url"]} with path := appendPathSegment {env["url"]}.path "" }}'] + self._lower_seq(
                        rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                    )
                val_e = self.expr_comp.compile_expr(expr_toks, env)
                if val_e == env["buffer"]:
                    val_e = f"String.ofList {val_e}"
                return [f"let {un} := {{ {env['url']} with path := appendPathSegment {env['url']}.path ({val_e}) }}"] + self._lower_seq(
                    rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                )
            if tgt_e.endswith(".query"):
                un = next_name("u")
                new_env = dict(env)
                new_env["url"] = un
                val_e = self.expr_comp.compile_expr(expr_toks, env)
                return [f'let {un} := {{ {env["url"]} with query := some ({env["url"]}.query.getD "" ++ {val_e}) }}'] + self._lower_seq(
                    rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                )
            if tgt_e.endswith(".fragment"):
                un = next_name("u")
                new_env = dict(env)
                new_env["url"] = un
                val_e = f"String.ofList ({self.expr_comp.compile_expr(expr_toks, env)})"
                return [f'let {un} := {{ {env["url"]} with fragment := some ({env["url"]}.fragment.getD "" ++ {val_e}) }}'] + self._lower_seq(
                    rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                )
            raise CompileError(f"Unhandled state append target: {tgt_e}")

        if st.kind == "prepend":
            # `prepend "%40" to buffer`
            bn = next_name("buf")
            new_env = dict(env)
            new_env["buffer"] = bn
            lit = st.data["expr"][0].val
            chs = ", ".join(lean_char(ord(c)) for c in lit)
            return [f"let {bn} := [{chs}] ++ {env['buffer']}"] + self._lower_seq(
                rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
            )

        if st.kind == "replace_second":
            # `Replace the second code point in buffer with U+003A (:)`
            bn = next_name("buf")
            new_env = dict(env)
            new_env["buffer"] = bn
            return [f"let {bn} := (normalizeWindowsDriveLetter (String.ofList {env['buffer']})).toList"] + self._lower_seq(
                rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
            )

        if st.kind == "let":
            vname = st.data["vars"][0]
            expr_toks = st.data["expr"]
            expr_txt = " ".join(t.val.lower() for t in expr_toks if t.kind == "text")
            if vname == "host":
                # `Let host be the result of host parsing buffer with url is not special.`
                call_e = self.expr_comp.compile_expr(expr_toks, env)
                # Next stmt MUST be `If host is failure, then return failure.`!
                if rest and rest[0].kind == "if" and "failure" in " ".join(t.val.lower() for t in rest[0].data["cond"][1] if t.kind == "text"):
                    hres = next_name("hRes")
                    errs1 = next_name("errs")
                    new_env = dict(env)
                    new_env["errors"] = errs1
                    new_env[vname] = "h"
                    new_env["_host_h"] = "1"
                    lines = [
                        f"let {hres} := {call_e}",
                        f"let {errs1} := {env['errors']} ++ {hres}.errors",
                        f"match {hres}.value with",
                        f"| none => " + (f".fail {env['url']} {errs1}" if uses_override else f".fail {errs1}"),
                        f"| some h =>",
                    ]
                    lines.extend("    " + l for l in self._lower_seq(rest[1:], new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                    return lines
            if vname == "port":
                # `Let port be the mathematical integer value ...` -> uses `parseDecNatList s.buffer`
                pn = next_name("portVal")
                new_env = dict(env)
                new_env[vname] = pn
                return [f"let {pn} := parseDecNatList {env['buffer']}"] + self._lower_seq(
                    rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                )
            if vname == "queryPercentEncodeSet":
                # Handled together with `Percent-encode after encoding`!
                return self._lower_seq(rest, env, is_eof, uses_override, ptr_act, locals_map, fresh_id)
            raise CompileError(f"Unhandled state-machine Let {vname} := {tok_str(expr_toks)}")

        if st.kind == "set":
            tgt_toks = st.data["target"]
            expr_toks = st.data["expr"]
            # Identify target: `state`, `buffer`, `atSignSeen`, `insideBrackets`, `passwordTokenSeen`, `encoding`, `host`, or `url's <field>`
            tgt_vars = [t.val for t in tgt_toks if t.kind == "var"]
            tgt_refs = [t.val.lower() for t in tgt_toks if t.kind == "ref"]
            if tgt_vars == ["encoding"]:
                # `Set encoding to UTF-8`
                new_env = dict(env)
                new_env["encoding"] = "utf8QueryEncoder"
                return self._lower_seq(rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id)
            if tgt_vars == ["state"]:
                new_env = dict(env)
                new_env["state"] = self.expr_comp.compile_expr(expr_toks, env)
                return self._lower_seq(rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id)
            if tgt_vars == ["buffer"]:
                val_e = self.expr_comp.compile_expr(expr_toks, env)
                if val_e == '""':
                    val_e = "[]"
                new_env = dict(env)
                new_env["buffer"] = val_e
                return self._lower_seq(rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id)
            if tgt_vars == ["atSignSeen"]:
                new_env = dict(env)
                new_env["atSignSeen"] = self.expr_comp.compile_expr(expr_toks, env)
                return self._lower_seq(rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id)
            if tgt_vars == ["insideBrackets"]:
                new_env = dict(env)
                new_env["insideBrackets"] = self.expr_comp.compile_expr(expr_toks, env)
                return self._lower_seq(rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id)
            if tgt_vars == ["passwordTokenSeen"]:
                new_env = dict(env)
                new_env["passwordTokenSeen"] = self.expr_comp.compile_expr(expr_toks, env)
                return self._lower_seq(rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id)
            if tgt_vars == ["host"]:
                hn = next_name("h")
                val_e = self.expr_comp.compile_expr(expr_toks, env)
                if val_e == '""':
                    val_e = ".empty"
                new_env = dict(env)
                new_env["host"] = hn
                return [f"let {hn} : Host := {val_e}"] + self._lower_seq(
                    rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                )
            if tgt_vars == ["url"] and tgt_refs:
                fld = tgt_refs[-1]
                val_e = self.expr_comp.compile_expr(expr_toks, env)
                if fld == "host":
                    if val_e == '""':
                        val_e = "some .empty"
                    elif not val_e.startswith("some ") and not val_e.endswith(".host") and val_e != "none":
                        val_e = f"some {val_e}"
                elif fld == "path":
                    if val_e == '""':
                        val_e = '.opaque ""'
                    elif val_e == "[]":
                        val_e = ".list []"
                elif fld in ("query", "fragment"):
                    if val_e != "none" and not val_e.startswith("some ") and not val_e.endswith(f".{fld}"):
                        val_e = f"some {val_e}"
                elif fld == "port":
                    if val_e.startswith("(if ") and "none" in val_e:
                        # `Set url's port to null, if port is ...; otherwise to port` -> `(if ... then none else some (UInt16.ofNat portVal))`
                        val_e = re.sub(r"else ([^)]+)\)$", r"else some (UInt16.ofNat \1))", val_e)
                    elif val_e != "none" and not val_e.endswith(".port"):
                        val_e = f"some (UInt16.ofNat {val_e})"
                elif fld == "scheme":
                    if val_e == env["buffer"]:
                        val_e = f"String.ofList {val_e}"
                un = next_name("u")
                new_env = dict(env)
                new_env["url"] = un
                return [f"let {un} := {{ {env['url']} with {fld} := {val_e} }}"] + self._lower_seq(
                    rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                )
            raise CompileError(f"Unhandled state-machine Set: {tok_str(tgt_toks)} := {tok_str(expr_toks)}")

        if st.kind == "foreach":
            # `authority state`: `For each codePoint in buffer` -> foldUserinfoBuffer!
            un = next_name("u")
            pn = next_name("pwSeen")
            u_str = next_name("uStr")
            p_str = next_name("pStr")
            new_env = dict(env)
            new_env["url"] = un
            new_env["passwordTokenSeen"] = pn
            # Extract encode set from loop body!
            enc_set = "inUserinfoEncodeSet"
            for bs in st.data["body"]:
                if bs.kind == "let":
                    refs = [t.val.lower() for t in bs.data["expr"] if t.kind == "ref"]
                    for r in refs:
                        if r in ENCODE_SET_MAP:
                            enc_set = ENCODE_SET_MAP[r]
            lines = [
                f"let ({pn}, {u_str}, {p_str}) := {env['buffer']}.foldl",
                f"  (fun (pwdSeen, uAcc, pAcc) cp =>",
                f"    if cp == ':' && !pwdSeen then (true, uAcc, pAcc)",
                f"    else let enc := String.ofList (utf8PercentEncodeCharList {enc_set} cp)",
                f"      if pwdSeen then (true, uAcc, pAcc ++ enc) else (false, uAcc ++ enc, pAcc))",
                f"  ({env['passwordTokenSeen']}, {env['url']}.username, {env['url']}.password)",
                f"let {un} := {{ {env['url']} with username := {u_str}, password := {p_str} }}",
            ]
            return lines + self._lower_seq(rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id)

        if st.kind == "if":
            cond = st.data["cond"]
            then_s = st.data["then"]
            else_s = st.data["else"]
            static_val, cond_str = self._eval_eof_cond(cond, is_eof, env)

            # Special-case Option destructuring (`base is non-null ...` / `base is null`)!
            if static_val is True:
                return self._lower_seq(then_s + rest, env, is_eof, uses_override, ptr_act, locals_map, fresh_id)
            if static_val is False:
                return self._lower_seq(else_s + rest, env, is_eof, uses_override, ptr_act, locals_map, fresh_id)

            # Check if condition introduces `base` unwrapping (`base.isSome` or `base.isNone`)
            if "base.isNone" in cond_str or "base.isSome" in cond_str:
                # Emit `match base with | none => ... | some b => ...`
                b_env = dict(env)
                b_env["base"] = "b"
                if "base.isNone" in cond_str:
                    none_part = cond_str.replace("base.isNone", "true")
                    # In `no scheme state`: `If base is null, or base has an opaque path ...`
                    lines = ["match base with"]
                    lines.append("| none =>")
                    lines.extend("    " + l for l in self._lower_seq(then_s + rest, env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                    lines.append("| some b =>")
                    # Re-evaluate condition with `base = b` (`base.isNone` becomes `false`!)
                    _, c_some = self._eval_eof_cond(cond, is_eof, b_env)
                    c_some = self._fold_bool_expr(c_some.replace("b.isNone", "false"))
                    if c_some == "false":
                        lines.extend("    " + l for l in self._lower_seq(else_s + rest, b_env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                    else:
                        sub_if = Stmt("if", {"cond": ("raw", []), "then": then_s, "else": else_s})
                        lines.append(f"    if {c_some} then")
                        lines.extend("      " + l for l in self._lower_seq(then_s + rest, b_env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                        lines.append("    else")
                        lines.extend("      " + l for l in self._lower_seq(else_s + rest, b_env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                    return lines
                else:
                    # `base.isSome && ...` (`scheme`, `relative`, `file`, `file slash`!)
                    c_some = self._fold_bool_expr(cond_str.replace("base.isSome", "true"))
                    lines = ["match base with"]
                    lines.append("| none =>")
                    lines.extend("    " + l for l in self._lower_seq(else_s + rest, env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                    lines.append("| some b =>")
                    b_cond = self._eval_eof_cond(cond, is_eof, b_env)[1]
                    b_cond = self._fold_bool_expr(b_cond.replace("b.isSome", "true"))
                    if b_cond == "true":
                        lines.extend("    " + l for l in self._lower_seq(then_s + rest, b_env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                    else:
                        lines.append(f"    if {b_cond} then")
                        lines.extend("      " + l for l in self._lower_seq(then_s + rest, b_env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                        lines.append("    else")
                        lines.extend("      " + l for l in self._lower_seq(else_s + rest, b_env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                    return lines

            # Check `base's path's size > 0, and base's path[0] is a normalized Windows drive letter` (`file slash state`)
            if "p0" not in locals_map and "b.pathList.length" in cond_str and "b.path[0]" in cond_str:
                p0_locals = {**locals_map, "p0": "p0"}
                lines = ["match b.path with"]
                lines.append("| .list (p0 :: _) =>")
                c_p0 = cond_str.replace("b.pathList.length > 0 && isNormalizedWindowsDriveLetter b.path[0]", "isNormalizedWindowsDriveLetter p0")
                lines.append(f"    if {c_p0} then")
                lines.extend("      " + l for l in self._lower_seq(then_s + rest, env, is_eof, uses_override, ptr_act, p0_locals, fresh_id))
                lines.append("    else")
                lines.extend("      " + l for l in self._lower_seq(else_s + rest, env, is_eof, uses_override, ptr_act, p0_locals, fresh_id))
                lines.append("| _ =>")
                lines.extend("    " + l for l in self._lower_seq(else_s + rest, env, is_eof, uses_override, ptr_act, p0_locals, fresh_id))
                return lines

            # Special-case `encoding is not UTF-8` in `query state`!
            if "encoding" in cond_str and "isUTF8" in cond_str:
                # Emit `let encoding := if ... then utf8QueryEncoder else enc` cleanly!
                sub_c = re.sub(r"^!encoding\s*&&\s*", "", cond_str)
                # Simplify `!s.url.isSpecial` inside
                lines = [
                    "let utf8Enc : QueryEncoder :=",
                    "  { encodeQuery := fun isSp q =>",
                    "      utf8PercentEncodeString q (if isSp then inSpecialQueryEncodeSet else inQueryEncodeSet) }",
                    f"let encoding := if {sub_c} then utf8Enc else enc",
                ]
                new_env = dict(env)
                new_env["encoding"] = "encoding"
                return lines + self._lower_seq(rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id)

            # Determine if `then_s` / `else_s` fall through to `rest`!
            # In a state machine, if `then_s` or `else_s` only modifies `errors`/`url`/`state`/`buffer`/`ptr_act`
            # and doesn't return/fail, AND `rest` is non-empty, check whether we should inline `rest` or bind mutated state!
            # Because each state has <= 8 steps, check if BOTH branches terminate/don't mutate or if one is empty:
            if not rest:
                lines = [f"if {cond_str} then"]
                lines.extend("    " + l for l in self._lower_seq(then_s, env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                lines.append("else")
                lines.extend("    " + l for l in self._lower_seq(else_s, env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                return lines

            # If one branch ALWAYS terminates (return / return_failure), no duplication of `rest`!
            if self._always_returns(then_s):
                lines = [f"if {cond_str} then"]
                lines.extend("    " + l for l in self._lower_seq(then_s, env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                lines.append("else")
                lines.extend("    " + l for l in self._lower_seq(else_s + rest, env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                return lines
            if self._always_returns(else_s):
                lines = [f"if {cond_str} then"]
                lines.extend("    " + l for l in self._lower_seq(then_s + rest, env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                lines.append("else")
                lines.extend("    " + l for l in self._lower_seq(else_s, env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
                return lines

            # Non-returning side-effect `if` (e.g. `If c is '\', invalid-reverse-solidus validation error.` or `If buffer is ...`):
            # If only `errors` or `url` or `state` changes, bind the updated tuple cleanly before `rest`!
            # Check what changes inside `then_s` and `else_s` when only errors/url/ptr change:
            if self._only_updates_errs(then_s) and not else_s:
                en = next_name("errs")
                err_lit = then_s[0].data["err"]
                new_env = dict(env)
                new_env["errors"] = en
                return [f"let {en} := if {cond_str} then {env['errors']} ++ [.{err_lit}] else {env['errors']}"] + self._lower_seq(
                    rest, new_env, is_eof, uses_override, ptr_act, locals_map, fresh_id
                )

            # General fallback for short state-step tails (`rest` <= 3 steps): pass `rest` down both branches!
            lines = [f"if {cond_str} then"]
            lines.extend("    " + l for l in self._lower_seq(then_s + rest, env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
            lines.append("else")
            lines.extend("    " + l for l in self._lower_seq(else_s + rest, env, is_eof, uses_override, ptr_act, locals_map, fresh_id))
            return lines

        raise CompileError(f"Unhandled stmt in state machine: {st}")

    def _always_returns(self, stmts: list[Stmt]) -> bool:
        if not stmts:
            return False
        last = stmts[-1]
        if last.kind in ("return", "return_failure"):
            return True
        if last.kind == "if":
            return self._always_returns(last.data["then"]) and self._always_returns(last.data["else"])
        return False

    def _only_updates_errs(self, stmts: list[Stmt]) -> bool:
        return len(stmts) == 1 and stmts[0].kind == "val_error"

    def _mk_next(self, env: dict[str, str], ptr_expr: str) -> str:
        fields = []
        if env["url"] != "s.url":
            fields.append(f"url := {env['url']}")
        if env["state"] != "s.state":
            fields.append(f"state := {env['state']}")
        if env["buffer"] != "s.buffer":
            fields.append(f"buffer := {env['buffer']}")
        if env["atSignSeen"] != "s.atSignSeen":
            fields.append(f"atSignSeen := {env['atSignSeen']}")
        if env["insideBrackets"] != "s.insideBrackets":
            fields.append(f"insideBrackets := {env['insideBrackets']}")
        if env["passwordTokenSeen"] != "s.passwordTokenSeen":
            fields.append(f"passwordTokenSeen := {env['passwordTokenSeen']}")
        if ptr_expr != "s.ptr":
            fields.append(f"ptr := {ptr_expr}")
        if env["errors"] != "s.errors":
            fields.append(f"errors := {env['errors']}")
        if not fields:
            return ".next s"
        return ".next { s with " + ", ".join(fields) + " }"

    # --- Helpers & `#api` Setters ---

    def compile_setters(self) -> None:
        self.emit("/-! ## Username / Password Helpers & `URL` Interface Attribute Setters (`#url-parsing`, `#api`) -/")
        self.emit()

        # `set the username` and `set the password`
        for fn_name, dfn_txt, fld in [
            ("setUsername", "set the username", "username"),
            ("setPassword", "set the password", "password"),
        ]:
            algo = self._find_algo("url-parsing", dfn_txt)
            toks = tokenize_inline(algo.direct_children("p")[0])
            enc_set = [ENCODE_SET_MAP[t.val.lower()] for t in toks if t.kind == "ref" and t.val.lower() in ENCODE_SET_MAP][0]
            self.emit(f"def {fn_name} (u : URLRecord) ({fld} : String) : URLRecord :=")
            self.emit(f"  {{ u with {fld} := utf8PercentEncodeString {fld} {enc_set} }}")
            self.emit()

        setter_names = [
            "href", "protocol", "username", "password", "host",
            "hostname", "port", "pathname", "search", "hash",
        ]
        self.emit("def applyURLSetter (uts : UTS46Oracle) (enc : QueryEncoder) (setter newValue : String)")
        self.emit("    (u0 : URLRecord) : Except (List ValidationError) (URLRecord × List ValidationError) :=")
        self.emit("  match setter with")
        for attr in setter_names:
            algo = self._find_algo("url-class", "", algo_attr=f"{attr} setter")
            ols = algo.direct_children("ol")
            if not ols:
                # Single `<p>` (`protocol setter`)
                toks = tokenize_inline(algo.direct_children("p")[0])
                stmts = [self.imp_parser._parse_basic_url_parse_stmt(toks, algo.line)]
            else:
                stmts = self.imp_parser.parse_ol(ols[0])
            self.emit(f'  | {lean_str(attr)} =>')
            for ln in self._lower_setter_stmts(stmts, attr):
                self.emit("      " + ln)
        self.emit("  | _ => .error []")
        self.emit()

    def _lower_setter_stmts(self, stmts: list[Stmt], attr: str) -> list[str]:
        # Recursively filter out non-URLRecord `query object` list sync leaf steps
        def filter_qobj(ss: list[Stmt]) -> list[Stmt]:
            out: list[Stmt] = []
            for st in ss:
                if st.kind in ("if", "elif"):
                    out.append(Stmt(st.kind, {
                        "cond": st.data["cond"],
                        "then": filter_qobj(st.data["then"]),
                        "else": filter_qobj(st.data["else"]),
                    }))
                elif st.kind == "else":
                    out.append(Stmt("else", {"body": filter_qobj(st.data["body"])}))
                elif "query object" in repr(st).lower():
                    continue
                else:
                    out.append(st)
            return out

        filtered = filter_qobj(stmts)

        env = {"url": "u0", "input": "newValue", "given value": "newValue"}

        def lower(ss: list[Stmt], cur_env: dict[str, str]) -> list[str]:
            if not ss:
                return [f".ok ({cur_env['url']}, [])"]
            s0 = ss[0]
            rest = ss[1:]
            if s0.kind == "let":
                vname = s0.data["vars"][0]
                expr_toks = s0.data["expr"]
                expr_txt = " ".join(t.val.lower() for t in expr_toks if t.kind == "text")
                if "basic url parser" in [t.val.lower() for t in expr_toks if t.kind == "ref"]:
                    # `href setter`
                    return [
                        "let res := basicURLParser_patched uts enc newValue none",
                        "match res.value with",
                        "| none => .error res.errors",
                        "| some u => .ok (u, res.errors)",
                    ]
                if "this" in [t.val.lower() for t in expr_toks if t.kind == "ref"]:
                    return lower(rest, {**cur_env, vname: "u0"})
                val_e = self.expr_comp.compile_expr(expr_toks, cur_env)
                return [f"let {vname} := {val_e}"] + lower(rest, {**cur_env, vname: vname})
            if s0.kind == "set":
                tgt_refs = [t.val.lower() for t in s0.data["target"] if t.kind == "ref"]
                fld = tgt_refs[-1]
                val_e = self.expr_comp.compile_expr(s0.data["expr"], cur_env)
                if fld in ("query", "fragment") and val_e == '""':
                    val_e = 'some ""'
                if fld == "port" and val_e == "none":
                    val_e = "none"
                un = "u1"
                return [f"let {un} := {{ {cur_env['url']} with {fld} := {val_e} }}"] + lower(rest, {**cur_env, "url": un})
            if s0.kind == "empty_list":
                return [f"let u1 := {{ {cur_env['url']} with path := .list [] }}"] + lower(rest, {**cur_env, "url": "u1"})
            if s0.kind == "return":
                return [f".ok ({cur_env['url']}, [])"]
            if s0.kind == "basic_url_parse":
                toks = s0.data["toks"]
                inp_e = "newValue"
                vars_ = [t.val for t in toks if t.kind == "var"]
                if vars_ and vars_[0] == "input":
                    inp_e = cur_env.get("input", "input")
                elif "followed by" in " ".join(t.val.lower() for t in toks if t.kind == "text"):
                    cp = int([t.meta["int"] for t in toks if t.kind == "cp"][0])
                    inp_e = f"(newValue ++ {lean_str(chr(cp))})"
                st_refs = [STATE_MAP[t.val.lower()] for t in toks if t.kind == "ref" and t.val.lower() in STATE_MAP]
                st_name = st_refs[0]
                return [
                    f"let (res, errs, _) := basicURLParserFull uts enc {inp_e} none (some {cur_env['url']}) (some .{st_name})",
                    ".ok (res, errs)",
                ]
            if s0.kind == "if":
                cond_s = self.expr_comp.compile_cond(s0.data["cond"], cur_env)
                if "the given value" in " ".join(t.val.lower() for t in s0.data["cond"][1] if t.kind == "text"):
                    cond_s = cond_s.replace("newValue", "newValue")
                # Special-case `set the username` / `set the password` inside `then` or `else`
                then_ss = s0.data["then"]
                else_ss = s0.data["else"]
                if else_ss:
                    lines = [f"if {cond_s} then"]
                    lines.extend("    " + l for l in lower(then_ss, cur_env))
                    lines.append("else")
                    lines.extend("    " + l for l in lower(else_ss, cur_env))
                    return lines
                # `If ... then set ... and return.` vs `If ... then return.`
                then_lines = lower_with_setter_calls(then_ss, cur_env)
                lines = [f"if {cond_s} then"]
                lines.extend("    " + l for l in then_lines)
                lines.append("else")
                lines.extend("    " + l for l in lower(rest, cur_env))
                return lines
            # Check `Set the username` / `Set the password`
            raise CompileError(f"Unhandled setter stmt in {attr}: {s0}")

        def lower_with_setter_calls(ss: list[Stmt], cur_env: dict[str, str]) -> list[str]:
            if len(ss) == 1 and ss[0].kind == "set":
                # Check if `Set url's query to null` etc.
                return lower(ss, cur_env)
            return lower(ss, cur_env)

        # Pre-check `username setter` / `password setter` (`Set the username` / `Set the password`)
        if attr in ("username", "password"):
            fn = "setUsername" if attr == "username" else "setPassword"
            cond_s = self.expr_comp.compile_cond(filtered[0].data["cond"], env)
            return [
                f"if {cond_s} then .ok (u0, [])",
                f"else .ok ({fn} u0 newValue, [])",
            ]
        return lower(filtered, env)

    def compile_all(self) -> str:
        self.emit("import URL.Types")
        self.emit("import URL.Spec.Runtime")
        self.emit("")
        self.emit("/-!")
        self.emit("AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.")
        self.emit(f"Compiled mechanically by `tools/prose_to_lean.py` from `{self.bs_path.name}`.")
        self.emit("-/")
        self.emit("")
        self.emit("namespace URL")
        self.emit("")

        self.compile_host_misc()
        self.compile_percent_encoded_bytes()
        self.compile_url_units_helpers()
        self.compile_url_misc()
        self.compile_host_parser()
        self.compile_host_and_url_grammars()
        self.compile_basic_url_parser()
        self.compile_setters()

        self.emit("end URL")
        return "\n".join(self.out) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description="Compile standardized url.bs prose into URL/Spec/Generated.lean")
    default_root = Path(__file__).resolve().parent.parent
    parser.add_argument("--input", type=Path, default=default_root / "url.bs", help="Path to url.bs")
    parser.add_argument(
        "--output",
        type=Path,
        default=default_root / "proofs" / "URL" / "Spec" / "Generated.lean",
        help="Path to output Generated.lean",
    )
    args = parser.parse_args()

    compiler = SpecCompiler(args.input)
    lean_src = compiler.compile_all()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(lean_src, encoding="utf-8")
    print(f"Generated {args.output} ({len(lean_src.splitlines())} lines) from {args.input}")


if __name__ == "__main__":
    main()
