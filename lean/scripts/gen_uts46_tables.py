#!/usr/bin/env python3
"""Generate `UTS46/Tables.lean` from Unicode 18.0.0 UCD + UTS #46 data files.

Reads:
  - `<unicode-dir>/idna/IdnaMappingTable.txt`
  - `<unicode-dir>/ucd/UnicodeData.txt`
  - `<unicode-dir>/ucd/CompositionExclusions.txt`
  - `<unicode-dir>/ucd/extracted/DerivedBidiClass.txt`
  - `<unicode-dir>/ucd/extracted/DerivedJoiningType.txt`

Emits compact bit-packed sorted `Array UInt64` / `Array UInt32` tables with
binary search and explicit ASCII (`c.toNat < 0x80`) and BOM (`U+FEFF`) fast
paths so both runtime execution and formal Lean 4 proofs are fast.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

CHUNK_SIZE = 128

MISSING_BIDI_NAME = {
    "Left_To_Right": "L",
    "Right_To_Left": "R",
    "Arabic_Letter": "AL",
    "European_Terminator": "ET",
}

BIDI_CODE = {
    "L": 0,
    "R": 1,
    "AL": 2,
    "EN": 3,
    "ES": 4,
    "ET": 5,
    "AN": 6,
    "CS": 7,
    "NSM": 8,
    "BN": 9,
    "ON": 10,
}

JOIN_CODE = {
    "U": 0,
    "L": 1,
    "R": 2,
    "D": 3,
    "T": 4,
}


def merge_ranges(pairs: list[tuple[int, int]]) -> list[tuple[int, int, int]]:
    out: list[tuple[int, int, int]] = []
    for cp, val in pairs:
        if out and out[-1][1] + 1 == cp and out[-1][2] == val:
            out[-1] = (out[-1][0], cp, val)
        else:
            out.append((cp, cp, val))
    return out


def format_u64_array(name: str, vals: list[int]) -> list[str]:
    if not vals:
        return [f"def {name} : Array UInt64 := #[]", ""]
    lines = [f'def {name} : Array UInt64 := decodeHexU64 "']
    for i in range(0, len(vals), 8):
        row = "".join(f"{v:016x}" for v in vals[i : i + 8])
        if i + 8 < len(vals):
            lines[-1] += row + "\\"
            lines.append("  ")
        else:
            lines[-1] += row + '"'
    lines.append("")
    return lines


def format_u32_array(name: str, vals: list[int]) -> list[str]:
    if not vals:
        return [f"def {name} : Array UInt32 := #[]", ""]
    lines = [f'def {name} : Array UInt32 := decodeHexU32 "']
    for i in range(0, len(vals), 16):
        row = "".join(f"{v:06x}" for v in vals[i : i + 16])
        if i + 16 < len(vals):
            lines[-1] += row + "\\"
            lines.append("  ")
        else:
            lines[-1] += row + '"'
    lines.append("")
    return lines


def generate(unicode_dir: Path) -> str:
    # 1. UnicodeData.txt
    marks: set[int] = set()
    ccc_map: dict[int, int] = {}
    decomp_map: dict[int, list[int]] = {}
    for line in (unicode_dir / "ucd/UnicodeData.txt").read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        fields = line.split(";")
        cp = int(fields[0], 16)
        cat = fields[2]
        ccc = int(fields[3])
        decomp = fields[5]
        if cat.startswith("M"):
            marks.add(cp)
        if ccc != 0:
            ccc_map[cp] = ccc
        if decomp and not decomp.startswith("<"):
            decomp_map[cp] = [int(x, 16) for x in decomp.split()]

    def full_decomp(cp: int) -> list[int]:
        if 0xAC00 <= cp <= 0xD7A3:
            s_idx = cp - 0xAC00
            l_cp = 0x1100 + s_idx // 588
            v_cp = 0x1161 + (s_idx % 588) // 28
            t_idx = s_idx % 28
            return [l_cp, v_cp] if t_idx == 0 else [l_cp, v_cp, 0x11A7 + t_idx]
        d = decomp_map.get(cp)
        if d is None:
            return [cp]
        out: list[int] = []
        for x in d:
            out.extend(full_decomp(x))
        return out

    # 2. CompositionExclusions.txt -> primary composites
    exclusions: set[int] = set()
    for line in (unicode_dir / "ucd/CompositionExclusions.txt").read_text(encoding="utf-8").splitlines():
        code = line.split("#", 1)[0].strip()
        if not code:
            continue
        if ".." in code:
            lo, hi = (int(x, 16) for x in code.split(".."))
            exclusions.update(range(lo, hi + 1))
        else:
            exclusions.add(int(code, 16))

    comp_pairs: list[tuple[int, int, int]] = []
    for cp, d in decomp_map.items():
        if len(d) == 2 and cp not in exclusions and ccc_map.get(d[0], 0) == 0:
            comp_pairs.append((d[0], d[1], cp))
    comp_pairs.sort(key=lambda t: (t[0] << 21) | t[1])

    # 3. DerivedBidiClass.txt (with @missing defaults)
    bidi_arr = ["L"] * 0x110000
    bidi_lines = (unicode_dir / "ucd/extracted/DerivedBidiClass.txt").read_text(encoding="utf-8").splitlines()
    for line in bidi_lines:
        if line.startswith("# @missing:"):
            rest = line.split(":", 1)[1].strip()
            rng, cls_name = [x.strip() for x in rest.split(";")]
            lo, hi = (int(x, 16) for x in rng.split(".."))
            cls = MISSING_BIDI_NAME[cls_name]
            for cp in range(lo, hi + 1):
                bidi_arr[cp] = cls
    for line in bidi_lines:
        code = line.split("#", 1)[0].strip()
        if not code:
            continue
        rng, cls = [x.strip() for x in code.split(";")]
        lo, hi = (int(x, 16) for x in rng.split("..")) if ".." in rng else (int(rng, 16), int(rng, 16))
        for cp in range(lo, hi + 1):
            bidi_arr[cp] = cls

    # 4. DerivedJoiningType.txt
    join_arr = ["U"] * 0x110000
    for line in (unicode_dir / "ucd/extracted/DerivedJoiningType.txt").read_text(encoding="utf-8").splitlines():
        code = line.split("#", 1)[0].strip()
        if not code:
            continue
        rng, jt = [x.strip() for x in code.split(";")]
        lo, hi = (int(x, 16) for x in rng.split("..")) if ".." in rng else (int(rng, 16), int(rng, 16))
        for cp in range(lo, hi + 1):
            join_arr[cp] = jt

    # 5. IdnaMappingTable.txt
    # status: 0=valid/deviation, 1=ignored, 2=disallowed, 3=mapped
    idna_status = [2] * 0x110000
    idna_mapped: dict[int, list[int]] = {}
    for line in (unicode_dir / "idna/IdnaMappingTable.txt").read_text(encoding="utf-8").splitlines():
        code = line.split("#", 1)[0].strip()
        if not code:
            continue
        parts = [x.strip() for x in code.split(";")]
        rng, st = parts[0], parts[1]
        mp = [int(x, 16) for x in parts[2].split()] if len(parts) > 2 and parts[2] else []
        lo, hi = (int(x, 16) for x in rng.split("..")) if ".." in rng else (int(rng, 16), int(rng, 16))
        for cp in range(lo, hi + 1):
            if st in ("valid", "deviation"):
                idna_status[cp] = 0
            elif st == "ignored":
                idna_status[cp] = 1
            elif st == "mapped":
                idna_status[cp] = 3
                idna_mapped[cp] = mp
            else:
                idna_status[cp] = 2

    # Assert all 7 ASCII/BOM fast-path invariants against the Unicode 18.0.0 source data!
    for cp in range(0x80):
        if 0x41 <= cp <= 0x5A:
            assert idna_status[cp] == 3 and idna_mapped[cp] == [cp + 32], f"ASCII upper {hex(cp)}"
        else:
            assert idna_status[cp] == 0, f"ASCII non-upper {hex(cp)}"
        assert ccc_map.get(cp, 0) == 0, f"ASCII ccc {hex(cp)}"
        assert cp not in marks, f"ASCII mark {hex(cp)}"
        assert cp not in decomp_map, f"ASCII decomp {hex(cp)}"
        assert join_arr[cp] == "U", f"ASCII join {hex(cp)}"
        assert bidi_arr[cp] not in ("R", "AL", "AN"), f"ASCII RTL {hex(cp)}"
    assert idna_status[0xFEFF] == 1, "U+FEFF must be ignored"
    for a, b, _ in comp_pairs:
        assert b >= 0x80, f"composePair ASCII rhs {hex(a)}, {hex(b)}"
        if a < 0x80:
            assert a in (0x3C, 0x3D, 0x3E) or (0x41 <= a <= 0x5A) or (0x61 <= a <= 0x7A), (
                f"unexpected ASCII compose lhs {hex(a)}"
            )

    # Pack tables (all >= 0x80; ASCII handled by explicit fast paths)
    idna_vi_ranges = merge_ranges(
        [(cp, idna_status[cp]) for cp in range(0x80, 0x110000) if idna_status[cp] in (0, 1)]
    )
    idna_vi_u64 = [(lo << 43) | (hi << 22) | st for lo, hi, st in idna_vi_ranges]

    m1_pairs = [
        (cp, idna_mapped[cp][0])
        for cp in range(0x80, 0x110000)
        if idna_status[cp] == 3 and len(idna_mapped[cp]) == 1
    ]
    m1_ranges: list[tuple[int, int, int]] = []
    for cp, tgt in m1_pairs:
        if m1_ranges and m1_ranges[-1][1] + 1 == cp and m1_ranges[-1][2] + (cp - m1_ranges[-1][0]) == tgt:
            m1_ranges[-1] = (m1_ranges[-1][0], cp, m1_ranges[-1][2])
        else:
            m1_ranges.append((cp, cp, tgt))
    idna_m1_u64 = [(lo << 43) | (hi << 22) | tgt for lo, hi, tgt in m1_ranges]

    idna_mm_idx: list[int] = []
    idna_mm_pool: list[int] = []
    for cp in range(0x80, 0x110000):
        if idna_status[cp] == 3 and len(idna_mapped[cp]) > 1:
            seq = idna_mapped[cp]
            assert len(seq) < 256
            off = len(idna_mm_pool)
            idna_mm_pool.extend(seq)
            idna_mm_idx.append((cp << 32) | (off << 8) | len(seq))

    fd1_u64: list[int] = []
    fdm_idx: list[int] = []
    fdm_pool: list[int] = []
    for cp in sorted(decomp_map):
        if cp < 0x80 or (0xAC00 <= cp <= 0xD7A3):
            continue
        seq = full_decomp(cp)
        if len(seq) == 1:
            fd1_u64.append((cp << 21) | seq[0])
        else:
            assert len(seq) < 256
            off = len(fdm_pool)
            fdm_pool.extend(seq)
            fdm_idx.append((cp << 32) | (off << 8) | len(seq))

    comp_u64 = [(a << 42) | (b << 21) | c for a, b, c in comp_pairs]

    ccc_ranges = merge_ranges([(cp, v) for cp, v in sorted(ccc_map.items()) if cp >= 0x80])
    ccc_u64 = [(lo << 43) | (hi << 22) | v for lo, hi, v in ccc_ranges]

    mark_ranges = merge_ranges([(cp, 1) for cp in sorted(marks) if cp >= 0x80])
    mark_u64 = [(lo << 43) | (hi << 22) | 1 for lo, hi, _ in mark_ranges]

    bidi_ranges = merge_ranges(
        [(cp, BIDI_CODE.get(bidi_arr[cp], 11)) for cp in range(0x80, 0x110000) if bidi_arr[cp] != "L"]
    )
    bidi_u64 = [(lo << 43) | (hi << 22) | v for lo, hi, v in bidi_ranges]

    join_ranges = merge_ranges(
        [(cp, JOIN_CODE[join_arr[cp]]) for cp in range(0x80, 0x110000) if join_arr[cp] in ("L", "R", "D", "T")]
    )
    join_u64 = [(lo << 43) | (hi << 22) | v for lo, hi, v in join_ranges]

    out: list[str] = [
        "module",
        "",
        "public import Infra",
        "",
        "/-!",
        "AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.",
        "Generated mechanically by `lean/scripts/gen_uts46_tables.py` from Unicode 18.0.0 UCD and",
        "UTS #46 (`IdnaMappingTable.txt`, `UnicodeData.txt`, `CompositionExclusions.txt`,",
        "`DerivedBidiClass.txt`, `DerivedJoiningType.txt`).",
        "-/",
        "",
        "namespace UTS46",
        "",
        "@[expose] public section",
        "",
        "inductive MapResult where",
        "  | valid",
        "  | ignored",
        "  | disallowed",
        "  | mapped (chars : List Char)",
        "  deriving DecidableEq, Repr",
        "",
        "inductive BidiClass where",
        "  | L | R | AL | EN | ES | ET | AN | CS | NSM | BN | ON | other",
        "  deriving DecidableEq, Repr",
        "",
        "inductive JoiningType where",
        "  | U | L | R | D | T",
        "  deriving DecidableEq, Repr",
        "",
        "end",
        "",
        "/-! ## Opaque Packed Unicode 18.0.0 Tables & Binary Search -/",
        "",
        "public section",
        "",
        "private def hexByteVal (b : UInt8) : UInt64 :=",
        "  if 0x30 ≤ b && b ≤ 0x39 then (b - 0x30).toUInt64",
        "  else if 0x61 ≤ b && b ≤ 0x66 then (b - 0x61 + 10).toUInt64",
        "  else if 0x41 ≤ b && b ≤ 0x46 then (b - 0x41 + 10).toUInt64",
        "  else 0",
        "",
        "private def decodeHexU64Loop (bs : ByteArray) (idx count : Nat) (acc : Array UInt64) : Array UInt64 :=",
        "  match count with",
        "  | 0 => acc",
        "  | n + 1 =>",
        "      let v : UInt64 :=",
        "        (hexByteVal (bs.get! idx) <<< 60) |||",
        "        (hexByteVal (bs.get! (idx + 1)) <<< 56) |||",
        "        (hexByteVal (bs.get! (idx + 2)) <<< 52) |||",
        "        (hexByteVal (bs.get! (idx + 3)) <<< 48) |||",
        "        (hexByteVal (bs.get! (idx + 4)) <<< 44) |||",
        "        (hexByteVal (bs.get! (idx + 5)) <<< 40) |||",
        "        (hexByteVal (bs.get! (idx + 6)) <<< 36) |||",
        "        (hexByteVal (bs.get! (idx + 7)) <<< 32) |||",
        "        (hexByteVal (bs.get! (idx + 8)) <<< 28) |||",
        "        (hexByteVal (bs.get! (idx + 9)) <<< 24) |||",
        "        (hexByteVal (bs.get! (idx + 10)) <<< 20) |||",
        "        (hexByteVal (bs.get! (idx + 11)) <<< 16) |||",
        "        (hexByteVal (bs.get! (idx + 12)) <<< 12) |||",
        "        (hexByteVal (bs.get! (idx + 13)) <<< 8) |||",
        "        (hexByteVal (bs.get! (idx + 14)) <<< 4) |||",
        "        (hexByteVal (bs.get! (idx + 15)))",
        "      decodeHexU64Loop bs (idx + 16) n (acc.push v)",
        "",
        "private def decodeHexU64 (s : String) : Array UInt64 :=",
        "  let bs := s.toUTF8",
        "  let count := bs.size / 16",
        "  decodeHexU64Loop bs 0 count (Array.mkEmpty count)",
        "",
        "private def decodeHexU32Loop (bs : ByteArray) (idx count : Nat) (acc : Array UInt32) : Array UInt32 :=",
        "  match count with",
        "  | 0 => acc",
        "  | n + 1 =>",
        "      let v : UInt32 :=",
        "        ((hexByteVal (bs.get! idx) <<< 20) |||",
        "         (hexByteVal (bs.get! (idx + 1)) <<< 16) |||",
        "         (hexByteVal (bs.get! (idx + 2)) <<< 12) |||",
        "         (hexByteVal (bs.get! (idx + 3)) <<< 8) |||",
        "         (hexByteVal (bs.get! (idx + 4)) <<< 4) |||",
        "         (hexByteVal (bs.get! (idx + 5)))).toUInt32",
        "      decodeHexU32Loop bs (idx + 6) n (acc.push v)",
        "",
        "private def decodeHexU32 (s : String) : Array UInt32 :=",
        "  let bs := s.toUTF8",
        "  let count := bs.size / 6",
        "  decodeHexU32Loop bs 0 count (Array.mkEmpty count)",
        "",
    ]

    out.extend(format_u64_array("idnaValidIgnoredTable", idna_vi_u64))
    out.extend(format_u64_array("idnaMapped1Table", idna_m1_u64))
    out.extend(format_u64_array("idnaMappedMultiIdx", idna_mm_idx))
    out.extend(format_u32_array("idnaMappedMultiPool", idna_mm_pool))
    out.extend(format_u64_array("fullDecomp1Table", fd1_u64))
    out.extend(format_u64_array("fullDecompMultiIdx", fdm_idx))
    out.extend(format_u32_array("fullDecompMultiPool", fdm_pool))
    out.extend(format_u64_array("compTable", comp_u64))
    out.extend(format_u64_array("cccTable", ccc_u64))
    out.extend(format_u64_array("markTable", mark_u64))
    out.extend(format_u64_array("bidiTable", bidi_u64))
    out.extend(format_u64_array("joiningTable", join_u64))

    out.extend([
        "/-! ## Total Binary Search Helpers -/",
        "",
        "private def bsearchRangeLoop (arr : Array UInt64) (cp : UInt32) (lo hi : Nat) : Option UInt32 :=",
        "  if hlt : lo < hi then",
        "    let mid := lo + (hi - lo) / 2",
        "    if hm : mid < arr.size then",
        "      let entry := arr[mid]",
        "      let rLo := (entry >>> 43).toUInt32",
        "      let rHi := ((entry >>> 22) &&& 0x1FFFFF).toUInt32",
        "      if cp < rLo then",
        "        bsearchRangeLoop arr cp lo mid",
        "      else if cp > rHi then",
        "        bsearchRangeLoop arr cp (mid + 1) hi",
        "      else",
        "        some (entry &&& 0x3FFFFF).toUInt32",
        "    else none",
        "  else none",
        "termination_by hi - lo",
        "",
        "def bsearchRange (arr : Array UInt64) (cp : UInt32) : Option UInt32 :=",
        "  bsearchRangeLoop arr cp 0 arr.size",
        "",
        "private def bsearchRangeOffsetLoop (arr : Array UInt64) (cp : UInt32) (lo hi : Nat) : Option UInt32 :=",
        "  if hlt : lo < hi then",
        "    let mid := lo + (hi - lo) / 2",
        "    if hm : mid < arr.size then",
        "      let entry := arr[mid]",
        "      let rLo := (entry >>> 43).toUInt32",
        "      let rHi := ((entry >>> 22) &&& 0x1FFFFF).toUInt32",
        "      if cp < rLo then",
        "        bsearchRangeOffsetLoop arr cp lo mid",
        "      else if cp > rHi then",
        "        bsearchRangeOffsetLoop arr cp (mid + 1) hi",
        "      else",
        "        let base := (entry &&& 0x3FFFFF).toUInt32",
        "        some (base + (cp - rLo))",
        "    else none",
        "  else none",
        "termination_by hi - lo",
        "",
        "def bsearchRangeOffset (arr : Array UInt64) (cp : UInt32) : Option UInt32 :=",
        "  bsearchRangeOffsetLoop arr cp 0 arr.size",
        "",
        "private def bsearchExact21Loop (arr : Array UInt64) (cp : UInt32) (lo hi : Nat) : Option UInt32 :=",
        "  if hlt : lo < hi then",
        "    let mid := lo + (hi - lo) / 2",
        "    if hm : mid < arr.size then",
        "      let entry := arr[mid]",
        "      let k := (entry >>> 21).toUInt32",
        "      if cp < k then",
        "        bsearchExact21Loop arr cp lo mid",
        "      else if cp > k then",
        "        bsearchExact21Loop arr cp (mid + 1) hi",
        "      else",
        "        some (entry &&& 0x1FFFFF).toUInt32",
        "    else none",
        "  else none",
        "termination_by hi - lo",
        "",
        "def bsearchExact21 (arr : Array UInt64) (cp : UInt32) : Option UInt32 :=",
        "  bsearchExact21Loop arr cp 0 arr.size",
        "",
        "private def slicePoolLoop (pool : Array UInt32) (off : Nat) : Nat → List Char",
        "  | 0 => []",
        "  | n + 1 =>",
        "      let ch := if h : off < pool.size then Char.ofNat pool[off].toNat else Char.ofNat 0",
        "      ch :: slicePoolLoop pool (off + 1) n",
        "",
        "private def bsearchMultiLoop (idxArr : Array UInt64) (pool : Array UInt32) (cp : UInt32)",
        "    (lo hi : Nat) : Option (List Char) :=",
        "  if hlt : lo < hi then",
        "    let mid := lo + (hi - lo) / 2",
        "    if hm : mid < idxArr.size then",
        "      let entry := idxArr[mid]",
        "      let k := (entry >>> 32).toUInt32",
        "      if cp < k then",
        "        bsearchMultiLoop idxArr pool cp lo mid",
        "      else if cp > k then",
        "        bsearchMultiLoop idxArr pool cp (mid + 1) hi",
        "      else",
        "        let off := ((entry >>> 8) &&& 0xFFFFFF).toNat",
        "        let len := (entry &&& 0xFF).toNat",
        "        some (slicePoolLoop pool off len)",
        "    else none",
        "  else none",
        "termination_by hi - lo",
        "",
        "def bsearchMulti (idxArr : Array UInt64) (pool : Array UInt32) (cp : UInt32) :",
        "    Option (List Char) :=",
        "  bsearchMultiLoop idxArr pool cp 0 idxArr.size",
        "",
        "private def bsearchPairLoop (arr : Array UInt64) (key : UInt64) (lo hi : Nat) : Option Char :=",
        "  if hlt : lo < hi then",
        "    let mid := lo + (hi - lo) / 2",
        "    if hm : mid < arr.size then",
        "      let entry := arr[mid]",
        "      let k := entry >>> 21",
        "      if key < k then",
        "        bsearchPairLoop arr key lo mid",
        "      else if key > k then",
        "        bsearchPairLoop arr key (mid + 1) hi",
        "      else",
        "        some (Char.ofNat (entry &&& 0x1FFFFF).toNat)",
        "    else none",
        "  else none",
        "termination_by hi - lo",
        "",
        "def bsearchPair (arr : Array UInt64) (a b : UInt32) : Option Char :=",
        "  bsearchPairLoop arr ((a.toUInt64 <<< 21) ||| b.toUInt64) 0 arr.size",
        "",
        "def bidiClassOfCode : UInt32 → BidiClass",
        "  | 0 => .L | 1 => .R | 2 => .AL | 3 => .EN | 4 => .ES | 5 => .ET",
        "  | 6 => .AN | 7 => .CS | 8 => .NSM | 9 => .BN | 10 => .ON | _ => .other",
        "",
        "def joiningTypeOfCode : UInt32 → JoiningType",
        "  | 1 => .L | 2 => .R | 3 => .D | 4 => .T | _ => .U",
        "",
        "end",
        "",
        "/-! ## Unicode 18.0.0 Property Lookups with Explicit ASCII & BOM Fast Paths -/",
        "",
        "@[expose] public section",
        "",
        "/-- UTS #46 `IdnaMappingTable.txt` mapping with `Transitional_Processing = false`. -/",
        "def mapCodePoint (c : Char) : MapResult :=",
        "  if c.toNat < 0x80 then",
        "    if Infra.isASCIIUpperAlpha c then .mapped [Infra.asciiLowerChar c]",
        "    else .valid",
        "  else if c == '\\uFEFF' then",
        "    .ignored",
        "  else",
        "    match bsearchRange idnaValidIgnoredTable c.val with",
        "    | some 0 => .valid",
        "    | some _ => .ignored",
        "    | none =>",
        "        match bsearchRangeOffset idnaMapped1Table c.val with",
        "        | some tgt => .mapped [Char.ofNat tgt.toNat]",
        "        | none =>",
        "            match bsearchMulti idnaMappedMultiIdx idnaMappedMultiPool c.val with",
        "            | some cs => .mapped cs",
        "            | none => .disallowed",
        "",
        "/-- Unicode 18.0.0 `Canonical_Combining_Class` (`0` for starters and all ASCII). -/",
        "def canonicalCombiningClass (c : Char) : UInt8 :=",
        "  if c.toNat < 0x80 then 0",
        "  else",
        "    match bsearchRange cccTable c.val with",
        "    | some v => v.toUInt8",
        "    | none => 0",
        "",
        "/-- True iff `General_Category` is a combining mark (`Mn`, `Mc`, or `Me`). -/",
        "def isCombiningMark (c : Char) : Bool :=",
        "  if c.toNat < 0x80 then false",
        "  else (bsearchRange markTable c.val).isSome",
        "",
        "/-- Full canonical NFD decomposition of a single scalar value (including Hangul). -/",
        "def fullDecomp (c : Char) : List Char :=",
        "  let n := c.toNat",
        "  if n < 0x80 then [c]",
        "  else if 0xAC00 ≤ n && n ≤ 0xD7A3 then",
        "    let sIdx := n - 0xAC00",
        "    let l := Char.ofNat (0x1100 + sIdx / 588)",
        "    let v := Char.ofNat (0x1161 + (sIdx % 588) / 28)",
        "    let t := sIdx % 28",
        "    if t == 0 then [l, v] else [l, v, Char.ofNat (0x11A7 + t)]",
        "  else",
        "    match bsearchExact21 fullDecomp1Table c.val with",
        "    | some v => [Char.ofNat v.toNat]",
        "    | none => (bsearchMulti fullDecompMultiIdx fullDecompMultiPool c.val).getD [c]",
        "",
        "/-- Unicode 18.0.0 canonical primary composition of `(a, b)` (including Hangul). -/",
        "def composePair (a b : Char) : Option Char :=",
        "  let na := a.toNat",
        "  let nb := b.toNat",
        "  if nb < 0x80 then none",
        "  else if na < 0x80 && !(a == '<' || a == '=' || a == '>' || Infra.isASCIIAlpha a) then none",
        "  else if 0x1100 ≤ na && na ≤ 0x1112 && 0x1161 ≤ nb && nb ≤ 0x1175 then",
        "    some (Char.ofNat (0xAC00 + ((na - 0x1100) * 21 + (nb - 0x1161)) * 28))",
        "  else if 0xAC00 ≤ na && na ≤ 0xD7A3 && (na - 0xAC00) % 28 == 0 && 0x11A8 ≤ nb && nb ≤ 0x11C2 then",
        "    some (Char.ofNat (na + (nb - 0x11A7)))",
        "  else",
        "    bsearchPair compTable a.val b.val",
        "",
        "/-- Exact Unicode 18.0.0 `Bidi_Class` for ASCII code points (`0x00..0x7F`). -/",
        "def asciiBidiClass (c : Char) : BidiClass :=",
        "  let n := c.toNat",
        "  if (0x41 ≤ n && n ≤ 0x5A) || (0x61 ≤ n && n ≤ 0x7A) then .L",
        "  else if 0x30 ≤ n && n ≤ 0x39 then .EN",
        "  else if n == 0x2B || n == 0x2D then .ES",
        "  else if n == 0x23 || n == 0x24 || n == 0x25 then .ET",
        "  else if n == 0x2C || n == 0x2E || n == 0x2F || n == 0x3A then .CS",
        "  else if (n ≤ 0x08) || (0x0E ≤ n && n ≤ 0x1B) || n == 0x7F then .BN",
        "  else if n == 0x09 || n == 0x0A || n == 0x0B || n == 0x0C || n == 0x0D ||",
        "      (0x1C ≤ n && n ≤ 0x20) then .other",
        "  else .ON",
        "",
        "/-- Unicode 18.0.0 `Bidi_Class` (`DerivedBidiClass.txt` including `@missing` defaults). -/",
        "def bidiClass (c : Char) : BidiClass :=",
        "  if c.toNat < 0x80 then asciiBidiClass c",
        "  else",
        "    match bsearchRange bidiTable c.val with",
        "    | some code => bidiClassOfCode code",
        "    | none => .L",
        "",
        "/-- Unicode 18.0.0 `Joining_Type` (`DerivedJoiningType.txt`). -/",
        "def joiningType (c : Char) : JoiningType :=",
        "  if c.toNat < 0x80 then .U",
        "  else",
        "    match bsearchRange joiningTable c.val with",
        "    | some code => joiningTypeOfCode code",
        "    | none => .U",
        "",
        "end",
        "",
        "end UTS46",
        "",
    ])

    return "\n".join(out)


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate UTS46/Tables.lean from Unicode 18.0.0 UCD")
    parser.add_argument(
        "--unicode-dir",
        type=Path,
        required=True,
        help="Path to Unicode 18.0.0 UCD directory containing idna/IdnaMappingTable.txt and ucd/",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "UTS46/Tables.lean",
    )
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    rendered = generate(args.unicode_dir)
    if args.check:
        if not args.output.is_file():
            sys.stderr.write(f"Missing generated file: {args.output}\n")
            return 1
        existing = args.output.read_text(encoding="utf-8")
        if existing != rendered:
            sys.stderr.write(f"Drift detected in {args.output}; re-run gen_uts46_tables.py\n")
            return 1
        return 0

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
