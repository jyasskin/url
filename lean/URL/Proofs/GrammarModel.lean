module

public import URL.Proofs.Compat

/-!
# Algebraic Model Types and Clean Recursive Views for `URL.Generated`

Non-normative inductive derivations (`ValidIPv4AddressParseTree`, `ValidIPv6AddressParseTree`,
`ValidHostParseTree`, `ValidOpaqueHostParseTree`, `ValidURLParseTree`, ...),
structural parsers (`percentDecodeBytesClean`, `ipv4ParserClean`, `ipv6ParserClean`,
`opaqueHostParserClean`), and pure percent-encoding/URL-unit helpers used by
the equivalence, invariant, and serializer proofs.

All equivalences connecting these definitions to the Bikeshed-compiled `Prop` and
combinator definitions in `URL.Generated` are proved in `URL.Proofs.SpecBridge`.
-/

namespace URL.Proofs

open URL

@[expose] public section

/-! ## Pure Percent-Decoding & Percent-Encoding Views -/

def isDecodedHexByte (h : UInt8) : Bool :=
  (0x30 ≤ h && h ≤ 0x39) || (0x41 ≤ h && h ≤ 0x46) || (0x61 ≤ h && h ≤ 0x66)

def percentDecodeBytesClean : List UInt8 → List UInt8
  | [] => []
  | b :: b1 :: b2 :: tail =>
      if b == 0x25 && isDecodedHexByte b1 && isDecodedHexByte b2 then
        UInt8.ofNat (hexByteVal b1 * 16 + hexByteVal b2) :: percentDecodeBytesClean tail
      else
        b :: percentDecodeBytesClean (b1 :: b2 :: tail)
  | b :: rest => b :: percentDecodeBytesClean rest

def utf8PercentEncodeByte (set : Char → Bool) (b : UInt8) : List Char :=
  if set (Char.ofNat b.toNat) then percentEncodeByteList b else [Char.ofNat b.toNat]

def utf8PercentEncodeBytes (set : Char → Bool) (bs : List UInt8) : List Char :=
  bs.flatMap (utf8PercentEncodeByte set)

def utf8PercentEncodeCharList (set : Char → Bool) (c : Char) : List Char :=
  utf8PercentEncodeBytes set (utf8EncodeCharList c)

def utf8PercentEncodeList (set : Char → Bool) (cs : List Char) : List Char :=
  utf8PercentEncodeBytes set (utf8EncodeList cs)

def utf8PercentEncodeString (s : String) (set : Char → Bool) : String :=
  String.ofList (utf8PercentEncodeList set s.toList)

def stringPercentEncodeAfterEncodingUTF8 (input : String) (set : Char → Bool)
    (spaceAsPlus : Bool := false) : String :=
  let bs := utf8EncodeString input
  String.ofList <| bs.flatMap fun b =>
    if spaceAsPlus && b == 0x20 then ['+']
    else utf8PercentEncodeByte set b

/-! ## URL Unit Parsing & Validation Helpers -/

def parseURLUnitsList (excluded : Char → Bool) : List Char → Option (List URLUnit)
  | [] => some []
  | c :: rest =>
      if c == '%' then
        match rest with
        | h1 :: h2 :: tail =>
            if isASCIIHexDigit h1 && isASCIIHexDigit h2 &&
                !excluded '%' && !excluded h1 && !excluded h2 then
              (parseURLUnitsList excluded tail).map (.percentEncodedByte h1 h2 :: ·)
            else none
        | _ => none
      else
        if isURLCodePoint c && !excluded c then
          (parseURLUnitsList excluded rest).map (.codePoint c :: ·)
        else none

def isURLUnits (excluded : Char → Bool) (s : String) : Bool :=
  (parseURLUnitsList excluded s.toList).isSome

def hasTwoHexAfter (cs : List Char) (idx : Nat) : Bool :=
  match cs[idx + 1]?, cs[idx + 2]? with
  | some h1, some h2 => isASCIIHexDigit h1 && isASCIIHexDigit h2
  | _, _ => false

def validateURLUnitAt (cs : List Char) (ptr : Nat) (ch : Char) : List ValidationError :=
  if (!isURLCodePoint ch && ch != '%') || (ch == '%' && !hasTwoHexAfter cs ptr) then
    [.invalidURLUnit]
  else []

/-! ## Clean Recursive Views of Host Parsers -/

def pow256 : Nat → Nat
  | 0 => 1
  | n + 1 => 256 * pow256 n

def parseIPv4NumberStr (s : String) : Option (Nat × Bool) :=
  if h : isASCIIString s = true then parseIPv4Number ⟨s, h⟩ else none

def parseIPv4Parts :
    List (List Char) → List Nat → List ValidationError → Option (List Nat) × List ValidationError
  | [], nums, errs => (some nums, errs)
  | p :: ps, nums, errs =>
      match parseIPv4NumberStr (String.ofList p) with
      | none => (none, errs ++ [.ipv4NonNumericPart])
      | some (n, isNonDec) =>
          let errs' := if isNonDec then errs ++ [.ipv4NonDecimalPart] else errs
          parseIPv4Parts ps (nums ++ [n]) errs'

def ipv4ParserClean (inp : String) : ParseOutcome UInt32 :=
  let parts0 := splitOnChar '.' inp.toList
  let (parts1, errs1) :=
    if parts0.getLast? == some [] then
      let p := if parts0.length > 1 then parts0.dropLast else parts0
      (p, [.ipv4EmptyPart])
    else
      (parts0, [])
  let errs2 := if parts1.length < 4 then errs1 ++ [.ipv4TooFewParts] else errs1
  if parts1.length > 4 then
    ⟨none, errs2 ++ [.ipv4TooManyParts]⟩
  else
    let (nums?, errs3) := parseIPv4Parts parts1 [] errs2
    match nums? with
    | none => ⟨none, errs3⟩
    | some numbers =>
        let errs4 := if numbers.any (· > 255) then errs3 ++ [.ipv4OutOfRangePart] else errs3
        if numbers.dropLast.any (· > 255) then
          ⟨none, errs4⟩
        else
          match numbers.getLast? with
          | none => ⟨none, errs4⟩
          | some lastNum =>
              if lastNum ≥ pow256 (5 - numbers.length) then
                ⟨none, errs4⟩
              else
                let initParts := numbers.dropLast
                let total := (initParts.zipIdx).foldl
                  (fun acc (n, counter) => acc + n * pow256 (3 - counter)) lastNum
                ⟨some (UInt32.ofNat total), errs4⟩

def scanHex4Aux (cs : List Char) (ptr val len : Nat) : Nat × Nat × Nat :=
  if _hlen : len < 4 then
    if _hptr : ptr < cs.length then
      let ch := cs[ptr]
      if isASCIIHexDigit ch then
        scanHex4Aux cs (ptr + 1) (val * 16 + hexDigitVal ch) (len + 1)
      else (val, len, ptr)
    else (val, len, ptr)
  else (val, len, ptr)
termination_by 4 - len

def scanIPv4InIPv6Octet (cs : List Char) (ptr : Nat) (acc : Option Nat) :
    Option (Nat × Nat) × Option ValidationError :=
  if _hptr : ptr < cs.length then
    let ch := cs[ptr]
    if isASCIIDigit ch then
      let d := decDigitVal ch
      match acc with
      | none => scanIPv4InIPv6Octet cs (ptr + 1) (some d)
      | some v =>
          if v == 0 then (none, some .ipv4InIPv6InvalidCodePoint)
          else
            let nv := v * 10 + d
            if nv > 255 then (none, some .ipv4InIPv6OutOfRangePart)
            else scanIPv4InIPv6Octet cs (ptr + 1) (some nv)
    else
      match acc with
      | none => (none, some .ipv4InIPv6InvalidCodePoint)
      | some v => (some (v, ptr), none)
  else
    match acc with
    | none => (none, some .ipv4InIPv6InvalidCodePoint)
    | some v => (some (v, ptr), none)
termination_by cs.length - ptr

def ipv4InIPv6Loop (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex numbersSeen : Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat) × List ValidationError :=
  if _hptr : ptr < cs.length then
    if numbersSeen == 0 || (cs[ptr] == '.' && numbersSeen < 4) then
      let octPtr := if numbersSeen > 0 then ptr + 1 else ptr
      let res := scanIPv4InIPv6Octet cs octPtr none
      match res.1 with
      | none => (none, errs ++ res.2.toList)
      | some (ipv4Piece, nextPtr) =>
          if _hnp : ptr < nextPtr ∧ nextPtr ≤ cs.length then
            let curVal := (address[pieceIndex]?.getD 0).toNat
            let address' := address.set pieceIndex (UInt16.ofNat (curVal * 0x100 + ipv4Piece))
            let numbersSeen' := numbersSeen + 1
            let pieceIndex' := if numbersSeen' == 2 || numbersSeen' == 4 then pieceIndex + 1 else pieceIndex
            ipv4InIPv6Loop cs nextPtr address' pieceIndex' numbersSeen' errs
          else (none, errs)
    else
      (none, errs ++ [.ipv4InIPv6InvalidCodePoint])
  else
    if numbersSeen != 4 then
      (none, errs ++ [.ipv4InIPv6TooFewParts])
    else
      (some (address, pieceIndex), errs)
termination_by cs.length - ptr

def pow16 : Nat → Nat
  | 0 => 1
  | n + 1 => 16 * pow16 n

def ipv6Loop (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex : Nat) (compress : Option Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat × Option Nat) × List ValidationError :=
  if _hptr : ptr < cs.length then
    if pieceIndex == 8 then
      (none, errs ++ [.ipv6TooManyPieces])
    else if cs[ptr] == ':' then
      if compress.isSome then
        (none, errs ++ [.ipv6MultipleCompression])
      else
        let pieceIndex' := pieceIndex + 1
        ipv6Loop cs (ptr + 1) address pieceIndex' (some pieceIndex') errs
    else
      match scanHex4Aux cs ptr 0 0 with
      | (value, length, nextPtr) =>
        if _hnp : nextPtr < cs.length then
          let ch := cs[nextPtr]
          if ch == '.' then
            if length == 0 then
              (none, errs ++ [.ipv4InIPv6InvalidCodePoint])
            else if pieceIndex > 6 then
              (none, errs ++ [.ipv4InIPv6TooManyPieces])
            else
              let (v4res, errs') := ipv4InIPv6Loop cs ptr address pieceIndex 0 errs
              match v4res with
              | none => (none, errs')
              | some (addr', pIdx') => (some (addr', pIdx', compress), errs')
          else if ch == ':' then
            if _hge : nextPtr + 1 ≥ cs.length then
              (none, errs ++ [.ipv6InvalidCodePoint])
            else if _hstep : ptr < nextPtr + 1 then
              let errs' := if length > 1 && value < pow16 (length - 1) then errs ++ [.ipv6PieceLeadingZero] else errs
              let address' := address.set pieceIndex (UInt16.ofNat value)
              ipv6Loop cs (nextPtr + 1) address' (pieceIndex + 1) compress errs'
            else (none, errs ++ [.ipv6InvalidCodePoint])
          else
            (none, errs ++ [.ipv6InvalidCodePoint])
        else
          if _hstep : ptr < nextPtr ∧ nextPtr ≤ cs.length then
            let errs' := if length > 1 && value < pow16 (length - 1) then errs ++ [.ipv6PieceLeadingZero] else errs
            let address' := address.set pieceIndex (UInt16.ofNat value)
            ipv6Loop cs nextPtr address' (pieceIndex + 1) compress errs'
          else (none, errs)
  else
    (some (address, pieceIndex, compress), errs)
termination_by cs.length - ptr

def ipv6CompressSwapLoop (address : List UInt16) (compress pieceIndex swaps : Nat) : List UInt16 :=
  if hstop : pieceIndex == 0 || swaps == 0 then
    address
  else
    have _hswaps : swaps > 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hstop
      exact Nat.pos_of_ne_zero hstop.2
    let j := compress + swaps - 1
    let ai := address[pieceIndex]?.getD 0
    let aj := address[j]?.getD 0
    let addr1 := address.set pieceIndex aj
    let addr2 := addr1.set j ai
    ipv6CompressSwapLoop addr2 compress (pieceIndex - 1) (swaps - 1)
termination_by swaps

def ipv6ParserClean (inp : String) : ParseOutcome (List UInt16) :=
  let cs := inp.toList
  let address0 : List UInt16 := List.replicate 8 0
  let step5? : Option (Nat × Nat × Option Nat) :=
    match cs with
    | ':' :: ':' :: _ => some (2, 1, some 1)
    | ':' :: _ => none
    | _ => some (0, 0, none)
  match step5? with
  | none => ⟨none, [.ipv6InvalidCompression]⟩
  | some (ptr0, pieceIndex0, compress0) =>
      let (loopRes, errs1) := ipv6Loop cs ptr0 address0 pieceIndex0 compress0 []
      match loopRes with
      | none => ⟨none, errs1⟩
      | some (addr1, pieceIndex1, compress1) =>
          match compress1 with
          | some cIdx =>
              let swaps := pieceIndex1 - cIdx
              let addr2 := ipv6CompressSwapLoop addr1 cIdx 7 swaps
              ⟨some addr2, errs1⟩
          | none =>
              if pieceIndex1 != 8 then
                ⟨none, errs1 ++ [.ipv6TooFewPieces]⟩
              else
                ⟨some addr1, errs1⟩

def hasNonURLUnitChar : List Char → Bool
  | [] => false
  | c :: rest => (!isURLCodePoint c && c != '%') || hasNonURLUnitChar rest

def hasInvalidPctUnit : List Char → Bool
  | [] => false
  | c :: rest =>
      let bad :=
        if c == '%' then
          match rest with
          | h1 :: h2 :: _ => !(isASCIIHexDigit h1 && isASCIIHexDigit h2)
          | _ => true
        else false
      bad || hasInvalidPctUnit rest

def opaqueHostUnitsErrors (cs : List Char) : List ValidationError :=
  (if hasNonURLUnitChar cs then [.invalidURLUnit] else []) ++
  (if hasInvalidPctUnit cs then [.invalidURLUnit] else [])

private theorem utf8PercentEncodeByte_c0_isASCII (b : UInt8) :
    ∀ c ∈ utf8PercentEncodeByte inC0EncodeSet b, Infra.isASCIICodePoint c = true := by
  unfold utf8PercentEncodeByte
  split
  · intro c hc
    simp only [percentEncodeByteList, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · decide
    · have h1 := Bikeshed2Lean.upperHexDigitChar_toNat_le (b.toNat / 16) (by have := b.toNat_lt; omega)
      simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
        Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have h2 := Bikeshed2Lean.upperHexDigitChar_toNat_le (b.toNat % 16) (Nat.mod_lt _ (by omega))
      simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
        Bool.and_eq_true, decide_eq_true_eq]
      omega
  · next hnot =>
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    have hlt : b.toNat < 256 := b.toNat_lt
    have hvalid : Nat.isValidChar b.toNat := Or.inl (by omega)
    have hto : (Char.ofNat b.toNat).toNat = b.toNat := by
      simp [Char.ofNat, hvalid, Char.toNat, Char.ofNatAux]
    simp only [inC0EncodeSet, Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, hto] at hnot
    simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq, hto]
    omega

theorem utf8PercentEncodeString_c0_isASCII (inp : String) :
    Infra.isASCIIString (utf8PercentEncodeString inp inC0EncodeSet) = true := by
  simp only [utf8PercentEncodeString, utf8PercentEncodeList, utf8PercentEncodeBytes,
    Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList,
    List.all_eq_true, List.mem_flatMap]
  intro c ⟨b, _, hc⟩
  exact utf8PercentEncodeByte_c0_isASCII b c hc

def opaqueHostParserClean (inp : String) : ParseOutcome Host :=
  if inp.toList.any isForbiddenHostCodePoint then
    ⟨none, [.hostInvalidCodePoint]⟩
  else
    let errs := opaqueHostUnitsErrors inp.toList
    let encoded := utf8PercentEncodeString inp inC0EncodeSet
    if h : encoded == "" then
      ⟨some .empty, errs⟩
    else
      ⟨some (.opaque ⟨⟨encoded, utf8PercentEncodeString_c0_isASCII inp⟩, by simpa [isOpaqueHost, bne_iff_ne] using h⟩), errs⟩

/-! ## Derivation Evaluation & Path-Segment Classification Helpers -/

def _root_.URL.ValidIPv4Part.val (p : ValidIPv4Part) : Nat :=
  parseDecNatList p.chars

def _root_.URL.ValidIPv6Piece.val (p : ValidIPv6Piece) : UInt16 :=
  UInt16.ofNat (parseHexNatList p.chars)

def _root_.URL.ValidIPv6PiecesParseTree.vals (d : ValidIPv6PiecesParseTree) : List UInt16 :=
  d.pieces.map (·.val)

inductive URLPathSegmentClass where
  | regular
  | singleDot
  | doubleDot
  deriving DecidableEq, Repr

def classifyPathSegment (s : ValidURLPathSegment) : URLPathSegmentClass :=
  if isSingleDotSegmentString s.render then .singleDot
  else if isDoubleDotSegmentString s.render then .doubleDot
  else .regular

end

end URL.Proofs
