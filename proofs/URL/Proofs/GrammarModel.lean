import URL.Manual
import URL.Generated
import URL.Proofs.Compat

/-!
# Algebraic Model Types and Clean Recursive Views for `URL.Generated`

Non-normative inductive derivations (`ValidIPv4Derivation`, `ValidIPv6Derivation`,
`ValidHostDerivation`, `ValidOpaqueHostDerivation`, `ValidURLDerivation`, ...),
structural parsers (`percentDecodeBytesClean`, `ipv4ParserClean`, `ipv6ParserClean`,
`opaqueHostParserClean`), and pure percent-encoding/URL-unit helpers used by
the equivalence, invariant, and serializer proofs.

All equivalences connecting these definitions to the Bikeshed-compiled `Prop` and
combinator definitions in `URL.Generated` are proved in `URL.Proofs.SpecBridge`.
-/

namespace URL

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

def percentEncodeAfterEncodingUTF8 (input : String) (set : Char → Bool)
    (spaceAsPlus : Bool := false) : String :=
  let bs := utf8EncodeString input
  String.ofList <| bs.flatMap fun b =>
    if spaceAsPlus && b == 0x20 then ['+']
    else utf8PercentEncodeByte set b

/-! ## URL Unit Parsing & Validation Helpers -/

def URLUnit.valid (excluded : Char → Bool) : URLUnit → Bool
  | .cp c => isURLCodePoint c && !excluded c
  | .pct h1 h2 =>
      isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2

def parseURLUnitsList (excluded : Char → Bool) : List Char → Option (List URLUnit)
  | [] => some []
  | c :: rest =>
      if c == '%' then
        match rest with
        | h1 :: h2 :: tail =>
            if isASCIIHexDigit h1 && isASCIIHexDigit h2 &&
                !excluded '%' && !excluded h1 && !excluded h2 then
              (parseURLUnitsList excluded tail).map (.pct h1 h2 :: ·)
            else none
        | _ => none
      else
        if isURLCodePoint c && !excluded c then
          (parseURLUnitsList excluded rest).map (.cp c :: ·)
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
  if inp.toList.any isForbiddenHostCP then
    ⟨none, [.hostInvalidCodePoint]⟩
  else
    let errs := opaqueHostUnitsErrors inp.toList
    let encoded := utf8PercentEncodeString inp inC0EncodeSet
    if h : encoded == "" then
      ⟨some .empty, errs⟩
    else
      ⟨some (.opaque ⟨⟨encoded, utf8PercentEncodeString_c0_isASCII inp⟩, by simpa using h⟩), errs⟩

/-! ## Host Writing Derivation Models (`#host-writing`) -/

def isValidIPv4PartList (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all isASCIIDigit && (cs.length == 1 || cs.head? != some '0') &&
    parseDecNatList cs ≤ 255

def isValidIPv4String (s : String) : Bool :=
  let parts := splitOnChar '.' s.toList
  parts.length == 4 && parts.all isValidIPv4PartList

structure ValidIPv4Part where
  chars : List Char
  valid : isValidIPv4PartList chars = true
  deriving DecidableEq, Repr

def ValidIPv4Part.val (p : ValidIPv4Part) : Nat :=
  parseDecNatList p.chars

structure ValidIPv4Derivation where
  p1 : ValidIPv4Part
  p2 : ValidIPv4Part
  p3 : ValidIPv4Part
  p4 : ValidIPv4Part
  deriving DecidableEq, Repr

def ValidIPv4Derivation.renderList (d : ValidIPv4Derivation) : List Char :=
  List.intercalate ['.'] [d.p1.chars, d.p2.chars, d.p3.chars, d.p4.chars]

def ValidIPv4Derivation.render (d : ValidIPv4Derivation) : String :=
  String.ofList d.renderList

def isValidIPv6PieceList (cs : List Char) : Bool :=
  !cs.isEmpty && cs.length ≤ 4 && cs.all isASCIIHexDigit && (cs.length == 1 || cs.head? != some '0')

structure ValidIPv6Piece where
  chars : List Char
  valid : isValidIPv6PieceList chars = true
  deriving DecidableEq, Repr

def ValidIPv6Piece.val (p : ValidIPv6Piece) : UInt16 :=
  UInt16.ofNat (parseHexNatList p.chars)

structure ValidIPv6PiecesDerivation where
  pieces : List ValidIPv6Piece
  nonEmpty : pieces ≠ []
  deriving DecidableEq, Repr

def ValidIPv6PiecesDerivation.effLen (d : ValidIPv6PiecesDerivation) : Nat :=
  d.pieces.length

def ValidIPv6PiecesDerivation.vals (d : ValidIPv6PiecesDerivation) : List UInt16 :=
  d.pieces.map (·.val)

def ValidIPv6PiecesDerivation.renderList (d : ValidIPv6PiecesDerivation) : List Char :=
  List.intercalate [':'] (d.pieces.map (·.chars))

inductive ValidIPv6PiecesAndIPv4Derivation where
  | piecesAndIPv4 (prefixPieces : ValidIPv6PiecesDerivation) (ipv4 : ValidIPv4Derivation)
  | ipv4Only (ipv4 : ValidIPv4Derivation)
  deriving DecidableEq, Repr

def ValidIPv6PiecesAndIPv4Derivation.effLen : ValidIPv6PiecesAndIPv4Derivation → Nat
  | .piecesAndIPv4 pre _ => pre.effLen + 2
  | .ipv4Only _ => 2

def ValidIPv6PiecesAndIPv4Derivation.renderList : ValidIPv6PiecesAndIPv4Derivation → List Char
  | .piecesAndIPv4 pre v4 => pre.renderList ++ ':' :: v4.renderList
  | .ipv4Only v4 => v4.renderList

inductive IPv6CompressedTail where
  | none
  | pieces (ps : ValidIPv6PiecesDerivation)
  | piecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation)
  deriving DecidableEq, Repr

def IPv6CompressedTail.effLen : IPv6CompressedTail → Nat
  | .none => 0
  | .pieces ps => ps.effLen
  | .piecesAndIPv4 pv4 => pv4.effLen

def IPv6CompressedTail.renderList : IPv6CompressedTail → List Char
  | .none => []
  | .pieces ps => ps.renderList
  | .piecesAndIPv4 pv4 => pv4.renderList

inductive ValidIPv6Derivation where
  | fullPieces (pieces : ValidIPv6PiecesDerivation) (len8 : pieces.effLen = 8)
  | fullPiecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation) (len8 : pv4.effLen = 8)
  | compressed (pre : Option ValidIPv6PiecesDerivation) (post : IPv6CompressedTail)
      (lenLe7 : (pre.map (·.effLen) |>.getD 0) + post.effLen ≤ 7)
  deriving DecidableEq, Repr

def ValidIPv6Derivation.renderList : ValidIPv6Derivation → List Char
  | .fullPieces ps _ => ps.renderList
  | .fullPiecesAndIPv4 pv4 _ => pv4.renderList
  | .compressed pre post _ =>
      (pre.map (·.renderList) |>.getD []) ++ [':', ':'] ++ post.renderList

def ValidIPv6Derivation.render (d : ValidIPv6Derivation) : String :=
  String.ofList d.renderList

structure ValidDomainDerivation (uts : UTS46Oracle) where
  raw : String
  ascii : Domain
  strictValid : uts.toASCII raw true = some ascii
  noEndsInNumber : endsInNumber ascii.val ascii.nonEmpty = false
  deriving DecidableEq, Repr

inductive ValidHostDerivation (uts : UTS46Oracle) where
  | domain (d : ValidDomainDerivation uts)
  | ipv4 (v4 : ValidIPv4Derivation)
  | ipv6 (v6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr

def renderHost {uts : UTS46Oracle} : ValidHostDerivation uts → String
  | .domain d => d.raw
  | .ipv4 v4 => v4.render
  | .ipv6 v6 => "[" ++ v6.render ++ "]"

inductive ValidOpaqueHostDerivation where
  | units (us : List URLUnit) (nonEmpty : us ≠ [])
      (allValid : ∀ u ∈ us, u.valid isForbiddenHostCP = true)
  | ipv6 (v6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr

def renderOpaqueHost : ValidOpaqueHostDerivation → String
  | .units us _ _ => renderURLUnits us
  | .ipv6 v6 => "[" ++ v6.render ++ "]"

/-! ## URL Writing Derivation Models (`#url-writing`) -/

def isSchemeContChar (c : Char) : Bool :=
  isASCIIAlnum c || c == '+' || c == '-' || c == '.'

def isURLSchemeString (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => isASCIIAlpha c && rest.all isSchemeContChar

def scanSchemePrefixList : List Char → Option (String × List Char)
  | [] => none
  | c0 :: rest =>
      if isASCIIAlpha c0 then
        match splitFirstChar (fun c => !isSchemeContChar c) rest with
        | (tail, some (':', afterColon)) =>
            some (String.ofList ((c0 :: tail).map asciiLowerChar), afterColon)
        | _ => none
      else none

structure ValidURLScheme where
  raw : String
  valid : isURLSchemeString raw = true
  deriving DecidableEq, Repr

def ValidURLScheme.lower (s : ValidURLScheme) : String :=
  asciiLowercase s.raw

inductive URLSchemeKind where
  | special
  | file
  | nonSpecial
  deriving DecidableEq, Repr

def isSpecialSchemeStr (s : String) : Bool :=
  if h : isASCIIString s = true then isSpecialScheme ⟨s, h⟩ else false

def isSingleDotSegmentStr (s : String) : Bool :=
  if h : isASCIIString s = true then isSingleDotSegment ⟨s, h⟩ else false

def isDoubleDotSegmentStr (s : String) : Bool :=
  if h : isASCIIString s = true then isDoubleDotSegment ⟨s, h⟩ else false

def ValidURLScheme.kind (s : ValidURLScheme) : URLSchemeKind :=
  let low := s.lower
  if low == "file" then .file else if isSpecialSchemeStr low then .special else .nonSpecial

def isValidPortString (s : String) : Bool :=
  s == "" || (s.toList.all isASCIIDigit && parseDecNatList s.toList ≤ 65535)

structure ValidURLPort where
  raw : String
  valid : isValidPortString raw = true
  deriving DecidableEq, Repr

structure ValidURLUnits (excluded : Char → Bool) where
  units : List URLUnit
  valid : ∀ u ∈ units, u.valid excluded = true
  deriving DecidableEq, Repr

def ValidURLUnits.renderList {excluded : Char → Bool} (u : ValidURLUnits excluded) : List Char :=
  renderURLUnitsList u.units

def ValidURLUnits.render {excluded : Char → Bool} (u : ValidURLUnits excluded) : String :=
  renderURLUnits u.units

abbrev ValidURLQuery := ValidURLUnits (fun _ => false)
abbrev ValidURLFragment := ValidURLUnits (fun _ => false)
abbrev ValidURLPathSegment := ValidURLUnits (fun c => c == '/' || c == '?')

inductive URLPathSegmentClass where
  | regular
  | singleDot
  | doubleDot
  deriving DecidableEq, Repr

def classifyPathSegment (s : ValidURLPathSegment) : URLPathSegmentClass :=
  if isSingleDotSegmentStr s.render then .singleDot
  else if isDoubleDotSegmentStr s.render then .doubleDot
  else .regular

structure ValidOpaquePath where
  body : ValidURLUnits (fun c => c == '?')
  headNotSlash : body.units.head? ≠ some (.cp '/')
  deriving DecidableEq, Repr

def ValidOpaquePath.render (p : ValidOpaquePath) : String :=
  p.body.render

structure ValidPathAbsolute where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  deriving DecidableEq, Repr

def ValidPathAbsolute.renderList (p : ValidPathAbsolute) : List Char :=
  '/' :: List.intercalate ['/'] (p.segs.map (·.renderList))

def ValidPathAbsolute.render (p : ValidPathAbsolute) : String :=
  String.ofList p.renderList

structure ValidPathAbsoluteNonAuthority where
  path : ValidPathAbsolute
  notDoubleSlash : match path.segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True
  deriving DecidableEq, Repr

def ValidPathAbsoluteNonAuthority.render (p : ValidPathAbsoluteNonAuthority) : String :=
  p.path.render

structure ValidPathRelative where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  headNotSlash : match segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True
  deriving DecidableEq, Repr

def ValidPathRelative.renderList (p : ValidPathRelative) : List Char :=
  List.intercalate ['/'] (p.segs.map (·.renderList))

def ValidPathRelative.render (p : ValidPathRelative) : String :=
  String.ofList p.renderList

structure ValidPathRelativeSchemeLess where
  path : ValidPathRelative
  noSchemePrefix : scanSchemePrefixList path.renderList = none
  deriving DecidableEq, Repr

def ValidPathRelativeSchemeLess.render (p : ValidPathRelativeSchemeLess) : String :=
  p.path.render

inductive ValidOpaqueHostAndPort where
  | empty
  | hostPort (host : ValidOpaqueHostDerivation) (port? : Option ValidURLPort)
  deriving DecidableEq, Repr

def ValidOpaqueHostAndPort.render : ValidOpaqueHostAndPort → String
  | .empty => ""
  | .hostPort h p? => renderOpaqueHost h ++ (p?.map (fun p => ":" ++ p.raw) |>.getD "")

structure ValidSchemeRelativeSpecial (uts : UTS46Oracle) where
  host : ValidHostDerivation uts
  port? : Option ValidURLPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr

def ValidSchemeRelativeSpecial.render {uts : UTS46Oracle} (d : ValidSchemeRelativeSpecial uts) : String :=
  "//" ++ renderHost d.host ++ (d.port?.map (fun p => ":" ++ p.raw) |>.getD "") ++
    (d.path?.map (·.render) |>.getD "")

structure ValidSchemeRelative where
  auth : ValidOpaqueHostAndPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr

def ValidSchemeRelative.render (d : ValidSchemeRelative) : String :=
  "//" ++ d.auth.render ++ (d.path?.map (·.render) |>.getD "")

inductive ValidFileRelativeBody (uts : UTS46Oracle) where
  | empty
  | hostAndPath (host : ValidHostDerivation uts) (path? : Option ValidPathAbsolute)
  | pathOnly (path : ValidPathAbsolute)
  deriving DecidableEq, Repr

structure ValidSchemeRelativeFile (uts : UTS46Oracle) where
  body : ValidFileRelativeBody uts
  deriving DecidableEq, Repr

def ValidSchemeRelativeFile.render {uts : UTS46Oracle} (d : ValidSchemeRelativeFile uts) : String :=
  "//" ++
    match d.body with
    | .empty => ""
    | .hostAndPath h p? => renderHost h ++ (p?.map (·.render) |>.getD "")
    | .pathOnly p => p.render

inductive ValidNonSpecialBody where
  | schemeRelative (sr : ValidSchemeRelative)
  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)
  | opaquePath (op : ValidOpaquePath)
  deriving DecidableEq, Repr

def ValidNonSpecialBody.render : ValidNonSpecialBody → String
  | .schemeRelative sr => sr.render
  | .pathAbsoluteNonAuth pa => pa.render
  | .opaquePath op => op.render

inductive ValidAbsoluteURL (uts : UTS46Oracle) where
  | special (scheme : ValidURLScheme) (hsp : scheme.kind = .special)
      (body : ValidSchemeRelativeSpecial uts) (query? : Option ValidURLQuery)
  | file (scheme : ValidURLScheme) (hf : scheme.kind = .file)
      (body : ValidSchemeRelativeFile uts) (query? : Option ValidURLQuery)
  | nonSpecial (scheme : ValidURLScheme) (hnsp : scheme.kind = .nonSpecial)
      (body : ValidNonSpecialBody) (query? : Option ValidURLQuery)
  deriving DecidableEq, Repr

def ValidAbsoluteURL.render {uts : UTS46Oracle} : ValidAbsoluteURL uts → String
  | .special s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")
  | .file s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")
  | .nonSpecial s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")

inductive ValidRelativeBody (uts : UTS46Oracle) (base : Option URLRecord) where
  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)
  | pathRelativeSchemeLess (pr : ValidPathRelativeSchemeLess)
  | schemeRelativeSpecial (b : URLRecord) (hb : base = some b)
      (hsp : isSpecialScheme b.scheme = true ∧ b.scheme ≠ "file")
      (body : ValidSchemeRelativeSpecial uts)
  | schemeRelativeFile (b : URLRecord) (hb : base = some b) (hf : b.scheme = "file")
      (body : ValidSchemeRelativeFile uts)
  | schemeRelative (b : URLRecord) (hb : base = some b) (hnsp : isSpecialScheme b.scheme = false)
      (body : ValidSchemeRelative)
  deriving DecidableEq, Repr

def ValidRelativeBody.render {uts : UTS46Oracle} {base : Option URLRecord} :
    ValidRelativeBody uts base → String
  | .pathAbsoluteNonAuth pa => pa.render
  | .pathRelativeSchemeLess pr => pr.render
  | .schemeRelativeSpecial _ _ _ body => body.render
  | .schemeRelativeFile _ _ _ body => body.render
  | .schemeRelative _ _ _ body => body.render

inductive ValidRelativeURLWithFragment (requireBase : Bool) (uts : UTS46Oracle) (base : Option URLRecord) where
  | opaqueBaseFrag (b : URLRecord) (hb : base = some b) (hop : b.opaquePath = true)
      (frag : ValidURLFragment)
  | nonOpaque
      (hbase : if requireBase then base.isSome = true ∧ ∀ b, base = some b → ¬ b.opaquePath
               else ∀ b, base = some b → ¬ b.opaquePath)
      (body : ValidRelativeBody uts base) (query? : Option ValidURLQuery) (frag? : Option ValidURLFragment)
  deriving DecidableEq, Repr

def ValidRelativeURLWithFragment.render {req : Bool} {uts : UTS46Oracle} {base : Option URLRecord} :
    ValidRelativeURLWithFragment req uts base → String
  | .opaqueBaseFrag _ _ _ frag => "#" ++ frag.render
  | .nonOpaque _ body q? f? =>
      body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
        (f?.map (fun f => "#" ++ f.render) |>.getD "")

inductive ValidURLDerivation (uts : UTS46Oracle) (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL uts) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment true uts base)
  deriving DecidableEq, Repr

def renderURLGrammar {uts : UTS46Oracle} {base : Option URLRecord} :
    ValidURLDerivation uts base → String
  | .absolute abs f? => abs.render ++ (f?.map (fun f => "#" ++ f.render) |>.getD "")
  | .relative rel => rel.render

end URL
