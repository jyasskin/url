import URL.Spec.UTS46

/-!
Single Source of Truth for `#idna` (`domain parser`, `url/url.bs` lines 930–983) and
`#host-parsing` (`url/url.bs` lines 1103–1505).

Every constant, error, branch condition, and step list is stored once in declarative
spec ASTs/descriptors that both lower directly to the executable Lean functions and
render to idiomatic WHATWG Bikeshed prose via `GenProse.lean`.
-/

namespace URL

/-! ## Declarative Host Parsing AST (`#idna` + `#host-parsing`) -/

/-- Step AST for `domain parser` (`url/url.bs` lines 930–983). -/
inductive DomainStep where
  | letStrictToASCII (err : ValidationError)
  | ifStrictReturn (beStrict : Bool)
  | initNullResult
  | ifASCIILowercaseElseToASCII (relaxedStrictFlag : Bool)
  | failIfEmptyResult
  | failIfForbiddenDomainCP
  | returnResult
  deriving Repr

/-- Spec definition for `domain parser` (`url/url.bs` lines 930–983). -/
structure DomainParserSpec where
  steps : List DomainStep
  deriving Repr

def domainParserSpec : DomainParserSpec where
  steps :=
    [ .letStrictToASCII .domainToASCII
    , .ifStrictReturn true
    , .initNullResult
    , .ifASCIILowercaseElseToASCII false
    , .failIfEmptyResult
    , .failIfForbiddenDomainCP
    , .returnResult
    ]

/-- Evaluates `domainParserSpec` directly (`url/url.bs` lines 930–983). -/
def evalDomainSteps (uts : UTS46) (domain : String) (beStrict : Bool)
    (strictRes? result? : Option String) (errs : List ValidationError) :
    List DomainStep → ParseOutcome String
  | [] => ⟨result?, errs⟩
  | s :: rest =>
      match s with
      | .letStrictToASCII err =>
          let sr := uts.toASCII domain true
          let errs' := if sr.isNone then errs ++ [err] else errs
          evalDomainSteps uts domain beStrict sr result? errs' rest
      | .ifStrictReturn flag =>
          if beStrict == flag then
            ⟨strictRes?, errs⟩
          else
            evalDomainSteps uts domain beStrict strictRes? result? errs rest
      | .initNullResult =>
          evalDomainSteps uts domain beStrict strictRes? none errs rest
      | .ifASCIILowercaseElseToASCII relaxedFlag =>
          let res? :=
            if isASCIIString domain then some (asciiLowercase domain)
            else uts.toASCII domain relaxedFlag
          match res? with
          | none => ⟨none, errs⟩
          | some r => evalDomainSteps uts domain beStrict strictRes? (some r) errs rest
      | .failIfEmptyResult =>
          match result? with
          | some r =>
              if r == "" then ⟨none, errs⟩
              else evalDomainSteps uts domain beStrict strictRes? (some r) errs rest
          | none => ⟨none, errs⟩
      | .failIfForbiddenDomainCP =>
          match result? with
          | some r =>
              if r.toList.any isForbiddenDomainCP then ⟨none, errs⟩
              else evalDomainSteps uts domain beStrict strictRes? (some r) errs rest
          | none => ⟨none, errs⟩
      | .returnResult => ⟨result?, errs⟩

/-- `domain parser` (`url/url.bs` lines 930–983), lowered directly from `domainParserSpec`. -/
def domainParser (uts : UTS46) (domain : String) (beStrict : Bool) : ParseOutcome String :=
  evalDomainSteps uts domain beStrict none none [] domainParserSpec.steps

/-! ## `ends in a number checker` (`url/url.bs` lines 1156–1187) -/

structure EndsInNumberSpec where
  sep : Char := '.'
  stripTrailingEmpty : Bool := true
  checkAllDigitsNonEmpty : Bool := true
  checkIPv4Number : Bool := true
  deriving Repr

abbrev endsInNumberSpec : EndsInNumberSpec := {}

/-! ## `IPv4 number parser` & `IPv4 parser` (`url/url.bs` lines 1189–1315) -/

structure IPv4NumberSpec where
  defaultRadix : Nat := 10
  hexPrefixes : List String := ["0X", "0x"]
  hexRadix : Nat := 16
  octalPrefix : Char := '0'
  octalRadix : Nat := 8
  emptyAfterPrefixVal : Nat := 0
  emptyAfterPrefixErr : Bool := true
  deriving Repr

abbrev ipv4NumberSpec : IPv4NumberSpec := {}

/-- `IPv4 number parser` (`url/url.bs` lines 1265–1314) driven by `ipv4NumberSpec`. -/
def parseIPv4Number (inp : String) : Option (Nat × Bool) :=
  let cs := inp.toList
  if cs.isEmpty then none
  else
    let (radix, valErr, digits) :=
      match cs with
      | c0 :: c1 :: rest =>
          if ipv4NumberSpec.hexPrefixes.contains (String.ofList [c0, c1]) then
            (ipv4NumberSpec.hexRadix, true, rest)
          else if c0 == ipv4NumberSpec.octalPrefix then
            (ipv4NumberSpec.octalRadix, true, c1 :: rest)
          else
            (ipv4NumberSpec.defaultRadix, false, cs)
      | _ => (ipv4NumberSpec.defaultRadix, false, cs)
    if digits.isEmpty then
      some (ipv4NumberSpec.emptyAfterPrefixVal, ipv4NumberSpec.emptyAfterPrefixErr)
    else if radix == ipv4NumberSpec.octalRadix then
      if digits.all (fun c => '0' ≤ c && c ≤ '7') then
        some (digits.foldl (fun acc c => acc * ipv4NumberSpec.octalRadix + decDigitVal c) 0, valErr)
      else none
    else if radix == ipv4NumberSpec.hexRadix then
      if digits.all isASCIIHexDigit then
        some (parseHexNatList digits, valErr)
      else none
    else
      if digits.all isASCIIDigit then
        some (parseDecNatList digits, valErr)
      else none

/-- `ends in a number checker` (`url/url.bs` lines 1157–1186) driven by `endsInNumberSpec`. -/
def endsInNumber (inp : String) : Bool :=
  if inp.isEmpty then false
  else
    let parts := splitOnChar endsInNumberSpec.sep inp.toList
    let parts' :=
      if endsInNumberSpec.stripTrailingEmpty && parts.getLast? == some [] then
        parts.dropLast
      else
        parts
    match parts'.getLast? with
    | none => false
    | some last =>
        (endsInNumberSpec.checkAllDigitsNonEmpty && !last.isEmpty && last.all isASCIIDigit) ||
        (endsInNumberSpec.checkIPv4Number && (parseIPv4Number (String.ofList last)).isSome)

structure IPv4ParserSpec where
  sep : Char := '.'
  maxParts : Nat := 4
  maxOctet : Nat := 255
  basePow : Nat := 256
  errEmptyPart : ValidationError := .ipv4EmptyPart
  errTooFewParts : ValidationError := .ipv4TooFewParts
  errTooManyParts : ValidationError := .ipv4TooManyParts
  errNonNumeric : ValidationError := .ipv4NonNumericPart
  errNonDecimal : ValidationError := .ipv4NonDecimalPart
  errOutOfRange : ValidationError := .ipv4OutOfRangePart
  deriving Repr

abbrev ipv4ParserSpec : IPv4ParserSpec := {}

def pow256 : Nat → Nat
  | 0 => 1
  | n + 1 => ipv4ParserSpec.basePow * pow256 n

def parseIPv4Parts :
    List (List Char) → List Nat → List ValidationError → Option (List Nat) × List ValidationError
  | [], nums, errs => (some nums, errs)
  | p :: ps, nums, errs =>
      match parseIPv4Number (String.ofList p) with
      | none => (none, errs ++ [ipv4ParserSpec.errNonNumeric])
      | some (n, isNonDec) =>
          let errs' := if isNonDec then errs ++ [ipv4ParserSpec.errNonDecimal] else errs
          parseIPv4Parts ps (nums ++ [n]) errs'

/-- `IPv4 parser` (`url/url.bs` lines 1190–1261) driven by `ipv4ParserSpec`. -/
def ipv4Parser (inp : String) : ParseOutcome UInt32 :=
  let parts0 := splitOnChar ipv4ParserSpec.sep inp.toList
  let (parts1, errs1) :=
    if parts0.getLast? == some [] then
      let p := if parts0.length > 1 then parts0.dropLast else parts0
      (p, [ipv4ParserSpec.errEmptyPart])
    else
      (parts0, [])
  let errs2 :=
    if parts1.length < ipv4ParserSpec.maxParts then errs1 ++ [ipv4ParserSpec.errTooFewParts]
    else errs1
  if parts1.length > ipv4ParserSpec.maxParts then
    ⟨none, errs2 ++ [ipv4ParserSpec.errTooManyParts]⟩
  else
    let (nums?, errs3) := parseIPv4Parts parts1 [] errs2
    match nums? with
    | none => ⟨none, errs3⟩
    | some numbers =>
        let errs4 :=
          if numbers.any (· > ipv4ParserSpec.maxOctet) then
            errs3 ++ [ipv4ParserSpec.errOutOfRange]
          else errs3
        if numbers.dropLast.any (· > ipv4ParserSpec.maxOctet) then
          ⟨none, errs4⟩
        else
          match numbers.getLast? with
          | none => ⟨none, errs4⟩
          | some lastNum =>
              if lastNum ≥ pow256 (ipv4ParserSpec.maxParts + 1 - numbers.length) then
                ⟨none, errs4⟩
              else
                let initParts := numbers.dropLast
                let total := (initParts.zipIdx).foldl
                  (fun acc (n, counter) => acc + n * pow256 (ipv4ParserSpec.maxParts - 1 - counter)) lastNum
                ⟨some (UInt32.ofNat total), errs4⟩

/-! ## `IPv6 parser` (`url/url.bs` lines 1319–1483) -/

structure IPv6ParserSpec where
  pieceCount : Nat := 8
  maxHexDigits : Nat := 4
  hexBase : Nat := 16
  ipv4MaxPieceIndex : Nat := 6
  ipv4Parts : Nat := 4
  ipv4MaxOctet : Nat := 255
  ipv4ByteFactor : Nat := 0x100
  compressSwapStart : Nat := 7
  errInvalidCompression : ValidationError := .ipv6InvalidCompression
  errTooManyPieces : ValidationError := .ipv6TooManyPieces
  errMultipleCompression : ValidationError := .ipv6MultipleCompression
  errIPv4InvalidCP : ValidationError := .ipv4InIPv6InvalidCodePoint
  errIPv4TooManyPieces : ValidationError := .ipv4InIPv6TooManyPieces
  errIPv4OutOfRange : ValidationError := .ipv4InIPv6OutOfRangePart
  errIPv4TooFewParts : ValidationError := .ipv4InIPv6TooFewParts
  errInvalidCodePoint : ValidationError := .ipv6InvalidCodePoint
  errPieceLeadingZero : ValidationError := .ipv6PieceLeadingZero
  errTooFewPieces : ValidationError := .ipv6TooFewPieces
  deriving Repr

abbrev ipv6ParserSpec : IPv6ParserSpec := {}

/-- Scan up to 4 ASCII hex digits from `cs` starting at `ptr` (`url/url.bs` lines 1369–1371).
Returns `(value, length, nextPtr)`. -/
def scanHex4Aux (cs : List Char) (ptr val len : Nat) : Nat × Nat × Nat :=
  if _hlen : len < ipv6ParserSpec.maxHexDigits then
    if _hptr : ptr < cs.length then
      let ch := cs[ptr]
      if isASCIIHexDigit ch then
        scanHex4Aux cs (ptr + 1) (val * ipv6ParserSpec.hexBase + hexDigitVal ch) (len + 1)
      else
        (val, len, ptr)
    else
      (val, len, ptr)
  else
    (val, len, ptr)
termination_by ipv6ParserSpec.maxHexDigits - len
decreasing_by simp_wf; dsimp only [ipv6ParserSpec] at _hlen; omega

theorem scanHex4Aux_bounds (cs : List Char) (ptr val len : Nat) (hptr : ptr ≤ cs.length) :
    let res := scanHex4Aux cs ptr val len
    ptr ≤ res.2.2 ∧ res.2.2 ≤ cs.length ∧
      (len ≤ ipv6ParserSpec.maxHexDigits → res.2.1 ≤ ipv6ParserSpec.maxHexDigits) ∧
      len ≤ res.2.1 ∧ (res.2.2 = ptr ↔ res.2.1 = len) := by
  unfold scanHex4Aux
  split
  · next hlen =>
    split
    · next hlt =>
      dsimp only
      split
      · have ih := scanHex4Aux_bounds cs (ptr + 1)
          (val * ipv6ParserSpec.hexBase + hexDigitVal cs[ptr]) (len + 1) hlt
        dsimp only [ipv6ParserSpec] at ih hlen ⊢
        refine ⟨by omega, ih.2.1, fun _ => ih.2.2.1 (by omega), by omega, ?_⟩
        constructor <;> intro h <;> omega
      · exact ⟨Nat.le_refl _, hptr, id, Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · exact ⟨Nat.le_refl _, hptr, id, Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · exact ⟨Nat.le_refl _, hptr, id, Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩
termination_by ipv6ParserSpec.maxHexDigits - len
decreasing_by simp_wf; dsimp only [ipv6ParserSpec] at *; omega

/-- Read ASCII digits for one IPv4-in-IPv6 octet (`url/url.bs` lines 1404–1426). -/
def scanIPv4InIPv6Octet (cs : List Char) (ptr : Nat) (acc : Option Nat) :
    Option (Nat × Nat) × Option ValidationError :=
  if _hptr : ptr < cs.length then
    let ch := cs[ptr]
    if isASCIIDigit ch then
      let d := decDigitVal ch
      match acc with
      | none => scanIPv4InIPv6Octet cs (ptr + 1) (some d)
      | some v =>
          if v == 0 then
            (none, some ipv6ParserSpec.errIPv4InvalidCP)
          else
            let nv := v * 10 + d
            if nv > ipv6ParserSpec.ipv4MaxOctet then
              (none, some ipv6ParserSpec.errIPv4OutOfRange)
            else
              scanIPv4InIPv6Octet cs (ptr + 1) (some nv)
    else
      match acc with
      | none => (none, some ipv6ParserSpec.errIPv4InvalidCP)
      | some v => (some (v, ptr), none)
  else
    match acc with
    | none => (none, some ipv6ParserSpec.errIPv4InvalidCP)
    | some v => (some (v, ptr), none)
termination_by cs.length - ptr

private theorem decDigitVal_le_9 (c : Char) : decDigitVal c ≤ 9 := by
  unfold decDigitVal isASCIIDigit
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · omega

theorem scanIPv4InIPv6Octet_bounds (cs : List Char) (ptr : Nat) (acc : Option Nat)
    (hptr : ptr ≤ cs.length) (hacc : ∀ v, acc = some v → v ≤ ipv6ParserSpec.ipv4MaxOctet) :
    ∀ v nextPtr, (scanIPv4InIPv6Octet cs ptr acc).1 = some (v, nextPtr) →
        (acc.isNone → ptr < nextPtr) ∧ ptr ≤ nextPtr ∧ nextPtr ≤ cs.length ∧
          v ≤ ipv6ParserSpec.ipv4MaxOctet := by
  intro v nextPtr hres
  unfold scanIPv4InIPv6Octet at hres
  split at hres
  · next hlt =>
    dsimp only at hres
    split at hres
    · cases acc with
      | none =>
          dsimp only at hres
          have hd : decDigitVal cs[ptr] ≤ ipv6ParserSpec.ipv4MaxOctet :=
            Nat.le_trans (decDigitVal_le_9 _) (by decide)
          have ih := scanIPv4InIPv6Octet_bounds cs (ptr + 1) (some (decDigitVal cs[ptr]))
            hlt (fun _ h => by cases h; exact hd) v nextPtr hres
          simp only [Option.isNone_none]
          dsimp only [ipv6ParserSpec] at ih ⊢
          exact ⟨fun _ => by omega, by omega, by omega, by omega⟩
      | some a =>
          dsimp only at hres
          split at hres
          · simp at hres
          · split at hres
            · simp at hres
            · have ih := scanIPv4InIPv6Octet_bounds cs (ptr + 1) (some (a * 10 + decDigitVal cs[ptr]))
                hlt (fun _ h => by cases h; dsimp only [ipv6ParserSpec] at *; omega) v nextPtr hres
              simp only [Option.isNone_some, Bool.false_eq_true, false_implies, true_and]
              dsimp only [ipv6ParserSpec] at ih ⊢
              omega
    · cases acc with
      | none => simp at hres
      | some _ =>
          cases hres
          simp only [Option.isNone_some, Bool.false_eq_true, false_implies, true_and]
          exact ⟨Nat.le_refl _, hptr, hacc v rfl⟩
  · cases acc with
    | none => simp at hres
    | some _ =>
        cases hres
        simp only [Option.isNone_some, Bool.false_eq_true, false_implies, true_and]
        exact ⟨Nat.le_refl _, hptr, hacc v rfl⟩
termination_by cs.length - ptr

/-- Loop parsing the 4 decimal octets of an IPv4-in-IPv6 suffix (`url/url.bs` lines 1388–1439). -/
def ipv4InIPv6Loop (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex numbersSeen : Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat) × List ValidationError :=
  if hptr : ptr < cs.length then
    if numbersSeen == 0 || (cs[ptr] == '.' && numbersSeen < ipv6ParserSpec.ipv4Parts) then
      let octPtr := if numbersSeen > 0 then ptr + 1 else ptr
      have hoct : octPtr ≤ cs.length := by
        dsimp only [octPtr]
        split <;> omega
      let res := scanIPv4InIPv6Octet cs octPtr none
      match ho : res.1 with
      | none => (none, errs ++ res.2.toList)
      | some (ipv4Piece, nextPtr) =>
          have hb : ptr < nextPtr := by
            have h := (scanIPv4InIPv6Octet_bounds cs octPtr none hoct (fun _ h => by cases h)
              ipv4Piece nextPtr ho).1 rfl
            dsimp only [octPtr] at h
            split at h <;> omega
          let curVal := (address[pieceIndex]?.getD 0).toNat
          let address' := address.set pieceIndex
            (UInt16.ofNat (curVal * ipv6ParserSpec.ipv4ByteFactor + ipv4Piece))
          let numbersSeen' := numbersSeen + 1
          let pieceIndex' := if numbersSeen' == 2 || numbersSeen' == 4 then pieceIndex + 1 else pieceIndex
          ipv4InIPv6Loop cs nextPtr address' pieceIndex' numbersSeen' errs
    else
      (none, errs ++ [ipv6ParserSpec.errIPv4InvalidCP])
  else
    if numbersSeen != ipv6ParserSpec.ipv4Parts then
      (none, errs ++ [ipv6ParserSpec.errIPv4TooFewParts])
    else
      (some (address, pieceIndex), errs)
termination_by cs.length - ptr

def pow16 : Nat → Nat
  | 0 => 1
  | n + 1 => ipv6ParserSpec.hexBase * pow16 n

/-- Main IPv6 piece loop (`url/url.bs` lines 1350–1462). -/
def ipv6Loop (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex : Nat) (compress : Option Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat × Option Nat) × List ValidationError :=
  if hptr : ptr < cs.length then
    if pieceIndex == ipv6ParserSpec.pieceCount then
      (none, errs ++ [ipv6ParserSpec.errTooManyPieces])
    else if cs[ptr] == ':' then
      if compress.isSome then
        (none, errs ++ [ipv6ParserSpec.errMultipleCompression])
      else
        let pieceIndex' := pieceIndex + 1
        ipv6Loop cs (ptr + 1) address pieceIndex' (some pieceIndex') errs
    else
      match hscan : scanHex4Aux cs ptr 0 0 with
      | (value, length, nextPtr) =>
        have hnp_ge : ptr ≤ nextPtr := by
          have hb := (scanHex4Aux_bounds cs ptr 0 0 (Nat.le_of_lt hptr)).1
          rw [hscan] at hb
          exact hb
        if hnp : nextPtr < cs.length then
          let ch := cs[nextPtr]
          if ch == '.' then
            if length == 0 then
              (none, errs ++ [ipv6ParserSpec.errIPv4InvalidCP])
            else
              if pieceIndex > ipv6ParserSpec.ipv4MaxPieceIndex then
                (none, errs ++ [ipv6ParserSpec.errIPv4TooManyPieces])
              else
                let (v4res, errs') := ipv4InIPv6Loop cs ptr address pieceIndex 0 errs
                match v4res with
                | none => (none, errs')
                | some (addr', pIdx') => (some (addr', pIdx', compress), errs')
          else if ch == ':' then
            if hge : nextPtr + 1 ≥ cs.length then
              (none, errs ++ [ipv6ParserSpec.errInvalidCodePoint])
            else
              have _hterm : cs.length - (nextPtr + 1) < cs.length - ptr := by omega
              let errs' :=
                if length > 1 && value < pow16 (length - 1) then
                  errs ++ [ipv6ParserSpec.errPieceLeadingZero]
                else errs
              let address' := address.set pieceIndex (UInt16.ofNat value)
              ipv6Loop cs (nextPtr + 1) address' (pieceIndex + 1) compress errs'
          else
            (none, errs ++ [ipv6ParserSpec.errInvalidCodePoint])
        else
          have _hterm : cs.length - nextPtr < cs.length - ptr := by omega
          let errs' :=
            if length > 1 && value < pow16 (length - 1) then
              errs ++ [ipv6ParserSpec.errPieceLeadingZero]
            else errs
          let address' := address.set pieceIndex (UInt16.ofNat value)
          ipv6Loop cs nextPtr address' (pieceIndex + 1) compress errs'
  else
    (some (address, pieceIndex, compress), errs)
termination_by cs.length - ptr

/-- Swap compressed IPv6 pieces to the end of the 8-piece array (`url/url.bs` lines 1464–1476). -/
def ipv6CompressSwapLoop (address : List UInt16) (compress pieceIndex swaps : Nat) : List UInt16 :=
  if hstop : pieceIndex == 0 || swaps == 0 then
    address
  else
    have hswaps : swaps > 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hstop
      exact Nat.pos_of_ne_zero hstop.2
    let j := compress + swaps - 1
    let ai := address[pieceIndex]?.getD 0
    let aj := address[j]?.getD 0
    let addr1 := address.set pieceIndex aj
    let addr2 := addr1.set j ai
    ipv6CompressSwapLoop addr2 compress (pieceIndex - 1) (swaps - 1)
termination_by swaps

/-- `IPv6 parser` (`url/url.bs` lines 1320–1482) driven by `ipv6ParserSpec`. -/
def ipv6Parser (inp : String) : ParseOutcome (List UInt16) :=
  let cs := inp.toList
  let address0 : List UInt16 := List.replicate ipv6ParserSpec.pieceCount 0
  let step5? : Option (Nat × Nat × Option Nat) :=
    match cs with
    | ':' :: ':' :: _ => some (2, 1, some 1)
    | ':' :: _ => none
    | _ => some (0, 0, none)
  match step5? with
  | none => ⟨none, [ipv6ParserSpec.errInvalidCompression]⟩
  | some (ptr0, pieceIndex0, compress0) =>
      let (loopRes, errs1) := ipv6Loop cs ptr0 address0 pieceIndex0 compress0 []
      match loopRes with
      | none => ⟨none, errs1⟩
      | some (addr1, pieceIndex1, compress1) =>
          match compress1 with
          | some cIdx =>
              let swaps := pieceIndex1 - cIdx
              let addr2 := ipv6CompressSwapLoop addr1 cIdx ipv6ParserSpec.compressSwapStart swaps
              ⟨some addr2, errs1⟩
          | none =>
              if pieceIndex1 != ipv6ParserSpec.pieceCount then
                ⟨none, errs1 ++ [ipv6ParserSpec.errTooFewPieces]⟩
              else
                ⟨some addr1, errs1⟩

/-! ## `opaque-host parser` & `host parser` (`url/url.bs` lines 1103–1152, 1487–1505) -/

/-- Scan a character list for `invalid-URL-unit` validation errors (`url/url.bs` lines 1496–1500). -/
def checkURLUnitsErrors : List Char → List ValidationError
  | [] => []
  | c :: rest =>
      let e1 := if !isURLCodePoint c && c != '%' then [.invalidURLUnit] else []
      let e2 :=
        if c == '%' then
          match rest with
          | h1 :: h2 :: _ => if isASCIIHexDigit h1 && isASCIIHexDigit h2 then [] else [.invalidURLUnit]
          | _ => [.invalidURLUnit]
        else []
      e1 ++ e2 ++ checkURLUnitsErrors rest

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

/-- Step AST for `opaque-host parser` (`url/url.bs` lines 1488–1504). -/
inductive OpaqueHostStep where
  | failIfForbiddenHostCP (err : ValidationError)
  | checkNonURLCodePoint (err : ValidationError)
  | checkBadPercent (err : ValidationError)
  | returnEncoded (encSet : EncodeSetId)
  deriving Repr

structure OpaqueHostParserSpec where
  steps : List OpaqueHostStep
  deriving Repr

def opaqueHostParserSpec : OpaqueHostParserSpec where
  steps :=
    [ .failIfForbiddenHostCP .hostInvalidCodePoint
    , .checkNonURLCodePoint .invalidURLUnit
    , .checkBadPercent .invalidURLUnit
    , .returnEncoded .c0Control
    ]

def opaqueHostUnitsErrors (cs : List Char) : List ValidationError :=
  (if hasNonURLUnitChar cs then [.invalidURLUnit] else []) ++
  (if hasInvalidPctUnit cs then [.invalidURLUnit] else [])

def evalOpaqueHostSteps (inp : String) (errs : List ValidationError) :
    List OpaqueHostStep → ParseOutcome Host
  | [] => ⟨none, errs⟩
  | s :: rest =>
      match s with
      | .failIfForbiddenHostCP err =>
          if inp.toList.any isForbiddenHostCP then ⟨none, errs ++ [err]⟩
          else evalOpaqueHostSteps inp errs rest
      | .checkNonURLCodePoint err =>
          let errs' := if hasNonURLUnitChar inp.toList then errs ++ [err] else errs
          evalOpaqueHostSteps inp errs' rest
      | .checkBadPercent err =>
          let errs' := if hasInvalidPctUnit inp.toList then errs ++ [err] else errs
          evalOpaqueHostSteps inp errs' rest
      | .returnEncoded encSet =>
          let encoded := utf8PercentEncodeString inp (evalEncodeSet encSet)
          if encoded == "" then ⟨some .empty, errs⟩
          else ⟨some (.opaque encoded), errs⟩

/-- `opaque-host parser` (`url/url.bs` lines 1488–1504), lowered directly from `opaqueHostParserSpec`. -/
def opaqueHostParser (inp : String) : ParseOutcome Host :=
  evalOpaqueHostSteps inp [] opaqueHostParserSpec.steps

/-- Step AST for `host parser` (`url/url.bs` lines 1104–1151). -/
inductive HostParserStep where
  | ifStartsWithBracketParseIPv6 (openChar closeChar : Char) (unclosedErr : ValidationError)
  | ifOpaqueRunOpaqueHostParser
  | assertNotEmpty
  | ifContainsPercentByteError (err : ValidationError)
  | letDomainUTF8DecodePercentDecode
  | letAsciiDomainDomainParser (beStrict : Bool)
  | ifAsciiDomainFailureReturnFailure
  | ifEndsInNumberParseIPv4 (checkBomInInput : Bool) (nonASCIIErr : ValidationError)
  | returnDomain
  deriving Repr

structure HostParserSpec where
  steps : List HostParserStep
  deriving Repr

def hostParserSpec (checkBomInInput : Bool) : HostParserSpec where
  steps :=
    [ .ifStartsWithBracketParseIPv6 '[' ']' .ipv6Unclosed
    , .ifOpaqueRunOpaqueHostParser
    , .assertNotEmpty
    , .ifContainsPercentByteError .domainPercentEncoded
    , .letDomainUTF8DecodePercentDecode
    , .letAsciiDomainDomainParser false
    , .ifAsciiDomainFailureReturnFailure
    , .ifEndsInNumberParseIPv4 checkBomInInput .ipv4NonASCIIInput
    , .returnDomain
    ]

def evalHostParserSteps (uts : UTS46) (inp : String) (isOpaque : Bool)
    (domain asciiDomain : String) (errs : List ValidationError) :
    List HostParserStep → ParseOutcome Host
  | [] => ⟨some (.domain asciiDomain), errs⟩
  | s :: rest =>
      match s with
      | .ifStartsWithBracketParseIPv6 openChar closeChar unclosedErr =>
          match inp.toList with
          | c :: cs =>
              if c == openChar then
                if cs.getLast? != some closeChar then ⟨none, errs ++ [unclosedErr]⟩
                else
                  let inner := String.ofList cs.dropLast
                  let res := ipv6Parser inner
                  ⟨res.value.map .ipv6, errs ++ res.errors⟩
              else evalHostParserSteps uts inp isOpaque domain asciiDomain errs rest
          | [] => evalHostParserSteps uts inp isOpaque domain asciiDomain errs rest
      | .ifOpaqueRunOpaqueHostParser =>
          if isOpaque then opaqueHostParser inp
          else evalHostParserSteps uts inp isOpaque domain asciiDomain errs rest
      | .assertNotEmpty =>
          evalHostParserSteps uts inp isOpaque domain asciiDomain errs rest
      | .ifContainsPercentByteError err =>
          let errs' := if hasPercentEncodedByte inp then errs ++ [err] else errs
          evalHostParserSteps uts inp isOpaque domain asciiDomain errs' rest
      | .letDomainUTF8DecodePercentDecode =>
          let dom := utf8DecodeWithoutBOM (percentDecodeString inp)
          evalHostParserSteps uts inp isOpaque dom asciiDomain errs rest
      | .letAsciiDomainDomainParser beStrict =>
          let domRes := domainParser uts domain beStrict
          let errs' := errs ++ domRes.errors
          match domRes.value with
          | none => ⟨none, errs'⟩
          | some a => evalHostParserSteps uts inp isOpaque domain a errs' rest
      | .ifAsciiDomainFailureReturnFailure =>
          evalHostParserSteps uts inp isOpaque domain asciiDomain errs rest
      | .ifEndsInNumberParseIPv4 checkBomInInput nonASCIIErr =>
          if endsInNumber asciiDomain then
            let checkedStr := if checkBomInInput then inp else domain
            let errs' := if !isASCIIString checkedStr then errs ++ [nonASCIIErr] else errs
            let v4Res := ipv4Parser asciiDomain
            ⟨v4Res.value.map .ipv4, errs' ++ v4Res.errors⟩
          else
            evalHostParserSteps uts inp isOpaque domain asciiDomain errs rest
      | .returnDomain =>
          ⟨some (.domain asciiDomain), errs⟩

/-- `host parser` (`url/url.bs` lines 1104–1151), lowered directly from `hostParserSpec`. -/
def hostParser (checkBomInInput : Bool) (uts : UTS46) (inp : String) (isOpaque : Bool) : ParseOutcome Host :=
  evalHostParserSteps uts inp isOpaque "" "" [] (hostParserSpec checkBomInInput).steps

def hostParser_unmodified := hostParser false
def hostParser_patched := hostParser true

end URL
