import URL.Spec.PercentEncoding

/-!
Normative specification for `#idna` (`domain parser`) and `#host-parsing`:
- `domainParser` (`#concept-domain-to-ascii`)
- `parseIPv4Number` (`#ipv4-number-parser`)
- `endsInNumber` (`#ends-in-a-number-checker`)
- `ipv4Parser` (`#concept-ipv4-parser`)
- `ipv6Parser` (`#concept-ipv6-parser`)
- `opaqueHostParser` (`#concept-opaque-host-parser`)
- `hostParser` (`#concept-host-parser`, checking `input` for non-ASCII before IPv4 parsing)
-/

namespace URL.Spec

/-! ## Domain Parser (`#idna`) -/

-- #region domain-parser
/-- `domain parser` (`#concept-domain-to-ascii`). -/
def domainParser (oracle : DomainOracle) (domain : String) (beStrict : Bool) :
    ParseOutcome String :=
  let strictResult := oracle.toASCII domain true
  let errs := if strictResult.isNone then [.domainToASCII] else []
  if beStrict then
    ⟨strictResult, errs⟩
  else
    let result? :=
      if isASCIIString domain then some (asciiLowercase domain)
      else oracle.toASCII domain false
    match result? with
    | none => ⟨none, errs⟩
    | some result =>
        if result == "" || result.toList.any isForbiddenDomainCP then
          ⟨none, errs⟩
        else
          ⟨some result, errs⟩
-- #endregion domain-parser

/-! ## IPv4 Number Parser, Ends-in-a-Number Checker, and IPv4 Parser -/

-- #region ipv4-number-parser
/-- `IPv4 number parser` (`#ipv4-number-parser`). Returns `(value, isNonDecimal)` or `none`. -/
def parseIPv4Number (input : String) : Option (Nat × Bool) :=
  let cs := input.toList
  if cs.isEmpty then
    none
  else
    let (radix, validationError, digits) :=
      match cs with
      | '0' :: 'x' :: rest => (16, true, rest)
      | '0' :: 'X' :: rest => (16, true, rest)
      | '0' :: d :: rest => (8, true, d :: rest)
      | _ => (10, false, cs)
    if digits.isEmpty then
      some (0, true)
    else if radix == 8 then
      if digits.all (fun c => '0' ≤ c && c ≤ '7') then
        some (digits.foldl (fun acc c => acc * 8 + decDigitVal c) 0, validationError)
      else
        none
    else if radix == 16 then
      if digits.all isASCIIHexDigit then
        some (parseHexNatList digits, validationError)
      else
        none
    else
      if digits.all isASCIIDigit then
        some (parseDecNatList digits, validationError)
      else
        none
-- #endregion ipv4-number-parser

-- #region ends-in-a-number
/-- `ends in a number checker` (`#ends-in-a-number-checker`). -/
def endsInNumber (input : String) : Bool :=
  if input.isEmpty then
    false
  else
    let parts := splitOnChar '.' input.toList
    let parts := if parts.getLast? == some [] then parts.dropLast else parts
    match parts.getLast? with
    | none => false
    | some last =>
        (!last.isEmpty && last.all isASCIIDigit) ||
          (parseIPv4Number (String.ofList last)).isSome
-- #endregion ends-in-a-number

def pow256 : Nat → Nat
  | 0 => 1
  | n + 1 => 256 * pow256 n

-- #region ipv4-parser
def parseIPv4Parts :
    List (List Char) → List Nat → List ValidationError → Option (List Nat) × List ValidationError
  | [], numbers, errs => (some numbers, errs)
  | part :: rest, numbers, errs =>
      match parseIPv4Number (String.ofList part) with
      | none => (none, errs ++ [.ipv4NonNumericPart])
      | some (n, isNonDecimal) =>
          let errs := if isNonDecimal then errs ++ [.ipv4NonDecimalPart] else errs
          parseIPv4Parts rest (numbers ++ [n]) errs

/-- `IPv4 parser` (`#concept-ipv4-parser`). -/
def ipv4Parser (input : String) : ParseOutcome UInt32 :=
  let parts := splitOnChar '.' input.toList
  let (parts, errs) :=
    if parts.getLast? == some [] then
      let trimmed := if parts.length > 1 then parts.dropLast else parts
      (trimmed, [.ipv4EmptyPart])
    else
      (parts, [])
  let errs := if parts.length < 4 then errs ++ [.ipv4TooFewParts] else errs
  if parts.length > 4 then
    ⟨none, errs ++ [.ipv4TooManyParts]⟩
  else
    let (numbers?, errs) := parseIPv4Parts parts [] errs
    match numbers? with
    | none => ⟨none, errs⟩
    | some numbers =>
        let errs := if numbers.any (· > 255) then errs ++ [.ipv4OutOfRangePart] else errs
        if numbers.dropLast.any (· > 255) then
          ⟨none, errs⟩
        else
          match numbers.getLast? with
          | none => ⟨none, errs⟩
          | some lastNumber =>
              if lastNumber ≥ pow256 (5 - numbers.length) then
                ⟨none, errs⟩
              else
                let total := (numbers.dropLast.zipIdx).foldl
                  (fun acc (n, counter) => acc + n * pow256 (3 - counter)) lastNumber
                ⟨some (UInt32.ofNat total), errs⟩
-- #endregion ipv4-parser

/-! ## IPv6 Parser (`#concept-ipv6-parser`) -/

def pow16 : Nat → Nat
  | 0 => 1
  | n + 1 => 16 * pow16 n

-- #region ipv6-parser
/-- Scan up to 4 ASCII hex digits from `rem`. Returns `(value, length, remaining)`. -/
def scanHexPiece : Nat → List Char → Nat → Nat → Nat × Nat × List Char
  | 0, rem, value, len => (value, len, rem)
  | n + 1, c :: rest, value, len =>
      if isASCIIHexDigit c then
        scanHexPiece n rest (value * 16 + hexDigitVal c) (len + 1)
      else
        (value, len, c :: rest)
  | _ + 1, [], value, len => (value, len, [])

/-- Scan one decimal IPv4-in-IPv6 octet (`0..255`, no leading zero). -/
def scanIPv4Octet : List Char → Option Nat → Option (Nat × List Char) × Option ValidationError
  | [], none => (none, some .ipv4InIPv6InvalidCodePoint)
  | [], some v => (some (v, []), none)
  | ch :: rest, acc =>
      if isASCIIDigit ch then
        let digit := decDigitVal ch
        match acc with
        | none => scanIPv4Octet rest (some digit)
        | some v =>
            if v == 0 then
              (none, some .ipv4InIPv6InvalidCodePoint)
            else
              let nextVal := v * 10 + digit
              if nextVal > 255 then
                (none, some .ipv4InIPv6OutOfRangePart)
              else
                scanIPv4Octet rest (some nextVal)
      else
        match acc with
        | none => (none, some .ipv4InIPv6InvalidCodePoint)
        | some v => (some (v, ch :: rest), none)

/-- Parse the 4 decimal octets of an embedded IPv4-in-IPv6 address. -/
def parseIPv4InIPv6 (rem : List Char) (address : List UInt16)
    (pieceIndex numbersSeen : Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat) × List ValidationError :=
  match rem with
  | [] =>
      if numbersSeen != 4 then
        (none, errs ++ [.ipv4InIPv6TooFewParts])
      else
        (some (address, pieceIndex), errs)
  | c :: rest =>
      if _ : numbersSeen ≥ 4 then
        (none, errs ++ [.ipv4InIPv6InvalidCodePoint])
      else if numbersSeen == 0 || c == '.' then
        let octRem := if numbersSeen > 0 then rest else rem
        match scanIPv4Octet octRem none with
        | (none, err?) => (none, errs ++ err?.toList)
        | (some (ipv4Piece, nextRem), _) =>
            let curVal := (address[pieceIndex]?.getD 0).toNat
            let address' := address.set pieceIndex (UInt16.ofNat (curVal * 0x100 + ipv4Piece))
            let numbersSeen' := numbersSeen + 1
            let pieceIndex' := if numbersSeen' == 2 || numbersSeen' == 4 then pieceIndex + 1 else pieceIndex
            parseIPv4InIPv6 nextRem address' pieceIndex' numbersSeen' errs
      else
        (none, errs ++ [.ipv4InIPv6InvalidCodePoint])
termination_by 4 - numbersSeen

/-- Parse `:`-separated IPv6 pieces and optional `::` compression. -/
def ipv6Loop (rem : List Char) (address : List UInt16) (pieceIndex : Nat)
    (compress : Option Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat × Option Nat) × List ValidationError :=
  match rem with
  | [] => (some (address, pieceIndex, compress), errs)
  | c :: rest =>
      if _ : pieceIndex ≥ 8 then
        (none, errs ++ [.ipv6TooManyPieces])
      else if c == ':' then
        if compress.isSome then
          (none, errs ++ [.ipv6MultipleCompression])
        else
          let pieceIndex' := pieceIndex + 1
          ipv6Loop rest address pieceIndex' (some pieceIndex') errs
      else
        let (value, length, afterHex) := scanHexPiece 4 rem 0 0
        match afterHex with
        | '.' :: _ =>
            if length == 0 then
              (none, errs ++ [.ipv4InIPv6InvalidCodePoint])
            else if pieceIndex > 6 then
              (none, errs ++ [.ipv4InIPv6TooManyPieces])
            else
              let (v4res, errs') := parseIPv4InIPv6 rem address pieceIndex 0 errs
              match v4res with
              | none => (none, errs')
              | some (addr', pIdx') => (some (addr', pIdx', compress), errs')
        | ':' :: afterColon =>
            if afterColon.isEmpty then
              (none, errs ++ [.ipv6InvalidCodePoint])
            else
              let errs' := if length > 1 && value < pow16 (length - 1) then errs ++ [.ipv6PieceLeadingZero] else errs
              let address' := address.set pieceIndex (UInt16.ofNat value)
              ipv6Loop afterColon address' (pieceIndex + 1) compress errs'
        | [] =>
            let errs' := if length > 1 && value < pow16 (length - 1) then errs ++ [.ipv6PieceLeadingZero] else errs
            let address' := address.set pieceIndex (UInt16.ofNat value)
            ipv6Loop [] address' (pieceIndex + 1) compress errs'
        | _ :: _ =>
            (none, errs ++ [.ipv6InvalidCodePoint])
termination_by 9 - pieceIndex

/-- Shift compressed trailing pieces to the end of the 8-piece IPv6 address. -/
def ipv6CompressSwapLoop (address : List UInt16) (compress pieceIndex : Nat) : Nat → List UInt16
  | 0 => address
  | swaps + 1 =>
      if pieceIndex == 0 then
        address
      else
        let j := compress + swaps
        let ai := address[pieceIndex]?.getD 0
        let aj := address[j]?.getD 0
        let addr1 := address.set pieceIndex aj
        let addr2 := addr1.set j ai
        ipv6CompressSwapLoop addr2 compress (pieceIndex - 1) swaps

/-- `IPv6 parser` (`#concept-ipv6-parser`). -/
def ipv6Parser (input : String) : ParseOutcome (List UInt16) :=
  let finish (rem : List Char) (pieceIndex : Nat) (compress : Option Nat) :
      ParseOutcome (List UInt16) :=
    let (loopRes, errs) := ipv6Loop rem (List.replicate 8 0) pieceIndex compress []
    match loopRes with
    | none => ⟨none, errs⟩
    | some (addr1, pieceIndex1, compress1) =>
        match compress1 with
        | some cIdx =>
            let swaps := pieceIndex1 - cIdx
            let addr2 := ipv6CompressSwapLoop addr1 cIdx 7 swaps
            ⟨some addr2, errs⟩
        | none =>
            if pieceIndex1 != 8 then
              ⟨none, errs ++ [.ipv6TooFewPieces]⟩
            else
              ⟨some addr1, errs⟩
  match input.toList with
  | ':' :: ':' :: rest => finish rest 1 (some 1)
  | ':' :: _ => ⟨none, [.ipv6InvalidCompression]⟩
  | cs => finish cs 0 none
-- #endregion ipv6-parser

/-! ## Opaque-Host Parser & Host Parser (`#host-parsing`) -/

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

-- #region opaque-host-parser
/-- `opaque-host parser` (`#concept-opaque-host-parser`). -/
def opaqueHostParser (input : String) : ParseOutcome Host :=
  if input.toList.any isForbiddenHostCP then
    ⟨none, [.hostInvalidCodePoint]⟩
  else
    let errs := opaqueHostUnitsErrors input.toList
    let encoded := utf8PercentEncodeString input inC0ControlEncodeSet
    if encoded == "" then
      ⟨some .empty, errs⟩
    else
      ⟨some (.opaque encoded), errs⟩
-- #endregion opaque-host-parser

-- #region host-parser
/-- `host parser` (`#concept-host-parser`).
    Checks `input` (rather than BOM-stripped `domain`) for non-ASCII before IPv4 parsing. -/
def hostParser (oracle : DomainOracle) (input : String) (isOpaque : Bool := false) :
    ParseOutcome Host :=
  match input.toList with
  | '[' :: rest =>
      if rest.getLast? != some ']' then
        ⟨none, [.ipv6Unclosed]⟩
      else
        let inner := String.ofList rest.dropLast
        let res := ipv6Parser inner
        ⟨res.value.map .ipv6, res.errors⟩
  | _ =>
      if isOpaque then
        opaqueHostParser input
      else
        let errs := if hasPercentEncodedByte input then [.domainPercentEncoded] else []
        let domain := utf8DecodeWithoutBOM (percentDecodeString input)
        let domRes := domainParser oracle domain false
        let errs := errs ++ domRes.errors
        match domRes.value with
        | none => ⟨none, errs⟩
        | some asciiDomain =>
            if endsInNumber asciiDomain then
              let errs := if !isASCIIString input then errs ++ [.ipv4NonASCIIInput] else errs
              let v4Res := ipv4Parser asciiDomain
              ⟨v4Res.value.map .ipv4, errs ++ v4Res.errors⟩
            else
              ⟨some (.domain asciiDomain), errs⟩
-- #endregion host-parser

end URL.Spec
