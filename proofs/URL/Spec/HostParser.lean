import URL.Spec.Types

/-!
# Host Parser (`URL/Spec/HostParser.lean`)

Pure normative definitions for WHATWG `#idna` (`domain parser`) and `#host-parsing`
(`host parser`, `ends in a number checker`, `IPv4 parser`, `IPv4 number parser`,
`IPv6 parser`, `opaque-host parser`). All supporting lemmas live in `URL/Proofs/HostParser.lean`.
-/

namespace URL

/-! ## Domain parser (`url.bs` lines 930-984) -/

-- #region domain-parser
/-- `domain parser` (`url.bs` lines 930-984). -/
def domainParser (u : UTS46) (domain : String) (beStrict : Bool) : ParseResult String :=
  let strictResult := u.toASCII domain true
  let errs := if strictResult.isNone then [.domainToASCII] else []
  if beStrict then
    match strictResult with
    | none => .error errs
    | some r => .ok (r, errs)
  else
    let result? :=
      if isAsciiString domain then some (asciiLowercase domain)
      else u.toASCII domain false
    match result? with
    | none => .error errs
    | some result =>
      if result == "" then .error errs
      else if result.toList.any isForbiddenDomainCodePoint then .error errs
      else .ok (result, errs)
-- #endregion domain-parser

/-! ## IPv4 number parser, `ends in a number checker`, and `IPv4 parser` (`url.bs` lines 1156-1315) -/

/-- Parse ASCII hex digits as an unsigned integer. -/
def parseHexDigits (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 16 + hexDigitVal c) 0

/-- Infra / URL radix-8 digit (`0`..`7`). -/
def isAsciiOctalDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '7'

/-- Parse ASCII octal digits as an unsigned integer. -/
def parseOctalDigits (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 8 + (c.toNat - '0'.toNat)) 0

-- #region ipv4-number-parser
/-- `IPv4 number parser` (`url.bs` lines 1264-1315). Returns `(value, validationErrorFlag)`. -/
def parseIPv4Number (inp : String) : Option (Nat × Bool) :=
  match inp.toList with
  | [] => none
  | c :: rest =>
    match rest with
    | [] =>
      if isAsciiDigit c then some (parseDecimalDigits [c], false) else none
    | d :: r2 =>
      if c == '0' && (d == 'x' || d == 'X') then
        if r2.isEmpty then some (0, true)
        else if r2.all isAsciiHexDigit then some (parseHexDigits r2, true)
        else none
      else if c == '0' then
        if (d :: r2).all isAsciiOctalDigit then some (parseOctalDigits (d :: r2), true)
        else none
      else
        if (c :: d :: r2).all isAsciiDigit then some (parseDecimalDigits (c :: d :: r2), false)
        else none
-- #endregion ipv4-number-parser

-- #region ends-in-number
/-- `ends in a number checker` (`url.bs` lines 1156-1187). -/
def endsInNumber (inp : String) : Bool :=
  if inp == "" then false
  else
    let parts0 := strSplitOnChar '.' inp
    let parts :=
      if parts0.getLast? == some "" then parts0.dropLast else parts0
    match parts.getLast? with
    | none => false
    | some last =>
      if last != "" && last.toList.all isAsciiDigit then true
      else (parseIPv4Number last).isSome
-- #endregion ends-in-number

-- #region ipv4-parser
/-- Assemble a 32-bit IPv4 integer from `(init, last)` (`url.bs` lines 1244-1260). -/
def assembleIPv4 (init : List Nat) (last counter : Nat) : Nat :=
  match init with
  | [] => last
  | n :: rest => assembleIPv4 rest (last + n * 256 ^ (3 - counter)) (counter + 1)

/-- Parse `parts` inside `ipv4Parser` (`url.bs` lines 1220-1233). -/
def parseIPv4Parts (parts : List String) (errs : List ValidationError) :
    Except (List ValidationError) (List Nat × List ValidationError) :=
  match parts with
  | [] => .ok ([], errs)
  | part :: rest =>
    match parseIPv4Number part with
    | none => .error (errs ++ [.ipv4NonNumericPart])
    | some (val, isNonDec) =>
      let errs' := if isNonDec then errs ++ [.ipv4NonDecimalPart] else errs
      match parseIPv4Parts rest errs' with
      | .error e => .error e
      | .ok (nums, errs'') => .ok (val :: nums, errs'')

/-- Remainder of `ipv4Parser` once `parts` has length `≤ 4` (`url.bs` lines 1218-1260). -/
def ipv4ParserBody (parts : List String) (errs1 : List ValidationError) : ParseResult Nat :=
  match parseIPv4Parts parts errs1 with
  | .error e => .error e
  | .ok (numbers, errs2) =>
    let errs3 := if numbers.any (fun n => n > 255) then errs2 ++ [.ipv4OutOfRangePart] else errs2
    if numbers.dropLast.any (fun n => n > 255) then
      .error errs3
    else
      match numbers.getLast? with
      | none => .error errs3
      | some last =>
        if last ≥ 256 ^ (5 - numbers.length) then .error errs3
        else .ok (assembleIPv4 numbers.dropLast last 0, errs3)

/-- Split IPv4 string on `'.'` and strip trailing empty segment when `parts.length > 1`. -/
def ipv4NormParts (inp : String) : List String :=
  let parts0 := strSplitOnChar '.' inp
  if (parts0.getLast? == some "") && parts0.length > 1 then parts0.dropLast else parts0

/-- Initial `IPv4-empty-part` / `IPv4-too-few-parts` validation errors. -/
def ipv4NormErrs (inp : String) : List ValidationError :=
  let parts0 := strSplitOnChar '.' inp
  let errs0 := if parts0.getLast? == some "" then [.ipv4EmptyPart] else []
  if (ipv4NormParts inp).length < 4 then errs0 ++ [.ipv4TooFewParts] else errs0

/-- `IPv4 parser` (`url.bs` lines 1189-1262). -/
def ipv4Parser (inp : String) : ParseResult Nat :=
  let parts := ipv4NormParts inp
  let errs1 := ipv4NormErrs inp
  if parts.length > 4 then
    .error (errs1 ++ [.ipv4TooManyParts])
  else
    ipv4ParserBody parts errs1
-- #endregion ipv4-parser

/-- Evaluate 4 decimal octets `[a, b, c, d]` to a 32-bit IPv4 integer. -/
def evalIPv4Octets (a b c d : Nat) : Nat :=
  ((a * 256 + b) * 256 + c) * 256 + d

/-- Evaluate a valid IPv4 string (`IsValidIPv4String s`) to its 32-bit integer. -/
def evalIPv4String (s : String) : Nat :=
  match strSplitOnChar '.' s with
  | [p1, p2, p3, p4] =>
    evalIPv4Octets
      (parseDecimalDigits p1.toList) (parseDecimalDigits p2.toList)
      (parseDecimalDigits p3.toList) (parseDecimalDigits p4.toList)
  | _ => 0

/-! ## IPv6 parser (`url.bs` lines 1319-1483) -/

/-- Consume up to 4 ASCII hex digits starting at `(val, len)`. -/
def takeUpTo4Hex (cs : List Char) (val len : Nat) : Nat × Nat × List Char :=
  if _ : len < 4 then
    match cs with
    | [] => (val, len, [])
    | c :: rest =>
      if isAsciiHexDigit c then
        takeUpTo4Hex rest (val * 16 + hexDigitVal c) (len + 1)
      else
        (val, len, c :: rest)
  else
    (val, len, cs)
termination_by 4 - len

theorem takeUpTo4Hex_props (cs : List Char) (val len : Nat) (hlen : len ≤ 4) :
    let res := takeUpTo4Hex cs val len
    res.2.1 ≤ 4 ∧ res.2.2.length + (res.2.1 - len) = cs.length ∧
    res.2.1 ≥ len ∧ res.2.2.length ≤ cs.length := by
  induction cs generalizing val len with
  | nil =>
    unfold takeUpTo4Hex
    split <;> simp <;> omega
  | cons c rest ih =>
    unfold takeUpTo4Hex
    split
    · dsimp only
      split
      · have ih' := ih (val * 16 + hexDigitVal c) (len + 1) (by omega)
        dsimp only at ih' ⊢
        simp only [List.length_cons]
        omega
      · simp; omega
    · simp; omega

-- #region ipv6-parser
/-- Consume one decimal octet in IPv4-in-IPv6 (`url.bs` lines 1404-1426). -/
def consumeIPv4InIPv6Octet (piece? : Option Nat) :
    List Char → Except ValidationError (Nat × List Char)
  | c :: rest =>
    if isAsciiDigit c then
      let num := c.toNat - '0'.toNat
      match piece? with
      | none => consumeIPv4InIPv6Octet (some num) rest
      | some 0 => .error .ipv4InIPv6InvalidCodePoint
      | some p =>
        let p' := p * 10 + num
        if p' > 255 then .error .ipv4InIPv6OutOfRangePart
        else consumeIPv4InIPv6Octet (some p') rest
    else
      match piece? with
      | none => .error .ipv4InIPv6InvalidCodePoint
      | some p => .ok (p, c :: rest)
  | [] =>
    match piece? with
    | none => .error .ipv4InIPv6InvalidCodePoint
    | some p => .ok (p, [])

/-- IPv4-in-IPv6 parser loop returning `(hi16, lo16)` (`url.bs` lines 1385-1440). -/
def parseIPv4InIPv6Loop (seen : Nat) (cs : List Char) (octets : List Nat) :
    Except ValidationError (Nat × Nat) :=
  match cs with
  | [] =>
    if seen == 4 then
      match octets with
      | [a, b, c, d] => .ok (a * 256 + b, c * 256 + d)
      | _ => .error .ipv4InIPv6TooFewParts
    else .error .ipv4InIPv6TooFewParts
  | c :: rest =>
    if seen > 0 then
      if _h : c == '.' && seen < 4 then
        match consumeIPv4InIPv6Octet none rest with
        | .error e => .error e
        | .ok (v, rest') => parseIPv4InIPv6Loop (seen + 1) rest' (octets ++ [v])
      else .error .ipv4InIPv6InvalidCodePoint
    else
      match consumeIPv4InIPv6Octet none (c :: rest) with
      | .error e => .error e
      | .ok (v, rest') => parseIPv4InIPv6Loop 1 rest' [v]
termination_by 4 - seen
decreasing_by
  all_goals
    simp_wf
    first
    | omega
    | (simp only [Bool.and_eq_true, decide_eq_true_eq] at _h; omega)

/-- Polymorphic entry swap on a list (no-op if either index is out of bounds). -/
def listSwap {α : Type} (xs : List α) (i j : Nat) : List α :=
  match xs[i]?, xs[j]? with
  | some vi, some vj => (xs.set i vj).set j vi
  | _, _ => xs

/-- IPv6 zero-compression swap iteration (`url.bs` lines 1465-1476). -/
def ipv6CompressSwapGo (compress : Nat) (a : List Nat) (pIdx swaps : Nat) : List Nat :=
  if pIdx != 0 && swaps > 0 then
    let j := compress + swaps - 1
    let a' := listSwap a pIdx j
    ipv6CompressSwapGo compress a' (pIdx - 1) (swaps - 1)
  else a
termination_by swaps
decreasing_by
  simp_wf
  simp_all
  omega

/-- IPv6 zero-compression swap loop. -/
def ipv6CompressSwap (addr : List Nat) (compress pieceIdx : Nat) : List Nat :=
  ipv6CompressSwapGo compress addr 7 (pieceIdx - compress)

/-- Main IPv6 parsing loop (`url.bs` lines 1350-1462). -/
def ipv6Loop (cs : List Char) (addr : List Nat) (pieceIdx : Nat)
    (compress : Option Nat) (errs : List ValidationError) :
    ParseResult (List Nat × Nat × Option Nat) :=
  match cs with
  | [] => .ok ((addr, pieceIdx, compress), errs)
  | c :: rest0 =>
    if pieceIdx == 8 then .error (errs ++ [.ipv6TooManyPieces])
    else if c == ':' then
      if compress.isSome then .error (errs ++ [.ipv6MultipleCompression])
      else ipv6Loop rest0 addr (pieceIdx + 1) (some (pieceIdx + 1)) errs
    else
      let val := (takeUpTo4Hex (c :: rest0) 0 0).1
      let len := (takeUpTo4Hex (c :: rest0) 0 0).2.1
      match hrest : (takeUpTo4Hex (c :: rest0) 0 0).2.2 with
      | '.' :: _ =>
        if len == 0 then .error (errs ++ [.ipv4InIPv6InvalidCodePoint])
        else if pieceIdx > 6 then .error (errs ++ [.ipv4InIPv6TooManyPieces])
        else
          match parseIPv4InIPv6Loop 0 (c :: rest0) [] with
          | .error e => .error (errs ++ [e])
          | .ok (hi16, lo16) =>
            let addr1 := (addr.set pieceIdx hi16).set (pieceIdx + 1) lo16
            .ok ((addr1, pieceIdx + 2, compress), errs)
      | ':' :: afterColon =>
        if afterColon.isEmpty then .error (errs ++ [.ipv6InvalidCodePoint])
        else
          let errs' :=
            if len > 1 && val < 16 ^ (len - 1) then errs ++ [.ipv6PieceLeadingZero]
            else errs
          let addr' := addr.set pieceIdx val
          ipv6Loop afterColon addr' (pieceIdx + 1) compress errs'
      | [] =>
        let errs' :=
          if len > 1 && val < 16 ^ (len - 1) then errs ++ [.ipv6PieceLeadingZero]
          else errs
        let addr' := addr.set pieceIdx val
        .ok ((addr', pieceIdx + 1, compress), errs')
      | _ :: _ =>
        .error (errs ++ [.ipv6InvalidCodePoint])
termination_by cs.length
decreasing_by
  simp_wf
  have hlt := (takeUpTo4Hex_props (c :: rest0) 0 0 (by decide)).2.2.2
  rw [hrest] at hlt
  simp only [List.length_cons] at hlt ⊢
  omega

/-- Initial prefix check for `IPv6 parser` (`url.bs` lines 1336-1347). -/
def ipv6Init : List Char → Except (List ValidationError) (List Char × Nat × Option Nat)
  | [] => .ok ([], 0, none)
  | c :: rest =>
    if c == ':' then
      match rest with
      | c2 :: rest' =>
        if c2 == ':' then .ok (rest', 1, some 1)
        else .error [.ipv6InvalidCompression]
      | [] => .error [.ipv6InvalidCompression]
    else .ok (c :: rest, 0, none)

/-- `IPv6 parser` (`url.bs` lines 1319-1483). -/
def ipv6Parser (inp : String) : ParseResult (List Nat) :=
  let addr0 := List.replicate 8 0
  match ipv6Init inp.toList with
  | .error e => .error e
  | .ok (cs, pieceIdx0, compress0) =>
    match ipv6Loop cs addr0 pieceIdx0 compress0 [] with
    | .error e => .error e
    | .ok ((addr, pieceIdx, compress), errs) =>
      match compress with
      | some comp => .ok (ipv6CompressSwap addr comp pieceIdx, errs)
      | none =>
        if pieceIdx != 8 then .error (errs ++ [.ipv6TooFewPieces])
        else .ok (addr, errs)
-- #endregion ipv6-parser

/-! ## Opaque-host parser & Host parser (`url.bs` lines 1103-1152, 1487-1505) -/

-- #region opaque-host-parser
/-- Check if a list of chars contains a `'%'` not followed by two ASCII hex digits. -/
def hasLonePercent : List Char → Bool
  | [] => false
  | c :: rest =>
    if c == '%' then
      match rest with
      | h1 :: h2 :: _ => !(isAsciiHexDigit h1 && isAsciiHexDigit h2) || hasLonePercent rest
      | _ => true
    else hasLonePercent rest

/-- `opaque-host parser` (`url.bs` lines 1487-1505). -/
def opaqueHostParser (inp : String) : ParseResult Host :=
  if inp.toList.any isForbiddenHostCodePoint then
    .error [.hostInvalidCodePoint]
  else
    let errs1 :=
      if inp.toList.any (fun c => !isURLCodePoint c && c != '%') then [.invalidURLUnit] else []
    let errs2 :=
      if hasLonePercent inp.toList then errs1 ++ [.invalidURLUnit] else errs1
    let encoded := utf8PercentEncode inp inC0ControlEncodeSet
    if encoded == "" then .ok (.empty, errs2)
    else .ok (.opaque encoded, errs2)
-- #endregion opaque-host-parser

-- #region host-parser
/-- Non-bracketed branch of `host parser` (`url.bs` lines 1120-1151). -/
def hostParserNonBracket (u : UTS46) (checkInputForIPv4 : Bool)
    (inp : String) (isOpaque : Bool := false) : ParseResult Host :=
  if isOpaque then
    opaqueHostParser inp
  else
    let errs0 := if hasPercentEncodedByte inp then [.domainPercentEncoded] else []
    let domain := utf8DecodeWithoutBOM (percentDecodeString inp)
    match domainParser u domain false with
    | .error domErrs => .error (errs0 ++ domErrs)
    | .ok (asciiDomain, domErrs) =>
      let errs1 := errs0 ++ domErrs
      if endsInNumber asciiDomain then
        let checkedStr := if checkInputForIPv4 then inp else domain
        let errs2 := if !isAsciiString checkedStr then errs1 ++ [.ipv4NonAsciiInput] else errs1
        match ipv4Parser asciiDomain with
        | .error v4Errs => .error (errs2 ++ v4Errs)
        | .ok (addr, v4Errs) => .ok (.ipv4 addr, errs2 ++ v4Errs)
      else
        .ok (.domain asciiDomain, errs1)

/-- `host parser` (`url.bs` lines 1103-1152). -/
def hostParserCore (u : UTS46) (checkInputForIPv4 : Bool)
    (inp : String) (isOpaque : Bool := false) : ParseResult Host :=
  match inp.toList with
  | [] => hostParserNonBracket u checkInputForIPv4 inp isOpaque
  | c :: rest =>
    if c == '[' then
      if rest.getLast? != some ']' then
        .error [.ipv6Unclosed]
      else
        let inner := String.ofList rest.dropLast
        match ipv6Parser inner with
        | .error errs => .error errs
        | .ok (pieces, errs) => .ok (.ipv6 pieces, errs)
    else
      hostParserNonBracket u checkInputForIPv4 inp isOpaque

/-- Host parser checking `input` for non-ASCII on IPv4 (`url.bs` line 1144). -/
def hostParser_patched (u : UTS46) (inp : String) (isOpaque : Bool := false) : ParseResult Host :=
  hostParserCore u true inp isOpaque
-- #endregion host-parser

/-- Legacy/unmodified `domain`-checking variant for specification gap counterexamples. -/
def hostParser_unmodified (u : UTS46) (inp : String) (isOpaque : Bool := false) : ParseResult Host :=
  hostParserCore u false inp isOpaque

/-- Minimal validity predicate for parsed `Host` values (`url.bs` lines 763-813). -/
def Host.IsValidProps : Host → Prop
  | .domain d => d ≠ "" ∧ isAsciiString d = true ∧
      (∀ c ∈ d.toList, isForbiddenDomainCodePoint c = false) ∧ endsInNumber d = false
  | .ipv4 addr => addr < 2 ^ 32
  | .ipv6 pieces => pieces.length = 8 ∧ ∀ x ∈ pieces, x < 65536
  | .opaque s => s ≠ "" ∧ isAsciiString s = true ∧
      ∀ c ∈ s.toList, isForbiddenHostCodePoint c = false
  | .empty => True

end URL
