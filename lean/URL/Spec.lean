module

public import URL.Prelude
public import URL.Generated

/-!
# Post-Generated WHATWG URL Specification Predicates, Invariants, Oracles & Serializers

Human-checked post-`URL.Generated` specification definitions cleanly separated from
`URL/Proofs/*` and `URL/Solution.lean` (ADR 0010):
1. Parser outcome adapters (`ParseOutcome`, `URLStepState`, `URLStepResult`,
   `URLStepResult.toParseOutcome`).
2. Host delimiter, IPv4 string, and URL scheme predicates (`isURLHostDelimiter`,
   `splitOnChar`, `isValidIPv4PartList`, `isValidIPv4String`, `isSchemeContChar`,
   `isURLSchemeString`).
3. WHATWG `Encoding` query-encoder adapters (`Encoding.Encoding.toQueryEncoder`,
   `utf8QueryEncoder`, `CheckedQueryEncoder`, `Encoding.Encoding.toCheckedQueryEncoder`,
   `utf8CheckedQueryEncoder`, `encodeQueryForScheme`).
4. Representation invariants (`BaseURLInvariant`, `HostFnValid`), complementing the
   compiled `Host.Invariant` and `URLRecord.Invariant` in `URL.Generated`.
5. Computational host and URL serializers (`ipv4Serializer`, `ipv6CompressedPieceIndex`,
   `ipv6Serializer`, `hostSerializer`, `urlPathSerializer`, `serializeAuthority`,
   `urlSerializer`) returning proof-carrying `Infra.ASCIIString`.
6. Writing-grammar derivation types and renderers (`ValidIPv4Derivation`,
   `ValidIPv6Derivation`, `ValidHostDerivation`, `ValidOpaqueHostDerivation`,
   `ValidURLDerivation`) for `#host-writing` and `#url-writing` uniqueness theorems.

Zero dependency on `URL/Proofs/*` or `URL/Solution.lean`.
-/

namespace URL

@[expose] public section

/-! ## Parser Outcome & State-Machine Result Adapters -/

/-- Outcome of a URL sub-parser returning an optional `Value` and accumulated validation errors. -/
abbrev ParseOutcome (Value : Type) := Bikeshed2Lean.ParseOutcome ValidationError Value

/-- In-flight state of the `basic URL parser` state machine. -/
abbrev URLStepState := Bikeshed2Lean.StateMachineState URLParserState ValidationError URLParserEnv

/-- Final result of running the `basic URL parser` state machine. -/
abbrev URLStepResult := Bikeshed2Lean.StateMachineResult ValidationError URLParserEnv

/-- Adapter converting `Bikeshed2Lean.StateMachineResult` to `ParseOutcome URLRecord`. -/
def URLStepResult.toParseOutcome (result : URLStepResult) : ParseOutcome URLRecord :=
  ⟨if result.succeeded then some result.env.url else none, result.errors⟩

/-! ## Host Delimiter, IPv4 & Scheme String Predicates -/

/-- Host-delimiting characters rejected by strict UTS #46 `ToASCII` (`VerifyDnsLength`,
    `UseSTD3ASCIIRules`, `CheckHyphens`, etc.) that terminate or corrupt a URL host token. -/
def isURLHostDelimiter (char : Char) : Bool :=
  char == '/' || char == '\\' || char == '?' || char == '#' || char == ':' || char == '@' ||
  char == '[' || char == ']' || char == '%' || char == ' ' || char == '\t' || char == '\n' ||
  char == '\r' || Infra.isC0Control char || char == '\x7F'

/-- Structural list splitter matching `Infra.strictlySplit`. -/
def splitOnChar (separator : Char) : List Char → List (List Char)
  | [] => [[]]
  | char :: rest =>
      if char == separator then
        [] :: splitOnChar separator rest
      else
        match splitOnChar separator rest with
        | [] => [[char]]
        | headPart :: tailParts => (char :: headPart) :: tailParts

/-- Decidable check for one shortest decimal IPv4 octet (`0`..`255`, no leading zeros). -/
def isValidIPv4PartList (chars : List Char) : Bool :=
  !chars.isEmpty && chars.all Infra.isASCIIDigit && (chars.length == 1 || chars.head? != some '0') &&
    Bikeshed2Lean.parseRadixNat 10 chars ≤ 255

/-- Decidable check for a canonical dotted-quad IPv4 address string (`url.bs` `#syntax-host-ipv4`). -/
def isValidIPv4String (input : String) : Bool :=
  let parts := splitOnChar '.' input.toList
  parts.length == 4 && parts.all isValidIPv4PartList

/-- Continuation code point for a `URL-scheme string` (`ASCII alphanumeric`, `+`, `-`, `.`). -/
def isSchemeContChar (char : Char) : Bool :=
  Infra.isASCIIAlphanumeric char || char == '+' || char == '-' || char == '.'

/-- Decidable check for a `URL-scheme string` (`url.bs` `#syntax-url-scheme`). -/
def isURLSchemeString (input : String) : Bool :=
  match input.toList with
  | [] => false
  | firstChar :: rest => Infra.isASCIIAlpha firstChar && rest.all isSchemeContChar

/-! ## Query Encoding Adapters -/

/-- `QueryEncoder` adapter for any WHATWG `Encoding`, backed by compiled `percentEncodeAfterEncoding`. -/
def _root_.Encoding.Encoding.toQueryEncoder (encoding : Encoding.Encoding) : QueryEncoder :=
  { encodeQuery := fun isSpecial query =>
      if isSpecial then
        percentEncodeAfterEncoding encoding query .specialQuery (Or.inr (Or.inl rfl))
      else
        percentEncodeAfterEncoding Encoding.utf8 query .query (Or.inl rfl) }

/-- UTF-8 `QueryEncoder` adapter backed by compiled `percentEncodeAfterEncoding`. -/
def utf8QueryEncoder : QueryEncoder :=
  Encoding.utf8.toQueryEncoder

/-- `QueryEncoder` paired with an explicit `encodeQuery_ascii` proof field.
    `QueryEncoder` lives in `URL.Prelude` as the minimal computational callback interface,
    whereas `CheckedQueryEncoder` exists separately here so invariant-preservation proofs
    in `URL.Proofs.Invariants` can consume a proof-carrying query encoder directly
    (with `encodeQuery_ascii` populated automatically from `Infra.ASCIIString.valid`). -/
structure CheckedQueryEncoder extends QueryEncoder where
  encodeQuery_ascii : ∀ isSpecial query, Infra.isASCIIString (encodeQuery isSpecial query).val = true :=
    fun isSpecial query => (encodeQuery isSpecial query).valid

/-- Every WHATWG `Encoding`'s `QueryEncoder` adapter produces ASCII strings. -/
theorem encoding_toQueryEncoder_isASCII (encoding : Encoding.Encoding) (isSpecial : Bool) (query : String) :
    Infra.isASCIIString (encoding.toQueryEncoder.encodeQuery isSpecial query).val = true :=
  (encoding.toQueryEncoder.encodeQuery isSpecial query).valid

/-- Concrete checked query encoder for any WHATWG `Encoding`, backed by compiled
    `percentEncodeAfterEncoding`. -/
def _root_.Encoding.Encoding.toCheckedQueryEncoder (encoding : Encoding.Encoding) : CheckedQueryEncoder where
  toQueryEncoder := encoding.toQueryEncoder

/-- Verification that `utf8QueryEncoder` produces ASCII strings. -/
theorem utf8QueryEncoder_isASCII (isSpecial : Bool) (query : String) :
    Infra.isASCIIString (utf8QueryEncoder.encodeQuery isSpecial query).val = true :=
  (utf8QueryEncoder.encodeQuery isSpecial query).valid

/-- Concrete checked UTF-8 query encoder backed by `utf8QueryEncoder`. -/
def utf8CheckedQueryEncoder : CheckedQueryEncoder :=
  Encoding.utf8.toCheckedQueryEncoder

/-- Query encoding inside `query state`: non-special URLs and `ws`/`wss` URLs always
    use `utf8QueryEncoder` even if `encoder` is a legacy encoding. -/
def encodeQueryForScheme (encoder : CheckedQueryEncoder) (scheme : Infra.ASCIIString) (query : String) :
    Infra.ASCIIString :=
  if isSpecialScheme scheme && scheme.val != "ws" && scheme.val != "wss" then
    encoder.encodeQuery true query
  else
    utf8QueryEncoder.encodeQuery (isSpecialScheme scheme) query

/-- `encodeQueryForScheme` always returns an ASCII string. -/
theorem encodeQueryForScheme_isASCII (encoder : CheckedQueryEncoder) (scheme : Infra.ASCIIString)
    (query : String) :
    Infra.isASCIIString (encodeQueryForScheme encoder scheme query).val = true :=
  (encodeQueryForScheme encoder scheme query).valid

/-! ## Extended Base-URL Invariant & Host-Parser Contract -/

/-- Extended base-URL invariant (`BaseURLInvariant`).
    Strengthens compiled `URLRecord.Invariant` with the additional requirement that a `"file"`
    URL's path is a non-empty list of segments — the invariant `file slash state` relies on
    when inspecting `base.path[0]` (and that `basic URL parser` itself always establishes on
    every parsed output). -/
def BaseURLInvariant (url : URLRecord) : Prop :=
  URLRecord.Invariant url ∧
    (url.scheme.val = "file" → ∃ segments, url.path = .list segments ∧ segments ≠ [])

/-- Postcondition contract for any `host parser` implementation (`url.bs` `#concept-host-parser`):
    every returned `host` satisfies `Host.Invariant`, non-opaque parsing never returns an opaque
    or empty host, opaque parsing never returns a domain or IPv4 address, and non-empty input
    never returns an empty host. -/
def HostFnValid (hostFn : String → Bool → ParseOutcome Host) : Prop :=
  ∀ input isOpaque host errors,
    hostFn input isOpaque = ⟨some host, errors⟩ →
      Host.Invariant host ∧
      (isOpaque = false → (∀ opaqueHost, host ≠ .opaque opaqueHost) ∧ host ≠ .empty) ∧
      (isOpaque = true → (∀ domain, host ≠ .domain domain) ∧ (∀ ipv4Address, host ≠ .ipv4 ipv4Address)) ∧
      (input ≠ "" → host ≠ .empty)

/-! ## Host & URL Serializer Definitions (`#host-serializing`, `#url-serializing`) -/

private theorem char_ofNat_toNat_lt_ser {code : Nat} (belowSurrogate : code < 0xD800) :
    (Char.ofNat code).toNat = code := by
  have isValid : Nat.isValidChar code := Or.inl belowSurrogate
  simp [Char.ofNat, isValid, Char.toNat, Char.ofNatAux]

/-- Lowercase hex digit for `nibble < 16`. -/
def lowerHexDigitChar (nibble : Nat) : Char :=
  if nibble < 10 then Char.ofNat (0x30 + nibble) else Char.ofNat (0x61 + (nibble - 10))

private theorem lowerHexDigitChar_isASCII (nibble : Nat) (inRange : nibble < 16) :
    Infra.isASCIICodePoint (lowerHexDigitChar nibble) = true := by
  unfold lowerHexDigitChar
  split <;> simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
    Bool.and_eq_true, decide_eq_true_eq]
  · rw [char_ofNat_toNat_lt_ser (by omega)]; omega
  · rw [char_ofNat_toNat_lt_ser (by omega)]; omega

/-- Format a natural number in shortest lowercase hexadecimal as a `List Char`. -/
def natToLowerHexAux (num : Nat) : List Char :=
  if num < 16 then
    [lowerHexDigitChar num]
  else
    natToLowerHexAux (num / 16) ++ [lowerHexDigitChar (num % 16)]

private theorem natToLowerHexAux_isASCII (num : Nat) :
    ∀ char ∈ natToLowerHexAux num, Infra.isASCIICodePoint char = true := by
  induction num using Nat.strongRecOn with
  | ind value ih =>
      unfold natToLowerHexAux
      split
      · intro char charMem
        simp only [List.mem_singleton] at charMem
        subst charMem
        exact lowerHexDigitChar_isASCII value (by omega)
      · intro char charMem
        rcases List.mem_append.mp charMem with inPrefix | inLast
        · exact ih (value / 16) (by omega) char inPrefix
        · simp only [List.mem_singleton] at inLast
          subst inLast
          exact lowerHexDigitChar_isASCII (value % 16) (Nat.mod_lt _ (by omega))

/-- Shortest lowercase hexadecimal representation of a natural number (`url.bs` `#concept-ipv6-serializer`). -/
def natToLowerHex (num : Nat) : Infra.ASCIIString :=
  Infra.ASCIIString.ofList (natToLowerHexAux num) (by
    rw [List.all_eq_true]
    exact natToLowerHexAux_isASCII num)

/-- Format a natural number in shortest decimal as a `List Char`. -/
def natToDecAux (num : Nat) : List Char :=
  if num < 10 then
    [Char.ofNat (0x30 + num)]
  else
    natToDecAux (num / 10) ++ [Char.ofNat (0x30 + num % 10)]

private theorem natToDecAux_isASCII (num : Nat) :
    ∀ char ∈ natToDecAux num, Infra.isASCIICodePoint char = true := by
  induction num using Nat.strongRecOn with
  | ind value ih =>
      unfold natToDecAux
      split
      · intro char charMem
        simp only [List.mem_singleton] at charMem
        subst charMem
        simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
          Bool.and_eq_true, decide_eq_true_eq]
        rw [char_ofNat_toNat_lt_ser (by omega)]; omega
      · intro char charMem
        rcases List.mem_append.mp charMem with inPrefix | inLast
        · exact ih (value / 10) (by omega) char inPrefix
        · simp only [List.mem_singleton] at inLast
          subst inLast
          have remLt : value % 10 < 10 := Nat.mod_lt _ (by omega)
          simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
            Bool.and_eq_true, decide_eq_true_eq]
          rw [char_ofNat_toNat_lt_ser (by omega)]; omega

/-- Decimal serialization of a natural number (`serialize an integer`). -/
def natToDec (num : Nat) : Infra.ASCIIString :=
  Infra.ASCIIString.ofList (natToDecAux num) (by
    rw [List.all_eq_true]
    exact natToDecAux_isASCII num)

/-- `IPv4 serializer` (`url.bs` `#concept-ipv4-serializer`). -/
def ipv4Serializer (address : UInt32) : Infra.ASCIIString :=
  let addrNat := address.toNat
  let octet3 := addrNat % 256
  let octet2 := (addrNat / 256) % 256
  let octet1 := (addrNat / 65536) % 256
  let octet0 := (addrNat / 16777216) % 256
  let dot : Infra.ASCIIString := ⟨".", by decide⟩
  natToDec octet0 ++ dot ++ natToDec octet1 ++ dot ++ natToDec octet2 ++ dot ++ natToDec octet3

/-- Scan the 8 IPv6 16-bit pieces to locate the start index of the longest run of `≥ 2` zero pieces. -/
def ipv6CompressedLoop (pieces : List UInt16) (index : Nat)
    (longestIndex : Option Nat) (longestSize : Nat)
    (foundIndex : Option Nat) (foundSize : Nat) : Option Nat :=
  if index ≥ 8 then
    if foundSize > longestSize then foundIndex else longestIndex
  else
    let piece := pieces[index]?.getD 0
    if piece != 0 then
      let (nextLongestIndex, nextLongestSize) :=
        if foundSize > longestSize then (foundIndex, foundSize) else (longestIndex, longestSize)
      ipv6CompressedLoop pieces (index + 1) nextLongestIndex nextLongestSize none 0
    else
      let nextFoundIndex := if foundIndex.isNone then some index else foundIndex
      ipv6CompressedLoop pieces (index + 1) longestIndex longestSize nextFoundIndex (foundSize + 1)
termination_by 8 - index

/-- `find the IPv6 address compressed piece index`. -/
def ipv6CompressedPieceIndex (pieces : List UInt16) : Option Nat :=
  ipv6CompressedLoop pieces 0 none 1 none 0

/-- Render the 8 IPv6 pieces sequentially, collapsing the compressed zero run at `compress`. -/
def ipv6SerializerLoop (pieces : List UInt16) (compress : Option Nat) (index : Nat)
    (ignoreZero : Bool) (output : Infra.ASCIIString) : Infra.ASCIIString :=
  if index ≥ 8 then
    output
  else if ignoreZero && ((pieces[index]?.getD 0) == 0) then
    ipv6SerializerLoop pieces compress (index + 1) ignoreZero output
  else if compress == some index then
    ipv6SerializerLoop pieces compress (index + 1) true
      (output ++ (if index == 0 then ⟨"::", by decide⟩ else ⟨":", by decide⟩))
  else
    ipv6SerializerLoop pieces compress (index + 1) false
      ((output ++ natToLowerHex (pieces[index]?.getD 0).toNat) ++
        (if index != 7 then ⟨":", by decide⟩ else Infra.ASCIIString.empty))
termination_by 8 - index

/-- `IPv6 serializer` (`url.bs` `#concept-ipv6-serializer`, RFC 5952). -/
def ipv6Serializer (pieces : List UInt16) : Infra.ASCIIString :=
  ipv6SerializerLoop pieces (ipv6CompressedPieceIndex pieces) 0 false Infra.ASCIIString.empty

/-- `host serializer` (`url.bs` `#concept-host-serializer`). -/
def hostSerializer : Host → Infra.ASCIIString
  | .ipv4 address => ipv4Serializer address
  | .ipv6 pieces => ⟨"[", by decide⟩ ++ ipv6Serializer pieces ++ ⟨"]", by decide⟩
  | .domain domain => domain.val
  | .opaque opaqueHost => opaqueHost.val
  | .empty => Infra.ASCIIString.empty

/-- `URL path serializer` (`url.bs` `#url-path-serializer`). -/
def urlPathSerializer (url : URLRecord) : Infra.ASCIIString :=
  match url.path with
  | .opaque opaquePath => opaquePath
  | .list segments =>
      segments.foldl (fun result segment => result ++ ⟨"/", by decide⟩ ++ segment) Infra.ASCIIString.empty

/-- Authority and `/.` prefix serialization helper (`url.bs` `#concept-url-serializer`). -/
def serializeAuthority (schemePrefix : Infra.ASCIIString) (url : URLRecord) : Infra.ASCIIString :=
  match url.host with
  | some host =>
      let withAuth :=
        if url.includesCredentials then
          let passwordPart :=
            if url.password.val != "" then ⟨":", by decide⟩ ++ url.password else Infra.ASCIIString.empty
          schemePrefix ++ ⟨"//", by decide⟩ ++ url.username ++ passwordPart ++ ⟨"@", by decide⟩
        else
          schemePrefix ++ ⟨"//", by decide⟩
      let withHost := withAuth ++ hostSerializer host
      match url.port with
      | some port => withHost ++ ⟨":", by decide⟩ ++ natToDec port.toNat
      | none => withHost
  | none =>
      match url.path with
      | .list (firstSegment :: _ :: _) =>
          if firstSegment.val == "" then schemePrefix ++ ⟨"/.", by decide⟩ else schemePrefix
      | _ => schemePrefix

/-- `URL serializer` (`url.bs` `#concept-url-serializer`). -/
def urlSerializer (url : URLRecord) (excludeScheme : Bool := false)
    (excludeFragment : Bool := false) : Infra.ASCIIString :=
  let schemePrefix := if !excludeScheme then url.scheme ++ ⟨":", by decide⟩ else Infra.ASCIIString.empty
  let withAuthorityAndPath := serializeAuthority schemePrefix url ++ urlPathSerializer url
  let withQuery :=
    match url.query with
    | some query => withAuthorityAndPath ++ ⟨"?", by decide⟩ ++ query
    | none => withAuthorityAndPath
  if !excludeFragment then
    match url.fragment with
    | some fragment => withQuery ++ ⟨"#", by decide⟩ ++ fragment
    | none => withQuery
  else
    withQuery

/-! ## Writing-Grammar Derivation Types (`#host-writing`, `#url-writing`) -/

/-- A single URL unit: either a URL code point or a percent-encoded byte `%HH`. -/
inductive URLUnit where
  | cp (char : Char)
  | pct (hexHigh hexLow : Char)
  deriving DecidableEq, Repr

/-- Render a single `URLUnit` back to its source code points. -/
def URLUnit.renderList : URLUnit → List Char
  | .cp char => [char]
  | .pct hexHigh hexLow => ['%', hexHigh, hexLow]

/-- Render a sequence of `URLUnit`s as a `List Char`. -/
def renderURLUnitsList (units : List URLUnit) : List Char :=
  units.flatMap URLUnit.renderList

/-- Render a sequence of `URLUnit`s as a `String`. -/
def renderURLUnits (units : List URLUnit) : String :=
  String.ofList (renderURLUnitsList units)

/-- Check that a `URLUnit` is a valid URL code point or `%HH` byte and avoids `excluded` characters. -/
def URLUnit.valid (excluded : Char → Bool) : URLUnit → Bool
  | .cp char => isURLCodePoint char && !excluded char
  | .pct hexHigh hexLow =>
      Infra.isASCIIHexDigit hexHigh && Infra.isASCIIHexDigit hexLow &&
        !excluded '%' && !excluded hexHigh && !excluded hexLow

/-- Derivation witness for one shortest decimal IPv4 octet (`0`..`255`). -/
structure ValidIPv4Part where
  chars : List Char
  valid : isValidIPv4PartList chars = true
  deriving DecidableEq, Repr

/-- Derivation witness for a canonical dotted-quad IPv4 address string (`#syntax-host-ipv4`). -/
structure ValidIPv4Derivation where
  p1 : ValidIPv4Part
  p2 : ValidIPv4Part
  p3 : ValidIPv4Part
  p4 : ValidIPv4Part
  deriving DecidableEq, Repr

/-- Render a `ValidIPv4Derivation` as a `List Char`. -/
def ValidIPv4Derivation.renderList (derivation : ValidIPv4Derivation) : List Char :=
  List.intercalate ['.'] [derivation.p1.chars, derivation.p2.chars, derivation.p3.chars, derivation.p4.chars]

/-- Render a `ValidIPv4Derivation` as a `String`. -/
def ValidIPv4Derivation.render (derivation : ValidIPv4Derivation) : String :=
  String.ofList derivation.renderList

/-- Decidable check for one shortest lowercase/uppercase hexadecimal IPv6 piece (`1`–`4` hex digits, no leading zero). -/
def isValidIPv6PieceList (chars : List Char) : Bool :=
  !chars.isEmpty && chars.length ≤ 4 && chars.all Infra.isASCIIHexDigit &&
    (chars.length == 1 || chars.head? != some '0')

/-- Derivation witness for one hexadecimal IPv6 piece (`0`..`ffff`). -/
structure ValidIPv6Piece where
  chars : List Char
  valid : isValidIPv6PieceList chars = true
  deriving DecidableEq, Repr

/-- Derivation witness for a non-empty `:`-separated sequence of IPv6 pieces. -/
structure ValidIPv6PiecesDerivation where
  pieces : List ValidIPv6Piece
  nonEmpty : pieces ≠ []
  deriving DecidableEq, Repr

/-- Number of 16-bit IPv6 pieces represented by a `ValidIPv6PiecesDerivation`. -/
def ValidIPv6PiecesDerivation.effectivePieceCount (derivation : ValidIPv6PiecesDerivation) : Nat :=
  derivation.pieces.length

/-- Render a `ValidIPv6PiecesDerivation` as `:`-separated characters. -/
def ValidIPv6PiecesDerivation.renderList (derivation : ValidIPv6PiecesDerivation) : List Char :=
  List.intercalate [':'] (derivation.pieces.map (·.chars))

/-- Derivation witness for an IPv6 piece sequence ending in a dotted-quad IPv4 address (which occupies 2 pieces). -/
inductive ValidIPv6PiecesAndIPv4Derivation where
  | piecesAndIPv4 (prefixPieces : ValidIPv6PiecesDerivation) (ipv4 : ValidIPv4Derivation)
  | ipv4Only (ipv4 : ValidIPv4Derivation)
  deriving DecidableEq, Repr

/-- Number of 16-bit IPv6 pieces represented (an embedded IPv4 address counts as 2 pieces). -/
def ValidIPv6PiecesAndIPv4Derivation.effectivePieceCount : ValidIPv6PiecesAndIPv4Derivation → Nat
  | .piecesAndIPv4 prefixPieces _ => prefixPieces.effectivePieceCount + 2
  | .ipv4Only _ => 2

/-- Render a `ValidIPv6PiecesAndIPv4Derivation` as a `List Char`. -/
def ValidIPv6PiecesAndIPv4Derivation.renderList : ValidIPv6PiecesAndIPv4Derivation → List Char
  | .piecesAndIPv4 prefixPieces ipv4 => prefixPieces.renderList ++ ':' :: ipv4.renderList
  | .ipv4Only ipv4 => ipv4.renderList

/-- Optional suffix appearing after `::` in a compressed IPv6 address derivation. -/
inductive IPv6CompressedTail where
  | none
  | pieces (pieces : ValidIPv6PiecesDerivation)
  | piecesAndIPv4 (piecesAndIPv4 : ValidIPv6PiecesAndIPv4Derivation)
  deriving DecidableEq, Repr

/-- Number of 16-bit IPv6 pieces represented by an `IPv6CompressedTail`. -/
def IPv6CompressedTail.effectivePieceCount : IPv6CompressedTail → Nat
  | .none => 0
  | .pieces piecesDeriv => piecesDeriv.effectivePieceCount
  | .piecesAndIPv4 piecesAndIPv4Deriv => piecesAndIPv4Deriv.effectivePieceCount

/-- Render an `IPv6CompressedTail` as a `List Char`. -/
def IPv6CompressedTail.renderList : IPv6CompressedTail → List Char
  | .none => []
  | .pieces piecesDeriv => piecesDeriv.renderList
  | .piecesAndIPv4 piecesAndIPv4Deriv => piecesAndIPv4Deriv.renderList

/-- Derivation witness for a valid IPv6 address string (`#syntax-host-ipv6`, without enclosing `[...]`). -/
inductive ValidIPv6Derivation where
  | fullPieces (pieces : ValidIPv6PiecesDerivation) (hasEightPieces : pieces.effectivePieceCount = 8)
  | fullPiecesAndIPv4 (piecesAndIPv4 : ValidIPv6PiecesAndIPv4Derivation)
      (hasEightPieces : piecesAndIPv4.effectivePieceCount = 8)
  | compressed (prefixPieces : Option ValidIPv6PiecesDerivation) (suffix : IPv6CompressedTail)
      (atMostSevenPieces :
        (prefixPieces.map (·.effectivePieceCount) |>.getD 0) + suffix.effectivePieceCount ≤ 7)
  deriving DecidableEq, Repr

/-- Render a `ValidIPv6Derivation` as a `List Char`. -/
def ValidIPv6Derivation.renderList : ValidIPv6Derivation → List Char
  | .fullPieces pieces _ => pieces.renderList
  | .fullPiecesAndIPv4 piecesAndIPv4 _ => piecesAndIPv4.renderList
  | .compressed prefixPieces suffix _ =>
      (prefixPieces.map (·.renderList) |>.getD []) ++ [':', ':'] ++ suffix.renderList

/-- Render a `ValidIPv6Derivation` as a `String`. -/
def ValidIPv6Derivation.render (derivation : ValidIPv6Derivation) : String :=
  String.ofList derivation.renderList

/-- Bridge from `Domain.nonEmpty` (`≠ ""`) to `Bikeshed2Lean.isIdentical ... "" = false` for `endsInNumber`. -/
theorem Domain.nonEmpty_isIdentical (domain : Domain) :
    Bikeshed2Lean.isIdentical domain.val.val "" = false := by
  simpa [Bikeshed2Lean.isIdentical] using domain.nonEmpty

/-- Derivation witness for a valid domain string (`#valid-domain-string`): strict UTS #46 succeeds
    and the resulting ASCII domain does not end in a number. -/
structure ValidDomainDerivation where
  raw : String
  ascii : Domain
  strictValid : domainParserToASCII raw true = some ascii
  noEndsInNumber : endsInNumber ascii.val ascii.nonEmpty_isIdentical = false
  deriving DecidableEq, Repr

/-- Derivation witness for a `#valid-host-string` (domain, IPv4, or bracketed IPv6). -/
inductive ValidHostDerivation where
  | domain (domain : ValidDomainDerivation)
  | ipv4 (ipv4 : ValidIPv4Derivation)
  | ipv6 (ipv6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr

/-- Render a `ValidHostDerivation` back to its source string. -/
def renderHost : ValidHostDerivation → String
  | .domain domain => domain.raw
  | .ipv4 ipv4 => ipv4.render
  | .ipv6 ipv6 => "[" ++ ipv6.render ++ "]"

/-- Derivation witness for a `#valid-opaque-host-string` (URL units avoiding forbidden host code points, or bracketed IPv6). -/
inductive ValidOpaqueHostDerivation where
  | units (units : List URLUnit) (nonEmpty : units ≠ [])
      (allValid : ∀ unit ∈ units, unit.valid isForbiddenHostCP = true)
  | ipv6 (ipv6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr

/-- Render a `ValidOpaqueHostDerivation` back to its source string. -/
def renderOpaqueHost : ValidOpaqueHostDerivation → String
  | .units units _ _ => renderURLUnits units
  | .ipv6 ipv6 => "[" ++ ipv6.render ++ "]"

/-- Scan a leading `scheme:` prefix from a character list, returning the lowercased scheme and remainder. -/
def scanSchemePrefixList : List Char → Option (String × List Char)
  | [] => none
  | firstChar :: rest =>
      if Infra.isASCIIAlpha firstChar then
        match Bikeshed2Lean.splitFirst (fun char => !isSchemeContChar char) rest with
        | (tail, some (':', afterColon)) =>
            some (String.ofList ((firstChar :: tail).map Infra.asciiLowerChar), afterColon)
        | _ => none
      else none

/-- Derivation witness for a `URL-scheme string` (`#syntax-url-scheme`). -/
structure ValidURLScheme where
  raw : String
  valid : isURLSchemeString raw = true
  deriving DecidableEq, Repr

/-- ASCII-lowercased form of a `ValidURLScheme`. -/
def ValidURLScheme.lower (scheme : ValidURLScheme) : String :=
  Infra.asciiLowercase scheme.raw

/-- Classification of a URL scheme for `#url-writing` grammar dispatch (`special`, `file`, or `nonSpecial`). -/
inductive URLSchemeKind where
  | special
  | file
  | nonSpecial
  deriving DecidableEq, Repr

/-- String-level wrapper around `isSpecialScheme` returning `false` for non-ASCII inputs. -/
def isSpecialSchemeStr (input : String) : Bool :=
  if isASCII : Infra.isASCIIString input = true then isSpecialScheme ⟨input, isASCII⟩ else false

/-- String-level wrapper around `isSingleDotSegment` returning `false` for non-ASCII inputs. -/
def isSingleDotSegmentStr (input : String) : Bool :=
  if isASCII : Infra.isASCIIString input = true then isSingleDotSegment ⟨input, isASCII⟩ else false

/-- String-level wrapper around `isDoubleDotSegment` returning `false` for non-ASCII inputs. -/
def isDoubleDotSegmentStr (input : String) : Bool :=
  if isASCII : Infra.isASCIIString input = true then isDoubleDotSegment ⟨input, isASCII⟩ else false

/-- Classify a `ValidURLScheme` as `.file`, `.special`, or `.nonSpecial`. -/
def ValidURLScheme.kind (scheme : ValidURLScheme) : URLSchemeKind :=
  let lowered := scheme.lower
  if lowered == "file" then .file else if isSpecialSchemeStr lowered then .special else .nonSpecial

/-- Decidable check for a `URL-port string` (empty or decimal integer `≤ 65535`). -/
def isValidPortString (input : String) : Bool :=
  input == "" || (input.toList.all Infra.isASCIIDigit && Bikeshed2Lean.parseRadixNat 10 input.toList ≤ 65535)

/-- Derivation witness for a `URL-port string` (`#syntax-url-port`). -/
structure ValidURLPort where
  raw : String
  valid : isValidPortString raw = true
  deriving DecidableEq, Repr

/-- Sequence of validated `URLUnit`s excluding characters matched by `excluded`. -/
structure ValidURLUnits (excluded : Char → Bool) where
  units : List URLUnit
  valid : ∀ unit ∈ units, unit.valid excluded = true
  deriving DecidableEq, Repr

/-- Render `ValidURLUnits` as a `List Char`. -/
def ValidURLUnits.renderList {excluded : Char → Bool} (validUnits : ValidURLUnits excluded) : List Char :=
  renderURLUnitsList validUnits.units

/-- Render `ValidURLUnits` as a `String`. -/
def ValidURLUnits.render {excluded : Char → Bool} (validUnits : ValidURLUnits excluded) : String :=
  renderURLUnits validUnits.units

/-- Valid `URL-query string` units (`#syntax-url-query`). -/
abbrev ValidURLQuery := ValidURLUnits (fun _ => false)

/-- Valid `URL-fragment string` units (`#syntax-url-fragment`). -/
abbrev ValidURLFragment := ValidURLUnits (fun _ => false)

/-- Valid `URL-path-segment string` units (excluding `/` and `?`). -/
abbrev ValidURLPathSegment := ValidURLUnits (fun char => char == '/' || char == '?')

/-- Derivation witness for a `URL-opaque-path string` (`#syntax-url-opaque-path`, cannot start with `/`). -/
structure ValidOpaquePath where
  body : ValidURLUnits (fun char => char == '?')
  headNotSlash : body.units.head? ≠ some (.cp '/')
  deriving DecidableEq, Repr

/-- Render a `ValidOpaquePath` back to its source string. -/
def ValidOpaquePath.render (opaquePath : ValidOpaquePath) : String :=
  opaquePath.body.render

/-- Derivation witness for a `path-absolute-URL string` (`/` followed by `/`-separated segments). -/
structure ValidPathAbsolute where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  deriving DecidableEq, Repr

/-- Render a `ValidPathAbsolute` as a `List Char`. -/
def ValidPathAbsolute.renderList (path : ValidPathAbsolute) : List Char :=
  '/' :: List.intercalate ['/'] (path.segs.map (·.renderList))

/-- Render a `ValidPathAbsolute` as a `String`. -/
def ValidPathAbsolute.render (path : ValidPathAbsolute) : String :=
  String.ofList path.renderList

/-- Derivation witness for a `path-absolute-non-authority-URL string` (cannot start with `//`). -/
structure ValidPathAbsoluteNonAuthority where
  path : ValidPathAbsolute
  notDoubleSlash : match path.segs with | firstSegment :: _ :: _ => firstSegment.units ≠ [] | _ => True
  deriving DecidableEq, Repr

/-- Render a `ValidPathAbsoluteNonAuthority` back to its source string. -/
def ValidPathAbsoluteNonAuthority.render (path : ValidPathAbsoluteNonAuthority) : String :=
  path.path.render

/-- Derivation witness for a `path-relative-URL string` (cannot start with `/`). -/
structure ValidPathRelative where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  headNotSlash : match segs with | firstSegment :: _ :: _ => firstSegment.units ≠ [] | _ => True
  deriving DecidableEq, Repr

/-- Render a `ValidPathRelative` as a `List Char`. -/
def ValidPathRelative.renderList (path : ValidPathRelative) : List Char :=
  List.intercalate ['/'] (path.segs.map (·.renderList))

/-- Render a `ValidPathRelative` as a `String`. -/
def ValidPathRelative.render (path : ValidPathRelative) : String :=
  String.ofList path.renderList

/-- Derivation witness for a `path-relative-scheme-less-URL string` (no leading `scheme:` prefix). -/
structure ValidPathRelativeSchemeLess where
  path : ValidPathRelative
  noSchemePrefix : scanSchemePrefixList path.renderList = none
  deriving DecidableEq, Repr

/-- Render a `ValidPathRelativeSchemeLess` back to its source string. -/
def ValidPathRelativeSchemeLess.render (path : ValidPathRelativeSchemeLess) : String :=
  path.path.render

/-- Authority component of a non-special scheme-relative URL (empty or opaque host with optional port). -/
inductive ValidOpaqueHostAndPort where
  | empty
  | hostPort (host : ValidOpaqueHostDerivation) (port? : Option ValidURLPort)
  deriving DecidableEq, Repr

/-- Render a `ValidOpaqueHostAndPort` back to its source string. -/
def ValidOpaqueHostAndPort.render : ValidOpaqueHostAndPort → String
  | .empty => ""
  | .hostPort host port? => renderOpaqueHost host ++ (port?.map (fun port => ":" ++ port.raw) |>.getD "")

/-- Derivation witness for a `scheme-relative-special-URL string` (`//host[:port][/path]`). -/
structure ValidSchemeRelativeSpecial where
  host : ValidHostDerivation
  port? : Option ValidURLPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr

/-- Render a `ValidSchemeRelativeSpecial` back to its source string. -/
def ValidSchemeRelativeSpecial.render (derivation : ValidSchemeRelativeSpecial) : String :=
  "//" ++ renderHost derivation.host ++ (derivation.port?.map (fun port => ":" ++ port.raw) |>.getD "") ++
    (derivation.path?.map (·.render) |>.getD "")

/-- Derivation witness for a non-special `scheme-relative-URL string` (`//[host[:port]][/path]`). -/
structure ValidSchemeRelative where
  auth : ValidOpaqueHostAndPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr

/-- Render a `ValidSchemeRelative` back to its source string. -/
def ValidSchemeRelative.render (derivation : ValidSchemeRelative) : String :=
  "//" ++ derivation.auth.render ++ (derivation.path?.map (·.render) |>.getD "")

/-- Body after `//` in a `scheme-relative-file-URL string`. -/
inductive ValidFileRelativeBody where
  | empty
  | hostAndPath (host : ValidHostDerivation) (path? : Option ValidPathAbsolute)
  | pathOnly (path : ValidPathAbsolute)
  deriving DecidableEq, Repr

/-- Derivation witness for a `scheme-relative-file-URL string` (`//...`). -/
structure ValidSchemeRelativeFile where
  body : ValidFileRelativeBody
  deriving DecidableEq, Repr

/-- Render a `ValidSchemeRelativeFile` back to its source string. -/
def ValidSchemeRelativeFile.render (derivation : ValidSchemeRelativeFile) : String :=
  "//" ++
    match derivation.body with
    | .empty => ""
    | .hostAndPath host path? => renderHost host ++ (path?.map (·.render) |>.getD "")
    | .pathOnly path => path.render

/-- Body after `scheme:` in a non-special `absolute-URL string`. -/
inductive ValidNonSpecialBody where
  | schemeRelative (schemeRelative : ValidSchemeRelative)
  | pathAbsoluteNonAuth (pathAbsolute : ValidPathAbsoluteNonAuthority)
  | opaquePath (opaquePath : ValidOpaquePath)
  deriving DecidableEq, Repr

/-- Render a `ValidNonSpecialBody` back to its source string. -/
def ValidNonSpecialBody.render : ValidNonSpecialBody → String
  | .schemeRelative schemeRel => schemeRel.render
  | .pathAbsoluteNonAuth pathAbsolute => pathAbsolute.render
  | .opaquePath opaquePathDeriv => opaquePathDeriv.render

/-- Derivation witness for an `absolute-URL string` (`#syntax-url-absolute`). -/
inductive ValidAbsoluteURL where
  | special (scheme : ValidURLScheme) (isSpecial : scheme.kind = .special)
      (body : ValidSchemeRelativeSpecial) (query? : Option ValidURLQuery)
  | file (scheme : ValidURLScheme) (isFile : scheme.kind = .file)
      (body : ValidSchemeRelativeFile) (query? : Option ValidURLQuery)
  | nonSpecial (scheme : ValidURLScheme) (isNonSpecial : scheme.kind = .nonSpecial)
      (body : ValidNonSpecialBody) (query? : Option ValidURLQuery)
  deriving DecidableEq, Repr

/-- Render a `ValidAbsoluteURL` back to its source string. -/
def ValidAbsoluteURL.render : ValidAbsoluteURL → String
  | .special scheme _ body query? =>
      scheme.raw ++ ":" ++ body.render ++ (query?.map (fun query => "?" ++ query.render) |>.getD "")
  | .file scheme _ body query? =>
      scheme.raw ++ ":" ++ body.render ++ (query?.map (fun query => "?" ++ query.render) |>.getD "")
  | .nonSpecial scheme _ body query? =>
      scheme.raw ++ ":" ++ body.render ++ (query?.map (fun query => "?" ++ query.render) |>.getD "")

/-- Derivation witness for a `relative-URL string` body relative to `base` (`#syntax-url-relative`). -/
inductive ValidRelativeBody (base : Option URLRecord) where
  | pathAbsoluteNonAuth (pathAbsolute : ValidPathAbsoluteNonAuthority)
  | pathRelativeSchemeLess (pathRelative : ValidPathRelativeSchemeLess)
  | schemeRelativeSpecial (baseURL : URLRecord) (baseIsSome : base = some baseURL)
      (baseIsSpecialNonFile : isSpecialScheme baseURL.scheme = true ∧ baseURL.scheme ≠ "file")
      (body : ValidSchemeRelativeSpecial)
  | schemeRelativeFile (baseURL : URLRecord) (baseIsSome : base = some baseURL)
      (baseIsFile : baseURL.scheme = "file")
      (body : ValidSchemeRelativeFile)
  | schemeRelative (baseURL : URLRecord) (baseIsSome : base = some baseURL)
      (baseIsNonSpecial : isSpecialScheme baseURL.scheme = false)
      (body : ValidSchemeRelative)
  deriving Repr

/-- Render a `ValidRelativeBody` back to its source string. -/
def ValidRelativeBody.render {base : Option URLRecord} :
    ValidRelativeBody base → String
  | .pathAbsoluteNonAuth pathAbsolute => pathAbsolute.render
  | .pathRelativeSchemeLess pathRelative => pathRelative.render
  | .schemeRelativeSpecial _ _ _ body => body.render
  | .schemeRelativeFile _ _ _ body => body.render
  | .schemeRelative _ _ _ body => body.render

/-- Derivation witness for a `relative-URL-with-fragment string` relative to `base`.
    When `requireBase = true` (patched `#url-writing`), relative URLs require a non-null `base`. -/
inductive ValidRelativeURLWithFragment (requireBase : Bool) (base : Option URLRecord) where
  | opaqueBaseFrag (baseURL : URLRecord) (baseIsSome : base = some baseURL)
      (baseHasOpaquePath : baseURL.opaquePath = true)
      (frag : ValidURLFragment)
  | nonOpaque
      (baseAllowsRelative :
        if requireBase then base.isSome = true ∧ ∀ baseURL, base = some baseURL → ¬ baseURL.opaquePath
        else ∀ baseURL, base = some baseURL → ¬ baseURL.opaquePath)
      (body : ValidRelativeBody base) (query? : Option ValidURLQuery) (frag? : Option ValidURLFragment)
  deriving Repr

/-- Render a `ValidRelativeURLWithFragment` back to its source string. -/
def ValidRelativeURLWithFragment.render {requireBase : Bool} {base : Option URLRecord} :
    ValidRelativeURLWithFragment requireBase base → String
  | .opaqueBaseFrag _ _ _ frag => "#" ++ frag.render
  | .nonOpaque _ body query? frag? =>
      body.render ++ (query?.map (fun query => "?" ++ query.render) |>.getD "") ++
        (frag?.map (fun frag => "#" ++ frag.render) |>.getD "")

/-- Top-level derivation witness for a `#valid-url-string` relative to `base`. -/
inductive ValidURLDerivation (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment true base)
  deriving Repr

/-- Render a `ValidURLDerivation` back to its source URL string. -/
def renderURLGrammar {base : Option URLRecord} :
    ValidURLDerivation base → String
  | .absolute abs frag? => abs.render ++ (frag?.map (fun frag => "#" ++ frag.render) |>.getD "")
  | .relative rel => rel.render

end

end URL
