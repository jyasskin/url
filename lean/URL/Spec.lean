module

public import URL.Prelude
public import URL.Generated

/-!
# Post-Generated WHATWG URL Specification Predicates, Invariants, Oracles & Serializers

Human-checked post-`URL.Generated` specification definitions cleanly separated from
`URL/Proofs/*` and `URL/Solution.lean` (ADR 0010):
1. Parser outcome adapters (`ParseOutcome`, `URLStepState`, `URLStepResult`,
   `URLStepResult.toParseOutcome`).
2. Computable IPv4 string, URL scheme, and port predicates (`splitOnChar`,
   `isValidIPv4PartList`, `isValidIPv4String`, `isURLSchemeContinuationChar`,
   `isURLSchemeString`, `isValidPortString`) mirroring the `Prop` grammars in `URL.Generated`.
3. WHATWG `Encoding` query-encoder adapters (`Encoding.Encoding.toQueryEncoder`,
   `utf8QueryEncoder`, `CheckedQueryEncoder`, `Encoding.Encoding.toCheckedQueryEncoder`,
   `utf8CheckedQueryEncoder`).
4. Host-parser contract (`HostFnValid`), complementing the compiled `Host.Invariant`,
   `URLRecord.Invariant`, and `BaseURLInvariant` in `URL.Generated`.
5. Computational host and URL serializers (`natToLowercaseHex`, `natToDecimal`,
   `ipv4Serializer`, `ipv6CompressedPieceIndexLoop`, `ipv6CompressedPieceIndex`,
   `ipv6Serializer`, `hostSerializer`, `urlPathSerializer`, `serializeAuthority`,
   `urlSerializer`) returning proof-carrying `Infra.ASCIIString`.
6. Writing-grammar derivation types with uniform `.render` methods (`ValidIPv4AddressParseTree`,
   `ValidIPv6AddressParseTree`, `ValidHostParseTree`, `ValidOpaqueHostParseTree`,
   `ValidURLParseTree`) for `#host-writing` and `#url-writing` uniqueness theorems.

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

/-! ## Computable IPv4 & Scheme String Predicates -/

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

/-- Computable `Bool` mirror of the `Prop` grammar `ValidIPv4AddressString` in `URL/Generated.lean`
    (`url.bs` `#syntax-host-ipv4`), used in derivation witnesses and executable checks. -/
def isValidIPv4String (input : String) : Bool :=
  let parts := splitOnChar '.' input.toList
  parts.length == 4 && parts.all isValidIPv4PartList

/-- Continuation code point allowed after the initial ASCII alpha in a `URL-scheme string`
    (`ASCII alphanumeric`, `+`, `-`, or `.`). -/
def isURLSchemeContinuationChar (char : Char) : Bool :=
  Infra.isASCIIAlphanumeric char || char == '+' || char == '-' || char == '.'

/-- Computable `Bool` mirror of the `Prop` grammar `URLSchemeString` in `URL/Generated.lean`
    (`url.bs` `#syntax-url-scheme`), used in `ValidURLScheme` witnesses and executable checks. -/
def isURLSchemeString (input : String) : Bool :=
  match input.toList with
  | [] => false
  | firstChar :: rest => Infra.isASCIIAlpha firstChar && rest.all isURLSchemeContinuationChar

/-! ## Query Encoding Adapters -/

/-- `QueryEncoder` adapter for any WHATWG `Encoding`, backed by compiled `stringPercentEncodeAfterEncoding`. -/
def _root_.Encoding.Encoding.toQueryEncoder (encoding : Encoding.Encoding) : QueryEncoder :=
  { encodeQuery := fun isSpecial query =>
      if isSpecial then
        stringPercentEncodeAfterEncoding encoding query .specialQuery (Or.inr (Or.inl rfl))
      else
        stringPercentEncodeAfterEncoding Encoding.utf8 query .query (Or.inl rfl) }

/-- UTF-8 `QueryEncoder` adapter backed by compiled `stringPercentEncodeAfterEncoding`. -/
def utf8QueryEncoder : QueryEncoder :=
  Encoding.utf8.toQueryEncoder

/-- `QueryEncoder` paired with an explicit `encodeQuery_isASCII` proof field.
    `QueryEncoder` lives in `URL.Prelude` as the minimal computational callback interface,
    whereas `CheckedQueryEncoder` exists separately here so invariant-preservation proofs
    in `URL.Proofs.Invariants` can consume a proof-carrying query encoder directly
    (with `encodeQuery_isASCII` populated automatically from `Infra.ASCIIString.valid`). -/
structure CheckedQueryEncoder extends QueryEncoder where
  /-- Proof that every encoded query returned by `encodeQuery` is an ASCII string. -/
  encodeQuery_isASCII : ∀ isSpecial query, Infra.isASCIIString (encodeQuery isSpecial query).val = true :=
    fun isSpecial query => (encodeQuery isSpecial query).valid

/-- Every WHATWG `Encoding`'s `QueryEncoder` adapter produces ASCII strings. -/
theorem encoding_toQueryEncoder_isASCII (encoding : Encoding.Encoding) (isSpecial : Bool) (query : String) :
    Infra.isASCIIString (encoding.toQueryEncoder.encodeQuery isSpecial query).val = true :=
  (encoding.toQueryEncoder.encodeQuery isSpecial query).valid

/-- Concrete checked query encoder for any WHATWG `Encoding`, backed by compiled
    `stringPercentEncodeAfterEncoding`. -/
def _root_.Encoding.Encoding.toCheckedQueryEncoder (encoding : Encoding.Encoding) : CheckedQueryEncoder where
  toQueryEncoder := encoding.toQueryEncoder

/-- Verification that `utf8QueryEncoder` produces ASCII strings. -/
theorem utf8QueryEncoder_isASCII (isSpecial : Bool) (query : String) :
    Infra.isASCIIString (utf8QueryEncoder.encodeQuery isSpecial query).val = true :=
  (utf8QueryEncoder.encodeQuery isSpecial query).valid

/-- Concrete checked UTF-8 query encoder backed by `utf8QueryEncoder`. -/
def utf8CheckedQueryEncoder : CheckedQueryEncoder :=
  Encoding.utf8.toCheckedQueryEncoder

/-! ## Host-Parser Contract -/

/-- Postcondition contract for any `host parser` implementation (`url.bs` `#concept-host-parser`):
    every returned `host` satisfies `Host.Invariant`, non-opaque parsing never returns an opaque
    or empty host, opaque parsing never returns a domain or IPv4 address, and non-empty input
    never returns an empty host. -/
def HostFnValid (hostFn : String → Bool → ParseOutcome Host) : Prop :=
  ∀ input isOpaque host errors,
    hostFn input isOpaque = ⟨some host, errors⟩ →
      Host.Invariant host ∧
      (isOpaque = false → (∀ opaqueHost, host ≠ .opaque opaqueHost) ∧ host ≠ .empty) ∧
      (isOpaque = true → (∀ domain, host ≠ .domain domain) ∧ (∀ ipv4Address, host ≠ .ipv4Address ipv4Address)) ∧
      (input ≠ "" → host ≠ .empty)

/-! ## Writing-Grammar Parse Tree Types (`#host-writing`, `#url-writing`) -/

/-- A single `URL unit` (`url.bs` `#url-units`): either a literal URL code point or a
    percent-encoded byte `%HH` with two ASCII hex digits. -/
inductive URLUnit where
  /-- A single literal URL code point. -/
  | codePoint (codePoint : Char)
  /-- A percent-encoded byte `%HH` with high and low ASCII hex digits. -/
  | percentEncodedByte (highHexDigit lowHexDigit : Char)
  deriving DecidableEq, Repr

/-- Render a single `URLUnit` back to its source code points. -/
def URLUnit.renderList : URLUnit → List Char
  | .codePoint char => [char]
  | .percentEncodedByte highHexDigit lowHexDigit => ['%', highHexDigit, lowHexDigit]

/-- Render a sequence of `URLUnit`s as a `List Char`. -/
def renderURLUnitsList (units : List URLUnit) : List Char :=
  units.flatMap URLUnit.renderList

/-- Render a sequence of `URLUnit`s as a `String`. -/
def renderURLUnits (units : List URLUnit) : String :=
  String.ofList (renderURLUnitsList units)

/-- Check that a `URLUnit` is a valid URL code point or `%HH` byte and avoids `excluded` characters. -/
def URLUnit.isValid (excluded : Char → Bool) : URLUnit → Bool
  | .codePoint char => isURLCodePoint char && !excluded char
  | .percentEncodedByte highHexDigit lowHexDigit =>
      Infra.isASCIIHexDigit highHexDigit && Infra.isASCIIHexDigit lowHexDigit &&
        !excluded '%' && !excluded highHexDigit && !excluded lowHexDigit

/-- Derivation witness for one shortest decimal IPv4 octet (`0`..`255`). -/
structure ValidIPv4Part where
  chars : List Char
  valid : isValidIPv4PartList chars = true
  deriving DecidableEq, Repr

/-- Derivation witness for a canonical dotted-quad IPv4 address string (`#syntax-host-ipv4`),
    holding its four shortest-decimal octet parts. -/
structure ValidIPv4AddressParseTree where
  /-- First dotted-quad octet (`0`..`255`). -/
  firstPart : ValidIPv4Part
  /-- Second dotted-quad octet (`0`..`255`). -/
  secondPart : ValidIPv4Part
  /-- Third dotted-quad octet (`0`..`255`). -/
  thirdPart : ValidIPv4Part
  /-- Fourth dotted-quad octet (`0`..`255`). -/
  fourthPart : ValidIPv4Part
  deriving DecidableEq, Repr

/-- Render a `ValidIPv4AddressParseTree` as a `List Char`. -/
def ValidIPv4AddressParseTree.renderList (derivation : ValidIPv4AddressParseTree) : List Char :=
  List.intercalate ['.']
    [derivation.firstPart.chars, derivation.secondPart.chars,
     derivation.thirdPart.chars, derivation.fourthPart.chars]

/-- Render a `ValidIPv4AddressParseTree` as a `String`. -/
def ValidIPv4AddressParseTree.render (derivation : ValidIPv4AddressParseTree) : String :=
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
structure ValidIPv6PiecesParseTree where
  pieces : List ValidIPv6Piece
  nonEmpty : pieces ≠ []
  deriving DecidableEq, Repr

/-- Effective piece length (number of 16-bit IPv6 pieces) represented by a `ValidIPv6PiecesParseTree`. -/
def ValidIPv6PiecesParseTree.effectivePieceLength (derivation : ValidIPv6PiecesParseTree) : Nat :=
  derivation.pieces.length

/-- Render a `ValidIPv6PiecesParseTree` as `:`-separated characters. -/
def ValidIPv6PiecesParseTree.renderList (derivation : ValidIPv6PiecesParseTree) : List Char :=
  List.intercalate [':'] (derivation.pieces.map (·.chars))

/-- Derivation witness for an IPv6 piece sequence ending in a dotted-quad IPv4 address
    (which counts as 2 16-bit pieces toward the effective piece length). -/
inductive ValidIPv6PiecesAndIPv4ParseTree where
  /-- One or more IPv6 hex pieces followed by `:` and an embedded IPv4 address. -/
  | piecesFollowedByIPv4 (prefixPieces : ValidIPv6PiecesParseTree) (ipv4Address : ValidIPv4AddressParseTree)
  /-- A standalone embedded IPv4 address (effective piece length 2). -/
  | ipv4Only (ipv4Address : ValidIPv4AddressParseTree)
  deriving DecidableEq, Repr

/-- Effective piece length (number of 16-bit IPv6 pieces represented; an embedded IPv4 address
    counts as 2 pieces). -/
def ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength : ValidIPv6PiecesAndIPv4ParseTree → Nat
  | .piecesFollowedByIPv4 prefixPieces _ => prefixPieces.effectivePieceLength + 2
  | .ipv4Only _ => 2

/-- Render a `ValidIPv6PiecesAndIPv4ParseTree` as a `List Char`. -/
def ValidIPv6PiecesAndIPv4ParseTree.renderList : ValidIPv6PiecesAndIPv4ParseTree → List Char
  | .piecesFollowedByIPv4 prefixPieces ipv4Address => prefixPieces.renderList ++ ':' :: ipv4Address.renderList
  | .ipv4Only ipv4Address => ipv4Address.renderList

/-- Optional suffix appearing after `::` in a compressed IPv6 address derivation. -/
inductive IPv6CompressedSuffix where
  /-- No pieces follow `::`. -/
  | empty
  /-- One or more IPv6 hex pieces follow `::`. -/
  | pieces (pieces : ValidIPv6PiecesParseTree)
  /-- IPv6 hex pieces and/or an embedded IPv4 address follow `::`. -/
  | piecesAndIPv4 (piecesAndIPv4 : ValidIPv6PiecesAndIPv4ParseTree)
  deriving DecidableEq, Repr

/-- Effective piece length (number of 16-bit IPv6 pieces) represented by an `IPv6CompressedSuffix`. -/
def IPv6CompressedSuffix.effectivePieceLength : IPv6CompressedSuffix → Nat
  | .empty => 0
  | .pieces piecesDerivation => piecesDerivation.effectivePieceLength
  | .piecesAndIPv4 piecesAndIPv4Derivation => piecesAndIPv4Derivation.effectivePieceLength

/-- Render an `IPv6CompressedSuffix` as a `List Char`. -/
def IPv6CompressedSuffix.renderList : IPv6CompressedSuffix → List Char
  | .empty => []
  | .pieces piecesDerivation => piecesDerivation.renderList
  | .piecesAndIPv4 piecesAndIPv4Derivation => piecesAndIPv4Derivation.renderList

/-- Derivation witness for a valid IPv6 address string (`#syntax-host-ipv6`, without enclosing `[...]`). -/
inductive ValidIPv6AddressParseTree where
  | fullPieces (pieces : ValidIPv6PiecesParseTree) (hasEightPieces : pieces.effectivePieceLength = 8)
  | fullPiecesAndIPv4 (piecesAndIPv4 : ValidIPv6PiecesAndIPv4ParseTree)
      (hasEightPieces : piecesAndIPv4.effectivePieceLength = 8)
  | compressed (prefixPieces : Option ValidIPv6PiecesParseTree) (suffix : IPv6CompressedSuffix)
      (atMostSevenPieces :
        (prefixPieces.map (·.effectivePieceLength) |>.getD 0) + suffix.effectivePieceLength ≤ 7)
  deriving DecidableEq, Repr

/-- Render a `ValidIPv6AddressParseTree` as a `List Char`. -/
def ValidIPv6AddressParseTree.renderList : ValidIPv6AddressParseTree → List Char
  | .fullPieces pieces _ => pieces.renderList
  | .fullPiecesAndIPv4 piecesAndIPv4 _ => piecesAndIPv4.renderList
  | .compressed prefixPieces suffix _ =>
      (prefixPieces.map (·.renderList) |>.getD []) ++ [':', ':'] ++ suffix.renderList

/-- Render a `ValidIPv6AddressParseTree` as a `String`. -/
def ValidIPv6AddressParseTree.render (derivation : ValidIPv6AddressParseTree) : String :=
  String.ofList derivation.renderList

/-- Bridge from `Domain.valid` (`!= ""`) to `Bikeshed2Lean.isIdentical ... "" = false` for `endsInNumber`. -/
theorem Domain.nonEmpty_isIdentical (domain : Domain) :
    Bikeshed2Lean.isIdentical domain.val.val "" = false := by
  simpa [Bikeshed2Lean.isIdentical, isDomain, bne_iff_ne] using domain.valid

/-- Parse tree witness for a valid domain string (`#valid-domain-string`): strict UTS #46 succeeds
    and the resulting ASCII domain does not end in a number. -/
structure ValidDomainParseTree where
  /-- Original input domain string as written in the URL. -/
  raw : String
  /-- ASCII domain produced by strict UTS #46 `domainParserToASCII`. -/
  asciiDomain : Domain
  /-- Proof that strict UTS #46 `domainParserToASCII` succeeds with `asciiDomain`. -/
  strictValid : domainParserToASCII raw true = some ⟨asciiDomain.val, asciiDomain.valid⟩
  /-- Proof that `asciiDomain` does not end in a number (`#ends-in-a-number-checker`). -/
  doesNotEndInNumber : endsInNumber asciiDomain.val asciiDomain.nonEmpty_isIdentical = false
  deriving DecidableEq, Repr

/-- Derivation witness for a `#valid-host-string` (domain, IPv4, or bracketed IPv6). -/
inductive ValidHostParseTree where
  | domain (domain : ValidDomainParseTree)
  | ipv4 (ipv4 : ValidIPv4AddressParseTree)
  | ipv6 (ipv6 : ValidIPv6AddressParseTree)
  deriving DecidableEq, Repr

/-- Render a `ValidHostParseTree` back to its source string. -/
def ValidHostParseTree.render : ValidHostParseTree → String
  | .domain domainDerivation => domainDerivation.raw
  | .ipv4 ipv4Derivation => ipv4Derivation.render
  | .ipv6 ipv6Derivation => "[" ++ ipv6Derivation.render ++ "]"

/-- Derivation witness for a `#valid-opaque-host-string` (URL units avoiding forbidden host code points, or bracketed IPv6). -/
inductive ValidOpaqueHostParseTree where
  | units (units : List URLUnit) (nonEmpty : units ≠ [])
      (allValid : ∀ unit ∈ units, unit.isValid isForbiddenHostCodePoint = true)
  | ipv6 (ipv6 : ValidIPv6AddressParseTree)
  deriving DecidableEq, Repr

/-- Render a `ValidOpaqueHostParseTree` back to its source string. -/
def ValidOpaqueHostParseTree.render : ValidOpaqueHostParseTree → String
  | .units urlUnits _ _ => renderURLUnits urlUnits
  | .ipv6 ipv6Derivation => "[" ++ ipv6Derivation.render ++ "]"

/-- Scan a leading `scheme:` prefix from a character list, returning the lowercased scheme and remainder. -/
def scanSchemePrefixList : List Char → Option (String × List Char)
  | [] => none
  | firstChar :: rest =>
      if Infra.isASCIIAlpha firstChar then
        match Bikeshed2Lean.splitFirst (fun char => !isURLSchemeContinuationChar char) rest with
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
def ValidURLScheme.lowercase (scheme : ValidURLScheme) : String :=
  Infra.asciiLowercase scheme.raw

/-- Classification of a URL scheme for `#url-writing` grammar dispatch (`special`, `file`, or `nonSpecial`). -/
inductive URLSchemeKind where
  | special
  | file
  | nonSpecial
  deriving DecidableEq, Repr

/-- String-level wrapper around `isSpecialScheme` returning `false` for non-ASCII strings. -/
def isSpecialSchemeString (input : String) : Bool :=
  if isASCII : Infra.isASCIIString input = true then isSpecialScheme ⟨input, isASCII⟩ else false

/-- String-level wrapper around `isSingleDotSegment` returning `false` for non-ASCII strings. -/
def isSingleDotSegmentString (input : String) : Bool :=
  if isASCII : Infra.isASCIIString input = true then isSingleDotSegment ⟨input, isASCII⟩ else false

/-- String-level wrapper around `isDoubleDotSegment` returning `false` for non-ASCII strings. -/
def isDoubleDotSegmentString (input : String) : Bool :=
  if isASCII : Infra.isASCIIString input = true then isDoubleDotSegment ⟨input, isASCII⟩ else false

/-- Classify a `ValidURLScheme` as `.file`, `.special`, or `.nonSpecial`. -/
def ValidURLScheme.kind (scheme : ValidURLScheme) : URLSchemeKind :=
  let lowered := scheme.lowercase
  if lowered == "file" then .file else if isSpecialSchemeString lowered then .special else .nonSpecial

/-- Computable `Bool` mirror of the `Prop` grammar `URLPortString` in `URL/Generated.lean`
    (`url.bs` `#url-port-string`: empty or decimal integer `≤ 65535`), used in `ValidURLPort`
    witnesses and executable checks. -/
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
  valid : ∀ unit ∈ units, unit.isValid excluded = true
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
  headNotSlash : body.units.head? ≠ some (.codePoint '/')
  deriving DecidableEq, Repr

/-- Render a `ValidOpaquePath` back to its source string. -/
def ValidOpaquePath.render (opaquePath : ValidOpaquePath) : String :=
  opaquePath.body.render

/-- Derivation witness for a `path-absolute-URL string` (`/` followed by `/`-separated segments). -/
structure ValidPathAbsolute where
  /-- Non-empty list of `/`-separated path segments following the leading `/`. -/
  segments : List ValidURLPathSegment
  nonEmpty : segments ≠ []
  deriving DecidableEq, Repr

/-- Render a `ValidPathAbsolute` as a `List Char`. -/
def ValidPathAbsolute.renderList (path : ValidPathAbsolute) : List Char :=
  '/' :: List.intercalate ['/'] (path.segments.map (·.renderList))

/-- Render a `ValidPathAbsolute` as a `String`. -/
def ValidPathAbsolute.render (path : ValidPathAbsolute) : String :=
  String.ofList path.renderList

/-- Derivation witness for a `path-absolute-non-authority-URL string` (cannot start with `//`). -/
structure ValidPathAbsoluteNonAuthority where
  path : ValidPathAbsolute
  notDoubleSlash : match path.segments with | firstSegment :: _ :: _ => firstSegment.units ≠ [] | _ => True
  deriving DecidableEq, Repr

/-- Render a `ValidPathAbsoluteNonAuthority` back to its source string. -/
def ValidPathAbsoluteNonAuthority.render (path : ValidPathAbsoluteNonAuthority) : String :=
  path.path.render

/-- Derivation witness for a `path-relative-URL string` (cannot start with `/`). -/
structure ValidPathRelative where
  /-- Non-empty list of `/`-separated path segments whose rendered string does not start with `/`. -/
  segments : List ValidURLPathSegment
  nonEmpty : segments ≠ []
  headNotSlash : match segments with | firstSegment :: _ :: _ => firstSegment.units ≠ [] | _ => True
  deriving DecidableEq, Repr

/-- Render a `ValidPathRelative` as a `List Char`. -/
def ValidPathRelative.renderList (path : ValidPathRelative) : List Char :=
  List.intercalate ['/'] (path.segments.map (·.renderList))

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
  /-- Empty authority (`//` followed directly by path, query, fragment, or EOF). -/
  | empty
  /-- Non-empty opaque host with an optional `:port` suffix. -/
  | hostAndPort (host : ValidOpaqueHostParseTree) (port : Option ValidURLPort)
  deriving DecidableEq, Repr

/-- Render a `ValidOpaqueHostAndPort` back to its source string. -/
def ValidOpaqueHostAndPort.render : ValidOpaqueHostAndPort → String
  | .empty => ""
  | .hostAndPort host port => host.render ++ (port.map (fun portVal => ":" ++ portVal.raw) |>.getD "")

/-- Derivation witness for a `scheme-relative-special-URL string` (`//host[:port][/path]`). -/
structure ValidSchemeRelativeSpecial where
  /-- Special-scheme host (domain, IPv4, or bracketed IPv6). -/
  host : ValidHostParseTree
  /-- Optional `:port` suffix. -/
  port : Option ValidURLPort
  /-- Optional absolute path beginning with `/`. -/
  path : Option ValidPathAbsolute
  deriving DecidableEq, Repr

/-- Render a `ValidSchemeRelativeSpecial` back to its source string. -/
def ValidSchemeRelativeSpecial.render (derivation : ValidSchemeRelativeSpecial) : String :=
  "//" ++ derivation.host.render ++ (derivation.port.map (fun portVal => ":" ++ portVal.raw) |>.getD "") ++
    (derivation.path.map (·.render) |>.getD "")

/-- Derivation witness for a non-special `scheme-relative-URL string` (`//[host[:port]][/path]`). -/
structure ValidSchemeRelative where
  /-- Optional opaque host and port authority component after `//`. -/
  hostAndPort : ValidOpaqueHostAndPort
  /-- Optional absolute path beginning with `/`. -/
  path : Option ValidPathAbsolute
  deriving DecidableEq, Repr

/-- Render a `ValidSchemeRelative` back to its source string. -/
def ValidSchemeRelative.render (derivation : ValidSchemeRelative) : String :=
  "//" ++ derivation.hostAndPort.render ++ (derivation.path.map (·.render) |>.getD "")

/-- Body after `//` in a `scheme-relative-file-URL string`. -/
inductive ValidFileRelativeBody where
  /-- Empty body (`file://`). -/
  | empty
  /-- Host followed by an optional absolute path (`file://host[/path]`). -/
  | hostAndPath (host : ValidHostParseTree) (path : Option ValidPathAbsolute)
  /-- Path-only body with empty host (`file:///path`). -/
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
    | .hostAndPath host path => host.render ++ (path.map (·.render) |>.getD "")
    | .pathOnly path => path.render

/-- Body after `scheme:` in a non-special `absolute-URL string`. -/
inductive ValidNonSpecialBody where
  /-- Scheme-relative authority and optional path (`//...`). -/
  | schemeRelative (schemeRelative : ValidSchemeRelative)
  /-- Path-absolute non-authority body (`/...` not starting with `//`). -/
  | pathAbsoluteNonAuthority (pathAbsoluteNonAuthority : ValidPathAbsoluteNonAuthority)
  /-- Opaque path body (not starting with `/`). -/
  | opaquePath (opaquePath : ValidOpaquePath)
  deriving DecidableEq, Repr

/-- Render a `ValidNonSpecialBody` back to its source string. -/
def ValidNonSpecialBody.render : ValidNonSpecialBody → String
  | .schemeRelative schemeRelativeBody => schemeRelativeBody.render
  | .pathAbsoluteNonAuthority pathAbsoluteNonAuthorityBody => pathAbsoluteNonAuthorityBody.render
  | .opaquePath opaquePathBody => opaquePathBody.render

/-- Derivation witness for an `absolute-URL string` (`#syntax-url-absolute`). -/
inductive ValidAbsoluteURL where
  /-- Special non-`file` scheme URL (`scheme://host[:port][/path][?query]`). -/
  | special (scheme : ValidURLScheme) (isSpecial : scheme.kind = .special)
      (body : ValidSchemeRelativeSpecial) (query : Option ValidURLQuery)
  /-- `file:` scheme URL (`file://...`). -/
  | file (scheme : ValidURLScheme) (isFile : scheme.kind = .file)
      (body : ValidSchemeRelativeFile) (query : Option ValidURLQuery)
  /-- Non-special scheme URL (`scheme:body[?query]`). -/
  | nonSpecial (scheme : ValidURLScheme) (isNonSpecial : scheme.kind = .nonSpecial)
      (body : ValidNonSpecialBody) (query : Option ValidURLQuery)
  deriving DecidableEq, Repr

/-- Render a `ValidAbsoluteURL` back to its source string. -/
def ValidAbsoluteURL.render : ValidAbsoluteURL → String
  | .special scheme _ body query =>
      scheme.raw ++ ":" ++ body.render ++ (query.map (fun queryVal => "?" ++ queryVal.render) |>.getD "")
  | .file scheme _ body query =>
      scheme.raw ++ ":" ++ body.render ++ (query.map (fun queryVal => "?" ++ queryVal.render) |>.getD "")
  | .nonSpecial scheme _ body query =>
      scheme.raw ++ ":" ++ body.render ++ (query.map (fun queryVal => "?" ++ queryVal.render) |>.getD "")

/-- Derivation witness for a `relative-URL string` body relative to `base` (`#syntax-url-relative`). -/
inductive ValidRelativeBody (base : Option URLRecord) where
  /-- Path-absolute non-authority relative URL (`/...` not starting with `//`). -/
  | pathAbsoluteNonAuthority (pathAbsoluteNonAuthority : ValidPathAbsoluteNonAuthority)
  /-- Path-relative scheme-less URL (does not start with `/` or `scheme:`). -/
  | pathRelativeSchemeLess (pathRelativeSchemeLess : ValidPathRelativeSchemeLess)
  /-- Scheme-relative URL resolved against a special non-`file` base URL. -/
  | schemeRelativeSpecial (baseURL : URLRecord) (baseIsSome : base = some baseURL)
      (baseIsSpecialNonFile : isSpecialScheme baseURL.scheme = true ∧ baseURL.scheme ≠ "file")
      (body : ValidSchemeRelativeSpecial)
  /-- Scheme-relative URL resolved against a `file:` base URL. -/
  | schemeRelativeFile (baseURL : URLRecord) (baseIsSome : base = some baseURL)
      (baseIsFile : baseURL.scheme = "file")
      (body : ValidSchemeRelativeFile)
  /-- Scheme-relative URL resolved against a non-special base URL. -/
  | schemeRelative (baseURL : URLRecord) (baseIsSome : base = some baseURL)
      (baseIsNonSpecial : isSpecialScheme baseURL.scheme = false)
      (body : ValidSchemeRelative)
  deriving Repr

/-- Render a `ValidRelativeBody` back to its source string. -/
def ValidRelativeBody.render {base : Option URLRecord} :
    ValidRelativeBody base → String
  | .pathAbsoluteNonAuthority pathAbsoluteNonAuthorityBody => pathAbsoluteNonAuthorityBody.render
  | .pathRelativeSchemeLess pathRelativeSchemeLessBody => pathRelativeSchemeLessBody.render
  | .schemeRelativeSpecial _ _ _ body => body.render
  | .schemeRelativeFile _ _ _ body => body.render
  | .schemeRelative _ _ _ body => body.render

/-- Derivation witness for a `relative-URL-with-fragment string` relative to `base`.
    When `requireBase = true` (patched `#url-writing`), relative URLs require a non-null `base`. -/
inductive ValidRelativeURLWithFragment (requireBase : Bool) (base : Option URLRecord) where
  /-- Fragment-only relative URL (`#fragment`) against a base URL that has an opaque path. -/
  | opaqueBaseFragment (baseURL : URLRecord) (baseIsSome : base = some baseURL)
      (baseHasOpaquePath : baseURL.opaquePath = true)
      (fragment : ValidURLFragment)
  /-- Relative URL body with optional `?query` and `#fragment` against a non-opaque base URL. -/
  | nonOpaqueBase
      (baseAllowsRelative :
        if requireBase then base.isSome = true ∧ ∀ baseURL, base = some baseURL → ¬ baseURL.opaquePath
        else ∀ baseURL, base = some baseURL → ¬ baseURL.opaquePath)
      (body : ValidRelativeBody base) (query : Option ValidURLQuery) (fragment : Option ValidURLFragment)
  deriving Repr

/-- Render a `ValidRelativeURLWithFragment` back to its source string. -/
def ValidRelativeURLWithFragment.render {requireBase : Bool} {base : Option URLRecord} :
    ValidRelativeURLWithFragment requireBase base → String
  | .opaqueBaseFragment _ _ _ fragment => "#" ++ fragment.render
  | .nonOpaqueBase _ body query fragment =>
      body.render ++ (query.map (fun queryVal => "?" ++ queryVal.render) |>.getD "") ++
        (fragment.map (fun fragmentVal => "#" ++ fragmentVal.render) |>.getD "")

/-- Top-level derivation witness for a `#valid-url-string` relative to `base`. -/
inductive ValidURLParseTree (base : Option URLRecord) where
  /-- An `absolute-URL string` with an optional `#fragment`. -/
  | absolute (absoluteURL : ValidAbsoluteURL) (fragment : Option ValidURLFragment)
  /-- A `relative-URL-with-fragment string` resolved against a non-null `base`. -/
  | relative (relativeURL : ValidRelativeURLWithFragment true base)
  deriving Repr

/-- Render a `ValidURLParseTree` back to its source URL string. -/
def ValidURLParseTree.render {base : Option URLRecord} :
    ValidURLParseTree base → String
  | .absolute absoluteURL fragment =>
      absoluteURL.render ++ (fragment.map (fun fragmentVal => "#" ++ fragmentVal.render) |>.getD "")
  | .relative relativeURL => relativeURL.render

end

end URL
