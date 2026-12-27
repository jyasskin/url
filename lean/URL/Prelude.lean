module

public import Bikeshed2Lean
public import Infra
public import Encoding
public import UTS46

/-!
# Prelude External-Spec, Radix-Formatting, Declarative & IPv4/IPv6 Grammar Definitions for WHATWG URL

Contains:
1. External-spec bridges not compiled from `url.bs`, `infra.bs`, or `encoding.bs`:
   - UTS #46 (`https://www.unicode.org/reports/tr46/`): `domainParserToASCII` backed by the
     standalone pure-Lean `UTS46` library (Unicode 18.0.0)
   - Document query encoding callback (`QueryEncoder`).
2. Radix formatting helpers (`serializeAnInteger`, `natToLowercaseHex`).
3. Short declarative predicates/helpers (`percentEncodeByte`, `isSingleDotSegment`,
   `isDoubleDotSegment`, `isWindowsDriveLetter`, `isNormalizedWindowsDriveLetter`,
   `startsWithWindowsDriveLetter` plus list helpers).
4. IPv4/IPv6 writing-grammar predicates (`ValidIPv4AddressString`, `ValidIPv6PieceString`,
   `ValidIPv6PiecesString`, `ValidIPv6PiecesAndIPv4String`, `ValidIPv6AddressString`).

`Domain`, `OpaqueHost`, `Host`, `URLPath`, `URLRecord`, `URLRecord.Invariant`, sets, lookup tables,
enums, `#url-writing` grammars, parsers, serializers, and API setters are compiled from `url.bs`
into `URL.Generated`.
-/

namespace URL

@[expose] public section

/-! ## External Spec Bridges (`QueryEncoder` & Pure-Lean UTS #46 `domainParserToASCII`) -/

/-- Pure computational interface for document query encoding (`percent-encode after encoding`),
    selecting the special-query vs. query percent-encode set via `isSpecial` and returning
    a proof-carrying `Infra.ASCIIString`. -/
structure QueryEncoder where
  encodeQuery : (isSpecial : Bool) → (query : String) → Infra.ASCIIString

/-- WHATWG URL `domain parser ToASCII` backed directly by the standalone pure-Lean
    Unicode 18.0.0 `UTS46.toASCII` specification:
    strict mode (`VerifyDnsLength = true`) yields a non-empty `Infra.ASCIIString` subtype
    matching `Domain.valid`; relaxed mode yields an `Infra.ASCIIString`. -/
def domainParserToASCII (domain : String) (beStrict : Bool) :
    Option (if beStrict then { s : Infra.ASCIIString // (s.val != "") = true } else Infra.ASCIIString) :=
  match toASCIIResult : UTS46.toASCII domain beStrict with
  | none => none
  | some asciiStr =>
      let ascii : Infra.ASCIIString := ⟨asciiStr, UTS46.toASCII_returns_ascii domain beStrict asciiStr toASCIIResult⟩
      match beStrict, toASCIIResult with
      | true, toASCIIResult =>
          some ⟨ascii, bne_iff_ne.mpr (UTS46.strict_toASCII_returns_nonempty domain asciiStr toASCIIResult)⟩
      | false, _ => some ascii

/-! ## Radix Formatting Helpers (`serialize an integer`, `IPv6 serializer`) -/

/-- Shortest decimal ASCII representation of `value` (`url.bs` `serialize an integer`),
    backed by `Bikeshed2Lean.natToDecList`. -/
def serializeAnInteger (value : Nat) : Infra.ASCIIString :=
  Infra.ASCIIString.ofList (Bikeshed2Lean.natToDecList value) (by
    rw [List.all_eq_true]
    intro char charMem
    have charBound := Bikeshed2Lean.natToDecList_toNat_le value char charMem
    simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
      Bool.and_eq_true, decide_eq_true_eq]
    omega)

/-- Shortest lowercase hexadecimal ASCII representation of `value` (`url.bs` `#concept-ipv6-serializer`),
    backed by `Bikeshed2Lean.natToLowerHexLoop`. -/
def natToLowercaseHex (value : Nat) : Infra.ASCIIString :=
  Infra.ASCIIString.ofList (Bikeshed2Lean.natToLowerHexLoop value) (by
    rw [List.all_eq_true]
    intro char charMem
    have charBound := Bikeshed2Lean.natToLowerHexLoop_toNat_le value char charMem
    simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
      Bool.and_eq_true, decide_eq_true_eq]
    omega)

/-! ## Declarative Helpers & Predicates (`#percent-encode`, `#single-dot-path-segment`, Windows Drive Letters) -/

/-- List-level helper for `percentEncodeByte` (`#percent-encode`). -/
def percentEncodeByteList (byte : UInt8) : List Char :=
  ['%', Bikeshed2Lean.upperHexDigitChar (byte.toNat / 16), Bikeshed2Lean.upperHexDigitChar (byte.toNat % 16)]

/-- `percent-encode` a byte (`url.bs` `#percent-encode`). -/
def percentEncodeByte (byte : UInt8) : Infra.ASCIIString :=
  ⟨String.ofList (percentEncodeByteList byte), by
    have byteBound := byte.toNat_lt
    have highHexBound := Bikeshed2Lean.upperHexDigitChar_toNat_le (byte.toNat / 16) (by omega)
    have lowHexBound := Bikeshed2Lean.upperHexDigitChar_toNat_le (byte.toNat % 16) (by omega)
    simp only [percentEncodeByteList, Infra.isASCIIString, Infra.isASCIICodePoint,
      Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.CharLike.toNat_char,
      String.toList_ofList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨by decide, ?_, ?_⟩ <;> omega⟩

/-- `single-dot URL path segment` (`url.bs` `#single-dot-path-segment`). -/
def isSingleDotSegment (input : Infra.ASCIIString) : Bool :=
  (Bikeshed2Lean.isIdentical (input.val) (".")) || (Infra.isASCIICaseInsensitive input.val "%2e")

/-- `double-dot URL path segment` (`url.bs` `#double-dot-path-segment`). -/
def isDoubleDotSegment (input : Infra.ASCIIString) : Bool :=
  (Bikeshed2Lean.isIdentical (input.val) ("..")) ||
    ((Infra.isASCIICaseInsensitive input.val ".%2e") ||
     (Infra.isASCIICaseInsensitive input.val "%2e.") ||
     (Infra.isASCIICaseInsensitive input.val "%2e%2e"))

/-- `Windows drive letter` (`url.bs` `#windows-drive-letter`). -/
def isWindowsDriveLetter (input : String) : Bool :=
  (input.toList.length == 2) &&
    ((match (input.toList[0]?) with | some char => Infra.isASCIIAlpha char | none => false) &&
     ((Bikeshed2Lean.isIdentical ((input.toList[1]?)) ((some (':')))) ||
      (Bikeshed2Lean.isIdentical ((input.toList[1]?)) ((some ('|'))))))

/-- `normalized Windows drive letter` (`url.bs` `#normalized-windows-drive-letter`). -/
def isNormalizedWindowsDriveLetter (input : String) : Bool :=
  (isWindowsDriveLetter input) && ((Bikeshed2Lean.isIdentical ((input.toList[1]?)) ((some (':')))))

/-- `starts with a Windows drive letter` (`url.bs` `#start-with-a-windows-drive-letter`). -/
def startsWithWindowsDriveLetter (input : String) : Bool :=
  (((Infra.stringLength input) ≥ 2)) &&
    (isWindowsDriveLetter (String.ofList (input.toList.take 2))) &&
    ((Bikeshed2Lean.isIdentical ((Infra.stringLength input)) (2)) ||
     ((Bikeshed2Lean.isIdentical ((input.toList[2]?)) ('/')) ||
      (Bikeshed2Lean.isIdentical ((input.toList[2]?)) ('\\')) ||
      (Bikeshed2Lean.isIdentical ((input.toList[2]?)) ('?')) ||
      (Bikeshed2Lean.isIdentical ((input.toList[2]?)) ('#'))))

/-- List-level helper for `startsWithWindowsDriveLetter`. -/
def startsWithWindowsDriveLetterList (chars : List Char) : Bool :=
  startsWithWindowsDriveLetter (String.ofList chars)

/-! ## IPv4 & IPv6 Writing-Grammar Predicates (`#host-writing`) -/

/-- `valid IPv4-address string` (`url.bs` `#syntax-host-ipv4`). -/
def ValidIPv4AddressString (input : String) : Prop :=
  ∃ segments : List String, segments.length = 4 ∧
    (∀ segment ∈ segments, Bikeshed2Lean.isShortestRadixInRange 10 0 255 segment = true) ∧
    input = String.ofList (List.intercalate ['.'] (segments.map String.toList))

/-- `valid IPv6-piece string` (`url.bs` `#valid-ipv6-piece-string`). -/
def ValidIPv6PieceString (input : String) : Prop :=
  Bikeshed2Lean.isShortestRadixInRange 16 0 65535 input = true

/-- `valid IPv6-pieces string` (`url.bs` `#valid-ipv6-pieces-string`). -/
def ValidIPv6PiecesString (effectivePieceLength : Nat) (input : String) : Prop :=
  effectivePieceLength ≥ 1 ∧
    ∃ segments : List String, segments.length = effectivePieceLength ∧
      (∀ segment ∈ segments, ValidIPv6PieceString segment) ∧
      input = String.ofList (List.intercalate [':'] (segments.map String.toList))

/-- `valid IPv6-pieces-and-IPv4 string` (`url.bs` `#valid-ipv6-pieces-and-ipv4-string`). -/
def ValidIPv6PiecesAndIPv4String (effectivePieceLength : Nat) (input : String) : Prop :=
  (effectivePieceLength ≥ 3 ∧
    ∃ (part1 : String) (part2 : String),
      ValidIPv6PiecesString (effectivePieceLength - 2) part1 ∧
      (ValidIPv4AddressString part2) ∧
      input = part1 ++ ":" ++ part2) ∨
  (effectivePieceLength = 2 ∧ ValidIPv4AddressString input)

/-- `valid IPv6-address string` (`url.bs` `#syntax-host-ipv6`). -/
def ValidIPv6AddressString (input : String) : Prop :=
  (ValidIPv6PiecesString 8 input) ∨
  (ValidIPv6PiecesAndIPv4String 8 input) ∨
  (∃ (before : String) (after : String) (count1 : Nat) (count2 : Nat),
    count1 + count2 ≤ 7 ∧
    ((before = "" ∧ count1 = 0) ∨ ValidIPv6PiecesString count1 before) ∧
    ((after = "" ∧ count2 = 0) ∨ (ValidIPv6PiecesString count2 after) ∨ (ValidIPv6PiecesAndIPv4String count2 after)) ∧
    input = before ++ "::" ++ after)

end

end URL
