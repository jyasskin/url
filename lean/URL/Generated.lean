module

public import Bikeshed2Lean
public import Infra
public import Encoding
public import URL.Prelude

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `url.bs`.
-/

@[expose] public section

namespace URL

open Bikeshed2Lean

/-- Compiled from `url.bs`:L100. -/
inductive ValidationError where
  | domainToASCII
  | domainPercentEncoded
  | hostInvalidCodePoint
  | ipv4EmptyPart
  | ipv4TooFewParts
  | ipv4TooManyParts
  | ipv4NonNumericPart
  | ipv4NonDecimalPart
  | ipv4OutOfRangePart
  | ipv4NonASCIIInput
  | ipv6Unclosed
  | ipv6InvalidCompression
  | ipv6TooManyPieces
  | ipv6MultipleCompression
  | ipv6InvalidCodePoint
  | ipv6TooFewPieces
  | ipv6PieceLeadingZero
  | ipv4InIPv6TooManyPieces
  | ipv4InIPv6InvalidCodePoint
  | ipv4InIPv6OutOfRangePart
  | ipv4InIPv6TooFewParts
  | invalidURLUnit
  | specialSchemeMissingFollowingSolidus
  | missingSchemeNonRelativeURL
  | invalidReverseSolidus
  | invalidCredentials
  | hostMissing
  | portOutOfRange
  | portInvalid
  | fileInvalidWindowsDriveLetter
  | fileInvalidWindowsDriveLetterHost
  deriving DecidableEq, Repr, Inhabited

instance : Bikeshed2Lean.ValueIdentity ValidationError where

def ValidationError.toSpecName : ValidationError → String
  | .domainToASCII => "domain-to-ASCII"
  | .domainPercentEncoded => "domain-percent-encoded"
  | .hostInvalidCodePoint => "host-invalid-code-point"
  | .ipv4EmptyPart => "IPv4-empty-part"
  | .ipv4TooFewParts => "IPv4-too-few-parts"
  | .ipv4TooManyParts => "IPv4-too-many-parts"
  | .ipv4NonNumericPart => "IPv4-non-numeric-part"
  | .ipv4NonDecimalPart => "IPv4-non-decimal-part"
  | .ipv4OutOfRangePart => "IPv4-out-of-range-part"
  | .ipv4NonASCIIInput => "IPv4-non-ASCII-input"
  | .ipv6Unclosed => "IPv6-unclosed"
  | .ipv6InvalidCompression => "IPv6-invalid-compression"
  | .ipv6TooManyPieces => "IPv6-too-many-pieces"
  | .ipv6MultipleCompression => "IPv6-multiple-compression"
  | .ipv6InvalidCodePoint => "IPv6-invalid-code-point"
  | .ipv6TooFewPieces => "IPv6-too-few-pieces"
  | .ipv6PieceLeadingZero => "IPv6-piece-leading-zero"
  | .ipv4InIPv6TooManyPieces => "IPv4-in-IPv6-too-many-pieces"
  | .ipv4InIPv6InvalidCodePoint => "IPv4-in-IPv6-invalid-code-point"
  | .ipv4InIPv6OutOfRangePart => "IPv4-in-IPv6-out-of-range-part"
  | .ipv4InIPv6TooFewParts => "IPv4-in-IPv6-too-few-parts"
  | .invalidURLUnit => "invalid-URL-unit"
  | .specialSchemeMissingFollowingSolidus => "special-scheme-missing-following-solidus"
  | .missingSchemeNonRelativeURL => "missing-scheme-non-relative-URL"
  | .invalidReverseSolidus => "invalid-reverse-solidus"
  | .invalidCredentials => "invalid-credentials"
  | .hostMissing => "host-missing"
  | .portOutOfRange => "port-out-of-range"
  | .portInvalid => "port-invalid"
  | .fileInvalidWindowsDriveLetter => "file-invalid-Windows-drive-letter"
  | .fileInvalidWindowsDriveLetterHost => "file-invalid-Windows-drive-letter-host"

/-- Compiled from `url.bs`:L406 (`#percent-encoded-byte`). -/
def hasPercentEncodedByteList (cs : List Char) : Bool :=
  Bikeshed2Lean.hasPairMatching '%' Infra.isASCIIHexDigit cs

def hasPercentEncodedByte (s : String) : Bool :=
  hasPercentEncodedByteList s.toList

def percentEncodeByteList (b : UInt8) : List Char :=
  ['%', Bikeshed2Lean.upperHexDigitChar (b.toNat / 16), Bikeshed2Lean.upperHexDigitChar (b.toNat % 16)]

/-- Compiled from `url.bs`:L417 (`#percent-encode`). -/
def percentEncodeByte (b : UInt8) : Infra.ASCIIString :=
  ⟨String.ofList (percentEncodeByteList b), by
    have _hb := b.toNat_lt
    have _h1 := Bikeshed2Lean.upperHexDigitChar_toNat_le (b.toNat / 16) (by omega)
    have _h2 := Bikeshed2Lean.upperHexDigitChar_toNat_le (b.toNat % 16) (by omega)
    simp only [percentEncodeByteList, Infra.isASCIIString, Infra.isASCIICodePoint, Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.CharLike.toNat_char, String.toList_ofList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by decide, ?_, ?_⟩ <;> omega⟩

/-- Compiled from `url.bs`:L423 (`#percent-decode`). -/
def percentDecodeBytes (input : Infra.ByteSequence) : Infra.ByteSequence :=
  let output := (Bikeshed2Lean.SeqLike.empty : Infra.ByteSequence)
  let forRes_5 := Bikeshed2Lean.forEachSkipLoop (Bikeshed2Lean.SeqLike.toList (input)) (fun _idx byte output_1 =>
    if !(Bikeshed2Lean.isIdentical (byte) (0x25)) then
      let output_2 := (Bikeshed2Lean.SeqLike.push output_1 (byte))
      Bikeshed2Lean.LoopStep.next (output_2, 0)
    else
      if (Bikeshed2Lean.isIdentical (byte) (0x25)) && (!(Bikeshed2Lean.hasTwoFollowing (fun _b => (0x30 ≤ _b && _b ≤ 0x39) || (0x41 ≤ _b && _b ≤ 0x46) || (0x61 ≤ _b && _b ≤ 0x66)) (Bikeshed2Lean.SeqLike.toList input) _idx)) then
        let output_3 := (Bikeshed2Lean.SeqLike.push output_1 (byte))
        Bikeshed2Lean.LoopStep.next (output_3, 0)
      else
        let bytePoint := (Bikeshed2Lean.parseRadixNat 16 (Infra.isomorphicDecode (Bikeshed2Lean.SeqLike.ofList [(Bikeshed2Lean.SeqLike.toList input)[_idx + 1]!, (Bikeshed2Lean.SeqLike.toList input)[_idx + 2]!])).toList)
        let output_4 := (Bikeshed2Lean.SeqLike.push output_1 ((UInt8.ofNat bytePoint)))
        Bikeshed2Lean.LoopStep.next (output_4, 2)
  ) output
  match forRes_5 with
  | .error r => r
  | .ok output_6 =>
    output_6

/-- Compiled from `url.bs`:L466 (`#string-percent-decode`). -/
def percentDecodeString (input : String) : Infra.ByteSequence :=
  let bytes := (Encoding.utf8Encode (input.toList))
  (percentDecodeBytes (Bikeshed2Lean.SeqLike.ofList bytes))

/-- Compiled from `url.bs`:L483 (`#c0-control-percent-encode-set`). -/
def inC0EncodeSet (c : Char) : Bool :=
  Infra.isC0Control c || c.toNat > 0x007E

/-- Compiled from `url.bs`:L487 (`#fragment-percent-encode-set`). -/
def inFragmentEncodeSet (c : Char) : Bool :=
  inC0EncodeSet c || c == ' ' || c == '"' || c == '<' || c == '>' || c == '`'

/-- Compiled from `url.bs`:L491 (`#query-percent-encode-set`). -/
def inQueryEncodeSet (c : Char) : Bool :=
  inC0EncodeSet c || c == ' ' || c == '"' || c == '#' || c == '<' || c == '>'

/-- Compiled from `url.bs`:L498 (`#special-query-percent-encode-set`). -/
def inSpecialQueryEncodeSet (c : Char) : Bool :=
  inQueryEncodeSet c || c == '\''

/-- Compiled from `url.bs`:L501 (`#path-percent-encode-set`). -/
def inPathEncodeSet (c : Char) : Bool :=
  inQueryEncodeSet c || c == '?' || c == '^' || c == '`' || c == '{' || c == '}'

/-- Compiled from `url.bs`:L505 (`#userinfo-percent-encode-set`). -/
def inUserinfoEncodeSet (c : Char) : Bool :=
  inPathEncodeSet c || c == '/' || c == ':' || c == ';' || c == '=' || c == '@' || (0x005B ≤ c.toNat && c.toNat ≤ 0x005D) || c == '|'

/-- Compiled from `url.bs`:L509 (`#component-percent-encode-set`). -/
def inComponentEncodeSet (c : Char) : Bool :=
  inUserinfoEncodeSet c || (0x0024 ≤ c.toNat && c.toNat ≤ 0x0026) || c == '+' || c == ','

/-- Compiled from `url.bs`:L520 (`#application-x-www-form-urlencoded-percent-encode-set`). -/
def inFormUrlencodedEncodeSet (c : Char) : Bool :=
  inComponentEncodeSet c || c == '!' || (0x0027 ≤ c.toNat && c.toNat ≤ 0x0029) || c == '~'

/-- Set family enum generated from `url.bs` `PercentEncodeSet` set-family definitions. -/
inductive PercentEncodeSet where
  | c0Control
  | fragment
  | query
  | specialQuery
  | path
  | userinfo
  | component
  | formUrlencoded
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity PercentEncodeSet where

def PercentEncodeSet.contains : PercentEncodeSet → Char → Bool
  | .c0Control => inC0EncodeSet
  | .fragment => inFragmentEncodeSet
  | .query => inQueryEncodeSet
  | .specialQuery => inSpecialQueryEncodeSet
  | .path => inPathEncodeSet
  | .userinfo => inUserinfoEncodeSet
  | .component => inComponentEncodeSet
  | .formUrlencoded => inFormUrlencodedEncodeSet

/-- Compiled from `url.bs`:L529 (`#string-percent-encode-after-encoding`). -/
def percentEncodeAfterEncoding (encoding : Encoding.Encoding) (input : String) (percentEncodeSet : PercentEncodeSet) (_h_assert_1 : encoding = Encoding.utf8 ∨ percentEncodeSet = PercentEncodeSet.specialQuery ∨ percentEncodeSet = PercentEncodeSet.formUrlencoded) : Infra.ASCIIString :=
  let _ := Bikeshed2Lean.isIdentical (encoding) (encoding)
  let spaceAsPlus := (if (Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.formUrlencoded)) then true else false)
  let encoder := (Encoding.getEncoder encoding)
  let inputQueue := (input.toList)
  let output : Infra.ASCIIString := ⟨"", rfl⟩
  let potentialError : Option Nat := some 0
  let rec whileLoop_1 inputQueue_l (output_l : Infra.ASCIIString) (potentialError_l : Option Nat) : Except (Infra.ASCIIString) _ :=
    if (potentialError_l.isSome) then
      let encodeOutput := []
      let qRes_2 := (encoder).run inputQueue_l
      let encodeOutput_3 := encodeOutput ++ qRes_2.1
      let potentialError_4 := qRes_2.2.1
      let inputQueue_5 := qRes_2.2.2
      have _h_consumer_prog := (encoder).progress inputQueue_l
      let forRes_12 := Bikeshed2Lean.forEachLoop (Bikeshed2Lean.SeqLike.toList (((Bikeshed2Lean.SeqLike.ofList (encodeOutput_3)) : Infra.ByteSequence))) (fun byte output_6 =>
        if (Bikeshed2Lean.isIdentical (spaceAsPlus) (true)) && (Bikeshed2Lean.isIdentical (byte) (0x20)) then
          let output_7 := ⟨(output_6).val.push ('+'), by have _hv := (output_6).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at _hv ⊢; refine ⟨_hv, ?_⟩; decide⟩
          Bikeshed2Lean.LoopStep.next output_7
        else
          let isomorph := (Char.ofNat (Infra.byteValue byte))
          have _h_assert_8 : ∀ _c : Char, !(Infra.isASCIICodePoint _c) = true → percentEncodeSet.contains _c = true := by
            intro _c _hc
            cases percentEncodeSet <;> simp [PercentEncodeSet.contains, Infra.isASCIICodePoint, inC0EncodeSet, inFragmentEncodeSet, inQueryEncodeSet, inSpecialQueryEncodeSet, inPathEncodeSet, inUserinfoEncodeSet, inComponentEncodeSet, inFormUrlencodedEncodeSet, Infra.isC0Control, Bikeshed2Lean.CharLike.toNat_char] at _hc ⊢ <;> omega
          if _h_if_9 : (!(percentEncodeSet.contains isomorph)) then
            let output_10 := ⟨(output_6).val.push (isomorph), by have _hv := (output_6).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at _hv ⊢; refine ⟨_hv, ?_⟩; exact Decidable.byContradiction fun _h_nc => by have _h_inc := _h_assert_8 (isomorph) (by simp [_h_nc]); simp_all⟩
            Bikeshed2Lean.LoopStep.next output_10
          else
            let output_11 := ⟨(output_6).val ++ ((percentEncodeByte byte)).val, by have _h1 := (output_6).valid; have _h2 := ((percentEncodeByte byte)).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at _h1 _h2 ⊢; exact ⟨_h1, _h2⟩⟩
            Bikeshed2Lean.LoopStep.next output_11
      ) output_l
      match forRes_12 with
      | .error r => Except.error r
      | .ok output_13 =>
        if (potentialError_4.isSome) then
          let output_14 := ⟨(output_13).val ++ (("%26%23" ++ (String.ofList (Bikeshed2Lean.natToDecList (potentialError_4.getD 0))) ++ "%3B")), by have _hv := (output_13).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, String.toList_ofList, List.all_append, Bool.and_eq_true] at _hv ⊢; repeat (first | exact _hv | decide | (apply And.intro) | (rw [List.all_eq_true]; intro _c _hc; have _hle := Bikeshed2Lean.natToDecList_toNat_le _ _c _hc; simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq]; omega))⟩
          whileLoop_1 inputQueue_5 output_14 potentialError_4
        else
          whileLoop_1 inputQueue_5 output_13 potentialError_4
    else
      Except.ok (inputQueue_l, output_l, potentialError_l)
  termination_by inputQueue_l.length + (if potentialError_l.isSome then 1 else 0)
  decreasing_by all_goals (rcases _h_consumer_prog with ⟨_hle, _hlt⟩; try simp_all +zetaDelta [Option.isSome_iff_ne_none]; try omega)
  let whileRes_15 := whileLoop_1 inputQueue output potentialError
  match whileRes_15 with
  | .error r => r
  | .ok (_, output_17, _) =>
    output_17

/-- Compiled from `url.bs`:L611 (`#utf-8-percent-encode`). -/
def utf8PercentEncodeScalar (scalarValue : Char) (percentEncodeSet : PercentEncodeSet) : Infra.ASCIIString :=
  (percentEncodeAfterEncoding Encoding.utf8 (String.singleton scalarValue) percentEncodeSet (Or.inl rfl))

/-- Compiled from `url.bs`:L618 (`#string-utf-8-percent-encode`). -/
def utf8PercentEncodeSpec (input : String) (percentEncodeSet : PercentEncodeSet) : Infra.ASCIIString :=
  (percentEncodeAfterEncoding Encoding.utf8 input percentEncodeSet (Or.inl rfl))

/-- Compiled from `url.bs`:L835 (`#forbidden-host-code-point`). -/
def isForbiddenHostCP (c : Char) : Bool :=
  c == '\x00' || c == '\t' || c == '\n' || c == '\r' || c == ' ' || c == '#' || c == '/' || c == ':' || c == '<' || c == '>' || c == '?' || c == '@' || c == '[' || c == '\\' || c == ']' || c == '^' || c == '|'

/-- Compiled from `url.bs`:L839 (`#forbidden-domain-code-point`). -/
def isForbiddenDomainCP (c : Char) : Bool :=
  isForbiddenHostCP c || Infra.isC0Control c || c == '%' || c.toNat == 0x007F

/-- Invariant compiled from `url.bs`:L800. -/
def Host.Invariant : Host → Prop
  | .domain _x => ∀ _c ∈ _x.val.val.toList, isForbiddenDomainCP _c = false
  | .ipv4 _ => True
  | .ipv6 _x => _x.length = 8
  | .opaque _x => ∀ _c ∈ _x.val.val.toList, isForbiddenHostCP _c = false
  | .empty => True

/-- Compiled from `url.bs`:L957 (`#concept-domain-to-ascii`). -/
def domainParser (domain : String) (beStrict : Bool) : Bikeshed2Lean.ParseOutcome ValidationError Domain :=
  Bikeshed2Lean.runParseM (do
    let strictResult := (URL.domainParserToASCII domain true)
    if (strictResult.isNone) then do
      Bikeshed2Lean.MonadParse.recordError .domainToASCII
      pure ()
    else do
      pure ()
    if (Bikeshed2Lean.isIdentical (beStrict) (true)) then do
      match strictResult with
      | none => do
        Bikeshed2Lean.MonadParse.fail
      | some strictResult_1 => do
        pure (strictResult_1)
    else do
      let result_5 ← if _h_if_2 : (Infra.isASCIIString domain) then do
        let result_3 := (Infra.asciiLowercase (⟨domain, _h_if_2⟩ : Infra.ASCIIString))
        pure result_3
      else do
        match (URL.domainParserToASCII domain false) with
        | none => do
          Bikeshed2Lean.MonadParse.fail
        | some result_4 => do
          pure result_4
      if _h_if_6 : ((Bikeshed2Lean.isIdentical (result_5.val) (""))) then do
        Bikeshed2Lean.MonadParse.fail
      else do
        if (result_5.toList.any isForbiddenDomainCP) then do
          Bikeshed2Lean.MonadParse.fail
        else do
          pure ((URL.Domain.mk result_5 (by simpa using _h_if_6)))
  ) domain.toList

/-- Compiled from `url.bs`:L1325 (`#ipv4-number-parser`). -/
def parseIPv4Number (input : Infra.ASCIIString) : Option (Nat × Bool) :=
  if _h_if_1 : ((Bikeshed2Lean.isIdentical (input.val) (""))) then
    none
  else
    let validationError := false
    let R := 10
    if (input.toList.length ≥ 2) && ((Bikeshed2Lean.isIdentical ((String.ofList (input.toList.take 2))) ("0X")) || (Bikeshed2Lean.isIdentical ((String.ofList (input.toList.take 2))) ("0x"))) then
      let validationError_2 := true
      let input_3 := (⟨String.ofList (input.val.toList.drop 2), by have _hv := (input).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList] at _hv ⊢; exact Bikeshed2Lean.all_drop _ _ 2 _hv⟩ : Infra.ASCIIString)
      let R_4 := 16
      if _h_if_5 : ((Bikeshed2Lean.isIdentical (input_3.val) (""))) then
        some ((0, true))
      else
        if (input_3.toList.any (fun _c => !(Bikeshed2Lean.isRadixDigit R_4 _c))) then
          none
        else
          let output := (Bikeshed2Lean.parseRadixNat R_4 input_3.toList)
          some ((output, validationError_2))
    else
      if (input.toList.length ≥ 2) && (Bikeshed2Lean.isIdentical ((input.toList[0]?)) ((some ('0')))) then
        let validationError_6 := true
        let input_7 := (⟨String.ofList (input.val.toList.drop 1), by have _hv := (input).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList] at _hv ⊢; exact Bikeshed2Lean.all_drop _ _ 1 _hv⟩ : Infra.ASCIIString)
        let R_8 := 8
        if _h_if_9 : ((Bikeshed2Lean.isIdentical (input_7.val) (""))) then
          some ((0, true))
        else
          if (input_7.toList.any (fun _c => !(Bikeshed2Lean.isRadixDigit R_8 _c))) then
            none
          else
            let output := (Bikeshed2Lean.parseRadixNat R_8 input_7.toList)
            some ((output, validationError_6))
      else
        if _h_if_10 : ((Bikeshed2Lean.isIdentical (input.val) (""))) then
          some ((0, true))
        else
          if (input.toList.any (fun _c => !(Bikeshed2Lean.isRadixDigit R _c))) then
            none
          else
            let output := (Bikeshed2Lean.parseRadixNat R input.toList)
            some ((output, validationError))

/-- Compiled from `url.bs`:L1213 (`#ends-in-a-number-checker`). -/
def endsInNumber (input : Infra.ASCIIString) (_h_assert_1 : input.val ≠ "") : Bool :=
  let parts := (Infra.strictlySplit input (CharLike.ofChar '.'))
  if _h_if_1 : ((Bikeshed2Lean.isIdentical ((parts.getLast!).val) (""))) then
    let parts_2 := (Infra.listRemove parts (fun _i _ => _i == parts.length - 1)).2
    let last := (parts_2.getLast!)
    if (!(Bikeshed2Lean.isIdentical (last.val) (""))) && (last.toList.all Infra.isASCIIDigit) then
      true
    else
      if ((parseIPv4Number last).isSome) then
        true
      else
        false
  else
    let last := (parts.getLast!)
    if (!(Bikeshed2Lean.isIdentical (last.val) (""))) && (last.toList.all Infra.isASCIIDigit) then
      true
    else
      if ((parseIPv4Number last).isSome) then
        true
      else
        false

/-- Compiled from `url.bs`:L1061 (`#valid-domain`). -/
def isValidDomain (input : Infra.JSString) : Bool :=
  if !(Infra.isScalarValueString input) then
    false
  else
    let pRes_1 := (domainParser (Bikeshed2Lean.StringLike.toString input) true)
    match pRes_1.value with
    | none => false
    | some domain =>
      if (endsInNumber domain.val (domain.nonEmpty)) then
        false
      else
        true

/-- Compiled from `url.bs`:L1246 (`#concept-ipv4-parser`). -/
def ipv4Parser (input : Infra.ASCIIString) : Bikeshed2Lean.ParseOutcome ValidationError UInt32 :=
  Bikeshed2Lean.runParseM (do
    let parts := (Infra.strictlySplit input (CharLike.ofChar '.'))
    let parts_3 ← if _h_if_1 : ((Bikeshed2Lean.isIdentical ((parts.getLast!).val) (""))) then do
      Bikeshed2Lean.MonadParse.recordError .ipv4EmptyPart
      if ((Infra.listSize parts) > 1) then do
        let parts_2 := (Infra.listRemove parts (fun _i _ => _i == parts.length - 1)).2
        pure parts_2
      else do
        pure parts
    else do
      pure parts
    if ((Infra.listSize parts_3) < 4) then do
      Bikeshed2Lean.MonadParse.recordError .ipv4TooFewParts
      pure ()
    else do
      pure ()
    if ((Infra.listSize parts_3) > 4) then do
      Bikeshed2Lean.MonadParse.recordError .ipv4TooManyParts
      Bikeshed2Lean.MonadParse.fail
    else do
      let numbers : List Nat := []
      let forRes_6 ← Bikeshed2Lean.forEachLoopM (parts_3) (fun part numbers_4 => do
        match (parseIPv4Number part) with
        | none => do
          Bikeshed2Lean.MonadParse.recordError .ipv4NonNumericPart
          Bikeshed2Lean.MonadParse.fail
        | some result => do
          if (Bikeshed2Lean.isIdentical ((result.2)) (true)) then do
            Bikeshed2Lean.MonadParse.recordError .ipv4NonDecimalPart
            pure ()
          else do
            pure ()
          let numbers_5 := (Infra.listAppend numbers_4 ((result.1)))
          pure (Bikeshed2Lean.LoopStep.next numbers_5)
      ) numbers
      match forRes_6 with
      | .error r => pure r
      | .ok numbers_7 => do
        if (numbers_7.any (fun _item => (_item > 255))) then do
          Bikeshed2Lean.MonadParse.recordError .ipv4OutOfRangePart
          pure ()
        else do
          pure ()
        if ((numbers_7.dropLast).any (fun _item => (_item > 255))) then do
          Bikeshed2Lean.MonadParse.fail
        else do
          if ((numbers_7.getLast!) ≥ (256 ^ (5 - (Infra.listSize numbers_7)))) then do
            Bikeshed2Lean.MonadParse.fail
          else do
            let ipv4 := (numbers_7.getLast!)
            let numbers_8 := (Infra.listRemove numbers_7 (fun _i _ => _i == numbers_7.length - 1)).2
            let counter := 0
            let forRes_13 ← Bikeshed2Lean.forEachLoopM (numbers_8) (fun n (counter_9, ipv4_10) => do
              let ipv4_11 := ipv4_10 + (n * (256 ^ (3 - counter_9)))
              let counter_12 := counter_9 + 1
              pure (Bikeshed2Lean.LoopStep.next (counter_12, ipv4_11))
            ) (counter, ipv4)
            match forRes_13 with
            | .error r => pure r
            | .ok (_, ipv4_15) => do
              pure ((UInt32.ofNat ipv4_15))
  ) input.toList

/-- Compiled from `url.bs`:L1380 (`#concept-ipv6-parser`). -/
def ipv6Parser (input : String) : Bikeshed2Lean.ParseOutcome ValidationError (List UInt16) :=
  Bikeshed2Lean.runParseM (do
    let address := (List.replicate 8 (0 : UInt16))
    let pieceIndex := 0
    let compress : Option Nat := none
    let _pcs_1 : List Char := input.toList
    let pointer : Int := 0
    let ⟨(compress_6, pieceIndex_7, pointer_8), _h_sub_9⟩ : { _t : (Option Nat) × Nat × Int // _t.2.1 ≤ 8 } ← if (Bikeshed2Lean.isIdentical ((if pointer < 0 then none else _pcs_1[pointer.toNat]?)) ((some (':')))) then do
      if _h_if_2 : (!((if pointer < 0 then _pcs_1 else _pcs_1.drop (pointer.toNat + 1)).head? == some ':')) then do
        Bikeshed2Lean.MonadParse.recordError .ipv6InvalidCompression
        Bikeshed2Lean.MonadParse.fail
      else do
        let pointer_3 : Int := pointer + (2 : Int)
        let pieceIndex_4 := pieceIndex + 1
        let compress_5 := (some (pieceIndex_4))
        pure ⟨(compress_5, pieceIndex_4, pointer_3), by (try simp_all +zetaDelta); try omega⟩
    else do
      pure ⟨(compress, pieceIndex, pointer), by (try simp_all +zetaDelta); try omega⟩
    let rec whileLoop_10 (address_l_11 : List UInt16) (compress_l_12 : Option Nat) (pieceIndex_l_13 : Nat) (pointer_l_14 : Int) (_h_bound_15 : pieceIndex_l_13 ≤ 8) : Bikeshed2Lean.ParseM ValidationError ((List UInt16) × (Option Nat) × Nat × Int) := do
      if _h_while : (((if pointer_l_14 < 0 then none else _pcs_1[pointer_l_14.toNat]?).isSome)) then do
        if _h_if_16 : ((Bikeshed2Lean.isIdentical (pieceIndex_l_13) (8))) then do
          Bikeshed2Lean.MonadParse.recordError .ipv6TooManyPieces
          Bikeshed2Lean.MonadParse.fail
        else do
          if _h_if_17 : ((Bikeshed2Lean.isIdentical ((if pointer_l_14 < 0 then none else _pcs_1[pointer_l_14.toNat]?)) ((some (':'))))) then do
            if _h_if_18 : ((compress_l_12.isSome)) then do
              Bikeshed2Lean.MonadParse.recordError .ipv6MultipleCompression
              Bikeshed2Lean.MonadParse.fail
            else do
              let pointer_19 : Int := pointer_l_14 + (1 : Int)
              let pieceIndex_20 := pieceIndex_l_13 + 1
              let compress_21 := (some (pieceIndex_20))
              whileLoop_10 address_l_11 compress_21 pieceIndex_20 pointer_19 (by (try simp_all +zetaDelta); try omega)
          else do
            let value := 0
            let length := 0
            let rec whileLoop_22 (length_l_23 : Nat) (pointer_l_24 : Int) (value_l_25 : Nat) : Bikeshed2Lean.ParseM ValidationError (Nat × Int × Nat) := do
              if _h_while : ((length_l_23 < 4) && (match (if pointer_l_24 < 0 then none else _pcs_1[pointer_l_24.toNat]?) with | some _ch => Infra.isASCIIHexDigit _ch | none => false)) then do
                let value_26 := ((value_l_25 * (0x10 : Nat)) + (Bikeshed2Lean.hexDigitVal ((if pointer_l_24 < 0 then none else _pcs_1[pointer_l_24.toNat]?).getD '\x00')))
                let pointer_27 : Int := pointer_l_24 + (1 : Int)
                let length_28 := length_l_23 + 1
                whileLoop_22 length_28 pointer_27 value_26
              else
                pure (length_l_23, pointer_l_24, value_l_25)
            termination_by 4 - length_l_23
            decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
            let (length_29, pointer_30, value_31) ← whileLoop_22 length pointer_l_14 value
            if _h_if_32 : ((Bikeshed2Lean.isIdentical ((if pointer_30 < 0 then none else _pcs_1[pointer_30.toNat]?)) ((some ('.'))))) then do
              if _h_if_33 : ((Bikeshed2Lean.isIdentical (length_29) (0))) then do
                Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                Bikeshed2Lean.MonadParse.fail
              else do
                let pointer_34 : Int := pointer_30 - (length_29 : Int)
                if _h_if_35 : ((pieceIndex_l_13 > 6)) then do
                  Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6TooManyPieces
                  Bikeshed2Lean.MonadParse.fail
                else do
                  let numbersSeen := 0
                  let rec whileLoop_36 (address_l_37 : List UInt16) (numbersSeen_l_38 : Nat) (pieceIndex_l_39 : Nat) (pointer_l_40 : Int) (_h_bound_41 : numbersSeen_l_38 ≤ 4) : Bikeshed2Lean.ParseM ValidationError ((List UInt16) × Nat × Nat × Int) := do
                    if _h_while : (((if pointer_l_40 < 0 then none else _pcs_1[pointer_l_40.toNat]?).isSome)) then do
                      let ipv4Piece : Option Nat := none
                      let ⟨pointer_45, _h_sub_46⟩ : { _t : Int // numbersSeen_l_38 < 4 } ← if _h_if_42 : ((numbersSeen_l_38 > 0)) then do
                        if _h_if_43 : ((Bikeshed2Lean.isIdentical ((if pointer_l_40 < 0 then none else _pcs_1[pointer_l_40.toNat]?)) ((some ('.')))) && (numbersSeen_l_38 < 4)) then do
                          let pointer_44 : Int := pointer_l_40 + (1 : Int)
                          pure ⟨pointer_44, by (try simp_all +zetaDelta); try omega⟩
                        else do
                          Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                          Bikeshed2Lean.MonadParse.fail
                      else do
                        pure ⟨pointer_l_40, by (try simp_all +zetaDelta); try omega⟩
                      if _h_if_47 : (!(match (if pointer_45 < 0 then none else _pcs_1[pointer_45.toNat]?) with | some _ch => Infra.isASCIIDigit _ch | none => false)) then do
                        Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                        Bikeshed2Lean.MonadParse.fail
                      else do
                        let rec whileLoop_48 (ipv4Piece_l_49 : Option Nat) (pointer_l_50 : Int) : Bikeshed2Lean.ParseM ValidationError ((Option Nat) × Int) := do
                          if _h_ptr : (0 ≤ pointer_l_50 ∧ pointer_l_50 < (List.length input.toList : Int)) then do
                            if _h_while : ((match (if pointer_l_50 < 0 then none else _pcs_1[pointer_l_50.toNat]?) with | some _ch => Infra.isASCIIDigit _ch | none => false)) then do
                              let number := (Bikeshed2Lean.decDigitVal ((if pointer_l_50 < 0 then none else _pcs_1[pointer_l_50.toNat]?).getD '\x00'))
                              let ipv4Piece_55 ← if _h_if_51 : ((ipv4Piece_l_49.isNone)) then do
                                let ipv4Piece_52 := (some (number))
                                pure ipv4Piece_52
                              else do
                                if _h_if_53 : ((Bikeshed2Lean.isIdentical (ipv4Piece_l_49) ((some (0))))) then do
                                  Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                                  Bikeshed2Lean.MonadParse.fail
                                else do
                                  let ipv4Piece_54 := (some ((((ipv4Piece_l_49.getD 0) * 10) + number)))
                                  pure ipv4Piece_54
                              if _h_if_56 : (((ipv4Piece_55.getD 0) > 255)) then do
                                Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6OutOfRangePart
                                Bikeshed2Lean.MonadParse.fail
                              else do
                                let pointer_57 : Int := pointer_l_50 + (1 : Int)
                                whileLoop_48 ipv4Piece_55 pointer_57
                            else
                              pure (ipv4Piece_l_49, pointer_l_50)
                          else
                            pure (ipv4Piece_l_49, pointer_l_50)
                        termination_by ((List.length input.toList : Int) - pointer_l_50).toNat
                        decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
                        let (ipv4Piece_58, pointer_59) ← whileLoop_48 ipv4Piece pointer_45
                        let address_60 := address_l_37.set (pieceIndex_l_39) ((UInt16.ofNat ((((address_l_37[pieceIndex_l_39]!).toNat) * 0x100) + (ipv4Piece_58.getD 0))))
                        let numbersSeen_61 := numbersSeen_l_38 + 1
                        if _h_if_62 : ((Bikeshed2Lean.isIdentical (numbersSeen_61) (2)) || (Bikeshed2Lean.isIdentical (numbersSeen_61) (4))) then do
                          let pieceIndex_63 := pieceIndex_l_39 + 1
                          whileLoop_36 address_60 numbersSeen_61 pieceIndex_63 pointer_59 (by (try simp_all +zetaDelta); try omega)
                        else do
                          whileLoop_36 address_60 numbersSeen_61 pieceIndex_l_39 pointer_59 (by (try simp_all +zetaDelta); try omega)
                    else
                      pure (address_l_37, numbersSeen_l_38, pieceIndex_l_39, pointer_l_40)
                  termination_by 4 - numbersSeen_l_38
                  decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
                  let (address_64, numbersSeen_65, pieceIndex_66, pointer_67) ← whileLoop_36 address_l_11 numbersSeen pieceIndex_l_13 pointer_34 (by (try simp_all +zetaDelta); try omega)
                  if _h_if_68 : (!(Bikeshed2Lean.isIdentical (numbersSeen_65) (4))) then do
                    Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6TooFewParts
                    Bikeshed2Lean.MonadParse.fail
                  else do
                    pure (address_64, compress_l_12, pieceIndex_66, pointer_67)
            else do
              let pointer_73 ← if _h_if_69 : ((Bikeshed2Lean.isIdentical ((if pointer_30 < 0 then none else _pcs_1[pointer_30.toNat]?)) ((some (':'))))) then do
                let pointer_70 : Int := pointer_30 + (1 : Int)
                if _h_if_71 : (((if pointer_70 < 0 then none else _pcs_1[pointer_70.toNat]?).isNone)) then do
                  Bikeshed2Lean.MonadParse.recordError .ipv6InvalidCodePoint
                  Bikeshed2Lean.MonadParse.fail
                else do
                  pure pointer_70
              else do
                if _h_if_72 : (((if pointer_30 < 0 then none else _pcs_1[pointer_30.toNat]?).isSome)) then do
                  Bikeshed2Lean.MonadParse.recordError .ipv6InvalidCodePoint
                  Bikeshed2Lean.MonadParse.fail
                else do
                  pure pointer_30
              if _h_if_74 : ((length_29 > 1) && (value_31 < ((0x10 : Nat) ^ (length_29 - 1)))) then do
                Bikeshed2Lean.MonadParse.recordError .ipv6PieceLeadingZero
                pure ()
              else do
                pure ()
              let address_75 := address_l_11.set (pieceIndex_l_13) ((UInt16.ofNat value_31))
              let pieceIndex_76 := pieceIndex_l_13 + 1
              whileLoop_10 address_75 compress_l_12 pieceIndex_76 pointer_73 (by (try simp_all +zetaDelta); try omega)
      else
        pure (address_l_11, compress_l_12, pieceIndex_l_13, pointer_l_14)
    termination_by 8 - pieceIndex_l_13
    decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
    let (address_77, compress_78, pieceIndex_79, _) ← whileLoop_10 address compress_6 pieceIndex_7 pointer_8 (by (try simp_all +zetaDelta); try omega)
    let (address_92, pieceIndex_93) ← if (compress_78.isSome) then do
      let swaps := (pieceIndex_79 - (compress_78.getD 0))
      let pieceIndex_81 := 7
      let rec whileLoop_82 (address_l_83 : List UInt16) (pieceIndex_l_84 : Nat) (swaps_l_85 : Nat) : Bikeshed2Lean.ParseM ValidationError ((List UInt16) × Nat × Nat) := do
        if _h_while : ((!(Bikeshed2Lean.isIdentical (pieceIndex_l_84) (0))) && (swaps_l_85 > 0)) then do
          let address_86 := Bikeshed2Lean.swapAt address_l_83 (pieceIndex_l_84) ((((compress_78.getD 0) + swaps_l_85) - 1))
          let pieceIndex_87 := pieceIndex_l_84 - 1
          let swaps_88 := swaps_l_85 - 1
          whileLoop_82 address_86 pieceIndex_87 swaps_88
        else
          pure (address_l_83, pieceIndex_l_84, swaps_l_85)
      termination_by swaps_l_85
      decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
      let (address_89, pieceIndex_90, _) ← whileLoop_82 address_77 pieceIndex_81 swaps
      pure (address_89, pieceIndex_90)
    else do
      if (compress_78.isNone) && (!(Bikeshed2Lean.isIdentical (pieceIndex_79) (8))) then do
        Bikeshed2Lean.MonadParse.recordError .ipv6TooFewPieces
        Bikeshed2Lean.MonadParse.fail
      else do
        pure (address_77, pieceIndex_79)
    pure (address_92)
  ) input.toList

/-- Compiled from `url.bs`:L2080 (`#url-path`). -/
inductive URLPath where
  | opaque (val : Infra.ASCIIString)
  | list (val : List Infra.ASCIIString)
  deriving DecidableEq, Repr

instance : Inhabited URLPath := ⟨.list []⟩

def URLPath.isOpaque : URLPath → Bool
  | .opaque _ => true
  | _ => false
@[simp] theorem URLPath.isOpaque_opaque (v : Infra.ASCIIString) : URLPath.isOpaque (.opaque v) = true := rfl
@[simp] theorem URLPath.isOpaque_list (v : List Infra.ASCIIString) : URLPath.isOpaque (.list v) = false := rfl

def URLPath.isList : URLPath → Bool
  | .list _ => true
  | _ => false
@[simp] theorem URLPath.isList_opaque (v : Infra.ASCIIString) : URLPath.isList (.opaque v) = false := rfl
@[simp] theorem URLPath.isList_list (v : List Infra.ASCIIString) : URLPath.isList (.list v) = true := rfl

@[simp] theorem URLPath.isList_eq_not_isOpaque (x : URLPath) :
    URLPath.isList x = !(URLPath.isOpaque x) := by
  cases x <;> rfl

/-- Compiled from `url.bs`:L1916. -/
structure URLRecord where
  scheme : Infra.ASCIIString := Infra.ASCIIString.empty
  username : Infra.ASCIIString := Infra.ASCIIString.empty
  password : Infra.ASCIIString := Infra.ASCIIString.empty
  host : Option URL.Host := none
  port : Option UInt16 := none
  path : URLPath := .list []
  query : Option Infra.ASCIIString := none
  fragment : Option Infra.ASCIIString := none
  deriving Repr, Inhabited

/-- Compiled from `url.bs`:L2094 (`#single-dot-path-segment`). -/
def isSingleDotSegment (s : Infra.ASCIIString) : Bool :=
  (Bikeshed2Lean.isIdentical (s.val) (".")) || (Infra.isASCIICaseInsensitive s.val "%2e")

/-- Compiled from `url.bs`:L2100 (`#double-dot-path-segment`). -/
def isDoubleDotSegment (s : Infra.ASCIIString) : Bool :=
  (Bikeshed2Lean.isIdentical (s.val) ("..")) || ((Infra.isASCIICaseInsensitive s.val ".%2e") || (Infra.isASCIICaseInsensitive s.val "%2e.") || (Infra.isASCIICaseInsensitive s.val "%2e%2e"))

/-- Compiled from `url.bs`:L2113 (`#default-port`). -/
def defaultPort (key : Infra.ASCIIString) : Option UInt16 :=
  match key.val with
  | "ftp" => some 21
  | "file" => none
  | "http" => some 80
  | "https" => some 443
  | "ws" => some 80
  | "wss" => some 443
  | _ => none

/-- Compiled from `url.bs`:L2113 (`#special-scheme`). -/
def isSpecialScheme (key : Infra.ASCIIString) : Bool :=
  key.val == "ftp" || key.val == "file" || key.val == "http" || key.val == "https" || key.val == "ws" || key.val == "wss"

/-- Compiled from `url.bs`:L2124 (`#is-special`). -/
def URLRecord.isSpecial (x : URLRecord) : Bool :=
  (isSpecialScheme x.scheme)

/-- Compiled from `url.bs`:L2125 (`#is-not-special`). -/
def URLRecord.isNotSpecial (x : URLRecord) : Bool :=
  !(URLRecord.isSpecial x)

/-- Compiled from `url.bs`:L2129 (`#include-credentials`). -/
def URLRecord.includesCredentials (x : URLRecord) : Bool :=
  (!(Bikeshed2Lean.isIdentical (x.username.val) (""))) || (!(Bikeshed2Lean.isIdentical (x.password.val) ("")))

/-- Compiled from `url.bs`:L2133 (`#url-opaque-path`). -/
def URLRecord.opaquePath (x : URLRecord) : Bool :=
  (URLPath.isOpaque x.path)

/-- Compiled from `url.bs`:L2136 (`#cannot-have-a-username-password-port`). -/
def cannotHaveUsernamePasswordPort (x : URLRecord) : Bool :=
  ((x.host.isNone) || (match x.host with | some .empty => true | _ => false)) || (Bikeshed2Lean.isIdentical (x.scheme.val) ("file"))

/-- Compiled from `url.bs`:L2147 (`#windows-drive-letter`). -/
def isWindowsDriveLetter (s : String) : Bool :=
  (s.toList.length == 2) && ((match (s.toList[0]?) with | some _ch => Infra.isASCIIAlpha _ch | none => false) && ((Bikeshed2Lean.isIdentical ((s.toList[1]?)) ((some (':')))) || (Bikeshed2Lean.isIdentical ((s.toList[1]?)) ((some ('|'))))))

/-- Compiled from `url.bs`:L2150 (`#normalized-windows-drive-letter`). -/
def isNormalizedWindowsDriveLetter (s : String) : Bool :=
  (isWindowsDriveLetter s) && ((Bikeshed2Lean.isIdentical ((s.toList[1]?)) ((some (':')))))

/-- Compiled from `url.bs`:L2157 (`#start-with-a-windows-drive-letter`). -/
def startsWithWindowsDriveLetter (s : String) : Bool :=
  (((Infra.stringLength s) ≥ 2)) && (isWindowsDriveLetter (String.ofList (s.toList.take 2))) && ((Bikeshed2Lean.isIdentical ((Infra.stringLength s)) (2)) || ((Bikeshed2Lean.isIdentical ((s.toList[2]?)) ('/')) || (Bikeshed2Lean.isIdentical ((s.toList[2]?)) ('\\')) || (Bikeshed2Lean.isIdentical ((s.toList[2]?)) ('?')) || (Bikeshed2Lean.isIdentical ((s.toList[2]?)) ('#'))))

def startsWithWindowsDriveLetterList (cs : List Char) : Bool :=
  startsWithWindowsDriveLetter (String.ofList cs)

/-- Compiled from `url.bs`:L2336 (`#url-code-points`). -/
def isURLCodePoint (c : Char) : Bool :=
  Infra.isASCIIAlphanumeric c || c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' || c == '*' || c == '+' || c == ',' || c == '-' || c == '.' || c == '/' || c == ':' || c == ';' || c == '=' || c == '?' || c == '@' || c == '_' || c == '~' || (0x00A0 ≤ c.toNat && c.toNat ≤ 0x10FFFD && !(Infra.isSurrogate c) && !(Infra.isNoncharacter c))

/-- Compiled from `url.bs`:L1580 (`#concept-opaque-host-parser`). -/
def opaqueHostParser (input : String) : Bikeshed2Lean.ParseOutcome ValidationError Host :=
  Bikeshed2Lean.runParseM (do
    if (input.toList.any isForbiddenHostCP) then do
      Bikeshed2Lean.MonadParse.recordError .hostInvalidCodePoint
      Bikeshed2Lean.MonadParse.fail
    else do
      if (input.toList.any (fun _c => !(isURLCodePoint _c) && _c != '%')) then do
        Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
        pure ()
      else do
        pure ()
      if Bikeshed2Lean.hasFollowingPairViolation '%' Infra.isASCIIHexDigit input.toList then do
        Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
        pure ()
      else do
        pure ()
      let output := (utf8PercentEncodeSpec input PercentEncodeSet.c0Control)
      if _h_if_1 : ((Bikeshed2Lean.isIdentical (output.val) (""))) then do
        pure (URL.Host.empty)
      else do
        pure ((URL.OpaqueHost.mk output (by simpa using _h_if_1)))
  ) input.toList

/-- Compiled from `url.bs`:L1144 (`#concept-host-parser`). -/
def hostParser (input : String) (isOpaque : Bool := false) : Bikeshed2Lean.ParseOutcome ValidationError Host :=
  Bikeshed2Lean.runParseM (do
    if (input.startsWith "[") then do
      if !(input.endsWith "]") then do
        Bikeshed2Lean.MonadParse.recordError .ipv6Unclosed
        Bikeshed2Lean.MonadParse.fail
      else do
        let pRes_1 := (ipv6Parser (String.ofList ((input.toList.drop 1).dropLast)))
        Bikeshed2Lean.recordErrors pRes_1.errors
        match pRes_1.value with
        | none => Bikeshed2Lean.MonadParse.fail
        | some _v => pure _v
    else do
      if (Bikeshed2Lean.isIdentical (isOpaque) (true)) then do
        let pRes_2 := (opaqueHostParser input)
        Bikeshed2Lean.recordErrors pRes_2.errors
        match pRes_2.value with
        | none => Bikeshed2Lean.MonadParse.fail
        | some _v => pure _v
      else do
        if hasPercentEncodedByte input then do
          Bikeshed2Lean.MonadParse.recordError .domainPercentEncoded
          pure ()
        else do
          pure ()
        let domain := (Encoding.utf8DecodeWithoutBOM (Bikeshed2Lean.SeqLike.toList (percentDecodeString input)))
        let pRes_3 := (domainParser (String.ofList domain) false)
        Bikeshed2Lean.recordErrors pRes_3.errors
        match pRes_3.value with
        | none => do
          Bikeshed2Lean.MonadParse.fail
        | some asciiDomain => do
          if endsInNumber asciiDomain.val (asciiDomain.nonEmpty) then do
            if _h_if_4 : (!(Infra.isASCIIString input)) then do
              Bikeshed2Lean.MonadParse.recordError .ipv4NonASCIIInput
              pure ()
            else do
              pure ()
            let pRes_5 := (ipv4Parser asciiDomain.val)
            Bikeshed2Lean.recordErrors pRes_5.errors
            match pRes_5.value with
            | none => Bikeshed2Lean.MonadParse.fail
            | some _v => pure _v
          else do
            pure (asciiDomain)
  ) input.toList

/-- Compiled from `url.bs`:L2384 (`#url-units`). -/
def isURLUnitsList (excluded : Char → Bool) (cs : List Char) : Bool :=
  Bikeshed2Lean.matchesEscapedUnits isURLCodePoint '%' Infra.isASCIIHexDigit excluded cs

/-- Compiled from `url.bs`:L3367 (`#set-the-username`). -/
def setUsername (url : URLRecord) (username : String) : URLRecord :=
  let url_1 := { url with username := (utf8PercentEncodeSpec username PercentEncodeSet.userinfo) }
  url_1

/-- Compiled from `url.bs`:L3374 (`#set-the-password`). -/
def setPassword (url : URLRecord) (password : String) : URLRecord :=
  let url_1 := { url with password := (utf8PercentEncodeSpec password PercentEncodeSet.userinfo) }
  url_1

/-- Compiled from `url.bs`:L4039 (`#usernameSetter`). -/
def setUsernameAttr (u0 : URLRecord) (newValue : String) : URLRecord :=
  if cannotHaveUsernamePasswordPort u0 then
    u0
  else
    let u0_1 := (setUsername u0 newValue)
    u0_1

/-- Compiled from `url.bs`:L4055 (`#passwordSetter`). -/
def setPasswordAttr (u0 : URLRecord) (newValue : String) : URLRecord :=
  if cannotHaveUsernamePasswordPort u0 then
    u0
  else
    let u0_1 := (setPassword u0 newValue)
    u0_1

/-- Compiled from `url.bs`:L1084 (`#valid-domain-string`). -/
def ValidDomainString (s : String) : Prop :=
  isValidDomain s = true

/-- Compiled from `url.bs`:L1087 (`#valid-ipv4-address-string`). -/
def ValidIPv4AddressString (s : String) : Prop :=
  ∃ parts1 : List String, parts1.length = 4 ∧ (∀ p2 ∈ parts1, Bikeshed2Lean.isShortestRadixInRange 10 0 255 p2 = true) ∧ s = String.ofList (List.intercalate ['.'] (parts1.map String.toList))

/-- Compiled from `url.bs`:L1114 (`#valid-ipv6-piece-string`). -/
def ValidIPv6PieceString (s : String) : Prop :=
  Bikeshed2Lean.isShortestRadixInRange 16 0 65535 s = true

/-- Compiled from `url.bs`:L1111 (`#valid-ipv6-pieces-string`). -/
def ValidIPv6PiecesString (measure : Nat) (s : String) : Prop :=
  measure ≥ 1 ∧ ∃ parts3 : List String, parts3.length = measure ∧ (∀ p4 ∈ parts3, ValidIPv6PieceString p4) ∧ s = String.ofList (List.intercalate [':'] (parts3.map String.toList))

/-- Compiled from `url.bs`:L1103 (`#valid-ipv6-pieces-and-ipv4-string`). -/
def ValidIPv6PiecesAndIPv4String (measure : Nat) (s : String) : Prop :=
  (measure ≥ 3 ∧ ∃ (s5 : String) (s6 : String), ValidIPv6PiecesString (measure - 2) s5 ∧ (ValidIPv4AddressString s6) ∧ s = s5 ++ ":" ++ s6) ∨ (measure = 2 ∧ ValidIPv4AddressString s)

/-- Compiled from `url.bs`:L1091 (`#valid-ipv6-address-string`). -/
def ValidIPv6AddressString (s : String) : Prop :=
  (ValidIPv6PiecesString 8 s) ∨ (ValidIPv6PiecesAndIPv4String 8 s) ∨ (∃ (pre7 : String) (post8 : String) (n9 : Nat) (n10 : Nat), n9 + n10 ≤ 7 ∧ ((pre7 = "" ∧ n9 = 0) ∨ ValidIPv6PiecesString n9 pre7) ∧ ((post8 = "" ∧ n10 = 0) ∨ (ValidIPv6PiecesString n10 post8) ∨ (ValidIPv6PiecesAndIPv4String n10 post8)) ∧ s = pre7 ++ "::" ++ post8)

/-- Compiled from `url.bs`:L1053 (`#valid-host-string`). -/
def ValidHostString (s : String) : Prop :=
  (ValidDomainString s) ∨ (ValidIPv4AddressString s) ∨ (∃ (s11 : String), (ValidIPv6AddressString s11) ∧ s = "[" ++ s11 ++ "]")

/-- Compiled from `url.bs`:L1126 (`#valid-opaque-host-string`). -/
def ValidOpaqueHostString (s : String) : Prop :=
  (isURLUnitsList isForbiddenHostCP s.toList = true ∧ s ≠ "") ∨ (∃ (s12 : String), (ValidIPv6AddressString s12) ∧ s = "[" ++ s12 ++ "]")

/-- Compiled from `url.bs`:L2231 (`#url-scheme-string`). -/
def URLSchemeString (s : String) : Prop :=
  ∃ (s13 : String) (s15 : String), (∃ ch14 : Char, s13 = String.singleton ch14 ∧ (Infra.isASCIIAlpha ch14) = true) ∧ (∀ c ∈ s15.toList, (Infra.isASCIIAlphanumeric c || c == '+' || c == '-' || c == '.') = true) ∧ s = s13 ++ s15

/-- Invariant compiled from `url.bs`:L1928. -/
def URLRecord.Invariant (u : URLRecord) : Prop :=
  URLSchemeString u.scheme.val ∧ Infra.asciiLowercase u.scheme.val = u.scheme.val ∧ (cannotHaveUsernamePasswordPort u = true → u.username.val = "" ∧ u.password.val = "") ∧ Option.elim u.host True Host.Invariant ∧ (URLRecord.isSpecial u = true → u.host.isSome = true ∧ (∀ _v, u.host ≠ some (.opaque _v)) ∧ (u.host = some .empty → u.scheme.val = "file")) ∧ (URLRecord.isNotSpecial u = true → (∀ _v, u.host ≠ some (.domain _v)) ∧ (∀ _v, u.host ≠ some (.ipv4 _v))) ∧ (u.port.isSome = true → URLRecord.opaquePath u = false ∧ cannotHaveUsernamePasswordPort u = false ∧ u.port ≠ defaultPort u.scheme) ∧ (URLRecord.isSpecial u = true → URLPath.isList u.path = true) ∧ (URLRecord.opaquePath u = true → u.host = none ∧ u.username.val = "" ∧ u.password.val = "" ∧ u.port = none)

/-- Compiled from `url.bs`:L2185 (`#shorten-a-urls-path`). -/
def URLRecord.shortenPath (url : URLRecord) (_h_assert_1 : URLRecord.opaquePath url = false) : URLRecord :=
  match _h_sum_1 : url.path with
  | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))
  | .list path =>
    if (Bikeshed2Lean.isIdentical (url.scheme.val) ("file")) && (Bikeshed2Lean.isIdentical ((Infra.listSize path)) (1)) && (isNormalizedWindowsDriveLetter ((path[0]!)).val) then
      url
    else
      let path_2 := (Infra.listRemove path (fun _i _ => _i == path.length - 1)).2
      let url_3 := { url with path := .list path_2 }
      url_3

theorem URLRecord.shortenPath_preserves_opaquePath (url : URLRecord) (h_assert_1 : URLRecord.opaquePath url = false) :
    URLRecord.opaquePath (URLRecord.shortenPath url h_assert_1) = false := by
  have _h_pre := h_assert_1
  unfold URLRecord.shortenPath
  repeat (first | (focus (simp_all +zetaDelta; done)) | (focus (simp_all +zetaDelta [URLRecord.opaquePath]; done)) | (focus split))

/-- State enum for `basicURLParserFull` (`url.bs`:L2428). -/
inductive URLParserState where
  | schemeStart
  | scheme
  | noScheme
  | specialRelativeOrAuthority
  | pathOrAuthority
  | relative
  | relativeSlash
  | specialAuthoritySlashes
  | specialAuthorityIgnoreSlashes
  | authority
  | host
  | hostname
  | port
  | file
  | fileSlash
  | fileHost
  | pathStart
  | path
  | opaquePath
  | query
  | fragment
  deriving DecidableEq, Repr, Inhabited

instance : Bikeshed2Lean.ValueIdentity URLParserState where

def URLParserState.rank : URLParserState → Nat
  | .schemeStart => 21
  | .scheme => 20
  | .noScheme => 19
  | .specialRelativeOrAuthority => 18
  | .pathOrAuthority => 15
  | .relative => 17
  | .relativeSlash => 16
  | .specialAuthoritySlashes => 16
  | .specialAuthorityIgnoreSlashes => 15
  | .authority => 14
  | .host => 13
  | .hostname => 13
  | .port => 11
  | .file => 17
  | .fileSlash => 16
  | .fileHost => 12
  | .pathStart => 10
  | .path => 9
  | .opaquePath => 9
  | .query => 8
  | .fragment => 7

structure URLParserEnv where
  encoding : Encoding.Encoding := Encoding.utf8
  url : URLRecord := ({} : URLRecord)
  buffer : String := ""
  atSignSeen : Bool := false
  insideBrackets : Bool := false
  passwordTokenSeen : Bool := false
  deriving Repr

def basicURLParserFullWith_stateAssert (base : Option URLRecord) : URLParserState → URLParserEnv → Prop
  | .scheme, env => Infra.isASCIIString env.buffer = true
  | .relative, _ => base.isSome = true ∧ (base.getD default).scheme.val ≠ "file" ∧ URLRecord.opaquePath (base.getD default) = false
  | .host, env => URLRecord.opaquePath env.url = false
  | .hostname, env => URLRecord.opaquePath env.url = false
  | .fileSlash, env => URLRecord.opaquePath env.url = false
  | .pathStart, env => URLRecord.opaquePath env.url = false
  | .path, env => URLRecord.opaquePath env.url = false ∧ Infra.isASCIIString env.buffer = true
  | .opaquePath, env => URLRecord.opaquePath env.url = true
  | _, _ => True

def basicURLParserFullWith_inv (base : Option URLRecord) (st : URLParserState) (env : URLParserEnv) : Prop :=
  Option.elim base True URLRecord.Invariant ∧ basicURLParserFullWith_stateAssert base st env

def basicURLParserFullWith_initPre (base : Option URLRecord) (url : Option URLRecord) (stateOverride : Option URLParserState) (st : URLParserState) (env : URLParserEnv) : Prop :=
  basicURLParserFullWith_inv base st env ∧ Option.elim url True URLRecord.Invariant ∧ (stateOverride = none ∨ stateOverride = some URLParserState.schemeStart ∨ stateOverride = some URLParserState.host ∨ stateOverride = some URLParserState.hostname ∨ stateOverride = some URLParserState.port ∨ stateOverride = some URLParserState.pathStart ∨ stateOverride = some URLParserState.query ∨ stateOverride = some URLParserState.fragment) ∧ ((stateOverride = none) → (url = none)) ∧ st = (stateOverride.getD URLParserState.schemeStart) ∧ env.url = url.getD ({} : URLRecord) ∧ env.buffer = "" ∧ env.atSignSeen = false ∧ env.insideBrackets = false ∧ env.passwordTokenSeen = false

def basicURLParserFullWith_step_schemeStart (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (_hinv : basicURLParserFullWith_inv base .schemeStart env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if _h_if_1 : ((match c with | some _ch => Infra.isASCIIAlpha _ch | none => false)) then do
    let env_2 := { env with buffer := (env.buffer.push ((Infra.asciiLowerChar (c.getD '\x00')))) }
    Bikeshed2Lean.setEnv env_2
    Bikeshed2Lean.setState URLParserState.scheme
  else do
    if _h_if_3 : (stateOverride.isNone) then do
      Bikeshed2Lean.setState URLParserState.noScheme
      Bikeshed2Lean.decreasePointer (1)
    else do
      Bikeshed2Lean.MonadParse.fail

theorem basicURLParserFullWith_step_schemeStart_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .schemeStart (basicURLParserFullWith_step_schemeStart base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_schemeStart
  spec_advances

def basicURLParserFullWith_step_scheme (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .scheme env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let _rem ← Bikeshed2Lean.remaining
  have _h_ro_inv_base : Option.elim base True URLRecord.Invariant := hinv.1
  have _h_sa_1 : Infra.isASCIIString env.buffer = true := hinv.2
  if _h_if_4 : ((match c with | some _ch => Infra.isASCIIAlphanumeric _ch | none => false) || (Bikeshed2Lean.isIdentical (c) ((some ('+')))) || (Bikeshed2Lean.isIdentical (c) ((some ('-')))) || (Bikeshed2Lean.isIdentical (c) ((some ('.'))))) then do
    let env_5 := { env with buffer := (env.buffer.push ((Infra.asciiLowerChar (c.getD '\x00')))) }
    Bikeshed2Lean.setEnv env_5
  else do
    if _h_if_6 : ((Bikeshed2Lean.isIdentical (c) ((some (':'))))) then do
      if _h_if_7 : (stateOverride.isSome) then do
        if _h_if_8 : ((isSpecialScheme env.url.scheme) && (!(isSpecialScheme ⟨env.buffer, _h_sa_1⟩))) then do
          Bikeshed2Lean.finish
        else do
          pure ()
        if _h_if_9 : ((!(isSpecialScheme env.url.scheme)) && (isSpecialScheme ⟨env.buffer, _h_sa_1⟩)) then do
          Bikeshed2Lean.finish
        else do
          pure ()
        if _h_if_10 : (((URLRecord.includesCredentials env.url) || (env.url.port.isSome)) && (Bikeshed2Lean.isIdentical (env.buffer) ("file"))) then do
          Bikeshed2Lean.finish
        else do
          pure ()
        if _h_if_11 : ((Bikeshed2Lean.isIdentical (env.url.scheme.val) ("file")) && (match env.url.host with | some .empty => true | _ => false)) then do
          Bikeshed2Lean.finish
        else do
          pure ()
      else do
        pure ()
      let env_12 := { env with url := { env.url with scheme := ⟨env.buffer, _h_sa_1⟩ } }
      Bikeshed2Lean.setEnv env_12
      let ⟨env_14, _h_join_15⟩ : { _e : URLParserEnv // _e.buffer = env_12.buffer } ←
        if _h_if_13 : (stateOverride.isSome) then do
          let ⟨env_26, _h_join_27⟩ : { _e : URLParserEnv // _e.buffer = env_12.buffer } ←
            if _h_if_25 : ((Bikeshed2Lean.isIdentical (env_12.url.port) ((defaultPort env_12.url.scheme)))) then do
              let env_29 := { env_12 with url := { env_12.url with port := none } }
              Bikeshed2Lean.setEnv env_29
              pure ⟨env_29, rfl⟩
            else do
              pure ⟨env_12, rfl⟩
          have _h_j_28 : env_26.buffer = env_12.buffer := _h_join_27
          Bikeshed2Lean.finish
        else do
          pure ⟨env_12, rfl⟩
      have _h_j_16 : env_14.buffer = env_12.buffer := _h_join_15
      let env_17 := { env_14 with buffer := "" }
      Bikeshed2Lean.setEnv env_17
      if _h_if_18 : ((Bikeshed2Lean.isIdentical (env_17.url.scheme.val) ("file"))) then do
        if _h_if_19 : (!((("//" : String).toList).isPrefixOf _rem)) then do
          Bikeshed2Lean.MonadParse.recordError .specialSchemeMissingFollowingSolidus
        else do
          pure ()
        Bikeshed2Lean.setState URLParserState.file
      else do
        if _h_if_20 : ((URLRecord.isSpecial env_17.url) && (base.isSome) && (Bikeshed2Lean.isIdentical ((base.getD default).scheme) (env_17.url.scheme))) then do
          have _h_assert_21 : (URLRecord.isSpecial (base.getD default)) = true := by first | (simp_all [URLRecord.isSpecial]; done) | (simp_all [URLRecord.isSpecial, URLRecord.Invariant]; done)
          Bikeshed2Lean.setState URLParserState.specialRelativeOrAuthority
        else do
          if _h_if_22 : (URLRecord.isSpecial env_17.url) then do
            Bikeshed2Lean.setState URLParserState.specialAuthoritySlashes
          else do
            if _h_if_23 : ((_rem.head? == some '/')) then do
              Bikeshed2Lean.setState URLParserState.pathOrAuthority
              Bikeshed2Lean.increasePointer (1)
            else do
              let env_24 := { env_17 with url := { env_17.url with path := (URLPath.opaque (⟨"", rfl⟩)) } }
              Bikeshed2Lean.setEnv env_24
              Bikeshed2Lean.setState URLParserState.opaquePath
    else do
      if _h_if_30 : (stateOverride.isNone) then do
        let env_31 := { env with buffer := "" }
        Bikeshed2Lean.setEnv env_31
        Bikeshed2Lean.setState URLParserState.noScheme
        Bikeshed2Lean.startOver
      else do
        Bikeshed2Lean.MonadParse.fail

theorem basicURLParserFullWith_step_scheme_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .scheme (basicURLParserFullWith_step_scheme base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_scheme
  spec_advances

def basicURLParserFullWith_step_noScheme (base : Option URLRecord) (env : URLParserEnv) (_hinv : basicURLParserFullWith_inv base .noScheme env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if _h_if_32 : ((base.isNone) || ((URLRecord.opaquePath (base.getD default)) && (!(Bikeshed2Lean.isIdentical (c) ((some ('#'))))))) then do
    Bikeshed2Lean.MonadParse.recordError .missingSchemeNonRelativeURL
    Bikeshed2Lean.MonadParse.fail
  else do
    if _h_if_33 : ((URLRecord.opaquePath (base.getD default)) && (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
      let env_34 := { env with url := { env.url with scheme := (base.getD default).scheme } }
      Bikeshed2Lean.setEnv env_34
      let env_35 := { env_34 with url := { env_34.url with path := (base.getD default).path } }
      Bikeshed2Lean.setEnv env_35
      let env_36 := { env_35 with url := { env_35.url with query := (base.getD default).query } }
      Bikeshed2Lean.setEnv env_36
      let env_37 := { env_36 with url := { env_36.url with fragment := (some ⟨"", rfl⟩) } }
      Bikeshed2Lean.setEnv env_37
      Bikeshed2Lean.setState URLParserState.fragment
    else do
      if _h_if_38 : (!(Bikeshed2Lean.isIdentical ((base.getD default).scheme.val) ("file"))) then do
        Bikeshed2Lean.setState URLParserState.relative
        Bikeshed2Lean.decreasePointer (1)
      else do
        Bikeshed2Lean.setState URLParserState.file
        Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_noScheme_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .noScheme (basicURLParserFullWith_step_noScheme base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_noScheme
  spec_advances

def basicURLParserFullWith_step_specialRelativeOrAuthority (base : Option URLRecord) (_env : URLParserEnv) (_hinv : basicURLParserFullWith_inv base .specialRelativeOrAuthority _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let _rem ← Bikeshed2Lean.remaining
  if _h_if_39 : ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) && (_rem.head? == some '/')) then do
    Bikeshed2Lean.setState URLParserState.specialAuthorityIgnoreSlashes
    Bikeshed2Lean.increasePointer (1)
  else do
    Bikeshed2Lean.MonadParse.recordError .specialSchemeMissingFollowingSolidus
    Bikeshed2Lean.setState URLParserState.relative
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_specialRelativeOrAuthority_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .specialRelativeOrAuthority (basicURLParserFullWith_step_specialRelativeOrAuthority base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_specialRelativeOrAuthority
  spec_advances

def basicURLParserFullWith_step_pathOrAuthority (base : Option URLRecord) (_env : URLParserEnv) (_hinv : basicURLParserFullWith_inv base .pathOrAuthority _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if _h_if_40 : ((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) then do
    Bikeshed2Lean.setState URLParserState.authority
  else do
    Bikeshed2Lean.setState URLParserState.path
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_pathOrAuthority_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .pathOrAuthority (basicURLParserFullWith_step_pathOrAuthority base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_pathOrAuthority
  spec_advances

def basicURLParserFullWith_step_relative (base : Option URLRecord) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .relative env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  have _h_ro_inv_base : Option.elim base True URLRecord.Invariant := hinv.1
  have _h_sa_1 : base.isSome = true := hinv.2.1
  have _h_sa_2 : (base.getD default).scheme.val ≠ "file" := hinv.2.2.1
  have _h_sa_3 : URLRecord.opaquePath (base.getD default) = false := hinv.2.2.2
  let env_41 := { env with url := { env.url with scheme := (base.getD default).scheme } }
  Bikeshed2Lean.setEnv env_41
  if _h_if_42 : ((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) then do
    Bikeshed2Lean.setState URLParserState.relativeSlash
  else do
    if _h_if_43 : ((URLRecord.isSpecial env_41.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
      Bikeshed2Lean.setState URLParserState.relativeSlash
    else do
      let env_44 := { env_41 with url := { env_41.url with username := (base.getD default).username } }
      Bikeshed2Lean.setEnv env_44
      let env_45 := { env_44 with url := { env_44.url with password := (base.getD default).password } }
      Bikeshed2Lean.setEnv env_45
      let env_46 := { env_45 with url := { env_45.url with host := (base.getD default).host } }
      Bikeshed2Lean.setEnv env_46
      let env_47 := { env_46 with url := { env_46.url with port := (base.getD default).port } }
      Bikeshed2Lean.setEnv env_47
      let env_48 := { env_47 with url := { env_47.url with path := (base.getD default).path } }
      Bikeshed2Lean.setEnv env_48
      let env_49 := { env_48 with url := { env_48.url with query := (base.getD default).query } }
      Bikeshed2Lean.setEnv env_49
      if _h_if_50 : ((Bikeshed2Lean.isIdentical (c) ((some ('?'))))) then do
        let env_51 := { env_49 with url := { env_49.url with query := (some ⟨"", rfl⟩) } }
        Bikeshed2Lean.setEnv env_51
        Bikeshed2Lean.setState URLParserState.query
      else do
        if _h_if_52 : ((Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
          let env_53 := { env_49 with url := { env_49.url with fragment := (some ⟨"", rfl⟩) } }
          Bikeshed2Lean.setEnv env_53
          Bikeshed2Lean.setState URLParserState.fragment
        else do
          if _h_if_54 : ((c.isSome)) then do
            let env_55 := { env_49 with url := { env_49.url with query := none } }
            Bikeshed2Lean.setEnv env_55
            have _h_arg_56 : URLRecord.opaquePath env_55.url = false := (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.opaquePath]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme] at *); (try simp_all +zetaDelta); done))))
            let env_57 := { env_55 with url := (URLRecord.shortenPath env_55.url _h_arg_56) }
            Bikeshed2Lean.setEnv env_57
            have _h_pres_58 : URLRecord.opaquePath env_57.url = false := URLRecord.shortenPath_preserves_opaquePath env_55.url _h_arg_56
            Bikeshed2Lean.setState URLParserState.path
            Bikeshed2Lean.decreasePointer (1)
          else do
            pure ()

theorem basicURLParserFullWith_step_relative_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .relative (basicURLParserFullWith_step_relative base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_relative
  spec_advances

def basicURLParserFullWith_step_relativeSlash (base : Option URLRecord) (env : URLParserEnv) (_hinv : basicURLParserFullWith_inv base .relativeSlash env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if _h_if_59 : ((URLRecord.isSpecial env.url) && ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
    if _h_if_60 : ((Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
    else do
      pure ()
    Bikeshed2Lean.setState URLParserState.specialAuthorityIgnoreSlashes
  else do
    if _h_if_61 : ((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) then do
      Bikeshed2Lean.setState URLParserState.authority
    else do
      let env_62 := { env with url := { env.url with username := (base.getD default).username } }
      Bikeshed2Lean.setEnv env_62
      let env_63 := { env_62 with url := { env_62.url with password := (base.getD default).password } }
      Bikeshed2Lean.setEnv env_63
      let env_64 := { env_63 with url := { env_63.url with host := (base.getD default).host } }
      Bikeshed2Lean.setEnv env_64
      let env_65 := { env_64 with url := { env_64.url with port := (base.getD default).port } }
      Bikeshed2Lean.setEnv env_65
      Bikeshed2Lean.setState URLParserState.path
      Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_relativeSlash_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .relativeSlash (basicURLParserFullWith_step_relativeSlash base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_relativeSlash
  spec_advances

def basicURLParserFullWith_step_specialAuthoritySlashes (base : Option URLRecord) (_env : URLParserEnv) (_hinv : basicURLParserFullWith_inv base .specialAuthoritySlashes _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let _rem ← Bikeshed2Lean.remaining
  if _h_if_66 : ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) && (_rem.head? == some '/')) then do
    Bikeshed2Lean.setState URLParserState.specialAuthorityIgnoreSlashes
    Bikeshed2Lean.increasePointer (1)
  else do
    Bikeshed2Lean.MonadParse.recordError .specialSchemeMissingFollowingSolidus
    Bikeshed2Lean.setState URLParserState.specialAuthorityIgnoreSlashes
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_specialAuthoritySlashes_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .specialAuthoritySlashes (basicURLParserFullWith_step_specialAuthoritySlashes base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_specialAuthoritySlashes
  spec_advances

def basicURLParserFullWith_step_specialAuthorityIgnoreSlashes (base : Option URLRecord) (_env : URLParserEnv) (_hinv : basicURLParserFullWith_inv base .specialAuthorityIgnoreSlashes _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if _h_if_67 : ((!(Bikeshed2Lean.isIdentical (c) ((some ('/'))))) && (!(Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
    Bikeshed2Lean.setState URLParserState.authority
    Bikeshed2Lean.decreasePointer (1)
  else do
    Bikeshed2Lean.MonadParse.recordError .specialSchemeMissingFollowingSolidus

theorem basicURLParserFullWith_step_specialAuthorityIgnoreSlashes_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .specialAuthorityIgnoreSlashes (basicURLParserFullWith_step_specialAuthorityIgnoreSlashes base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_specialAuthorityIgnoreSlashes
  spec_advances

def basicURLParserFullWith_step_authority (base : Option URLRecord) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .authority env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  have _h_ro_inv_base : Option.elim base True URLRecord.Invariant := hinv.1
  if _h_if_68 : ((Bikeshed2Lean.isIdentical (c) ((some ('@'))))) then do
    Bikeshed2Lean.MonadParse.recordError .invalidCredentials
    let ⟨env_70, _h_join_71⟩ : { _e : URLParserEnv // _e.url = env.url } ←
      if _h_if_69 : ((Bikeshed2Lean.isIdentical (env.atSignSeen) (true))) then do
        let env_76 := { env with buffer := (("%40") ++ env.buffer) }
        Bikeshed2Lean.setEnv env_76
        pure ⟨env_76, rfl⟩
      else do
        pure ⟨env, rfl⟩
    have _h_j_72 : env_70.url = env.url := _h_join_71
    let env_73 := { env_70 with atSignSeen := true }
    Bikeshed2Lean.setEnv env_73
    Bikeshed2Lean.forEachStepM (env_73.buffer.toList) (fun codePoint => do
      let env ← Bikeshed2Lean.getEnv
      if (Bikeshed2Lean.isIdentical (codePoint) (':')) && (Bikeshed2Lean.isIdentical (env.passwordTokenSeen) (false)) then do
        Bikeshed2Lean.modifyEnv fun env => { env with passwordTokenSeen := true }
        pure (Bikeshed2Lean.LoopStep.next ())
      else do
        let encodedCodePoints ← pure ((utf8PercentEncodeScalar codePoint PercentEncodeSet.userinfo))
        if (Bikeshed2Lean.isIdentical (env.passwordTokenSeen) (true)) then do
          Bikeshed2Lean.modifyEnv fun env => { env with url := { env.url with password := ⟨(env.url.password).val ++ (encodedCodePoints).val, by have _h1 := (env.url.password).valid; have _h2 := (encodedCodePoints).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at _h1 _h2 ⊢; exact ⟨_h1, _h2⟩⟩ } }
          pure (Bikeshed2Lean.LoopStep.next ())
        else do
          Bikeshed2Lean.modifyEnv fun env => { env with url := { env.url with username := ⟨(env.url.username).val ++ (encodedCodePoints).val, by have _h1 := (env.url.username).valid; have _h2 := (encodedCodePoints).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at _h1 _h2 ⊢; exact ⟨_h1, _h2⟩⟩ } }
          pure (Bikeshed2Lean.LoopStep.next ())
    )
    let env_74 ← Bikeshed2Lean.getEnv
    let env_75 := { env_74 with buffer := "" }
    Bikeshed2Lean.setEnv env_75
  else do
    if _h_if_77 : (((c.isNone) || (Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('?')))) || (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) || ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
      if _h_if_78 : ((Bikeshed2Lean.isIdentical (env.atSignSeen) (true)) && (Bikeshed2Lean.isIdentical (env.buffer) (""))) then do
        Bikeshed2Lean.MonadParse.recordError .hostMissing
        Bikeshed2Lean.MonadParse.fail
      else do
        pure ()
      Bikeshed2Lean.decreasePointer (((Infra.stringCodePointLength env.buffer) + 1))
      let env_79 := { env with buffer := "" }
      Bikeshed2Lean.setEnv env_79
      Bikeshed2Lean.setState URLParserState.host
    else do
      let env_80 := { env with buffer := (env.buffer.push ((c.getD '\x00'))) }
      Bikeshed2Lean.setEnv env_80

theorem basicURLParserFullWith_step_authority_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .authority (basicURLParserFullWith_step_authority base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_authority
  spec_advances

def basicURLParserFullWith_step_host (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (_hinv : basicURLParserFullWith_inv base .host env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if _h_if_81 : ((stateOverride.isSome) && (Bikeshed2Lean.isIdentical (env.url.scheme.val) ("file"))) then do
    Bikeshed2Lean.decreasePointer (1)
    Bikeshed2Lean.setState URLParserState.fileHost
  else do
    if _h_if_82 : ((Bikeshed2Lean.isIdentical (c) ((some (':')))) && (Bikeshed2Lean.isIdentical (env.insideBrackets) (false))) then do
      if _h_if_83 : ((Bikeshed2Lean.isIdentical (env.buffer) (""))) then do
        Bikeshed2Lean.MonadParse.recordError .hostMissing
        Bikeshed2Lean.MonadParse.fail
      else do
        pure ()
      if _h_if_84 : ((stateOverride.isSome) && (Bikeshed2Lean.isIdentical (stateOverride) ((some URLParserState.hostname)))) then do
        Bikeshed2Lean.MonadParse.fail
      else do
        pure ()
      let pRes_85 ← pure ((hostFn env.buffer (URLRecord.isNotSpecial env.url)))
      Bikeshed2Lean.recordErrors pRes_85.errors
      match pRes_85.value with
      | none => Bikeshed2Lean.MonadParse.fail
      | some host => do
        let env_86 := { env with url := { env.url with host := (some (host)) } }
        Bikeshed2Lean.setEnv env_86
        let env_87 := { env_86 with buffer := "" }
        Bikeshed2Lean.setEnv env_87
        Bikeshed2Lean.setState URLParserState.port
    else do
      if _h_if_88 : (((c.isNone) || (Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('?')))) || (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) || ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
        Bikeshed2Lean.decreasePointer (1)
        if _h_if_89 : ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (env.buffer) (""))) then do
          Bikeshed2Lean.MonadParse.recordError .hostMissing
          Bikeshed2Lean.MonadParse.fail
        else do
          if _h_if_90 : ((stateOverride.isSome) && (Bikeshed2Lean.isIdentical (env.buffer) ("")) && ((URLRecord.includesCredentials env.url) || (env.url.port.isSome))) then do
            Bikeshed2Lean.MonadParse.fail
          else do
            pure ()
        let pRes_91 ← pure ((hostFn env.buffer (URLRecord.isNotSpecial env.url)))
        Bikeshed2Lean.recordErrors pRes_91.errors
        match pRes_91.value with
        | none => Bikeshed2Lean.MonadParse.fail
        | some host => do
          let env_92 := { env with url := { env.url with host := (some (host)) } }
          Bikeshed2Lean.setEnv env_92
          let env_93 := { env_92 with buffer := "" }
          Bikeshed2Lean.setEnv env_93
          Bikeshed2Lean.setState URLParserState.pathStart
          if _h_if_94 : (stateOverride.isSome) then do
            Bikeshed2Lean.finish
          else do
            pure ()
      else do
        let ⟨env_96, _h_join_97⟩ : { _e : URLParserEnv // _e.url = env.url ∧ (_e.insideBrackets = true ∨ ¬(((Bikeshed2Lean.isIdentical (c) ((some ('['))))) = true)) } ←
          if _h_if_95 : ((Bikeshed2Lean.isIdentical (c) ((some ('['))))) then do
            let env_107 := { env with insideBrackets := true }
            Bikeshed2Lean.setEnv env_107
            pure ⟨env_107, ⟨rfl, Or.inl rfl⟩⟩
          else do
            pure ⟨env, ⟨rfl, Or.inr _h_if_95⟩⟩
        have _h_j_98 : env_96.url = env.url := _h_join_97.1
        have _h_j_99 : (env_96.insideBrackets = true ∨ ¬(((Bikeshed2Lean.isIdentical (c) ((some ('['))))) = true)) := _h_join_97.2
        let ⟨env_101, _h_join_102⟩ : { _e : URLParserEnv // _e.url = env_96.url ∧ (_e.insideBrackets = false ∨ ¬(((Bikeshed2Lean.isIdentical (c) ((some (']'))))) = true)) } ←
          if _h_if_100 : ((Bikeshed2Lean.isIdentical (c) ((some (']'))))) then do
            let env_106 := { env_96 with insideBrackets := false }
            Bikeshed2Lean.setEnv env_106
            pure ⟨env_106, ⟨rfl, Or.inl rfl⟩⟩
          else do
            pure ⟨env_96, ⟨rfl, Or.inr _h_if_100⟩⟩
        have _h_j_103 : env_101.url = env_96.url := _h_join_102.1
        have _h_j_104 : (env_101.insideBrackets = false ∨ ¬(((Bikeshed2Lean.isIdentical (c) ((some (']'))))) = true)) := _h_join_102.2
        let env_105 := { env_101 with buffer := (env_101.buffer.push ((c.getD '\x00'))) }
        Bikeshed2Lean.setEnv env_105

theorem basicURLParserFullWith_step_host_advances (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .host env) : Bikeshed2Lean.AdvancesAtMost URLParserState.rank 13 (basicURLParserFullWith_step_host hostFn base stateOverride env hinv) := by
  unfold basicURLParserFullWith_step_host
  spec_advances

theorem basicURLParserFullWith_step_host_progress (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .host (basicURLParserFullWith_step_host hostFn base stateOverride) := by
  exact Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost URLParserState.rank (basicURLParserFullWith_inv base) .host (basicURLParserFullWith_step_host hostFn base stateOverride) (fun env hinv => basicURLParserFullWith_step_host_advances hostFn base stateOverride env hinv)

def basicURLParserFullWith_step_hostname (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .hostname env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit :=
  basicURLParserFullWith_step_host hostFn base stateOverride env hinv

theorem basicURLParserFullWith_step_hostname_progress (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .hostname (basicURLParserFullWith_step_hostname hostFn base stateOverride) := by
  exact Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost URLParserState.rank (basicURLParserFullWith_inv base) .hostname (basicURLParserFullWith_step_hostname hostFn base stateOverride) (fun env hinv => basicURLParserFullWith_step_host_advances hostFn base stateOverride env hinv)

def basicURLParserFullWith_step_port (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (_hinv : basicURLParserFullWith_inv base .port env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if _h_if_108 : ((match c with | some _ch => Infra.isASCIIDigit _ch | none => false)) then do
    let env_109 := { env with buffer := (env.buffer.push ((c.getD '\x00'))) }
    Bikeshed2Lean.setEnv env_109
  else do
    if _h_if_110 : (((c.isNone) || (Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('?')))) || (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) || ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) || (stateOverride.isSome)) then do
      if _h_if_111 : (!(Bikeshed2Lean.isIdentical (env.buffer) (""))) then do
        let port := (Bikeshed2Lean.parseRadixNat 10 env.buffer.toList)
        if _h_if_114 : ((port ≥ 65536)) then do
          Bikeshed2Lean.MonadParse.recordError .portOutOfRange
          Bikeshed2Lean.MonadParse.fail
        else do
          pure ()
        let env_115 := { env with url := { env.url with port := (if (Bikeshed2Lean.isIdentical ((some (UInt16.ofNat port))) ((defaultPort env.url.scheme))) then none else (some (UInt16.ofNat port))) } }
        Bikeshed2Lean.setEnv env_115
        let env_116 := { env_115 with buffer := "" }
        Bikeshed2Lean.setEnv env_116
        if _h_if_117 : (stateOverride.isSome) then do
          Bikeshed2Lean.finish
        else do
          pure ()
      else do
        pure ()
      if _h_if_113 : (stateOverride.isSome) then do
        Bikeshed2Lean.MonadParse.fail
      else do
        pure ()
      Bikeshed2Lean.setState URLParserState.pathStart
      Bikeshed2Lean.decreasePointer (1)
    else do
      Bikeshed2Lean.MonadParse.recordError .portInvalid
      Bikeshed2Lean.MonadParse.fail

theorem basicURLParserFullWith_step_port_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .port (basicURLParserFullWith_step_port base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_port
  spec_advances

def basicURLParserFullWith_step_file (base : Option URLRecord) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .file env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let _ms ← Bikeshed2Lean.getMachineState
  have _h_ro_inv_base : Option.elim base True URLRecord.Invariant := hinv.1
  let env_118 := { env with url := { env.url with scheme := ⟨"file", rfl⟩ } }
  Bikeshed2Lean.setEnv env_118
  let env_119 := { env_118 with url := { env_118.url with host := URL.Host.empty } }
  Bikeshed2Lean.setEnv env_119
  if _h_if_120 : ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
    if _h_if_121 : ((Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
    else do
      pure ()
    Bikeshed2Lean.setState URLParserState.fileSlash
  else do
    if _h_if_122 : ((base.isSome) && (Bikeshed2Lean.isIdentical ((base.getD default).scheme.val) ("file"))) then do
      let env_123 := { env_119 with url := { env_119.url with host := (base.getD default).host } }
      Bikeshed2Lean.setEnv env_123
      let env_124 := { env_123 with url := { env_123.url with path := (base.getD default).path } }
      Bikeshed2Lean.setEnv env_124
      let env_125 := { env_124 with url := { env_124.url with query := (base.getD default).query } }
      Bikeshed2Lean.setEnv env_125
      if _h_if_126 : ((Bikeshed2Lean.isIdentical (c) ((some ('?'))))) then do
        let env_127 := { env_125 with url := { env_125.url with query := (some ⟨"", rfl⟩) } }
        Bikeshed2Lean.setEnv env_127
        Bikeshed2Lean.setState URLParserState.query
      else do
        if _h_if_128 : ((Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
          let env_129 := { env_125 with url := { env_125.url with fragment := (some ⟨"", rfl⟩) } }
          Bikeshed2Lean.setEnv env_129
          Bikeshed2Lean.setState URLParserState.fragment
        else do
          if _h_if_130 : ((c.isSome)) then do
            let env_131 := { env_125 with url := { env_125.url with query := none } }
            Bikeshed2Lean.setEnv env_131
            if _h_if_132 : (!(startsWithWindowsDriveLetter (Infra.codePointSubstringToEnd (_ms.pointer.toNat) (String.ofList _ms.input)))) then do
              have _h_arg_134 : URLRecord.opaquePath env_131.url = false := (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.opaquePath]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme] at *); (try simp_all +zetaDelta); done))))
              let env_135 := { env_131 with url := (URLRecord.shortenPath env_131.url _h_arg_134) }
              Bikeshed2Lean.setEnv env_135
              have _h_pres_136 : URLRecord.opaquePath env_135.url = false := URLRecord.shortenPath_preserves_opaquePath env_131.url _h_arg_134
            else do
              Bikeshed2Lean.MonadParse.recordError .fileInvalidWindowsDriveLetter
              let env_137 := { env_131 with url := { env_131.url with path := .list [] } }
              Bikeshed2Lean.setEnv env_137
            Bikeshed2Lean.setState URLParserState.path
            Bikeshed2Lean.decreasePointer (1)
          else do
            pure ()
    else do
      Bikeshed2Lean.setState URLParserState.path
      Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_file_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .file (basicURLParserFullWith_step_file base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_file
  spec_advances

def basicURLParserFullWith_step_fileSlash (base : Option URLRecord) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .fileSlash env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let _ms ← Bikeshed2Lean.getMachineState
  have _h_ro_inv_base : Option.elim base True URLRecord.Invariant := hinv.1
  have _h_sa_1 : URLRecord.opaquePath env.url = false := hinv.2
  if _h_if_138 : ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
    if _h_if_139 : ((Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
    else do
      pure ()
    Bikeshed2Lean.setState URLParserState.fileHost
  else do
    if _h_if_140 : ((base.isSome) && (Bikeshed2Lean.isIdentical ((base.getD default).scheme.val) ("file"))) then do
      let env_144 := { env with url := { env.url with host := (base.getD default).host } }
      Bikeshed2Lean.setEnv env_144
      if _h_if_145 : ((!(startsWithWindowsDriveLetter (Infra.codePointSubstringToEnd (_ms.pointer.toNat) (String.ofList _ms.input)))) && (((match _h_sum : (base.getD default).path with | .list _ps => _ps | .opaque _ => False.elim (by cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))).length) > 0) && (isNormalizedWindowsDriveLetter (((match _h_sum : (base.getD default).path with | .list _ps => _ps | .opaque _ => False.elim (by cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done)))[0]!)).val)) then do
        let env_147 := { env_144 with url := { env_144.url with path := (match _h_sum_146 : env_144.url.path with | .list _ps => .list (Infra.listAppend _ps (((match _h_sum : (base.getD default).path with | .list _ps => _ps | .opaque _ => False.elim (by cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done)))[0]!))) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
        Bikeshed2Lean.setEnv env_147
      else do
        pure ()
    else do
      pure ()
    Bikeshed2Lean.setState URLParserState.path
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_fileSlash_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .fileSlash (basicURLParserFullWith_step_fileSlash base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_fileSlash
  spec_advances

def basicURLParserFullWith_step_fileHost (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .fileHost env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  have _h_ro_inv_base : Option.elim base True URLRecord.Invariant := hinv.1
  if _h_if_148 : ((c.isNone) || (Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('\\')))) || (Bikeshed2Lean.isIdentical (c) ((some ('?')))) || (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
    Bikeshed2Lean.decreasePointer (1)
    if _h_if_149 : ((stateOverride.isNone) && (isWindowsDriveLetter env.buffer)) then do
      Bikeshed2Lean.MonadParse.recordError .fileInvalidWindowsDriveLetterHost
      Bikeshed2Lean.setState URLParserState.path
    else do
      if _h_if_150 : ((Bikeshed2Lean.isIdentical (env.buffer) (""))) then do
        let env_151 := { env with url := { env.url with host := URL.Host.empty } }
        Bikeshed2Lean.setEnv env_151
        if _h_if_152 : (stateOverride.isSome) then do
          Bikeshed2Lean.finish
        else do
          pure ()
        Bikeshed2Lean.setState URLParserState.pathStart
      else do
        let pRes_153 ← pure ((hostFn env.buffer (URLRecord.isNotSpecial env.url)))
        Bikeshed2Lean.recordErrors pRes_153.errors
        match pRes_153.value with
        | none => Bikeshed2Lean.MonadParse.fail
        | some host => do
          let host_154 ← if (Bikeshed2Lean.isIdentical (host) ((URL.Domain.mk ⟨"localhost", rfl⟩ (by decide)))) then pure (URL.Host.empty) else pure host
          let env_155 := { env with url := { env.url with host := (some (host_154)) } }
          Bikeshed2Lean.setEnv env_155
          if _h_if_156 : (stateOverride.isSome) then do
            Bikeshed2Lean.finish
          else do
            pure ()
          let env_157 := { env_155 with buffer := "" }
          Bikeshed2Lean.setEnv env_157
          Bikeshed2Lean.setState URLParserState.pathStart
  else do
    let env_158 := { env with buffer := (env.buffer.push ((c.getD '\x00'))) }
    Bikeshed2Lean.setEnv env_158

theorem basicURLParserFullWith_step_fileHost_progress (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .fileHost (basicURLParserFullWith_step_fileHost hostFn base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_fileHost
  spec_advances

def basicURLParserFullWith_step_pathStart (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .pathStart env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  have _h_ro_inv_base : Option.elim base True URLRecord.Invariant := hinv.1
  have _h_sa_1 : URLRecord.opaquePath env.url = false := hinv.2
  if _h_if_159 : (URLRecord.isSpecial env.url) then do
    if _h_if_160 : ((Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
    else do
      pure ()
    Bikeshed2Lean.setState URLParserState.path
    if _h_if_161 : ((!(Bikeshed2Lean.isIdentical (c) ((some ('/'))))) && (!(Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
      Bikeshed2Lean.decreasePointer (1)
    else do
      pure ()
  else do
    if _h_if_162 : ((stateOverride.isNone) && (Bikeshed2Lean.isIdentical (c) ((some ('?'))))) then do
      let env_163 := { env with url := { env.url with query := (some ⟨"", rfl⟩) } }
      Bikeshed2Lean.setEnv env_163
      Bikeshed2Lean.setState URLParserState.query
    else do
      if _h_if_164 : ((stateOverride.isNone) && (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
        let env_165 := { env with url := { env.url with fragment := (some ⟨"", rfl⟩) } }
        Bikeshed2Lean.setEnv env_165
        Bikeshed2Lean.setState URLParserState.fragment
      else do
        if _h_if_166 : ((c.isSome)) then do
          Bikeshed2Lean.setState URLParserState.path
          if _h_if_167 : (!(Bikeshed2Lean.isIdentical (c) ((some ('/'))))) then do
            Bikeshed2Lean.decreasePointer (1)
          else do
            pure ()
        else do
          if _h_if_168 : ((stateOverride.isSome) && (env.url.host.isNone)) then do
            let env_170 := { env with url := { env.url with path := (match _h_sum_169 : env.url.path with | .list _ps => .list (Infra.listAppend _ps (⟨"", rfl⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
            Bikeshed2Lean.setEnv env_170
          else do
            pure ()

theorem basicURLParserFullWith_step_pathStart_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .pathStart (basicURLParserFullWith_step_pathStart base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_pathStart
  spec_advances

def basicURLParserFullWith_step_path (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .path env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let _rem ← Bikeshed2Lean.remaining
  have _h_ro_inv_base : Option.elim base True URLRecord.Invariant := hinv.1
  have _h_sa_1 : URLRecord.opaquePath env.url = false := hinv.2.1
  have _h_sa_2 : Infra.isASCIIString env.buffer = true := hinv.2.2
  if _h_if_171 : (((c.isNone) || (Bikeshed2Lean.isIdentical (c) ((some ('/'))))) || ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) || ((stateOverride.isNone) && ((Bikeshed2Lean.isIdentical (c) ((some ('?')))) || (Bikeshed2Lean.isIdentical (c) ((some ('#'))))))) then do
    if _h_if_172 : ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
    else do
      pure ()
    let ⟨env_174, _h_join_175⟩ : { _e : URLParserEnv // Infra.isASCIIString _e.buffer = true ∧ URLRecord.opaquePath _e.url = false } ←
      if _h_if_173 : (isDoubleDotSegment ⟨env.buffer, _h_sa_2⟩) then do
        have _h_arg_187 : URLRecord.opaquePath env.url = false := (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.opaquePath]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme] at *); (try simp_all +zetaDelta); done))))
        let env_188 := { env with url := (URLRecord.shortenPath env.url _h_arg_187) }
        Bikeshed2Lean.setEnv env_188
        have _h_pres_189 : URLRecord.opaquePath env_188.url = false := URLRecord.shortenPath_preserves_opaquePath env.url _h_arg_187
        if _h_if_190 : (!((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) && !((URLRecord.isSpecial env_188.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
          let env_192 := { env_188 with url := { env_188.url with path := (match _h_sum_191 : env_188.url.path with | .list _ps => .list (Infra.listAppend _ps (⟨"", rfl⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
          Bikeshed2Lean.setEnv env_192
          pure ⟨env_192, ⟨_h_sa_2, (by first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dsimp only [env_192, URLRecord.opaquePath]; (try clear env_192); split <;> (first | (simp_all; done) | (exfalso; simp_all; done) | (exfalso; simp_all [URLRecord.opaquePath]; done) | (simp_all [URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done))))⟩⟩
        else do
          pure ⟨env_188, ⟨_h_sa_2, _h_pres_189⟩⟩
      else do
        if _h_if_193 : ((isSingleDotSegment ⟨env.buffer, _h_sa_2⟩) && (!((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) && !((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))))) then do
          let env_195 := { env with url := { env.url with path := (match _h_sum_194 : env.url.path with | .list _ps => .list (Infra.listAppend _ps (⟨"", rfl⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
          Bikeshed2Lean.setEnv env_195
          pure ⟨env_195, ⟨_h_sa_2, (by first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dsimp only [env_195, URLRecord.opaquePath]; (try clear env_195); split <;> (first | (simp_all; done) | (exfalso; simp_all; done) | (exfalso; simp_all [URLRecord.opaquePath]; done) | (simp_all [URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done))))⟩⟩
        else do
          if _h_if_196 : (!(isSingleDotSegment ⟨env.buffer, _h_sa_2⟩)) then do
            let ⟨env_198, _h_join_199⟩ : { _e : URLParserEnv // Infra.isASCIIString _e.buffer = true ∧ _e.url = env.url } ←
              if _h_if_197 : ((Bikeshed2Lean.isIdentical (env.url.scheme.val) ("file")) && ((match _h_sum : env.url.path with | .list _ps => _ps | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))).isEmpty) && (isWindowsDriveLetter env.buffer)) then do
                let env_204 := { env with buffer := String.ofList (Bikeshed2Lean.replaceAt env.buffer.toList 1 ':') }
                Bikeshed2Lean.setEnv env_204
                have _h_ref_205 : Infra.isASCIIString env_204.buffer = true := by
                  have _hv := _h_sa_2
                  dsimp only [env_204]
                  simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList, List.all_eq_true] at _hv ⊢
                  intro _c _hc
                  rcases Bikeshed2Lean.mem_replaceAt _ _ _ _hc with _hm | rfl
                  · exact _hv _c _hm
                  · decide
                pure ⟨env_204, ⟨_h_ref_205, rfl⟩⟩
              else do
                pure ⟨env, ⟨_h_sa_2, rfl⟩⟩
            have _h_j_200 : Infra.isASCIIString env_198.buffer = true := _h_join_199.1
            have _h_j_201 : env_198.url = env.url := _h_join_199.2
            let env_203 := { env_198 with url := { env_198.url with path := (match _h_sum_202 : env_198.url.path with | .list _ps => .list (Infra.listAppend _ps (⟨env_198.buffer, _h_j_200⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
            Bikeshed2Lean.setEnv env_203
            pure ⟨env_203, ⟨_h_j_200, (by first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dsimp only [env_203, URLRecord.opaquePath]; (try clear env_203); split <;> (first | (simp_all; done) | (exfalso; simp_all; done) | (exfalso; simp_all [URLRecord.opaquePath]; done) | (simp_all [URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done))))⟩⟩
          else do
            pure ⟨env, ⟨_h_sa_2, _h_sa_1⟩⟩
    have _h_j_176 : Infra.isASCIIString env_174.buffer = true := _h_join_175.1
    have _h_j_177 : URLRecord.opaquePath env_174.url = false := _h_join_175.2
    let env_178 := { env_174 with buffer := "" }
    Bikeshed2Lean.setEnv env_178
    let ⟨env_180, _h_join_181⟩ : { _e : URLParserEnv // _e.buffer = env_178.buffer ∧ URLRecord.opaquePath _e.url = false } ←
      if _h_if_179 : ((Bikeshed2Lean.isIdentical (c) ((some ('?'))))) then do
        let env_186 := { env_178 with url := { env_178.url with query := (some ⟨"", rfl⟩) } }
        Bikeshed2Lean.setEnv env_186
        Bikeshed2Lean.setState URLParserState.query
        pure ⟨env_186, ⟨rfl, (by first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dsimp only [env_186, URLRecord.opaquePath]; (try clear env_186); split <;> (first | (simp_all; done) | (exfalso; simp_all; done) | (exfalso; simp_all [URLRecord.opaquePath]; done) | (simp_all [URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done))))⟩⟩
      else do
        pure ⟨env_178, ⟨rfl, _h_j_177⟩⟩
    have _h_j_182 : env_180.buffer = env_178.buffer := _h_join_181.1
    have _h_j_183 : URLRecord.opaquePath env_180.url = false := _h_join_181.2
    if _h_if_184 : ((Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
      let env_185 := { env_180 with url := { env_180.url with fragment := (some ⟨"", rfl⟩) } }
      Bikeshed2Lean.setEnv env_185
      Bikeshed2Lean.setState URLParserState.fragment
    else do
      pure ()
  else do
    if _h_if_206 : ((!(match c with | some _ch => isURLCodePoint _ch | none => false)) && (!(Bikeshed2Lean.isIdentical (c) ((some ('%')))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
    else do
      pure ()
    if _h_if_207 : ((Bikeshed2Lean.isIdentical (c) ((some ('%')))) && (!(Bikeshed2Lean.startsWithTwo Infra.isASCIIHexDigit _rem))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
    else do
      pure ()
    let env_208 := { env with buffer := (env.buffer ++ ((utf8PercentEncodeScalar (c.getD '\x00') PercentEncodeSet.path))) }
    Bikeshed2Lean.setEnv env_208

theorem basicURLParserFullWith_step_path_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .path (basicURLParserFullWith_step_path base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_path
  spec_advances

def basicURLParserFullWith_step_opaquePath (base : Option URLRecord) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .opaquePath env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let _rem ← Bikeshed2Lean.remaining
  have _h_ro_inv_base : Option.elim base True URLRecord.Invariant := hinv.1
  have _h_sa_1 : URLRecord.opaquePath env.url = true := hinv.2
  if _h_if_209 : ((Bikeshed2Lean.isIdentical (c) ((some ('?'))))) then do
    let env_210 := { env with url := { env.url with query := (some ⟨"", rfl⟩) } }
    Bikeshed2Lean.setEnv env_210
    Bikeshed2Lean.setState URLParserState.query
  else do
    if _h_if_211 : ((Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
      let env_212 := { env with url := { env.url with fragment := (some ⟨"", rfl⟩) } }
      Bikeshed2Lean.setEnv env_212
      Bikeshed2Lean.setState URLParserState.fragment
    else do
      if _h_if_213 : ((Bikeshed2Lean.isIdentical (c) ((some (' '))))) then do
        Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
        if _h_if_214 : ((_rem.head? == some '?') || (_rem.head? == some '#')) then do
          let env_216 := { env with url := { env.url with path := (match _h_sum_215 : env.url.path with | .opaque _s => .opaque (⟨(_s).val ++ "%20", by have _hv := (_s).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at _hv ⊢; exact ⟨_hv, by decide⟩⟩) | .list _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
          Bikeshed2Lean.setEnv env_216
        else do
          let env_218 := { env with url := { env.url with path := (match _h_sum_217 : env.url.path with | .opaque _s => .opaque (⟨(_s).val.push (' '), by have _hv := (_s).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at _hv ⊢; refine ⟨_hv, ?_⟩; decide⟩) | .list _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
          Bikeshed2Lean.setEnv env_218
      else do
        if _h_if_219 : ((c.isSome)) then do
          if _h_if_220 : ((!(match c with | some _ch => isURLCodePoint _ch | none => false)) && (!(Bikeshed2Lean.isIdentical (c) ((some ('%')))))) then do
            Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
          else do
            pure ()
          if _h_if_221 : ((Bikeshed2Lean.isIdentical (c) ((some ('%')))) && (!(Bikeshed2Lean.startsWithTwo Infra.isASCIIHexDigit _rem))) then do
            Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
          else do
            pure ()
          let env_223 := { env with url := { env.url with path := (match _h_sum_222 : env.url.path with | .opaque _s => .opaque (⟨(_s).val ++ ((utf8PercentEncodeScalar (c.getD '\x00') PercentEncodeSet.c0Control)).val, by have _h1 := (_s).valid; have _h2 := ((utf8PercentEncodeScalar (c.getD '\x00') PercentEncodeSet.c0Control)).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at _h1 _h2 ⊢; exact ⟨_h1, _h2⟩⟩) | .list _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
          Bikeshed2Lean.setEnv env_223
        else do
          pure ()

theorem basicURLParserFullWith_step_opaquePath_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .opaquePath (basicURLParserFullWith_step_opaquePath base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_opaquePath
  spec_advances

def basicURLParserFullWith_step_query (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base .query env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let _rem ← Bikeshed2Lean.remaining
  have _h_ro_inv_base : Option.elim base True URLRecord.Invariant := hinv.1
  let ⟨env_225, _h_join_226⟩ : { _e : URLParserEnv // _e.url = env.url ∧ (_e.encoding = Encoding.utf8 ∨ ¬(((!(Bikeshed2Lean.isIdentical (_e.encoding) (Encoding.utf8))) && ((URLRecord.isNotSpecial _e.url) || ((Bikeshed2Lean.isIdentical (_e.url.scheme.val) ("ws")) || (Bikeshed2Lean.isIdentical (_e.url.scheme.val) ("wss"))))) = true)) } ←
    if _h_if_224 : ((!(Bikeshed2Lean.isIdentical (env.encoding) (Encoding.utf8))) && ((URLRecord.isNotSpecial env.url) || ((Bikeshed2Lean.isIdentical (env.url.scheme.val) ("ws")) || (Bikeshed2Lean.isIdentical (env.url.scheme.val) ("wss"))))) then do
      let env_238 := { env with encoding := Encoding.utf8 }
      Bikeshed2Lean.setEnv env_238
      pure ⟨env_238, ⟨rfl, Or.inl rfl⟩⟩
    else do
      pure ⟨env, ⟨rfl, Or.inr _h_if_224⟩⟩
  have _h_j_227 : env_225.url = env.url := _h_join_226.1
  have _h_j_228 : (env_225.encoding = Encoding.utf8 ∨ ¬(((!(Bikeshed2Lean.isIdentical (env_225.encoding) (Encoding.utf8))) && ((URLRecord.isNotSpecial env_225.url) || ((Bikeshed2Lean.isIdentical (env_225.url.scheme.val) ("ws")) || (Bikeshed2Lean.isIdentical (env_225.url.scheme.val) ("wss"))))) = true)) := _h_join_226.2
  if _h_if_229 : (((stateOverride.isNone) && (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) || (c.isNone)) then do
    let queryPercentEncodeSet := (if URLRecord.isSpecial env_225.url then PercentEncodeSet.specialQuery else PercentEncodeSet.query)
    let env_230 := { env_225 with url := { env_225.url with query := Bikeshed2Lean.appendOption env_225.url.query ((percentEncodeAfterEncoding env_225.encoding env_225.buffer queryPercentEncodeSet (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.isNotSpecial]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => (first | (simp_all +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some _b => (first | (simp_all +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | ((cases _hc : env_225.encoding) <;> (try simp_all +zetaDelta) <;> (try split) <;> (first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [BEq.beq]; done) | (simp_all +zetaDelta [URLRecord.isNotSpecial]; done) | (simp_all +zetaDelta [URLRecord.isNotSpecial, BEq.beq]; done) | (simp_all +zetaDelta [bne, BEq.beq]; done) | (simp_all +zetaDelta [URLRecord.isNotSpecial, bne, BEq.beq]; done)))))) } }
    Bikeshed2Lean.setEnv env_230
    let env_231 := { env_230 with buffer := "" }
    Bikeshed2Lean.setEnv env_231
    if _h_if_232 : ((Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
      let env_233 := { env_231 with url := { env_231.url with fragment := (some ⟨"", rfl⟩) } }
      Bikeshed2Lean.setEnv env_233
      Bikeshed2Lean.setState URLParserState.fragment
    else do
      pure ()
  else do
    if _h_if_234 : ((c.isSome)) then do
      if _h_if_235 : ((!(match c with | some _ch => isURLCodePoint _ch | none => false)) && (!(Bikeshed2Lean.isIdentical (c) ((some ('%')))))) then do
        Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
      else do
        pure ()
      if _h_if_236 : ((Bikeshed2Lean.isIdentical (c) ((some ('%')))) && (!(Bikeshed2Lean.startsWithTwo Infra.isASCIIHexDigit _rem))) then do
        Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
      else do
        pure ()
      let env_237 := { env_225 with buffer := (env_225.buffer.push ((c.getD '\x00'))) }
      Bikeshed2Lean.setEnv env_237
    else do
      pure ()

theorem basicURLParserFullWith_step_query_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .query (basicURLParserFullWith_step_query base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_query
  spec_advances

def basicURLParserFullWith_step_fragment (base : Option URLRecord) (env : URLParserEnv) (_hinv : basicURLParserFullWith_inv base .fragment env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let _rem ← Bikeshed2Lean.remaining
  if _h_if_239 : ((c.isSome)) then do
    if _h_if_240 : ((!(match c with | some _ch => isURLCodePoint _ch | none => false)) && (!(Bikeshed2Lean.isIdentical (c) ((some ('%')))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
    else do
      pure ()
    if _h_if_241 : ((Bikeshed2Lean.isIdentical (c) ((some ('%')))) && (!(Bikeshed2Lean.startsWithTwo Infra.isASCIIHexDigit _rem))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
    else do
      pure ()
    let env_242 := { env with url := { env.url with fragment := Bikeshed2Lean.appendOption env.url.fragment ((utf8PercentEncodeScalar (c.getD '\x00') PercentEncodeSet.fragment)) } }
    Bikeshed2Lean.setEnv env_242
  else do
    pure ()

theorem basicURLParserFullWith_step_fragment_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .fragment (basicURLParserFullWith_step_fragment base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env hinv
  unfold basicURLParserFullWith_step_fragment
  spec_advances

def basicURLParserFullWith_dispatch (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) (st : URLParserState) (env : URLParserEnv) (hinv : basicURLParserFullWith_inv base st env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit :=
  match st, hinv with
  | .schemeStart, hinv => basicURLParserFullWith_step_schemeStart base stateOverride env hinv
  | .scheme, hinv => basicURLParserFullWith_step_scheme base stateOverride env hinv
  | .noScheme, hinv => basicURLParserFullWith_step_noScheme base env hinv
  | .specialRelativeOrAuthority, hinv => basicURLParserFullWith_step_specialRelativeOrAuthority base env hinv
  | .pathOrAuthority, hinv => basicURLParserFullWith_step_pathOrAuthority base env hinv
  | .relative, hinv => basicURLParserFullWith_step_relative base env hinv
  | .relativeSlash, hinv => basicURLParserFullWith_step_relativeSlash base env hinv
  | .specialAuthoritySlashes, hinv => basicURLParserFullWith_step_specialAuthoritySlashes base env hinv
  | .specialAuthorityIgnoreSlashes, hinv => basicURLParserFullWith_step_specialAuthorityIgnoreSlashes base env hinv
  | .authority, hinv => basicURLParserFullWith_step_authority base env hinv
  | .host, hinv => basicURLParserFullWith_step_host hostFn base stateOverride env hinv
  | .hostname, hinv => basicURLParserFullWith_step_hostname hostFn base stateOverride env hinv
  | .port, hinv => basicURLParserFullWith_step_port base stateOverride env hinv
  | .file, hinv => basicURLParserFullWith_step_file base env hinv
  | .fileSlash, hinv => basicURLParserFullWith_step_fileSlash base env hinv
  | .fileHost, hinv => basicURLParserFullWith_step_fileHost hostFn base stateOverride env hinv
  | .pathStart, hinv => basicURLParserFullWith_step_pathStart base stateOverride env hinv
  | .path, hinv => basicURLParserFullWith_step_path base stateOverride env hinv
  | .opaquePath, hinv => basicURLParserFullWith_step_opaquePath base env hinv
  | .query, hinv => basicURLParserFullWith_step_query base stateOverride env hinv
  | .fragment, hinv => basicURLParserFullWith_step_fragment base env hinv

theorem basicURLParserFullWith_progress (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) (basicURLParserFullWith_dispatch hostFn base stateOverride) := by
  apply Bikeshed2Lean.stepProgressInv_dispatch
  intro st
  cases st
  · exact basicURLParserFullWith_step_schemeStart_progress base stateOverride
  · exact basicURLParserFullWith_step_scheme_progress base stateOverride
  · exact basicURLParserFullWith_step_noScheme_progress base
  · exact basicURLParserFullWith_step_specialRelativeOrAuthority_progress base
  · exact basicURLParserFullWith_step_pathOrAuthority_progress base
  · exact basicURLParserFullWith_step_relative_progress base
  · exact basicURLParserFullWith_step_relativeSlash_progress base
  · exact basicURLParserFullWith_step_specialAuthoritySlashes_progress base
  · exact basicURLParserFullWith_step_specialAuthorityIgnoreSlashes_progress base
  · exact basicURLParserFullWith_step_authority_progress base
  · exact basicURLParserFullWith_step_host_progress hostFn base stateOverride
  · exact basicURLParserFullWith_step_hostname_progress hostFn base stateOverride
  · exact basicURLParserFullWith_step_port_progress base stateOverride
  · exact basicURLParserFullWith_step_file_progress base
  · exact basicURLParserFullWith_step_fileSlash_progress base
  · exact basicURLParserFullWith_step_fileHost_progress hostFn base stateOverride
  · exact basicURLParserFullWith_step_pathStart_progress base stateOverride
  · exact basicURLParserFullWith_step_path_progress base stateOverride
  · exact basicURLParserFullWith_step_opaquePath_progress base
  · exact basicURLParserFullWith_step_query_progress base stateOverride
  · exact basicURLParserFullWith_step_fragment_progress base

abbrev basicURLParserFullWith_InvBundle (hostFn : String → Bool → ParseOutcome ValidationError Host) : Type :=
  ∀ (base : Option URLRecord) (stateOverride : Option URLParserState) (url : Option URLRecord),
    Bikeshed2Lean.InvWitness (basicURLParserFullWith_initPre base url stateOverride) (basicURLParserFullWith_inv base) (fun _ => True) (basicURLParserFullWith_dispatch hostFn base stateOverride)

/-- State-indexed invariant-carrying driver compiled from `url.bs`:L2428 (`#concept-basic-url-parser`). -/
def basicURLParserFullWith (hostFn : String → Bool → ParseOutcome ValidationError Host) (w : basicURLParserFullWith_InvBundle hostFn) (input : String) (base : Option URLRecord := none) (encoding : Encoding.Encoding := Encoding.utf8) (url : Option URLRecord := none) (stateOverride : Option URLParserState := none) (h_assert_1 : stateOverride = none ∨ stateOverride = some URLParserState.schemeStart ∨ stateOverride = some URLParserState.host ∨ stateOverride = some URLParserState.hostname ∨ stateOverride = some URLParserState.port ∨ stateOverride = some URLParserState.pathStart ∨ stateOverride = some URLParserState.query ∨ stateOverride = some URLParserState.fragment := by simp) (h_assert_2 : (stateOverride = none) → (url = none) := by simp) (h_base_inv : Option.elim base True URLRecord.Invariant := by trivial) (h_url_inv : Option.elim url True URLRecord.Invariant := by trivial) (h_entry : Option.elim stateOverride True (fun _st => basicURLParserFullWith_stateAssert base _st ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "", atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) : Bikeshed2Lean.StateMachineResult ValidationError URLParserEnv :=
  let _preErrs0 : List ValidationError := []
  let _pre_8 :=
    if url.isNone then
      let url_1 := ({} : URLRecord)
      let _pre_errors_3 :=
        if Bikeshed2Lean.hasLeadingOrTrailing Infra.isC0ControlOrSpace input.toList then
          let _preErrs_2 := _preErrs0 ++ [.invalidURLUnit]
          _preErrs_2
        else
          _preErrs0
      let input_4 := String.ofList (Bikeshed2Lean.trimList Infra.isC0ControlOrSpace input.toList)
      (input_4, url_1, _pre_errors_3)
    else
      (input, (url.getD ({} : URLRecord)), _preErrs0)
  let input_5 := _pre_8.1
  let url_6 := _pre_8.2.1
  let _pre_errors_7 := _pre_8.2.2
  let _pre_errors_10 :=
    if (input_5.toList.any Infra.isASCIITabOrNewline) then
      let _preErrs_9 := _pre_errors_7 ++ [.invalidURLUnit]
      _preErrs_9
    else
      _pre_errors_7
  let input_11 := String.ofList (input_5.toList.filter (fun c => !(Infra.isASCIITabOrNewline c)))
  let state_12 := (stateOverride.getD URLParserState.schemeStart)
  let encoding_13 := (Encoding.getOutputEncoding encoding)
  let buffer_14 := ""
  let atSignSeen_15 := false
  let insideBrackets_16 := false
  let passwordTokenSeen_17 := false
  Bikeshed2Lean.runStateMachineInv URLParserState.rank (basicURLParserFullWith_progress hostFn base stateOverride) (w base stateOverride url)
    { state := state_12, env := { encoding := encoding_13, url := url_6, buffer := buffer_14, atSignSeen := atSignSeen_15, insideBrackets := insideBrackets_16, passwordTokenSeen := passwordTokenSeen_17 }, input := input_11.toList, pointer := 0, errors := _pre_errors_10 }
    (by cases stateOverride with | none => cases url <;> (first | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done) | decide) | some _st => cases _st <;> cases url <;> (first | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done) | decide))

/-- Compiled from `url.bs`:L3995 (`#hrefSetter`). -/
def setHrefWith (w : basicURLParserFullWith_InvBundle (fun input isOpaque => hostParser input isOpaque)) (_u0 : URLRecord) (newValue : String) : Except (List ValidationError) (URLRecord × List ValidationError) :=
  let smRes_1 := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) w newValue none Encoding.utf8 none none (Or.inl rfl) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial trivial trivial)
  if !smRes_1.succeeded then
    Except.error smRes_1.errors
  else
    let parsedURL := smRes_1.env.url
    let u0_2 := parsedURL
    Except.ok (u0_2, smRes_1.errors)

/-- Compiled from `url.bs`:L4027 (`#protocolSetter`). -/
def setProtocolWith (w : basicURLParserFullWith_InvBundle (fun input isOpaque => hostParser input isOpaque)) (u0 : URLRecord) (newValue : String) (hinv_u0 : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  let smRes_1 := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) w (newValue ++ ":") none Encoding.utf8 (some (u0)) (some (URLParserState.schemeStart)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial hinv_u0 (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
  let u0_2 := smRes_1.env.url
  (u0_2, smRes_1.errors)

/-- Compiled from `url.bs`:L4083 (`#hostSetter`). -/
def setHostWith (w : basicURLParserFullWith_InvBundle (fun input isOpaque => hostParser input isOpaque)) (u0 : URLRecord) (newValue : String) (hinv_u0 : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  if _h_if_1 : (URLRecord.opaquePath u0) then
    (u0, [])
  else
    let smRes_2 := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) w newValue none Encoding.utf8 (some (u0)) (some (URLParserState.host)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial hinv_u0 (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let u0_3 := smRes_2.env.url
    (u0_3, smRes_2.errors)

/-- Compiled from `url.bs`:L4112 (`#hostnameSetter`). -/
def setHostnameWith (w : basicURLParserFullWith_InvBundle (fun input isOpaque => hostParser input isOpaque)) (u0 : URLRecord) (newValue : String) (hinv_u0 : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  if _h_if_1 : (URLRecord.opaquePath u0) then
    (u0, [])
  else
    let smRes_2 := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) w newValue none Encoding.utf8 (some (u0)) (some (URLParserState.hostname)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial hinv_u0 (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let u0_3 := smRes_2.env.url
    (u0_3, smRes_2.errors)

/-- Compiled from `url.bs`:L4136 (`#portSetter`). -/
def setPortWith (w : basicURLParserFullWith_InvBundle (fun input isOpaque => hostParser input isOpaque)) (u0 : URLRecord) (newValue : String) (hinv_u0 : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  if cannotHaveUsernamePasswordPort u0 then
    (u0, [])
  else
    if _h_if_1 : ((Bikeshed2Lean.isIdentical (newValue) (""))) then
      let u0_2 := { u0 with port := none }
      (u0_2, [])
    else
      let smRes_3 := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) w newValue none Encoding.utf8 (some (u0)) (some (URLParserState.port)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial hinv_u0 (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
      let u0_4 := smRes_3.env.url
      (u0_4, smRes_3.errors)

/-- Compiled from `url.bs`:L4157 (`#pathnameSetter`). -/
def setPathnameWith (w : basicURLParserFullWith_InvBundle (fun input isOpaque => hostParser input isOpaque)) (u0 : URLRecord) (newValue : String) (hinv_u0 : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  if _h_if_1 : (URLRecord.opaquePath u0) then
    (u0, [])
  else
    let u0_2 := { u0 with path := .list [] }
    let smRes_3 := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) w newValue none Encoding.utf8 (some (u0_2)) (some (URLParserState.pathStart)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial (by have _ := hinv_u0; first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.Invariant]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done)) (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let u0_4 := smRes_3.env.url
    (u0_4, smRes_3.errors)

/-- Compiled from `url.bs`:L4182 (`#searchSetter`). -/
def setSearchWith (w : basicURLParserFullWith_InvBundle (fun input isOpaque => hostParser input isOpaque)) (u0 : URLRecord) (newValue : String) (hinv_u0 : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  let url := u0
  if _h_if_1 : ((Bikeshed2Lean.isIdentical (newValue) (""))) then
    let url_2 := { url with query := none }
    (url_2, [])
  else
    let input := (Bikeshed2Lean.stripLeadingChar '?' newValue)
    let url_3 := { url with query := (some ⟨"", rfl⟩) }
    let smRes_4 := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) w input none Encoding.utf8 (some (url_3)) (some (URLParserState.query)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial (by have _ := hinv_u0; first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.Invariant]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done)) (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let url_5 := smRes_4.env.url
    (url_5, smRes_4.errors)

/-- Compiled from `url.bs`:L4221 (`#hashSetter`). -/
def setHashWith (w : basicURLParserFullWith_InvBundle (fun input isOpaque => hostParser input isOpaque)) (u0 : URLRecord) (newValue : String) (hinv_u0 : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  if _h_if_1 : ((Bikeshed2Lean.isIdentical (newValue) (""))) then
    let u0_2 := { u0 with fragment := none }
    (u0_2, [])
  else
    let input := (Bikeshed2Lean.stripLeadingChar '#' newValue)
    let u0_3 := { u0 with fragment := (some ⟨"", rfl⟩) }
    let smRes_4 := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) w input none Encoding.utf8 (some (u0_3)) (some (URLParserState.fragment)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial (by have _ := hinv_u0; first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.Invariant]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done)) (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let u0_5 := smRes_4.env.url
    (u0_5, smRes_4.errors)

/-- Compiled from `url.bs`:L2275 (`#url-port-string`). -/
def URLPortString (s : String) : Prop :=
  (s = "") ∨ (Bikeshed2Lean.isRadixInRange 10 0 65535 s = true)

/-- Compiled from `url.bs`:L2321 (`#url-path-segment-string`). -/
def URLPathSegmentString (s : String) : Prop :=
  ((isURLUnitsList (fun c => c == '/' || c == '?') s.toList = true) ∧ (if _h : Infra.isASCIIString (s) = true then isSingleDotSegment ⟨s, _h⟩ else false) = false ∧ (if _h : Infra.isASCIIString (s) = true then isDoubleDotSegment ⟨s, _h⟩ else false) = false) ∨ ((if _h : Infra.isASCIIString (s) = true then isSingleDotSegment ⟨s, _h⟩ else false) = true) ∨ ((if _h : Infra.isASCIIString (s) = true then isDoubleDotSegment ⟨s, _h⟩ else false) = true)

/-- Compiled from `url.bs`:L2303 (`#path-absolute-url-string`). -/
def PathAbsoluteURLString (s : String) : Prop :=
  ∃ (s16 : String), (∃ parts17 : List String, parts17.length ≥ 1 ∧ (∀ p18 ∈ parts17, URLPathSegmentString p18) ∧ s16 = String.ofList (List.intercalate ['/'] (parts17.map String.toList))) ∧ s = "/" ++ s16

/-- Compiled from `url.bs`:L2271 (`#scheme-relative-special-url-string`). -/
def SchemeRelativeSpecialURLString (s : String) : Prop :=
  ∃ (s19 : String) (s20 : String) (s22 : String), (ValidHostString s19) ∧ (s20 = "" ∨ (∃ (s21 : String), (URLPortString s21) ∧ s20 = ":" ++ s21)) ∧ (s22 = "" ∨ (PathAbsoluteURLString s22)) ∧ s = "//" ++ s19 ++ s20 ++ s22

/-- Compiled from `url.bs`:L2287 (`#opaque-host-and-port-string`). -/
def OpaqueHostAndPortString (s : String) : Prop :=
  (s = "") ∨ (∃ (s23 : String) (s24 : String), (ValidOpaqueHostString s23) ∧ (s24 = "" ∨ (∃ (s25 : String), (URLPortString s25) ∧ s24 = ":" ++ s25)) ∧ s = s23 ++ s24)

/-- Compiled from `url.bs`:L2283 (`#scheme-relative-url-string`). -/
def SchemeRelativeURLString (s : String) : Prop :=
  ∃ (s26 : String) (s27 : String), (OpaqueHostAndPortString s26) ∧ (s27 = "" ∨ (PathAbsoluteURLString s27)) ∧ s = "//" ++ s26 ++ s27

/-- Compiled from `url.bs`:L2306 (`#path-absolute-non-authority-url-string`). -/
def PathAbsoluteNonAuthorityURLString (s : String) : Prop :=
  (PathAbsoluteURLString s) ∧ s.startsWith "//" = false

/-- Compiled from `url.bs`:L2318 (`#opaque-path-url-string`). -/
def OpaquePathURLString (s : String) : Prop :=
  (isURLUnitsList (fun c => c == '?') s.toList = true) ∧ s.toList.head? ≠ some '/'

/-- Compiled from `url.bs`:L2295 (`#scheme-relative-file-url-string`). -/
def SchemeRelativeFileURLString (s : String) : Prop :=
  ∃ (s28 : String), (s28 = "" ∨ ((∃ (s29 : String) (s30 : String), (ValidHostString s29) ∧ (s30 = "" ∨ (PathAbsoluteURLString s30)) ∧ s28 = s29 ++ s30) ∨ (PathAbsoluteURLString s28))) ∧ s = "//" ++ s28

/-- Compiled from `url.bs`:L2331 (`#url-query-string`). -/
def URLQueryString (s : String) : Prop :=
  isURLUnitsList (fun _ => false) s.toList = true

/-- Compiled from `url.bs`:L2216 (`#absolute-url-string`). -/
def AbsoluteURLString (s : String) : Prop :=
  ∃ (s31 : String) (s38 : String), ((∃ (s32 : String) (s33 : String), (URLSchemeString s32 ∧ (if _h : Infra.isASCIIString ((Infra.asciiLowercase s32)) = true then isSpecialScheme ⟨(Infra.asciiLowercase s32), _h⟩ else false) = true ∧ Infra.isASCIICaseInsensitive s32 "file" = false) ∧ (SchemeRelativeSpecialURLString s33) ∧ s31 = s32 ++ ":" ++ s33) ∨ (∃ (s34 : String) (s35 : String), (URLSchemeString s34 ∧ (if _h : Infra.isASCIIString ((Infra.asciiLowercase s34)) = true then isSpecialScheme ⟨(Infra.asciiLowercase s34), _h⟩ else false) = false) ∧ ((SchemeRelativeURLString s35) ∨ (PathAbsoluteNonAuthorityURLString s35) ∨ (OpaquePathURLString s35)) ∧ s31 = s34 ++ ":" ++ s35) ∨ (∃ (s36 : String) (s37 : String), (URLSchemeString s36 ∧ Infra.isASCIICaseInsensitive s36 "file" = true) ∧ (SchemeRelativeFileURLString s37) ∧ s31 = s36 ++ ":" ++ s37)) ∧ (s38 = "" ∨ (∃ (s39 : String), (URLQueryString s39) ∧ s38 = "?" ++ s39)) ∧ s = s31 ++ s38

/-- Compiled from `url.bs`:L2333 (`#url-fragment-string`). -/
def URLFragmentString (s : String) : Prop :=
  isURLUnitsList (fun _ => false) s.toList = true

/-- Compiled from `url.bs`:L2213 (`#absolute-url-with-fragment-string`). -/
def AbsoluteURLWithFragmentString (s : String) : Prop :=
  ∃ (s40 : String) (s41 : String), (AbsoluteURLString s40) ∧ (s41 = "" ∨ (∃ (s42 : String), (URLFragmentString s42) ∧ s41 = "#" ++ s42)) ∧ s = s40 ++ s41

/-- Compiled from `url.bs`:L2309 (`#path-relative-url-string`). -/
def PathRelativeURLString (s : String) : Prop :=
  (∃ parts43 : List String, parts43.length ≥ 1 ∧ (∀ p44 ∈ parts43, URLPathSegmentString p44) ∧ s = String.ofList (List.intercalate ['/'] (parts43.map String.toList))) ∧ s.startsWith "/" = false

/-- Compiled from `url.bs`:L2314 (`#path-relative-scheme-less-url-string`). -/
def PathRelativeSchemeLessURLString (s : String) : Prop :=
  (PathRelativeURLString s) ∧ ¬(∃ (pre45 : String) (post46 : String), (∃ (s47 : String), (URLSchemeString s47) ∧ pre45 = s47 ++ ":") ∧ s = pre45 ++ post46)

/-- Compiled from `url.bs`:L2248 (`#relative-url-string`). -/
def RelativeURLString (base : Option URLRecord) (s : String) : Prop :=
  ∃ (s48 : String) (s49 : String), ((PathAbsoluteNonAuthorityURLString s48) ∨ (PathRelativeSchemeLessURLString s48) ∨ ((∃ bv, base = some bv ∧ (isSpecialScheme bv.scheme = true ∧ bv.scheme.val ≠ "file") ∧ (SchemeRelativeSpecialURLString s48))) ∨ ((∃ bv, base = some bv ∧ (bv.scheme.val = "file") ∧ (SchemeRelativeFileURLString s48))) ∨ ((∃ bv, base = some bv ∧ (¬(isSpecialScheme bv.scheme = true ∧ bv.scheme.val ≠ "file") ∧ ¬(bv.scheme.val = "file")) ∧ (SchemeRelativeURLString s48)))) ∧ (s49 = "" ∨ (∃ (s50 : String), (URLQueryString s50) ∧ s49 = "?" ++ s50)) ∧ s = s48 ++ s49

/-- Compiled from `url.bs`:L2238 (`#relative-url-with-fragment-string`). -/
def RelativeURLWithFragmentString (base : Option URLRecord) (s : String) : Prop :=
  base.isSome = true ∧ (((∃ bv, base = some bv ∧ (URLRecord.opaquePath bv = true) ∧ (∃ (s51 : String), (URLFragmentString s51) ∧ s = "#" ++ s51))) ∨ ((∃ bv, base = some bv ∧ (URLRecord.opaquePath bv = false) ∧ (∃ (s52 : String) (s53 : String), (RelativeURLString base s52) ∧ (s53 = "" ∨ (∃ (s54 : String), (URLFragmentString s54) ∧ s53 = "#" ++ s54)) ∧ s = s52 ++ s53))))

/-- Compiled from `url.bs`:L2205 (`#valid-url-string`). -/
def ValidURLString (base : Option URLRecord) (s : String) : Prop :=
  (AbsoluteURLWithFragmentString s) ∨ (base.isSome = true ∧ (RelativeURLWithFragmentString base s))

end URL

end
