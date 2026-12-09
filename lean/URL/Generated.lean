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

/-- Compiled from `url.bs`:L186. -/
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

/-- Compiled from `url.bs`:L492 (`#percent-encoded-byte`). -/
def hasPercentEncodedByteList (chars : List Char) : Bool :=
  Bikeshed2Lean.hasPairMatching '%' Infra.isASCIIHexDigit chars

def hasPercentEncodedByte (str : String) : Bool :=
  hasPercentEncodedByteList str.toList

def percentEncodeByteList (byte : UInt8) : List Char :=
  ['%', Bikeshed2Lean.upperHexDigitChar (byte.toNat / 16), Bikeshed2Lean.upperHexDigitChar (byte.toNat % 16)]

/-- Compiled from `url.bs`:L503 (`#percent-encode`). -/
def percentEncodeByte (byte : UInt8) : Infra.ASCIIString :=
  ⟨String.ofList (percentEncodeByteList byte), by
    have byteBound := byte.toNat_lt
    have highHexBound := Bikeshed2Lean.upperHexDigitChar_toNat_le (byte.toNat / 16) (by omega)
    have lowHexBound := Bikeshed2Lean.upperHexDigitChar_toNat_le (byte.toNat % 16) (by omega)
    simp only [percentEncodeByteList, Infra.isASCIIString, Infra.isASCIICodePoint, Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.CharLike.toNat_char, String.toList_ofList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by decide, ?_, ?_⟩ <;> omega⟩

/-- Compiled from `url.bs`:L509 (`#percent-decode`). -/
def percentDecodeBytes (input : Infra.ByteSequence) : Infra.ByteSequence :=
  let output := (Bikeshed2Lean.SeqLike.empty : Infra.ByteSequence)
  let loopResult := Bikeshed2Lean.forEachSkipLoop (Bikeshed2Lean.SeqLike.toList (input)) (fun idx byte output =>
    if !(Bikeshed2Lean.isIdentical (byte) (0x25)) then
      let output := (Bikeshed2Lean.SeqLike.push output (byte))
      Bikeshed2Lean.LoopStep.next (output, 0)
    else
      if (Bikeshed2Lean.isIdentical (byte) (0x25)) && (!(Bikeshed2Lean.hasTwoFollowing (fun byte => (0x30 ≤ byte && byte ≤ 0x39) || (0x41 ≤ byte && byte ≤ 0x46) || (0x61 ≤ byte && byte ≤ 0x66)) (Bikeshed2Lean.SeqLike.toList input) idx)) then
        let output := (Bikeshed2Lean.SeqLike.push output (byte))
        Bikeshed2Lean.LoopStep.next (output, 0)
      else
        let bytePoint := (Bikeshed2Lean.parseRadixNat 16 (Infra.isomorphicDecode (Bikeshed2Lean.SeqLike.ofList [(Bikeshed2Lean.SeqLike.toList input)[idx + 1]!, (Bikeshed2Lean.SeqLike.toList input)[idx + 2]!])).toList)
        let output := (Bikeshed2Lean.SeqLike.push output ((UInt8.ofNat bytePoint)))
        Bikeshed2Lean.LoopStep.next (output, 2)
  ) output
  match loopResult with
  | .earlyReturn value => value
  | .completed output =>
    output

/-- Compiled from `url.bs`:L552 (`#string-percent-decode`). -/
def percentDecodeString (input : String) : Infra.ByteSequence :=
  let bytes := (Encoding.utf8Encode (input.toList))
  (percentDecodeBytes (Bikeshed2Lean.SeqLike.ofList bytes))

/-- Compiled from `url.bs`:L569 (`#c0-control-percent-encode-set`). -/
def inC0EncodeSet (char : Char) : Bool :=
  Infra.isC0Control char || char.toNat > 0x007E

/-- Compiled from `url.bs`:L573 (`#fragment-percent-encode-set`). -/
def inFragmentEncodeSet (char : Char) : Bool :=
  inC0EncodeSet char || char == ' ' || char == '"' || char == '<' || char == '>' || char == '`'

/-- Compiled from `url.bs`:L577 (`#query-percent-encode-set`). -/
def inQueryEncodeSet (char : Char) : Bool :=
  inC0EncodeSet char || char == ' ' || char == '"' || char == '#' || char == '<' || char == '>'

/-- Compiled from `url.bs`:L584 (`#special-query-percent-encode-set`). -/
def inSpecialQueryEncodeSet (char : Char) : Bool :=
  inQueryEncodeSet char || char == '\''

/-- Compiled from `url.bs`:L587 (`#path-percent-encode-set`). -/
def inPathEncodeSet (char : Char) : Bool :=
  inQueryEncodeSet char || char == '?' || char == '^' || char == '`' || char == '{' || char == '}'

/-- Compiled from `url.bs`:L591 (`#userinfo-percent-encode-set`). -/
def inUserinfoEncodeSet (char : Char) : Bool :=
  inPathEncodeSet char || char == '/' || char == ':' || char == ';' || char == '=' || char == '@'
    || (0x005B ≤ char.toNat && char.toNat ≤ 0x005D) || char == '|'

/-- Compiled from `url.bs`:L595 (`#component-percent-encode-set`). -/
def inComponentEncodeSet (char : Char) : Bool :=
  inUserinfoEncodeSet char || (0x0024 ≤ char.toNat && char.toNat ≤ 0x0026) || char == '+'
    || char == ','

/-- Compiled from `url.bs`:L606 (`#application-x-www-form-urlencoded-percent-encode-set`). -/
def inFormUrlencodedEncodeSet (char : Char) : Bool :=
  inComponentEncodeSet char || char == '!' || (0x0027 ≤ char.toNat && char.toNat ≤ 0x0029)
    || char == '~'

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

/-- Compiled from `url.bs`:L615 (`#string-percent-encode-after-encoding`). -/
def percentEncodeAfterEncoding (encoding : Encoding.Encoding) (input : String) (percentEncodeSet : PercentEncodeSet) (_precondition : Bikeshed2Lean.isIdentical (encoding) (Encoding.utf8) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.specialQuery) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.formUrlencoded) = true) : Infra.ASCIIString :=
  let spaceAsPlus := (if (Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.formUrlencoded)) then true else false)
  let encoder := (Encoding.getEncoder encoding)
  let inputQueue := (input.toList)
  let output : Infra.ASCIIString := ⟨"", rfl⟩
  let potentialError : Option Nat := some 0
  let rec loop inputQueue (output : Infra.ASCIIString) (potentialError : Option Nat) : Bikeshed2Lean.LoopOutcome (Infra.ASCIIString) _ :=
    if (potentialError.isSome) then
      let encodeOutput := []
      let queueResult := (encoder).run inputQueue
      have := ((encoder).progress inputQueue).1
      have := ((encoder).progress inputQueue).2
      let encodeOutput := encodeOutput ++ queueResult.1
      let potentialError := queueResult.2.1
      let inputQueue := queueResult.2.2
      let loopResult := Bikeshed2Lean.forEachLoop (Bikeshed2Lean.SeqLike.toList (((Bikeshed2Lean.SeqLike.ofList (encodeOutput)) : Infra.ByteSequence))) (fun byte output =>
        if (Bikeshed2Lean.isIdentical (spaceAsPlus) (true)) && (Bikeshed2Lean.isIdentical (byte) (0x20)) then
          let output := ⟨(output).val.push ('+'), by have targetValid := (output).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; refine ⟨targetValid, ?_⟩; decide⟩
          Bikeshed2Lean.LoopStep.next output
        else
          let isomorph := (Char.ofNat (Infra.byteValue byte))
          have assertProof : ∀ char : Char, !(Infra.isASCIICodePoint char) = true → percentEncodeSet.contains char = true := by
            intro char charMem
            cases percentEncodeSet <;> simp [PercentEncodeSet.contains, Infra.isASCIICodePoint, inC0EncodeSet, inFragmentEncodeSet, inQueryEncodeSet, inSpecialQueryEncodeSet, inPathEncodeSet, inUserinfoEncodeSet, inComponentEncodeSet, inFormUrlencodedEncodeSet, Infra.isC0Control, Bikeshed2Lean.CharLike.toNat_char] at charMem ⊢ <;> omega
          if branchCondition : (!(percentEncodeSet.contains isomorph)) then
            let output := ⟨(output).val.push (isomorph), by have targetValid := (output).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; refine ⟨targetValid, ?_⟩; exact Decidable.byContradiction fun notValid => by have inSet := assertProof (isomorph) (by simp [notValid]); simp_all⟩
            Bikeshed2Lean.LoopStep.next output
          else
            let output := ⟨(output).val ++ ((percentEncodeByte byte)).val, by have targetValid := (output).valid; have valValid := ((percentEncodeByte byte)).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩
            Bikeshed2Lean.LoopStep.next output
      ) output
      match loopResult with
      | .earlyReturn value => Bikeshed2Lean.LoopOutcome.earlyReturn value
      | .completed output =>
        if (potentialError.isSome) then
          let output := ⟨(output).val ++ (("%26%23" ++ (String.ofList (Bikeshed2Lean.natToDecList (potentialError.getD 0))) ++ "%3B")), by have targetValid := (output).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, String.toList_ofList, List.all_append, Bool.and_eq_true] at targetValid ⊢; repeat (first | exact targetValid | decide | (apply And.intro) | (rw [List.all_eq_true]; intro char charMem; have charBound := Bikeshed2Lean.natToDecList_toNat_le _ char charMem; simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq]; omega))⟩
          loop inputQueue output potentialError
        else
          loop inputQueue output potentialError
    else
      Bikeshed2Lean.LoopOutcome.completed (inputQueue, output, potentialError)
  termination_by inputQueue.length + (if potentialError.isSome then 1 else 0)
  decreasing_by all_goals (try simp_all +zetaDelta [Option.isSome_iff_ne_none]; try omega)
  let loopResult := loop inputQueue output potentialError
  match loopResult with
  | .earlyReturn value => value
  | .completed (_, output, _) =>
    output

/-- Compiled from `url.bs`:L697 (`#utf-8-percent-encode`). -/
def utf8PercentEncodeScalar (scalarValue : Char) (percentEncodeSet : PercentEncodeSet) : Infra.ASCIIString :=
  (percentEncodeAfterEncoding Encoding.utf8 (String.singleton scalarValue) percentEncodeSet (Or.inl rfl))

/-- Compiled from `url.bs`:L704 (`#string-utf-8-percent-encode`). -/
def utf8PercentEncodeSpec (input : String) (percentEncodeSet : PercentEncodeSet) : Infra.ASCIIString :=
  (percentEncodeAfterEncoding Encoding.utf8 input percentEncodeSet (Or.inl rfl))

/-- Compiled from `url.bs`:L921 (`#forbidden-host-code-point`). -/
def isForbiddenHostCP (char : Char) : Bool :=
  char == '\x00' || char == '\t' || char == '\n' || char == '\r' || char == ' ' || char == '#'
    || char == '/' || char == ':' || char == '<' || char == '>' || char == '?' || char == '@'
    || char == '[' || char == '\\' || char == ']' || char == '^' || char == '|'

/-- Compiled from `url.bs`:L925 (`#forbidden-domain-code-point`). -/
def isForbiddenDomainCP (char : Char) : Bool :=
  isForbiddenHostCP char || Infra.isC0Control char || char == '%' || char.toNat == 0x007F

/-- Well-formedness invariant for `Host`, compiled from `url.bs`:L886. -/
def Host.Invariant : Host → Prop
  | .domain payload => ∀ char ∈ payload.val.val.toList, isForbiddenDomainCP char = false
  | .ipv4 _ => True
  | .ipv6 payload => payload.length = 8
  | .opaque payload => ∀ char ∈ payload.val.val.toList, isForbiddenHostCP char = false
  | .empty => True

/-- Compiled from `url.bs`:L1043 (`#concept-domain-to-ascii`). -/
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
      | some strictResult => do
        pure (strictResult)
    else do
      let result ← if branchCondition : (Infra.isASCIIString domain) then do
        let result := (Infra.asciiLowercase (⟨domain, branchCondition⟩ : Infra.ASCIIString))
        pure result
      else do
        match (URL.domainParserToASCII domain false) with
        | none => do
          Bikeshed2Lean.MonadParse.fail
        | some result => do
          pure result
      if branchCondition : ((Bikeshed2Lean.isIdentical (result.val) (""))) then do
        Bikeshed2Lean.MonadParse.fail
      else do
        if (result.toList.any isForbiddenDomainCP) then do
          Bikeshed2Lean.MonadParse.fail
        else do
          pure ((URL.Domain.mk result (by simpa using branchCondition)))
  ) domain.toList

/-- Compiled from `url.bs`:L1411 (`#ipv4-number-parser`). -/
def parseIPv4Number (input : Infra.ASCIIString) : Option (Nat × Bool) :=
  if branchCondition : ((Bikeshed2Lean.isIdentical (input.val) (""))) then
    none
  else
    let validationError := false
    let R := 10
    if (input.toList.length ≥ 2) && ((Bikeshed2Lean.isIdentical ((String.ofList (input.toList.take 2))) ("0X")) || (Bikeshed2Lean.isIdentical ((String.ofList (input.toList.take 2))) ("0x"))) then
      let validationError := true
      let input := (⟨String.ofList (input.val.toList.drop 2), by have valueValid := (input).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList] at valueValid ⊢; exact Bikeshed2Lean.all_drop _ _ 2 valueValid⟩ : Infra.ASCIIString)
      let R := 16
      if (Bikeshed2Lean.isIdentical (input.val) ("")) then
        some ((0, true))
      else
        if (input.toList.any (fun char => !(Bikeshed2Lean.isRadixDigit R char))) then
          none
        else
          let output := (Bikeshed2Lean.parseRadixNat R input.toList)
          some ((output, validationError))
    else
      if (input.toList.length ≥ 2) && (Bikeshed2Lean.isIdentical ((input.toList[0]?)) ((some ('0')))) then
        let validationError := true
        let input := (⟨String.ofList (input.val.toList.drop 1), by have valueValid := (input).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList] at valueValid ⊢; exact Bikeshed2Lean.all_drop _ _ 1 valueValid⟩ : Infra.ASCIIString)
        let R := 8
        if (Bikeshed2Lean.isIdentical (input.val) ("")) then
          some ((0, true))
        else
          if (input.toList.any (fun char => !(Bikeshed2Lean.isRadixDigit R char))) then
            none
          else
            let output := (Bikeshed2Lean.parseRadixNat R input.toList)
            some ((output, validationError))
      else
        if (Bikeshed2Lean.isIdentical (input.val) ("")) then
          some ((0, true))
        else
          if (input.toList.any (fun char => !(Bikeshed2Lean.isRadixDigit R char))) then
            none
          else
            let output := (Bikeshed2Lean.parseRadixNat R input.toList)
            some ((output, validationError))

/-- Compiled from `url.bs`:L1299 (`#ends-in-a-number-checker`). -/
def endsInNumber (input : Infra.ASCIIString) (_precondition : Bikeshed2Lean.isIdentical (input.val) ("") = false) : Bool :=
  let parts := (Infra.strictlySplit input (CharLike.ofChar '.'))
  if (Bikeshed2Lean.isIdentical ((parts.getLast!).val) ("")) then
    let parts := (Infra.listRemove parts (fun idx _ => idx == parts.length - 1)).2
    let last := (parts.getLast!)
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

/-- Compiled from `url.bs`:L1147 (`#valid-domain`). -/
def isValidDomain (input : Infra.JSString) : Bool :=
  if !(Infra.isScalarValueString input) then
    false
  else
    let parseResult := (domainParser (Bikeshed2Lean.StringLike.toString input) true)
    match parseResult.value with
    | none => false
    | some domain =>
      if (endsInNumber domain.val (by simpa [Bikeshed2Lean.isIdentical] using domain.nonEmpty)) then
        false
      else
        true

/-- Compiled from `url.bs`:L1332 (`#concept-ipv4-parser`). -/
def ipv4Parser (input : Infra.ASCIIString) : Bikeshed2Lean.ParseOutcome ValidationError UInt32 :=
  Bikeshed2Lean.runParseM (do
    let parts := (Infra.strictlySplit input (CharLike.ofChar '.'))
    let parts ← if (Bikeshed2Lean.isIdentical ((parts.getLast!).val) ("")) then do
      Bikeshed2Lean.MonadParse.recordError .ipv4EmptyPart
      if ((Infra.listSize parts) > 1) then do
        let parts := (Infra.listRemove parts (fun idx _ => idx == parts.length - 1)).2
        pure parts
      else do
        pure parts
    else do
      pure parts
    if ((Infra.listSize parts) < 4) then do
      Bikeshed2Lean.MonadParse.recordError .ipv4TooFewParts
      pure ()
    else do
      pure ()
    if ((Infra.listSize parts) > 4) then do
      Bikeshed2Lean.MonadParse.recordError .ipv4TooManyParts
      Bikeshed2Lean.MonadParse.fail
    else do
      let numbers : List Nat := []
      let loopResult ← Bikeshed2Lean.forEachLoopM (parts) (fun part numbers => do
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
          let numbers := (Infra.listAppend numbers ((result.1)))
          pure (Bikeshed2Lean.LoopStep.next numbers)
      ) numbers
      match loopResult with
      | .earlyReturn value => pure value
      | .completed numbers => do
        if (numbers.any (fun item => (item > 255))) then do
          Bikeshed2Lean.MonadParse.recordError .ipv4OutOfRangePart
          pure ()
        else do
          pure ()
        if ((numbers.dropLast).any (fun item => (item > 255))) then do
          Bikeshed2Lean.MonadParse.fail
        else do
          if ((numbers.getLast!) ≥ (256 ^ (5 - (Infra.listSize numbers)))) then do
            Bikeshed2Lean.MonadParse.fail
          else do
            let ipv4 := (numbers.getLast!)
            let numbers := (Infra.listRemove numbers (fun idx _ => idx == numbers.length - 1)).2
            let counter := 0
            let loopResult ← Bikeshed2Lean.forEachLoopM (numbers) (fun n (counter, ipv4) => do
              let ipv4 := ipv4 + (n * (256 ^ (3 - counter)))
              let counter := counter + 1
              pure (Bikeshed2Lean.LoopStep.next (counter, ipv4))
            ) (counter, ipv4)
            match loopResult with
            | .earlyReturn value => pure value
            | .completed (_, ipv4) => do
              pure ((UInt32.ofNat ipv4))
  ) input.toList

/-- Compiled from `url.bs`:L1466 (`#concept-ipv6-parser`). -/
def ipv6Parser (input : String) : Bikeshed2Lean.ParseOutcome ValidationError (List UInt16) :=
  Bikeshed2Lean.runParseM (do
    let address := (List.replicate 8 (0 : UInt16))
    let pieceIndex := 0
    let compress : Option Nat := none
    let inputChars : List Char := input.toList
    let pointer : Int := 0
    let ⟨(compress, pieceIndex, pointer), boundProof⟩ : { nextState : (Option Nat) × Nat × Int // nextState.2.1 ≤ 8 } ← if (Bikeshed2Lean.isIdentical ((if pointer < 0 then none else inputChars[pointer.toNat]?)) ((some (':')))) then do
      if branchCondition : (!((if pointer < 0 then inputChars else inputChars.drop (pointer.toNat + 1)).head? == some ':')) then do
        Bikeshed2Lean.MonadParse.recordError .ipv6InvalidCompression
        Bikeshed2Lean.MonadParse.fail
      else do
        let pointer : Int := pointer + (2 : Int)
        let pieceIndex := pieceIndex + 1
        let compress := (some (pieceIndex))
        pure ⟨(compress, pieceIndex, pointer), by (try simp_all +zetaDelta); try omega⟩
    else do
      pure ⟨(compress, pieceIndex, pointer), by (try simp_all +zetaDelta); try omega⟩
    let rec loop (address : List UInt16) (compress : Option Nat) (pieceIndex : Nat) (pointer : Int) (boundProof : pieceIndex ≤ 8) : Bikeshed2Lean.ParseM ValidationError ((List UInt16) × (Option Nat) × Nat × Int) := do
      if loopCondition : (((if pointer < 0 then none else inputChars[pointer.toNat]?).isSome)) then do
        if branchCondition : ((Bikeshed2Lean.isIdentical (pieceIndex) (8))) then do
          Bikeshed2Lean.MonadParse.recordError .ipv6TooManyPieces
          Bikeshed2Lean.MonadParse.fail
        else do
          if branchCondition : ((Bikeshed2Lean.isIdentical ((if pointer < 0 then none else inputChars[pointer.toNat]?)) ((some (':'))))) then do
            if branchCondition : ((compress.isSome)) then do
              Bikeshed2Lean.MonadParse.recordError .ipv6MultipleCompression
              Bikeshed2Lean.MonadParse.fail
            else do
              let pointer : Int := pointer + (1 : Int)
              let pieceIndex := pieceIndex + 1
              let compress := (some (pieceIndex))
              loop address compress pieceIndex pointer (by (try simp_all +zetaDelta); try omega)
          else do
            let value := 0
            let length := 0
            let rec innerLoop (length : Nat) (pointer : Int) (value : Nat) : Bikeshed2Lean.ParseM ValidationError (Nat × Int × Nat) := do
              if loopCondition : ((length < 4) && (match (if pointer < 0 then none else inputChars[pointer.toNat]?) with | some char => Infra.isASCIIHexDigit char | none => false)) then do
                let value := ((value * (0x10 : Nat)) + (Bikeshed2Lean.hexDigitVal ((if pointer < 0 then none else inputChars[pointer.toNat]?).getD '\x00')))
                let pointer : Int := pointer + (1 : Int)
                let length := length + 1
                innerLoop length pointer value
              else
                pure (length, pointer, value)
            termination_by 4 - length
            decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
            let (length, pointer, value) ← innerLoop length pointer value
            if branchCondition : ((Bikeshed2Lean.isIdentical ((if pointer < 0 then none else inputChars[pointer.toNat]?)) ((some ('.'))))) then do
              if branchCondition : ((Bikeshed2Lean.isIdentical (length) (0))) then do
                Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                Bikeshed2Lean.MonadParse.fail
              else do
                let pointer : Int := pointer - (length : Int)
                if branchCondition : ((pieceIndex > 6)) then do
                  Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6TooManyPieces
                  Bikeshed2Lean.MonadParse.fail
                else do
                  let numbersSeen := 0
                  let rec innerLoop2 (address : List UInt16) (numbersSeen : Nat) (pieceIndex : Nat) (pointer : Int) (boundProof : numbersSeen ≤ 4) : Bikeshed2Lean.ParseM ValidationError ((List UInt16) × Nat × Nat × Int) := do
                    if loopCondition : (((if pointer < 0 then none else inputChars[pointer.toNat]?).isSome)) then do
                      let ipv4Piece : Option Nat := none
                      let ⟨pointer, boundProof⟩ : { nextState : Int // numbersSeen < 4 } ← if branchCondition : ((numbersSeen > 0)) then do
                        if branchCondition : ((Bikeshed2Lean.isIdentical ((if pointer < 0 then none else inputChars[pointer.toNat]?)) ((some ('.')))) && (numbersSeen < 4)) then do
                          let pointer : Int := pointer + (1 : Int)
                          pure ⟨pointer, by (try simp_all +zetaDelta); try omega⟩
                        else do
                          Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                          Bikeshed2Lean.MonadParse.fail
                      else do
                        pure ⟨pointer, by (try simp_all +zetaDelta); try omega⟩
                      if branchCondition : (!(match (if pointer < 0 then none else inputChars[pointer.toNat]?) with | some char => Infra.isASCIIDigit char | none => false)) then do
                        Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                        Bikeshed2Lean.MonadParse.fail
                      else do
                        let rec nestedLoop (ipv4Piece : Option Nat) (pointer : Int) : Bikeshed2Lean.ParseM ValidationError ((Option Nat) × Int) := do
                          if pointerProof : (0 ≤ pointer ∧ pointer < (List.length input.toList : Int)) then do
                            if loopCondition : ((match (if pointer < 0 then none else inputChars[pointer.toNat]?) with | some char => Infra.isASCIIDigit char | none => false)) then do
                              let number := (Bikeshed2Lean.decDigitVal ((if pointer < 0 then none else inputChars[pointer.toNat]?).getD '\x00'))
                              let ipv4Piece ← if branchCondition : ((ipv4Piece.isNone)) then do
                                let ipv4Piece := (some (number))
                                pure ipv4Piece
                              else do
                                if branchCondition : ((Bikeshed2Lean.isIdentical (ipv4Piece) ((some (0))))) then do
                                  Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                                  Bikeshed2Lean.MonadParse.fail
                                else do
                                  let ipv4Piece := (some ((((ipv4Piece.getD 0) * 10) + number)))
                                  pure ipv4Piece
                              if branchCondition : (((ipv4Piece.getD 0) > 255)) then do
                                Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6OutOfRangePart
                                Bikeshed2Lean.MonadParse.fail
                              else do
                                let pointer : Int := pointer + (1 : Int)
                                nestedLoop ipv4Piece pointer
                            else
                              pure (ipv4Piece, pointer)
                          else
                            pure (ipv4Piece, pointer)
                        termination_by ((List.length input.toList : Int) - pointer).toNat
                        decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
                        let (ipv4Piece, pointer) ← nestedLoop ipv4Piece pointer
                        let address := address.set (pieceIndex) ((UInt16.ofNat ((((address[pieceIndex]!).toNat) * 0x100) + (ipv4Piece.getD 0))))
                        let numbersSeen := numbersSeen + 1
                        if branchCondition : ((Bikeshed2Lean.isIdentical (numbersSeen) (2)) || (Bikeshed2Lean.isIdentical (numbersSeen) (4))) then do
                          let pieceIndex := pieceIndex + 1
                          innerLoop2 address numbersSeen pieceIndex pointer (by (try simp_all +zetaDelta); try omega)
                        else do
                          innerLoop2 address numbersSeen pieceIndex pointer (by (try simp_all +zetaDelta); try omega)
                    else
                      pure (address, numbersSeen, pieceIndex, pointer)
                  termination_by 4 - numbersSeen
                  decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
                  let (address, numbersSeen, pieceIndex, pointer) ← innerLoop2 address numbersSeen pieceIndex pointer (by (try simp_all +zetaDelta); try omega)
                  if branchCondition : (!(Bikeshed2Lean.isIdentical (numbersSeen) (4))) then do
                    Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6TooFewParts
                    Bikeshed2Lean.MonadParse.fail
                  else do
                    pure (address, compress, pieceIndex, pointer)
            else do
              let pointer ← if branchCondition : ((Bikeshed2Lean.isIdentical ((if pointer < 0 then none else inputChars[pointer.toNat]?)) ((some (':'))))) then do
                let pointer : Int := pointer + (1 : Int)
                if branchCondition : (((if pointer < 0 then none else inputChars[pointer.toNat]?).isNone)) then do
                  Bikeshed2Lean.MonadParse.recordError .ipv6InvalidCodePoint
                  Bikeshed2Lean.MonadParse.fail
                else do
                  pure pointer
              else do
                if branchCondition : (((if pointer < 0 then none else inputChars[pointer.toNat]?).isSome)) then do
                  Bikeshed2Lean.MonadParse.recordError .ipv6InvalidCodePoint
                  Bikeshed2Lean.MonadParse.fail
                else do
                  pure pointer
              if branchCondition : ((length > 1) && (value < ((0x10 : Nat) ^ (length - 1)))) then do
                Bikeshed2Lean.MonadParse.recordError .ipv6PieceLeadingZero
                pure ()
              else do
                pure ()
              let address := address.set (pieceIndex) ((UInt16.ofNat value))
              let pieceIndex := pieceIndex + 1
              loop address compress pieceIndex pointer (by (try simp_all +zetaDelta); try omega)
      else
        pure (address, compress, pieceIndex, pointer)
    termination_by 8 - pieceIndex
    decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
    let (address, compress, pieceIndex, _) ← loop address compress pieceIndex pointer (by (try simp_all +zetaDelta); try omega)
    let (address, pieceIndex) ← if (compress.isSome) then do
      let swaps := (pieceIndex - (compress.getD 0))
      let pieceIndex := 7
      let rec loop2 (address : List UInt16) (pieceIndex : Nat) (swaps : Nat) : Bikeshed2Lean.ParseM ValidationError ((List UInt16) × Nat × Nat) := do
        if loopCondition : ((!(Bikeshed2Lean.isIdentical (pieceIndex) (0))) && (swaps > 0)) then do
          let address := Bikeshed2Lean.swapAt address (pieceIndex) ((((compress.getD 0) + swaps) - 1))
          let pieceIndex := pieceIndex - 1
          let swaps := swaps - 1
          loop2 address pieceIndex swaps
        else
          pure (address, pieceIndex, swaps)
      termination_by swaps
      decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
      let (address, pieceIndex, _) ← loop2 address pieceIndex swaps
      pure (address, pieceIndex)
    else do
      if (compress.isNone) && (!(Bikeshed2Lean.isIdentical (pieceIndex) (8))) then do
        Bikeshed2Lean.MonadParse.recordError .ipv6TooFewPieces
        Bikeshed2Lean.MonadParse.fail
      else do
        pure (address, pieceIndex)
    pure (address)
  ) input.toList

/-- Compiled from `url.bs`:L2166 (`#url-path`). -/
inductive URLPath where
  | opaque (val : Infra.ASCIIString)
  | list (val : List Infra.ASCIIString)
  deriving DecidableEq, Repr

instance : Inhabited URLPath := ⟨.list []⟩

def URLPath.isOpaque : URLPath → Bool
  | .opaque _ => true
  | _ => false
@[simp] theorem URLPath.isOpaque_opaque (value : Infra.ASCIIString) : URLPath.isOpaque (.opaque value) = true := rfl
@[simp] theorem URLPath.isOpaque_list (value : List Infra.ASCIIString) : URLPath.isOpaque (.list value) = false := rfl

def URLPath.isList : URLPath → Bool
  | .list _ => true
  | _ => false
@[simp] theorem URLPath.isList_opaque (value : Infra.ASCIIString) : URLPath.isList (.opaque value) = false := rfl
@[simp] theorem URLPath.isList_list (value : List Infra.ASCIIString) : URLPath.isList (.list value) = true := rfl

@[simp] theorem URLPath.isList_eq_not_isOpaque (value : URLPath) :
    URLPath.isList value = !(URLPath.isOpaque value) := by
  cases value <;> rfl

/-- Compiled from `url.bs`:L2002. -/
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

/-- Compiled from `url.bs`:L2180 (`#single-dot-path-segment`). -/
def isSingleDotSegment (input : Infra.ASCIIString) : Bool :=
  (Bikeshed2Lean.isIdentical (input.val) (".")) || (Infra.isASCIICaseInsensitive input.val "%2e")

/-- Compiled from `url.bs`:L2186 (`#double-dot-path-segment`). -/
def isDoubleDotSegment (input : Infra.ASCIIString) : Bool :=
  (Bikeshed2Lean.isIdentical (input.val) ("..")) || ((Infra.isASCIICaseInsensitive input.val ".%2e") || (Infra.isASCIICaseInsensitive input.val "%2e.") || (Infra.isASCIICaseInsensitive input.val "%2e%2e"))

/-- Compiled from `url.bs`:L2199 (`#default-port`). -/
def defaultPort (key : Infra.ASCIIString) : Option UInt16 :=
  match key.val with
  | "ftp" => some 21
  | "file" => none
  | "http" => some 80
  | "https" => some 443
  | "ws" => some 80
  | "wss" => some 443
  | _ => none

/-- Compiled from `url.bs`:L2199 (`#special-scheme`). -/
def isSpecialScheme (key : Infra.ASCIIString) : Bool :=
  key.val == "ftp" || key.val == "file" || key.val == "http" || key.val == "https"
    || key.val == "ws" || key.val == "wss"

/-- Compiled from `url.bs`:L2210 (`#is-special`). -/
def URLRecord.isSpecial (value : URLRecord) : Bool :=
  (isSpecialScheme value.scheme)

/-- Compiled from `url.bs`:L2211 (`#is-not-special`). -/
def URLRecord.isNotSpecial (value : URLRecord) : Bool :=
  !(URLRecord.isSpecial value)

/-- Compiled from `url.bs`:L2215 (`#include-credentials`). -/
def URLRecord.includesCredentials (value : URLRecord) : Bool :=
  (!(Bikeshed2Lean.isIdentical (value.username.val) (""))) || (!(Bikeshed2Lean.isIdentical (value.password.val) ("")))

/-- Compiled from `url.bs`:L2219 (`#url-opaque-path`). -/
def URLRecord.opaquePath (value : URLRecord) : Bool :=
  (URLPath.isOpaque value.path)

/-- Compiled from `url.bs`:L2222 (`#cannot-have-a-username-password-port`). -/
def cannotHaveUsernamePasswordPort (value : URLRecord) : Bool :=
  ((value.host.isNone) || (match value.host with | some .empty => true | _ => false)) || (Bikeshed2Lean.isIdentical (value.scheme.val) ("file"))

/-- Compiled from `url.bs`:L2233 (`#windows-drive-letter`). -/
def isWindowsDriveLetter (input : String) : Bool :=
  (input.toList.length == 2) && ((match (input.toList[0]?) with | some char => Infra.isASCIIAlpha char | none => false) && ((Bikeshed2Lean.isIdentical ((input.toList[1]?)) ((some (':')))) || (Bikeshed2Lean.isIdentical ((input.toList[1]?)) ((some ('|'))))))

/-- Compiled from `url.bs`:L2236 (`#normalized-windows-drive-letter`). -/
def isNormalizedWindowsDriveLetter (input : String) : Bool :=
  (isWindowsDriveLetter input) && ((Bikeshed2Lean.isIdentical ((input.toList[1]?)) ((some (':')))))

/-- Compiled from `url.bs`:L2243 (`#start-with-a-windows-drive-letter`). -/
def startsWithWindowsDriveLetter (input : String) : Bool :=
  (((Infra.stringLength input) ≥ 2)) && (isWindowsDriveLetter (String.ofList (input.toList.take 2))) && ((Bikeshed2Lean.isIdentical ((Infra.stringLength input)) (2)) || ((Bikeshed2Lean.isIdentical ((input.toList[2]?)) ('/')) || (Bikeshed2Lean.isIdentical ((input.toList[2]?)) ('\\')) || (Bikeshed2Lean.isIdentical ((input.toList[2]?)) ('?')) || (Bikeshed2Lean.isIdentical ((input.toList[2]?)) ('#'))))

def startsWithWindowsDriveLetterList (chars : List Char) : Bool :=
  startsWithWindowsDriveLetter (String.ofList chars)

/-- Compiled from `url.bs`:L2422 (`#url-code-points`). -/
def isURLCodePoint (char : Char) : Bool :=
  Infra.isASCIIAlphanumeric char || char == '!' || char == '$' || char == '&' || char == '\''
    || char == '(' || char == ')' || char == '*' || char == '+' || char == ',' || char == '-'
    || char == '.' || char == '/' || char == ':' || char == ';' || char == '=' || char == '?'
    || char == '@' || char == '_' || char == '~'
    || (0x00A0 ≤ char.toNat && char.toNat ≤ 0x10FFFD && !(Infra.isSurrogate char) && !(Infra.isNoncharacter char))

/-- Compiled from `url.bs`:L1666 (`#concept-opaque-host-parser`). -/
def opaqueHostParser (input : String) : Bikeshed2Lean.ParseOutcome ValidationError Host :=
  Bikeshed2Lean.runParseM (do
    if (input.toList.any isForbiddenHostCP) then do
      Bikeshed2Lean.MonadParse.recordError .hostInvalidCodePoint
      Bikeshed2Lean.MonadParse.fail
    else do
      if (input.toList.any (fun char => !(isURLCodePoint char) && char != '%')) then do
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
      if branchCondition : ((Bikeshed2Lean.isIdentical (output.val) (""))) then do
        pure (URL.Host.empty)
      else do
        pure ((URL.OpaqueHost.mk output (by simpa using branchCondition)))
  ) input.toList

/-- Compiled from `url.bs`:L1230 (`#concept-host-parser`). -/
def hostParser (input : String) (isOpaque : Bool := false) : Bikeshed2Lean.ParseOutcome ValidationError Host :=
  Bikeshed2Lean.runParseM (do
    if (input.startsWith "[") then do
      if !(input.endsWith "]") then do
        Bikeshed2Lean.MonadParse.recordError .ipv6Unclosed
        Bikeshed2Lean.MonadParse.fail
      else do
        let parseResult := (ipv6Parser (String.ofList ((input.toList.drop 1).dropLast)))
        Bikeshed2Lean.recordErrors parseResult.errors
        match parseResult.value with
        | none => Bikeshed2Lean.MonadParse.fail
        | some value => pure value
    else do
      if (Bikeshed2Lean.isIdentical (isOpaque) (true)) then do
        let parseResult := (opaqueHostParser input)
        Bikeshed2Lean.recordErrors parseResult.errors
        match parseResult.value with
        | none => Bikeshed2Lean.MonadParse.fail
        | some value => pure value
      else do
        if hasPercentEncodedByte input then do
          Bikeshed2Lean.MonadParse.recordError .domainPercentEncoded
          pure ()
        else do
          pure ()
        let domain := (Encoding.utf8DecodeWithoutBOM (Bikeshed2Lean.SeqLike.toList (percentDecodeString input)))
        let parseResult := (domainParser (String.ofList domain) false)
        Bikeshed2Lean.recordErrors parseResult.errors
        match parseResult.value with
        | none => do
          Bikeshed2Lean.MonadParse.fail
        | some asciiDomain => do
          if endsInNumber asciiDomain.val (by simpa [Bikeshed2Lean.isIdentical] using asciiDomain.nonEmpty) then do
            if !(Infra.isASCIIString input) then do
              Bikeshed2Lean.MonadParse.recordError .ipv4NonASCIIInput
              pure ()
            else do
              pure ()
            let parseResult := (ipv4Parser asciiDomain.val)
            Bikeshed2Lean.recordErrors parseResult.errors
            match parseResult.value with
            | none => Bikeshed2Lean.MonadParse.fail
            | some value => pure value
          else do
            pure (asciiDomain)
  ) input.toList

/-- Compiled from `url.bs`:L2470 (`#url-units`). -/
def isURLUnitsList (excluded : Char → Bool) (chars : List Char) : Bool :=
  Bikeshed2Lean.matchesEscapedUnits isURLCodePoint '%' Infra.isASCIIHexDigit excluded chars

/-- Compiled from `url.bs`:L3453 (`#set-the-username`). -/
def setUsername (url : URLRecord) (username : String) : URLRecord :=
  let url := { url with username := (utf8PercentEncodeSpec username PercentEncodeSet.userinfo) }
  url

/-- Compiled from `url.bs`:L3460 (`#set-the-password`). -/
def setPassword (url : URLRecord) (password : String) : URLRecord :=
  let url := { url with password := (utf8PercentEncodeSpec password PercentEncodeSet.userinfo) }
  url

/-- Compiled from `url.bs`:L4125 (`#usernameSetter`). -/
def setUsernameAttr (targetURL : URLRecord) (newValue : String) : URLRecord :=
  if cannotHaveUsernamePasswordPort targetURL then
    targetURL
  else
    let targetURL := (setUsername targetURL newValue)
    targetURL

/-- Compiled from `url.bs`:L4141 (`#passwordSetter`). -/
def setPasswordAttr (targetURL : URLRecord) (newValue : String) : URLRecord :=
  if cannotHaveUsernamePasswordPort targetURL then
    targetURL
  else
    let targetURL := (setPassword targetURL newValue)
    targetURL

/-- Compiled from `url.bs`:L1170 (`#valid-domain-string`). -/
def ValidDomainString (input : String) : Prop :=
  isValidDomain input = true

/-- Compiled from `url.bs`:L1173 (`#valid-ipv4-address-string`). -/
def ValidIPv4AddressString (input : String) : Prop :=
  ∃ segments : List String, segments.length = 4 ∧ (∀ segment ∈ segments, Bikeshed2Lean.isShortestRadixInRange 10 0 255 segment = true) ∧ input = String.ofList (List.intercalate ['.'] (segments.map String.toList))

/-- Compiled from `url.bs`:L1200 (`#valid-ipv6-piece-string`). -/
def ValidIPv6PieceString (input : String) : Prop :=
  Bikeshed2Lean.isShortestRadixInRange 16 0 65535 input = true

/-- Compiled from `url.bs`:L1197 (`#valid-ipv6-pieces-string`). -/
def ValidIPv6PiecesString (measure : Nat) (input : String) : Prop :=
  measure ≥ 1 ∧ ∃ segments : List String, segments.length = measure ∧ (∀ segment ∈ segments, ValidIPv6PieceString segment) ∧ input = String.ofList (List.intercalate [':'] (segments.map String.toList))

/-- Compiled from `url.bs`:L1189 (`#valid-ipv6-pieces-and-ipv4-string`). -/
def ValidIPv6PiecesAndIPv4String (measure : Nat) (input : String) : Prop :=
  (measure ≥ 3 ∧ ∃ (part1 : String) (part2 : String), ValidIPv6PiecesString (measure - 2) part1 ∧ (ValidIPv4AddressString part2) ∧ input = part1 ++ ":" ++ part2) ∨ (measure = 2 ∧ ValidIPv4AddressString input)

/-- Compiled from `url.bs`:L1177 (`#valid-ipv6-address-string`). -/
def ValidIPv6AddressString (input : String) : Prop :=
  (ValidIPv6PiecesString 8 input) ∨ (ValidIPv6PiecesAndIPv4String 8 input) ∨ (∃ (before : String) (after : String) (count1 : Nat) (count2 : Nat), count1 + count2 ≤ 7 ∧ ((before = "" ∧ count1 = 0) ∨ ValidIPv6PiecesString count1 before) ∧ ((after = "" ∧ count2 = 0) ∨ (ValidIPv6PiecesString count2 after) ∨ (ValidIPv6PiecesAndIPv4String count2 after)) ∧ input = before ++ "::" ++ after)

/-- Compiled from `url.bs`:L1139 (`#valid-host-string`). -/
def ValidHostString (input : String) : Prop :=
  (ValidDomainString input) ∨ (ValidIPv4AddressString input) ∨ (∃ (part : String), (ValidIPv6AddressString part) ∧ input = "[" ++ part ++ "]")

/-- Compiled from `url.bs`:L1212 (`#valid-opaque-host-string`). -/
def ValidOpaqueHostString (input : String) : Prop :=
  (isURLUnitsList isForbiddenHostCP input.toList = true ∧ input ≠ "") ∨ (∃ (part : String), (ValidIPv6AddressString part) ∧ input = "[" ++ part ++ "]")

/-- Compiled from `url.bs`:L2317 (`#url-scheme-string`). -/
def URLSchemeString (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), (∃ char : Char, part1 = String.singleton char ∧ (Infra.isASCIIAlpha char) = true) ∧ (∀ char ∈ part2.toList, (Infra.isASCIIAlphanumeric char || char == '+' || char == '-' || char == '.') = true) ∧ input = part1 ++ part2

/-- Well-formedness invariant for `URLRecord`, compiled from `url.bs`:L2014. -/
def URLRecord.Invariant (record : URLRecord) : Prop :=
  URLSchemeString record.scheme.val ∧ Infra.asciiLowercase record.scheme.val = record.scheme.val ∧ (cannotHaveUsernamePasswordPort record = true → record.username.val = "" ∧ record.password.val = "") ∧ Option.elim record.host True Host.Invariant ∧ (URLRecord.isSpecial record = true → record.host.isSome = true ∧ (∀ value, record.host ≠ some (.opaque value)) ∧ (record.host = some .empty → record.scheme.val = "file")) ∧ (URLRecord.isNotSpecial record = true → (∀ value, record.host ≠ some (.domain value)) ∧ (∀ value, record.host ≠ some (.ipv4 value))) ∧ (record.port.isSome = true → URLRecord.opaquePath record = false ∧ cannotHaveUsernamePasswordPort record = false ∧ record.port ≠ defaultPort record.scheme) ∧ (URLRecord.isSpecial record = true → URLPath.isList record.path = true) ∧ (URLRecord.opaquePath record = true → record.host = none ∧ record.username.val = "" ∧ record.password.val = "" ∧ record.port = none)

/-- Compiled from `url.bs`:L2271 (`#shorten-a-urls-path`). -/
def URLRecord.shortenPath (url : URLRecord) (_precondition : URLRecord.opaquePath url = false) : URLRecord :=
  match caseProof : url.path with
  | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))
  | .list path =>
    if (Bikeshed2Lean.isIdentical (url.scheme.val) ("file")) && (Bikeshed2Lean.isIdentical ((Infra.listSize path)) (1)) && (isNormalizedWindowsDriveLetter ((path[0]!)).val) then
      url
    else
      let path := (Infra.listRemove path (fun idx _ => idx == path.length - 1)).2
      let url := { url with path := .list path }
      url

theorem URLRecord.shortenPath_preserves_opaquePath (url : URLRecord) (precondition : URLRecord.opaquePath url = false) :
    URLRecord.opaquePath (URLRecord.shortenPath url precondition) = false := by
  have := precondition
  unfold URLRecord.shortenPath
  repeat (first | (focus (simp_all +zetaDelta; done)) | (focus (simp_all +zetaDelta [URLRecord.opaquePath]; done)) | (focus split))

/-- State enum for `basicURLParserFullWith` (`url.bs`:L2514). -/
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

/-- Termination rank for `URLParserState`: each step must advance the pointer or move to a strictly smaller rank. -/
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

/-- Mutable state threaded through `basicURLParserFullWith` steps. -/
structure URLParserEnv where
  encoding : Encoding.Encoding := Encoding.utf8
  url : URLRecord := ({} : URLRecord)
  buffer : String := ""
  atSignSeen : Bool := false
  insideBrackets : Bool := false
  passwordTokenSeen : Bool := false
  deriving Repr

/-- Per-state preconditions compiled from leading `Assert:` steps in `basicURLParserFullWith`. -/
def basicURLParserFullWith_stateAssert (base : Option URLRecord) : URLParserState → URLParserEnv → Prop
  | .scheme, env => Infra.isASCIIString env.buffer = true
  | .relative, _ => base.isSome = true ∧ Bikeshed2Lean.isIdentical ((base.getD default).scheme.val) ("file") = false ∧ URLRecord.opaquePath (base.getD default) = false
  | .host, env => URLRecord.opaquePath env.url = false
  | .hostname, env => URLRecord.opaquePath env.url = false
  | .fileSlash, env => URLRecord.opaquePath env.url = false
  | .pathStart, env => URLRecord.opaquePath env.url = false
  | .path, env => URLRecord.opaquePath env.url = false ∧ Infra.isASCIIString env.buffer = true
  | .opaquePath, env => URLRecord.opaquePath env.url = true
  | _, _ => True

/-- Step invariant maintained across every transition of `basicURLParserFullWith`. -/
def basicURLParserFullWith_inv (base : Option URLRecord) (state : URLParserState) (env : URLParserEnv) : Prop :=
  Option.elim base True URLRecord.Invariant ∧ basicURLParserFullWith_stateAssert base state env

/-- Initial precondition established before `basicURLParserFullWith` enters its state-machine loop. -/
def basicURLParserFullWith_initPre (base : Option URLRecord) (url : Option URLRecord) (stateOverride : Option URLParserState) (state : URLParserState) (env : URLParserEnv) : Prop :=
  basicURLParserFullWith_inv base state env ∧ Option.elim url True URLRecord.Invariant ∧ (stateOverride = none ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true) ∧ ((stateOverride = none) → (url = none)) ∧ state = (stateOverride.getD URLParserState.schemeStart) ∧ env.url = url.getD ({} : URLRecord) ∧ env.buffer = "" ∧ env.atSignSeen = false ∧ env.insideBrackets = false ∧ env.passwordTokenSeen = false

def basicURLParserFullWith_step_schemeStart (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (_stateValid : basicURLParserFullWith_inv base .schemeStart env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if ((match c with | some char => Infra.isASCIIAlpha char | none => false)) then do
    let env := { env with buffer := (env.buffer.push ((Infra.asciiLowerChar (c.getD '\x00')))) }
    Bikeshed2Lean.setEnv env
    Bikeshed2Lean.setState URLParserState.scheme
  else do
    if (stateOverride.isNone) then do
      Bikeshed2Lean.setState URLParserState.noScheme
      Bikeshed2Lean.decreasePointer (1)
    else do
      Bikeshed2Lean.MonadParse.fail

theorem basicURLParserFullWith_step_schemeStart_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .schemeStart (basicURLParserFullWith_step_schemeStart base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_schemeStart
  spec_advances

def basicURLParserFullWith_step_scheme (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .scheme env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let remainingChars ← Bikeshed2Lean.remaining
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  have bufferValid : Infra.isASCIIString env.buffer = true := stateValid.2
  if branchCondition : ((match c with | some char => Infra.isASCIIAlphanumeric char | none => false) || (Bikeshed2Lean.isIdentical (c) ((some ('+')))) || (Bikeshed2Lean.isIdentical (c) ((some ('-')))) || (Bikeshed2Lean.isIdentical (c) ((some ('.'))))) then do
    let env := { env with buffer := (env.buffer.push ((Infra.asciiLowerChar (c.getD '\x00')))) }
    Bikeshed2Lean.setEnv env
  else do
    if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some (':'))))) then do
      if (stateOverride.isSome) then do
        if ((isSpecialScheme env.url.scheme) && (!(isSpecialScheme ⟨env.buffer, bufferValid⟩))) then do
          Bikeshed2Lean.finish
        else do
          pure ()
        if ((!(isSpecialScheme env.url.scheme)) && (isSpecialScheme ⟨env.buffer, bufferValid⟩)) then do
          Bikeshed2Lean.finish
        else do
          pure ()
        if (((URLRecord.includesCredentials env.url) || (env.url.port.isSome)) && (Bikeshed2Lean.isIdentical (env.buffer) ("file"))) then do
          Bikeshed2Lean.finish
        else do
          pure ()
        if ((Bikeshed2Lean.isIdentical (env.url.scheme.val) ("file")) && (match env.url.host with | some .empty => true | _ => false)) then do
          Bikeshed2Lean.finish
        else do
          pure ()
      else do
        pure ()
      let env := { env with url := { env.url with scheme := ⟨env.buffer, bufferValid⟩ } }
      Bikeshed2Lean.setEnv env
      let ⟨env, joinProof⟩ : { nextEnv : URLParserEnv // nextEnv.buffer = env.buffer } ←
        if (stateOverride.isSome) then do
          let env ← if ((Bikeshed2Lean.isIdentical (env.url.port) ((defaultPort env.url.scheme)))) then do
            let env := { env with url := { env.url with port := none } }
            Bikeshed2Lean.setEnv env
            pure env
          else do
            pure env
          Bikeshed2Lean.finish
        else do
          pure ⟨env, rfl⟩
      have := joinProof
      let env := { env with buffer := "" }
      Bikeshed2Lean.setEnv env
      if branchCondition : ((Bikeshed2Lean.isIdentical (env.url.scheme.val) ("file"))) then do
        if (!((("//" : String).toList).isPrefixOf remainingChars)) then do
          Bikeshed2Lean.MonadParse.recordError .specialSchemeMissingFollowingSolidus
        else do
          pure ()
        Bikeshed2Lean.setState URLParserState.file
      else do
        if branchCondition : ((URLRecord.isSpecial env.url) && (base.isSome) && (Bikeshed2Lean.isIdentical ((base.getD default).scheme) (env.url.scheme))) then do
          have : (URLRecord.isSpecial (base.getD default)) = true := by first | (simp_all [URLRecord.isSpecial]; done) | (simp_all [URLRecord.isSpecial, URLRecord.Invariant]; done)
          Bikeshed2Lean.setState URLParserState.specialRelativeOrAuthority
        else do
          if (URLRecord.isSpecial env.url) then do
            Bikeshed2Lean.setState URLParserState.specialAuthoritySlashes
          else do
            if ((remainingChars.head? == some '/')) then do
              Bikeshed2Lean.setState URLParserState.pathOrAuthority
              Bikeshed2Lean.increasePointer (1)
            else do
              let env := { env with url := { env.url with path := (URLPath.opaque (⟨"", rfl⟩)) } }
              Bikeshed2Lean.setEnv env
              Bikeshed2Lean.setState URLParserState.opaquePath
    else do
      if (stateOverride.isNone) then do
        let env := { env with buffer := "" }
        Bikeshed2Lean.setEnv env
        Bikeshed2Lean.setState URLParserState.noScheme
        Bikeshed2Lean.startOver
      else do
        Bikeshed2Lean.MonadParse.fail

theorem basicURLParserFullWith_step_scheme_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .scheme (basicURLParserFullWith_step_scheme base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_scheme
  spec_advances

def basicURLParserFullWith_step_noScheme (base : Option URLRecord) (env : URLParserEnv) (_stateValid : basicURLParserFullWith_inv base .noScheme env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if ((base.isNone) || ((URLRecord.opaquePath (base.getD default)) && (!(Bikeshed2Lean.isIdentical (c) ((some ('#'))))))) then do
    Bikeshed2Lean.MonadParse.recordError .missingSchemeNonRelativeURL
    Bikeshed2Lean.MonadParse.fail
  else do
    if ((URLRecord.opaquePath (base.getD default)) && (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
      let env := { env with url := { env.url with scheme := (base.getD default).scheme } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with path := (base.getD default).path } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with query := (base.getD default).query } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with fragment := (some ⟨"", rfl⟩) } }
      Bikeshed2Lean.setEnv env
      Bikeshed2Lean.setState URLParserState.fragment
    else do
      if (!(Bikeshed2Lean.isIdentical ((base.getD default).scheme.val) ("file"))) then do
        Bikeshed2Lean.setState URLParserState.relative
        Bikeshed2Lean.decreasePointer (1)
      else do
        Bikeshed2Lean.setState URLParserState.file
        Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_noScheme_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .noScheme (basicURLParserFullWith_step_noScheme base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_noScheme
  spec_advances

def basicURLParserFullWith_step_specialRelativeOrAuthority (base : Option URLRecord) (_env : URLParserEnv) (_stateValid : basicURLParserFullWith_inv base .specialRelativeOrAuthority _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let remainingChars ← Bikeshed2Lean.remaining
  if ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) && (remainingChars.head? == some '/')) then do
    Bikeshed2Lean.setState URLParserState.specialAuthorityIgnoreSlashes
    Bikeshed2Lean.increasePointer (1)
  else do
    Bikeshed2Lean.MonadParse.recordError .specialSchemeMissingFollowingSolidus
    Bikeshed2Lean.setState URLParserState.relative
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_specialRelativeOrAuthority_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .specialRelativeOrAuthority (basicURLParserFullWith_step_specialRelativeOrAuthority base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_specialRelativeOrAuthority
  spec_advances

def basicURLParserFullWith_step_pathOrAuthority (base : Option URLRecord) (_env : URLParserEnv) (_stateValid : basicURLParserFullWith_inv base .pathOrAuthority _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if ((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) then do
    Bikeshed2Lean.setState URLParserState.authority
  else do
    Bikeshed2Lean.setState URLParserState.path
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_pathOrAuthority_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .pathOrAuthority (basicURLParserFullWith_step_pathOrAuthority base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_pathOrAuthority
  spec_advances

def basicURLParserFullWith_step_relative (base : Option URLRecord) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .relative env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  have : base.isSome = true := stateValid.2.1
  have : Bikeshed2Lean.isIdentical ((base.getD default).scheme.val) ("file") = false := stateValid.2.2.1
  have : URLRecord.opaquePath (base.getD default) = false := stateValid.2.2.2
  let env := { env with url := { env.url with scheme := (base.getD default).scheme } }
  Bikeshed2Lean.setEnv env
  if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) then do
    Bikeshed2Lean.setState URLParserState.relativeSlash
  else do
    if branchCondition : ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
      Bikeshed2Lean.setState URLParserState.relativeSlash
    else do
      let env := { env with url := { env.url with username := (base.getD default).username } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with password := (base.getD default).password } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with host := (base.getD default).host } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with port := (base.getD default).port } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with path := (base.getD default).path } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with query := (base.getD default).query } }
      Bikeshed2Lean.setEnv env
      if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some ('?'))))) then do
        let env := { env with url := { env.url with query := (some ⟨"", rfl⟩) } }
        Bikeshed2Lean.setEnv env
        Bikeshed2Lean.setState URLParserState.query
      else do
        if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
          let env := { env with url := { env.url with fragment := (some ⟨"", rfl⟩) } }
          Bikeshed2Lean.setEnv env
          Bikeshed2Lean.setState URLParserState.fragment
        else do
          if branchCondition : ((c.isSome)) then do
            let env := { env with url := { env.url with query := none } }
            Bikeshed2Lean.setEnv env
            have argProof : URLRecord.opaquePath env.url = false := (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.opaquePath]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme] at *); (try simp_all +zetaDelta); done))))
            let env := { env with url := (URLRecord.shortenPath env.url argProof) }
            Bikeshed2Lean.setEnv env
            Bikeshed2Lean.setState URLParserState.path
            Bikeshed2Lean.decreasePointer (1)
          else do
            pure ()

theorem basicURLParserFullWith_step_relative_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .relative (basicURLParserFullWith_step_relative base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_relative
  spec_advances

def basicURLParserFullWith_step_relativeSlash (base : Option URLRecord) (env : URLParserEnv) (_stateValid : basicURLParserFullWith_inv base .relativeSlash env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if ((URLRecord.isSpecial env.url) && ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
    if ((Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
    else do
      pure ()
    Bikeshed2Lean.setState URLParserState.specialAuthorityIgnoreSlashes
  else do
    if ((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) then do
      Bikeshed2Lean.setState URLParserState.authority
    else do
      let env := { env with url := { env.url with username := (base.getD default).username } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with password := (base.getD default).password } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with host := (base.getD default).host } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with port := (base.getD default).port } }
      Bikeshed2Lean.setEnv env
      Bikeshed2Lean.setState URLParserState.path
      Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_relativeSlash_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .relativeSlash (basicURLParserFullWith_step_relativeSlash base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_relativeSlash
  spec_advances

def basicURLParserFullWith_step_specialAuthoritySlashes (base : Option URLRecord) (_env : URLParserEnv) (_stateValid : basicURLParserFullWith_inv base .specialAuthoritySlashes _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let remainingChars ← Bikeshed2Lean.remaining
  if ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) && (remainingChars.head? == some '/')) then do
    Bikeshed2Lean.setState URLParserState.specialAuthorityIgnoreSlashes
    Bikeshed2Lean.increasePointer (1)
  else do
    Bikeshed2Lean.MonadParse.recordError .specialSchemeMissingFollowingSolidus
    Bikeshed2Lean.setState URLParserState.specialAuthorityIgnoreSlashes
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_specialAuthoritySlashes_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .specialAuthoritySlashes (basicURLParserFullWith_step_specialAuthoritySlashes base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_specialAuthoritySlashes
  spec_advances

def basicURLParserFullWith_step_specialAuthorityIgnoreSlashes (base : Option URLRecord) (_env : URLParserEnv) (_stateValid : basicURLParserFullWith_inv base .specialAuthorityIgnoreSlashes _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if ((!(Bikeshed2Lean.isIdentical (c) ((some ('/'))))) && (!(Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
    Bikeshed2Lean.setState URLParserState.authority
    Bikeshed2Lean.decreasePointer (1)
  else do
    Bikeshed2Lean.MonadParse.recordError .specialSchemeMissingFollowingSolidus

theorem basicURLParserFullWith_step_specialAuthorityIgnoreSlashes_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .specialAuthorityIgnoreSlashes (basicURLParserFullWith_step_specialAuthorityIgnoreSlashes base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_specialAuthorityIgnoreSlashes
  spec_advances

def basicURLParserFullWith_step_authority (base : Option URLRecord) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .authority env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some ('@'))))) then do
    Bikeshed2Lean.MonadParse.recordError .invalidCredentials
    let ⟨env, joinProof⟩ : { nextEnv : URLParserEnv // nextEnv.url = env.url } ←
      if ((Bikeshed2Lean.isIdentical (env.atSignSeen) (true))) then do
        let env := { env with buffer := (("%40") ++ env.buffer) }
        Bikeshed2Lean.setEnv env
        pure ⟨env, rfl⟩
      else do
        pure ⟨env, rfl⟩
    have := joinProof
    let env := { env with atSignSeen := true }
    Bikeshed2Lean.setEnv env
    Bikeshed2Lean.forEachStepM (env.buffer.toList) (fun codePoint => do
      let env ← Bikeshed2Lean.getEnv
      if (Bikeshed2Lean.isIdentical (codePoint) (':')) && (Bikeshed2Lean.isIdentical (env.passwordTokenSeen) (false)) then do
        Bikeshed2Lean.modifyEnv fun env => { env with passwordTokenSeen := true }
        pure (Bikeshed2Lean.LoopStep.next ())
      else do
        let encodedCodePoints ← pure ((utf8PercentEncodeScalar codePoint PercentEncodeSet.userinfo))
        if (Bikeshed2Lean.isIdentical (env.passwordTokenSeen) (true)) then do
          Bikeshed2Lean.modifyEnv fun env => { env with url := { env.url with password := ⟨(env.url.password).val ++ (encodedCodePoints).val, by have targetValid := (env.url.password).valid; have valValid := (encodedCodePoints).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩ } }
          pure (Bikeshed2Lean.LoopStep.next ())
        else do
          Bikeshed2Lean.modifyEnv fun env => { env with url := { env.url with username := ⟨(env.url.username).val ++ (encodedCodePoints).val, by have targetValid := (env.url.username).valid; have valValid := (encodedCodePoints).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩ } }
          pure (Bikeshed2Lean.LoopStep.next ())
    )
    let env ← Bikeshed2Lean.getEnv
    let env := { env with buffer := "" }
    Bikeshed2Lean.setEnv env
  else do
    if (((c.isNone) || (Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('?')))) || (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) || ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
      if ((Bikeshed2Lean.isIdentical (env.atSignSeen) (true)) && (Bikeshed2Lean.isIdentical (env.buffer) (""))) then do
        Bikeshed2Lean.MonadParse.recordError .hostMissing
        Bikeshed2Lean.MonadParse.fail
      else do
        pure ()
      Bikeshed2Lean.decreasePointer (((Infra.stringCodePointLength env.buffer) + 1))
      let env := { env with buffer := "" }
      Bikeshed2Lean.setEnv env
      Bikeshed2Lean.setState URLParserState.host
    else do
      let env := { env with buffer := (env.buffer.push ((c.getD '\x00'))) }
      Bikeshed2Lean.setEnv env

theorem basicURLParserFullWith_step_authority_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .authority (basicURLParserFullWith_step_authority base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_authority
  spec_advances

def basicURLParserFullWith_step_host (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (_stateValid : basicURLParserFullWith_inv base .host env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if ((stateOverride.isSome) && (Bikeshed2Lean.isIdentical (env.url.scheme.val) ("file"))) then do
    Bikeshed2Lean.decreasePointer (1)
    Bikeshed2Lean.setState URLParserState.fileHost
  else do
    if ((Bikeshed2Lean.isIdentical (c) ((some (':')))) && (Bikeshed2Lean.isIdentical (env.insideBrackets) (false))) then do
      if ((Bikeshed2Lean.isIdentical (env.buffer) (""))) then do
        Bikeshed2Lean.MonadParse.recordError .hostMissing
        Bikeshed2Lean.MonadParse.fail
      else do
        pure ()
      if ((stateOverride.isSome) && (Bikeshed2Lean.isIdentical (stateOverride) ((some URLParserState.hostname)))) then do
        Bikeshed2Lean.MonadParse.fail
      else do
        pure ()
      let parseResult ← pure ((hostFn env.buffer (URLRecord.isNotSpecial env.url)))
      Bikeshed2Lean.recordErrors parseResult.errors
      match parseResult.value with
      | none => Bikeshed2Lean.MonadParse.fail
      | some host => do
        let env := { env with url := { env.url with host := (some (host)) } }
        Bikeshed2Lean.setEnv env
        let env := { env with buffer := "" }
        Bikeshed2Lean.setEnv env
        Bikeshed2Lean.setState URLParserState.port
    else do
      if (((c.isNone) || (Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('?')))) || (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) || ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
        Bikeshed2Lean.decreasePointer (1)
        if ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (env.buffer) (""))) then do
          Bikeshed2Lean.MonadParse.recordError .hostMissing
          Bikeshed2Lean.MonadParse.fail
        else do
          if ((stateOverride.isSome) && (Bikeshed2Lean.isIdentical (env.buffer) ("")) && ((URLRecord.includesCredentials env.url) || (env.url.port.isSome))) then do
            Bikeshed2Lean.MonadParse.fail
          else do
            pure ()
        let parseResult ← pure ((hostFn env.buffer (URLRecord.isNotSpecial env.url)))
        Bikeshed2Lean.recordErrors parseResult.errors
        match parseResult.value with
        | none => Bikeshed2Lean.MonadParse.fail
        | some host => do
          let env := { env with url := { env.url with host := (some (host)) } }
          Bikeshed2Lean.setEnv env
          let env := { env with buffer := "" }
          Bikeshed2Lean.setEnv env
          Bikeshed2Lean.setState URLParserState.pathStart
          if (stateOverride.isSome) then do
            Bikeshed2Lean.finish
          else do
            pure ()
      else do
        let env ← if ((Bikeshed2Lean.isIdentical (c) ((some ('['))))) then do
          let env := { env with insideBrackets := true }
          Bikeshed2Lean.setEnv env
          pure env
        else do
          pure env
        let env ← if ((Bikeshed2Lean.isIdentical (c) ((some (']'))))) then do
          let env := { env with insideBrackets := false }
          Bikeshed2Lean.setEnv env
          pure env
        else do
          pure env
        let env := { env with buffer := (env.buffer.push ((c.getD '\x00'))) }
        Bikeshed2Lean.setEnv env

theorem basicURLParserFullWith_step_host_advances (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .host env) : Bikeshed2Lean.AdvancesAtMost URLParserState.rank 13 (basicURLParserFullWith_step_host hostFn base stateOverride env stateValid) := by
  unfold basicURLParserFullWith_step_host
  spec_advances

theorem basicURLParserFullWith_step_host_progress (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .host (basicURLParserFullWith_step_host hostFn base stateOverride) := by
  exact Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost URLParserState.rank (basicURLParserFullWith_inv base) .host (basicURLParserFullWith_step_host hostFn base stateOverride) (fun env stateValid => basicURLParserFullWith_step_host_advances hostFn base stateOverride env stateValid)

def basicURLParserFullWith_step_hostname (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .hostname env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit :=
  basicURLParserFullWith_step_host hostFn base stateOverride env stateValid

theorem basicURLParserFullWith_step_hostname_progress (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .hostname (basicURLParserFullWith_step_hostname hostFn base stateOverride) := by
  exact Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost URLParserState.rank (basicURLParserFullWith_inv base) .hostname (basicURLParserFullWith_step_hostname hostFn base stateOverride) (fun env stateValid => basicURLParserFullWith_step_host_advances hostFn base stateOverride env stateValid)

def basicURLParserFullWith_step_port (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (_stateValid : basicURLParserFullWith_inv base .port env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if ((match c with | some char => Infra.isASCIIDigit char | none => false)) then do
    let env := { env with buffer := (env.buffer.push ((c.getD '\x00'))) }
    Bikeshed2Lean.setEnv env
  else do
    if (((c.isNone) || (Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('?')))) || (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) || ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) || (stateOverride.isSome)) then do
      if (!(Bikeshed2Lean.isIdentical (env.buffer) (""))) then do
        let port := (Bikeshed2Lean.parseRadixNat 10 env.buffer.toList)
        if ((port ≥ 65536)) then do
          Bikeshed2Lean.MonadParse.recordError .portOutOfRange
          Bikeshed2Lean.MonadParse.fail
        else do
          pure ()
        let env := { env with url := { env.url with port := (if (Bikeshed2Lean.isIdentical ((some (UInt16.ofNat port))) ((defaultPort env.url.scheme))) then none else (some (UInt16.ofNat port))) } }
        Bikeshed2Lean.setEnv env
        let env := { env with buffer := "" }
        Bikeshed2Lean.setEnv env
        if (stateOverride.isSome) then do
          Bikeshed2Lean.finish
        else do
          pure ()
      else do
        pure ()
      if (stateOverride.isSome) then do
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
  intro env stateValid
  unfold basicURLParserFullWith_step_port
  spec_advances

def basicURLParserFullWith_step_file (base : Option URLRecord) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .file env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let machineState ← Bikeshed2Lean.getMachineState
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  let env := { env with url := { env.url with scheme := ⟨"file", rfl⟩ } }
  Bikeshed2Lean.setEnv env
  let env := { env with url := { env.url with host := URL.Host.empty } }
  Bikeshed2Lean.setEnv env
  if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
    if ((Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
    else do
      pure ()
    Bikeshed2Lean.setState URLParserState.fileSlash
  else do
    if branchCondition : ((base.isSome) && (Bikeshed2Lean.isIdentical ((base.getD default).scheme.val) ("file"))) then do
      let env := { env with url := { env.url with host := (base.getD default).host } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with path := (base.getD default).path } }
      Bikeshed2Lean.setEnv env
      let env := { env with url := { env.url with query := (base.getD default).query } }
      Bikeshed2Lean.setEnv env
      if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some ('?'))))) then do
        let env := { env with url := { env.url with query := (some ⟨"", rfl⟩) } }
        Bikeshed2Lean.setEnv env
        Bikeshed2Lean.setState URLParserState.query
      else do
        if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
          let env := { env with url := { env.url with fragment := (some ⟨"", rfl⟩) } }
          Bikeshed2Lean.setEnv env
          Bikeshed2Lean.setState URLParserState.fragment
        else do
          if branchCondition : ((c.isSome)) then do
            let env := { env with url := { env.url with query := none } }
            Bikeshed2Lean.setEnv env
            if branchCondition : (!(startsWithWindowsDriveLetter (Infra.codePointSubstringToEnd (machineState.pointer.toNat) (String.ofList machineState.input)))) then do
              have argProof : URLRecord.opaquePath env.url = false := (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.opaquePath]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme] at *); (try simp_all +zetaDelta); done))))
              let env := { env with url := (URLRecord.shortenPath env.url argProof) }
              Bikeshed2Lean.setEnv env
            else do
              Bikeshed2Lean.MonadParse.recordError .fileInvalidWindowsDriveLetter
              let env := { env with url := { env.url with path := .list [] } }
              Bikeshed2Lean.setEnv env
            Bikeshed2Lean.setState URLParserState.path
            Bikeshed2Lean.decreasePointer (1)
          else do
            pure ()
    else do
      Bikeshed2Lean.setState URLParserState.path
      Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_file_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .file (basicURLParserFullWith_step_file base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_file
  spec_advances

def basicURLParserFullWith_step_fileSlash (base : Option URLRecord) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .fileSlash env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let machineState ← Bikeshed2Lean.getMachineState
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  have : URLRecord.opaquePath env.url = false := stateValid.2
  if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
    if ((Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
    else do
      pure ()
    Bikeshed2Lean.setState URLParserState.fileHost
  else do
    if branchCondition : ((base.isSome) && (Bikeshed2Lean.isIdentical ((base.getD default).scheme.val) ("file"))) then do
      let env := { env with url := { env.url with host := (base.getD default).host } }
      Bikeshed2Lean.setEnv env
      if branchCondition : ((!(startsWithWindowsDriveLetter (Infra.codePointSubstringToEnd (machineState.pointer.toNat) (String.ofList machineState.input)))) && (((match caseProof : (base.getD default).path with | .list items => items | .opaque _ => False.elim (by cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))).length) > 0) && (isNormalizedWindowsDriveLetter (((match caseProof : (base.getD default).path with | .list items => items | .opaque _ => False.elim (by cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done)))[0]!)).val)) then do
        let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .list items => .list (Infra.listAppend items (((match caseProof : (base.getD default).path with | .list items => items | .opaque _ => False.elim (by cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done)))[0]!))) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
        Bikeshed2Lean.setEnv env
      else do
        pure ()
    else do
      pure ()
    Bikeshed2Lean.setState URLParserState.path
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserFullWith_step_fileSlash_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .fileSlash (basicURLParserFullWith_step_fileSlash base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_fileSlash
  spec_advances

def basicURLParserFullWith_step_fileHost (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .fileHost env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  if branchCondition : ((c.isNone) || (Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('\\')))) || (Bikeshed2Lean.isIdentical (c) ((some ('?')))) || (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
    Bikeshed2Lean.decreasePointer (1)
    if branchCondition : ((stateOverride.isNone) && (isWindowsDriveLetter env.buffer)) then do
      Bikeshed2Lean.MonadParse.recordError .fileInvalidWindowsDriveLetterHost
      Bikeshed2Lean.setState URLParserState.path
    else do
      if branchCondition : ((Bikeshed2Lean.isIdentical (env.buffer) (""))) then do
        let env := { env with url := { env.url with host := URL.Host.empty } }
        Bikeshed2Lean.setEnv env
        if (stateOverride.isSome) then do
          Bikeshed2Lean.finish
        else do
          pure ()
        Bikeshed2Lean.setState URLParserState.pathStart
      else do
        let parseResult ← pure ((hostFn env.buffer (URLRecord.isNotSpecial env.url)))
        Bikeshed2Lean.recordErrors parseResult.errors
        match parseResult.value with
        | none => Bikeshed2Lean.MonadParse.fail
        | some host => do
          let host ← if (Bikeshed2Lean.isIdentical (host) ((URL.Domain.mk ⟨"localhost", rfl⟩ (by decide)))) then pure (URL.Host.empty) else pure host
          let env := { env with url := { env.url with host := (some (host)) } }
          Bikeshed2Lean.setEnv env
          if (stateOverride.isSome) then do
            Bikeshed2Lean.finish
          else do
            pure ()
          let env := { env with buffer := "" }
          Bikeshed2Lean.setEnv env
          Bikeshed2Lean.setState URLParserState.pathStart
  else do
    let env := { env with buffer := (env.buffer.push ((c.getD '\x00'))) }
    Bikeshed2Lean.setEnv env

theorem basicURLParserFullWith_step_fileHost_progress (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .fileHost (basicURLParserFullWith_step_fileHost hostFn base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_fileHost
  spec_advances

def basicURLParserFullWith_step_pathStart (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .pathStart env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  have : URLRecord.opaquePath env.url = false := stateValid.2
  if branchCondition : (URLRecord.isSpecial env.url) then do
    if ((Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
    else do
      pure ()
    Bikeshed2Lean.setState URLParserState.path
    if ((!(Bikeshed2Lean.isIdentical (c) ((some ('/'))))) && (!(Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
      Bikeshed2Lean.decreasePointer (1)
    else do
      pure ()
  else do
    if branchCondition : ((stateOverride.isNone) && (Bikeshed2Lean.isIdentical (c) ((some ('?'))))) then do
      let env := { env with url := { env.url with query := (some ⟨"", rfl⟩) } }
      Bikeshed2Lean.setEnv env
      Bikeshed2Lean.setState URLParserState.query
    else do
      if branchCondition : ((stateOverride.isNone) && (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
        let env := { env with url := { env.url with fragment := (some ⟨"", rfl⟩) } }
        Bikeshed2Lean.setEnv env
        Bikeshed2Lean.setState URLParserState.fragment
      else do
        if branchCondition : ((c.isSome)) then do
          Bikeshed2Lean.setState URLParserState.path
          if (!(Bikeshed2Lean.isIdentical (c) ((some ('/'))))) then do
            Bikeshed2Lean.decreasePointer (1)
          else do
            pure ()
        else do
          if branchCondition : ((stateOverride.isSome) && (env.url.host.isNone)) then do
            let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .list items => .list (Infra.listAppend items (⟨"", rfl⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
            Bikeshed2Lean.setEnv env
          else do
            pure ()

theorem basicURLParserFullWith_step_pathStart_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .pathStart (basicURLParserFullWith_step_pathStart base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_pathStart
  spec_advances

def basicURLParserFullWith_step_path (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .path env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let remainingChars ← Bikeshed2Lean.remaining
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  have : URLRecord.opaquePath env.url = false := stateValid.2.1
  have bufferValid : Infra.isASCIIString env.buffer = true := stateValid.2.2
  if branchCondition : (((c.isNone) || (Bikeshed2Lean.isIdentical (c) ((some ('/'))))) || ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) || ((stateOverride.isNone) && ((Bikeshed2Lean.isIdentical (c) ((some ('?')))) || (Bikeshed2Lean.isIdentical (c) ((some ('#'))))))) then do
    if ((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidReverseSolidus
    else do
      pure ()
    let env ← if branchCondition : (isDoubleDotSegment ⟨env.buffer, bufferValid⟩) then do
      have argProof : URLRecord.opaquePath env.url = false := (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.opaquePath]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isSpecialScheme] at *); (try simp_all +zetaDelta); done))))
      have : URLRecord.opaquePath (URLRecord.shortenPath env.url argProof) = false := URLRecord.shortenPath_preserves_opaquePath env.url argProof
      let env := { env with url := (URLRecord.shortenPath env.url argProof) }
      Bikeshed2Lean.setEnv env
      if innerBranchCondition : (!((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) && !((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
        let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .list items => .list (Infra.listAppend items (⟨"", rfl⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
        Bikeshed2Lean.setEnv env
        pure env
      else do
        pure env
    else do
      if innerBranchCondition : ((isSingleDotSegment ⟨env.buffer, bufferValid⟩) && (!((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) && !((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))))) then do
        let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .list items => .list (Infra.listAppend items (⟨"", rfl⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
        Bikeshed2Lean.setEnv env
        pure env
      else do
        if innerBranchCondition : (!(isSingleDotSegment ⟨env.buffer, bufferValid⟩)) then do
          let ⟨env, joinProof⟩ : { nextEnv : URLParserEnv // Infra.isASCIIString nextEnv.buffer = true ∧ nextEnv.url = env.url } ←
            if innerBranchCondition : ((Bikeshed2Lean.isIdentical (env.url.scheme.val) ("file")) && ((match caseProof : env.url.path with | .list items => items | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))).isEmpty) && (isWindowsDriveLetter env.buffer)) then do
              let env := { env with buffer := String.ofList (Bikeshed2Lean.replaceAt env.buffer.toList 1 ':') }
              Bikeshed2Lean.setEnv env
              have bufferValid : Infra.isASCIIString env.buffer = true := by
                have prevValid := bufferValid
                dsimp only [env]
                simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList, List.all_eq_true] at prevValid ⊢
                intro char charMem
                rcases Bikeshed2Lean.mem_replaceAt _ _ _ charMem with inOrig | rfl
                · exact prevValid char inOrig
                · decide
              pure ⟨env, ⟨bufferValid, rfl⟩⟩
            else do
              pure ⟨env, ⟨bufferValid, rfl⟩⟩
          have bufferValid := joinProof.1
          have := joinProof.2
          let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .list items => .list (Infra.listAppend items (⟨env.buffer, bufferValid⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
          Bikeshed2Lean.setEnv env
          pure env
        else do
          pure env
    let env := { env with buffer := "" }
    Bikeshed2Lean.setEnv env
    let env ← if ((Bikeshed2Lean.isIdentical (c) ((some ('?'))))) then do
      let env := { env with url := { env.url with query := (some ⟨"", rfl⟩) } }
      Bikeshed2Lean.setEnv env
      Bikeshed2Lean.setState URLParserState.query
      pure env
    else do
      pure env
    if ((Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
      let env := { env with url := { env.url with fragment := (some ⟨"", rfl⟩) } }
      Bikeshed2Lean.setEnv env
      Bikeshed2Lean.setState URLParserState.fragment
    else do
      pure ()
  else do
    if ((!(match c with | some char => isURLCodePoint char | none => false)) && (!(Bikeshed2Lean.isIdentical (c) ((some ('%')))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
    else do
      pure ()
    if ((Bikeshed2Lean.isIdentical (c) ((some ('%')))) && (!(Bikeshed2Lean.startsWithTwo Infra.isASCIIHexDigit remainingChars))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
    else do
      pure ()
    let env := { env with buffer := (env.buffer ++ ((utf8PercentEncodeScalar (c.getD '\x00') PercentEncodeSet.path))) }
    Bikeshed2Lean.setEnv env

theorem basicURLParserFullWith_step_path_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .path (basicURLParserFullWith_step_path base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_path
  spec_advances

def basicURLParserFullWith_step_opaquePath (base : Option URLRecord) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .opaquePath env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let remainingChars ← Bikeshed2Lean.remaining
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  have : URLRecord.opaquePath env.url = true := stateValid.2
  if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some ('?'))))) then do
    let env := { env with url := { env.url with query := (some ⟨"", rfl⟩) } }
    Bikeshed2Lean.setEnv env
    Bikeshed2Lean.setState URLParserState.query
  else do
    if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
      let env := { env with url := { env.url with fragment := (some ⟨"", rfl⟩) } }
      Bikeshed2Lean.setEnv env
      Bikeshed2Lean.setState URLParserState.fragment
    else do
      if branchCondition : ((Bikeshed2Lean.isIdentical (c) ((some (' '))))) then do
        Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
        if branchCondition : ((remainingChars.head? == some '?') || (remainingChars.head? == some '#')) then do
          let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .opaque strVal => .opaque (⟨(strVal).val ++ "%20", by have targetValid := (strVal).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid ⊢; exact ⟨targetValid, by decide⟩⟩) | .list _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
          Bikeshed2Lean.setEnv env
        else do
          let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .opaque strVal => .opaque (⟨(strVal).val.push (' '), by have targetValid := (strVal).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; refine ⟨targetValid, ?_⟩; decide⟩) | .list _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
          Bikeshed2Lean.setEnv env
      else do
        if branchCondition : ((c.isSome)) then do
          if ((!(match c with | some char => isURLCodePoint char | none => false)) && (!(Bikeshed2Lean.isIdentical (c) ((some ('%')))))) then do
            Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
          else do
            pure ()
          if ((Bikeshed2Lean.isIdentical (c) ((some ('%')))) && (!(Bikeshed2Lean.startsWithTwo Infra.isASCIIHexDigit remainingChars))) then do
            Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
          else do
            pure ()
          let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .opaque strVal => .opaque (⟨(strVal).val ++ ((utf8PercentEncodeScalar (c.getD '\x00') PercentEncodeSet.c0Control)).val, by have targetValid := (strVal).valid; have valValid := ((utf8PercentEncodeScalar (c.getD '\x00') PercentEncodeSet.c0Control)).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩) | .list _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
          Bikeshed2Lean.setEnv env
        else do
          pure ()

theorem basicURLParserFullWith_step_opaquePath_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .opaquePath (basicURLParserFullWith_step_opaquePath base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_opaquePath
  spec_advances

def basicURLParserFullWith_step_query (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base .query env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let remainingChars ← Bikeshed2Lean.remaining
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  let ⟨env, joinProof⟩ : { nextEnv : URLParserEnv // nextEnv.url = env.url ∧ (nextEnv.encoding = Encoding.utf8 ∨ ¬(((!(Bikeshed2Lean.isIdentical (nextEnv.encoding) (Encoding.utf8))) && ((URLRecord.isNotSpecial nextEnv.url) || ((Bikeshed2Lean.isIdentical (nextEnv.url.scheme.val) ("ws")) || (Bikeshed2Lean.isIdentical (nextEnv.url.scheme.val) ("wss"))))) = true)) } ←
    if branchCondition : ((!(Bikeshed2Lean.isIdentical (env.encoding) (Encoding.utf8))) && ((URLRecord.isNotSpecial env.url) || ((Bikeshed2Lean.isIdentical (env.url.scheme.val) ("ws")) || (Bikeshed2Lean.isIdentical (env.url.scheme.val) ("wss"))))) then do
      let env := { env with encoding := Encoding.utf8 }
      Bikeshed2Lean.setEnv env
      pure ⟨env, ⟨rfl, Or.inl rfl⟩⟩
    else do
      pure ⟨env, ⟨rfl, Or.inr branchCondition⟩⟩
  have := joinProof.1
  have := joinProof.2
  if branchCondition : (((stateOverride.isNone) && (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) || (c.isNone)) then do
    let queryPercentEncodeSet := (if URLRecord.isSpecial env.url then PercentEncodeSet.specialQuery else PercentEncodeSet.query)
    let env := { env with url := { env.url with query := Bikeshed2Lean.appendOption env.url.query ((percentEncodeAfterEncoding env.encoding env.buffer queryPercentEncodeSet (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.isNotSpecial]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | ((cases caseEq : env.encoding) <;> (try simp_all +zetaDelta) <;> (try split) <;> (first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [BEq.beq]; done) | (simp_all +zetaDelta [URLRecord.isNotSpecial]; done) | (simp_all +zetaDelta [URLRecord.isNotSpecial, BEq.beq]; done) | (simp_all +zetaDelta [bne, BEq.beq]; done) | (simp_all +zetaDelta [URLRecord.isNotSpecial, bne, BEq.beq]; done)))))) } }
    Bikeshed2Lean.setEnv env
    let env := { env with buffer := "" }
    Bikeshed2Lean.setEnv env
    if ((Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
      let env := { env with url := { env.url with fragment := (some ⟨"", rfl⟩) } }
      Bikeshed2Lean.setEnv env
      Bikeshed2Lean.setState URLParserState.fragment
    else do
      pure ()
  else do
    if ((c.isSome)) then do
      if ((!(match c with | some char => isURLCodePoint char | none => false)) && (!(Bikeshed2Lean.isIdentical (c) ((some ('%')))))) then do
        Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
      else do
        pure ()
      if ((Bikeshed2Lean.isIdentical (c) ((some ('%')))) && (!(Bikeshed2Lean.startsWithTwo Infra.isASCIIHexDigit remainingChars))) then do
        Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
      else do
        pure ()
      let env := { env with buffer := (env.buffer.push ((c.getD '\x00'))) }
      Bikeshed2Lean.setEnv env
    else do
      pure ()

theorem basicURLParserFullWith_step_query_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .query (basicURLParserFullWith_step_query base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_query
  spec_advances

def basicURLParserFullWith_step_fragment (base : Option URLRecord) (env : URLParserEnv) (_stateValid : basicURLParserFullWith_inv base .fragment env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let remainingChars ← Bikeshed2Lean.remaining
  if ((c.isSome)) then do
    if ((!(match c with | some char => isURLCodePoint char | none => false)) && (!(Bikeshed2Lean.isIdentical (c) ((some ('%')))))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
    else do
      pure ()
    if ((Bikeshed2Lean.isIdentical (c) ((some ('%')))) && (!(Bikeshed2Lean.startsWithTwo Infra.isASCIIHexDigit remainingChars))) then do
      Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
    else do
      pure ()
    let env := { env with url := { env.url with fragment := Bikeshed2Lean.appendOption env.url.fragment ((utf8PercentEncodeScalar (c.getD '\x00') PercentEncodeSet.fragment)) } }
    Bikeshed2Lean.setEnv env
  else do
    pure ()

theorem basicURLParserFullWith_step_fragment_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) .fragment (basicURLParserFullWith_step_fragment base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserFullWith_step_fragment
  spec_advances

def basicURLParserFullWith_dispatch (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) (state : URLParserState) (env : URLParserEnv) (stateValid : basicURLParserFullWith_inv base state env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit :=
  match state, stateValid with
  | .schemeStart, stateValid => basicURLParserFullWith_step_schemeStart base stateOverride env stateValid
  | .scheme, stateValid => basicURLParserFullWith_step_scheme base stateOverride env stateValid
  | .noScheme, stateValid => basicURLParserFullWith_step_noScheme base env stateValid
  | .specialRelativeOrAuthority, stateValid => basicURLParserFullWith_step_specialRelativeOrAuthority base env stateValid
  | .pathOrAuthority, stateValid => basicURLParserFullWith_step_pathOrAuthority base env stateValid
  | .relative, stateValid => basicURLParserFullWith_step_relative base env stateValid
  | .relativeSlash, stateValid => basicURLParserFullWith_step_relativeSlash base env stateValid
  | .specialAuthoritySlashes, stateValid => basicURLParserFullWith_step_specialAuthoritySlashes base env stateValid
  | .specialAuthorityIgnoreSlashes, stateValid => basicURLParserFullWith_step_specialAuthorityIgnoreSlashes base env stateValid
  | .authority, stateValid => basicURLParserFullWith_step_authority base env stateValid
  | .host, stateValid => basicURLParserFullWith_step_host hostFn base stateOverride env stateValid
  | .hostname, stateValid => basicURLParserFullWith_step_hostname hostFn base stateOverride env stateValid
  | .port, stateValid => basicURLParserFullWith_step_port base stateOverride env stateValid
  | .file, stateValid => basicURLParserFullWith_step_file base env stateValid
  | .fileSlash, stateValid => basicURLParserFullWith_step_fileSlash base env stateValid
  | .fileHost, stateValid => basicURLParserFullWith_step_fileHost hostFn base stateOverride env stateValid
  | .pathStart, stateValid => basicURLParserFullWith_step_pathStart base stateOverride env stateValid
  | .path, stateValid => basicURLParserFullWith_step_path base stateOverride env stateValid
  | .opaquePath, stateValid => basicURLParserFullWith_step_opaquePath base env stateValid
  | .query, stateValid => basicURLParserFullWith_step_query base stateOverride env stateValid
  | .fragment, stateValid => basicURLParserFullWith_step_fragment base env stateValid

theorem basicURLParserFullWith_progress (hostFn : String → Bool → ParseOutcome ValidationError Host) (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StepProgressInv URLParserState.rank (basicURLParserFullWith_inv base) (basicURLParserFullWith_dispatch hostFn base stateOverride) := by
  apply Bikeshed2Lean.stepProgressInv_dispatch
  intro state
  cases state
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

/-- Invariant witness family (`Bikeshed2Lean.InvWitness`) for `basicURLParserFullWith`, supplying the proof that `basicURLParserFullWith_inv` holds across every state transition. -/
abbrev basicURLParserFullWith_Invariants (hostFn : String → Bool → ParseOutcome ValidationError Host) : Type :=
  ∀ (base : Option URLRecord) (stateOverride : Option URLParserState) (url : Option URLRecord),
    Bikeshed2Lean.InvWitness (basicURLParserFullWith_initPre base url stateOverride) (basicURLParserFullWith_inv base) (fun _ => True) (basicURLParserFullWith_dispatch hostFn base stateOverride)

/-- State-indexed invariant-carrying driver compiled from `url.bs`:L2514 (`#concept-basic-url-parser`).
Parameterizes `hostParser` via `hostFn` and takes `basicURLParserFullWith_Invariants` in `invariants`. -/
def basicURLParserFullWith (hostFn : String → Bool → ParseOutcome ValidationError Host) (invariants : basicURLParserFullWith_Invariants hostFn) (input : String) (base : Option URLRecord := none) (encoding : Encoding.Encoding := Encoding.utf8) (url : Option URLRecord := none) (stateOverride : Option URLParserState := none) (precondition1 : stateOverride = none ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true := by simp) (precondition2 : (stateOverride = none) → (url = none) := by simp) (baseValid : Option.elim base True URLRecord.Invariant := by trivial) (urlValid : Option.elim url True URLRecord.Invariant := by trivial) (entryStateValid : Option.elim stateOverride True (fun overrideState => basicURLParserFullWith_stateAssert base overrideState ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "", atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) : Bikeshed2Lean.StateMachineResult ValidationError URLParserEnv :=
  let initErrors : List ValidationError := []
  let preResult :=
    if url.isNone then
      let resolvedUrl := ({} : URLRecord)
      let initErrors :=
        if Bikeshed2Lean.hasLeadingOrTrailing Infra.isC0ControlOrSpace input.toList then
          let initErrors := initErrors ++ [.invalidURLUnit]
          initErrors
        else
          initErrors
      let input := String.ofList (Bikeshed2Lean.trimList Infra.isC0ControlOrSpace input.toList)
      (input, resolvedUrl, initErrors)
    else
      (input, (url.getD ({} : URLRecord)), initErrors)
  let input := preResult.1
  let resolvedUrl := preResult.2.1
  let initErrors := preResult.2.2
  let initErrors :=
    if (input.toList.any Infra.isASCIITabOrNewline) then
      let initErrors := initErrors ++ [.invalidURLUnit]
      initErrors
    else
      initErrors
  let input := String.ofList (input.toList.filter (fun char => !(Infra.isASCIITabOrNewline char)))
  let state := (stateOverride.getD URLParserState.schemeStart)
  let encoding := (Encoding.getOutputEncoding encoding)
  let buffer := ""
  let atSignSeen := false
  let insideBrackets := false
  let passwordTokenSeen := false
  Bikeshed2Lean.runStateMachineInv URLParserState.rank (basicURLParserFullWith_progress hostFn base stateOverride) (invariants base stateOverride url)
    { state := state, env := { encoding := encoding, url := resolvedUrl, buffer := buffer, atSignSeen := atSignSeen, insideBrackets := insideBrackets, passwordTokenSeen := passwordTokenSeen }, input := input.toList, pointer := 0, errors := initErrors }
    (by cases stateOverride with | none => cases url <;> (first | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done) | decide) | some overrideState => cases overrideState <;> cases url <;> (first | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | (simp_all +zetaDelta [basicURLParserFullWith_initPre, basicURLParserFullWith_inv, basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done) | decide))

/-- Compiled from `url.bs`:L4081 (`#hrefSetter`). -/
def setHrefWith (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (_targetURL : URLRecord) (newValue : String) : Except (List ValidationError) (URLRecord × List ValidationError) :=
  let machineResult := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants newValue none Encoding.utf8 none none (Or.inl rfl) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial trivial trivial)
  if !machineResult.succeeded then
    Except.error machineResult.errors
  else
    let parsedURL := machineResult.env.url
    let targetURL := parsedURL
    Except.ok (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4113 (`#protocolSetter`). -/
def setProtocolWith (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  let machineResult := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants (newValue ++ ":") none Encoding.utf8 (some (targetURL)) (some (URLParserState.schemeStart)) (Or.inr (Or.inl rfl)) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial targetURLValid (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
  let targetURL := machineResult.env.url
  (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4169 (`#hostSetter`). -/
def setHostWith (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  if branchCondition : (URLRecord.opaquePath targetURL) then
    (targetURL, [])
  else
    let machineResult := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants newValue none Encoding.utf8 (some (targetURL)) (some (URLParserState.host)) (Or.inr (Or.inr (Or.inl rfl))) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial targetURLValid (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let targetURL := machineResult.env.url
    (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4198 (`#hostnameSetter`). -/
def setHostnameWith (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  if branchCondition : (URLRecord.opaquePath targetURL) then
    (targetURL, [])
  else
    let machineResult := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants newValue none Encoding.utf8 (some (targetURL)) (some (URLParserState.hostname)) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial targetURLValid (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let targetURL := machineResult.env.url
    (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4222 (`#portSetter`). -/
def setPortWith (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  if cannotHaveUsernamePasswordPort targetURL then
    (targetURL, [])
  else
    if branchCondition : ((Bikeshed2Lean.isIdentical (newValue) (""))) then
      let targetURL := { targetURL with port := none }
      (targetURL, [])
    else
      let machineResult := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants newValue none Encoding.utf8 (some (targetURL)) (some (URLParserState.port)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial targetURLValid (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
      let targetURL := machineResult.env.url
      (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4243 (`#pathnameSetter`). -/
def setPathnameWith (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  if branchCondition : (URLRecord.opaquePath targetURL) then
    (targetURL, [])
  else
    let targetURL := { targetURL with path := .list [] }
    let machineResult := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants newValue none Encoding.utf8 (some (targetURL)) (some (URLParserState.pathStart)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial (by have := targetURLValid; first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.Invariant]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done)) (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let targetURL := machineResult.env.url
    (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4268 (`#searchSetter`). -/
def setSearchWith (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  let url := targetURL
  if branchCondition : ((Bikeshed2Lean.isIdentical (newValue) (""))) then
    let url := { url with query := none }
    (url, [])
  else
    let input := (Bikeshed2Lean.stripLeadingChar '?' newValue)
    let url := { url with query := (some ⟨"", rfl⟩) }
    let machineResult := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants input none Encoding.utf8 (some (url)) (some (URLParserState.query)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial (by have := targetURLValid; first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.Invariant]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done)) (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let url := machineResult.env.url
    (url, machineResult.errors)

/-- Compiled from `url.bs`:L4307 (`#hashSetter`). -/
def setHashWith (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  if branchCondition : ((Bikeshed2Lean.isIdentical (newValue) (""))) then
    let targetURL := { targetURL with fragment := none }
    (targetURL, [])
  else
    let input := (Bikeshed2Lean.stripLeadingChar '#' newValue)
    let targetURL := { targetURL with fragment := (some ⟨"", rfl⟩) }
    let machineResult := (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants input none Encoding.utf8 (some (targetURL)) (some (URLParserState.fragment)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) trivial (by have := targetURLValid; first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.Invariant]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isSpecialScheme]; done)) (by first | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserFullWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let targetURL := machineResult.env.url
    (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L2361 (`#url-port-string`). -/
def URLPortString (input : String) : Prop :=
  (input = "") ∨ (Bikeshed2Lean.isRadixInRange 10 0 65535 input = true)

/-- Compiled from `url.bs`:L2407 (`#url-path-segment-string`). -/
def URLPathSegmentString (input : String) : Prop :=
  ((isURLUnitsList (fun char => char == '/' || char == '?') input.toList = true) ∧ (if isValid : Infra.isASCIIString (input) = true then isSingleDotSegment ⟨input, isValid⟩ else false) = false ∧ (if isValid : Infra.isASCIIString (input) = true then isDoubleDotSegment ⟨input, isValid⟩ else false) = false) ∨ ((if isValid : Infra.isASCIIString (input) = true then isSingleDotSegment ⟨input, isValid⟩ else false) = true) ∨ ((if isValid : Infra.isASCIIString (input) = true then isDoubleDotSegment ⟨input, isValid⟩ else false) = true)

/-- Compiled from `url.bs`:L2389 (`#path-absolute-url-string`). -/
def PathAbsoluteURLString (input : String) : Prop :=
  ∃ (part : String), (∃ segments : List String, segments.length ≥ 1 ∧ (∀ segment ∈ segments, URLPathSegmentString segment) ∧ part = String.ofList (List.intercalate ['/'] (segments.map String.toList))) ∧ input = "/" ++ part

/-- Compiled from `url.bs`:L2357 (`#scheme-relative-special-url-string`). -/
def SchemeRelativeSpecialURLString (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String) (part3 : String), (ValidHostString part1) ∧ (part2 = "" ∨ (∃ (part : String), (URLPortString part) ∧ part2 = ":" ++ part)) ∧ (part3 = "" ∨ (PathAbsoluteURLString part3)) ∧ input = "//" ++ part1 ++ part2 ++ part3

/-- Compiled from `url.bs`:L2373 (`#opaque-host-and-port-string`). -/
def OpaqueHostAndPortString (input : String) : Prop :=
  (input = "") ∨ (∃ (part1 : String) (part2 : String), (ValidOpaqueHostString part1) ∧ (part2 = "" ∨ (∃ (part : String), (URLPortString part) ∧ part2 = ":" ++ part)) ∧ input = part1 ++ part2)

/-- Compiled from `url.bs`:L2369 (`#scheme-relative-url-string`). -/
def SchemeRelativeURLString (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), (OpaqueHostAndPortString part1) ∧ (part2 = "" ∨ (PathAbsoluteURLString part2)) ∧ input = "//" ++ part1 ++ part2

/-- Compiled from `url.bs`:L2392 (`#path-absolute-non-authority-url-string`). -/
def PathAbsoluteNonAuthorityURLString (input : String) : Prop :=
  (PathAbsoluteURLString input) ∧ input.startsWith "//" = false

/-- Compiled from `url.bs`:L2404 (`#opaque-path-url-string`). -/
def OpaquePathURLString (input : String) : Prop :=
  (isURLUnitsList (fun char => char == '?') input.toList = true) ∧ input.toList.head? ≠ some '/'

/-- Compiled from `url.bs`:L2381 (`#scheme-relative-file-url-string`). -/
def SchemeRelativeFileURLString (input : String) : Prop :=
  ∃ (part : String), (part = "" ∨ ((∃ (part1 : String) (part2 : String), (ValidHostString part1) ∧ (part2 = "" ∨ (PathAbsoluteURLString part2)) ∧ part = part1 ++ part2) ∨ (PathAbsoluteURLString part))) ∧ input = "//" ++ part

/-- Compiled from `url.bs`:L2417 (`#url-query-string`). -/
def URLQueryString (input : String) : Prop :=
  isURLUnitsList (fun _ => false) input.toList = true

/-- Compiled from `url.bs`:L2302 (`#absolute-url-string`). -/
def AbsoluteURLString (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), ((∃ (part3 : String) (part4 : String), (URLSchemeString part3 ∧ (if isValid : Infra.isASCIIString ((Infra.asciiLowercase part3)) = true then isSpecialScheme ⟨(Infra.asciiLowercase part3), isValid⟩ else false) = true ∧ Infra.isASCIICaseInsensitive part3 "file" = false) ∧ (SchemeRelativeSpecialURLString part4) ∧ part1 = part3 ++ ":" ++ part4) ∨ (∃ (part3 : String) (part4 : String), (URLSchemeString part3 ∧ (if isValid : Infra.isASCIIString ((Infra.asciiLowercase part3)) = true then isSpecialScheme ⟨(Infra.asciiLowercase part3), isValid⟩ else false) = false) ∧ ((SchemeRelativeURLString part4) ∨ (PathAbsoluteNonAuthorityURLString part4) ∨ (OpaquePathURLString part4)) ∧ part1 = part3 ++ ":" ++ part4) ∨ (∃ (part3 : String) (part4 : String), (URLSchemeString part3 ∧ Infra.isASCIICaseInsensitive part3 "file" = true) ∧ (SchemeRelativeFileURLString part4) ∧ part1 = part3 ++ ":" ++ part4)) ∧ (part2 = "" ∨ (∃ (part : String), (URLQueryString part) ∧ part2 = "?" ++ part)) ∧ input = part1 ++ part2

/-- Compiled from `url.bs`:L2419 (`#url-fragment-string`). -/
def URLFragmentString (input : String) : Prop :=
  isURLUnitsList (fun _ => false) input.toList = true

/-- Compiled from `url.bs`:L2299 (`#absolute-url-with-fragment-string`). -/
def AbsoluteURLWithFragmentString (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), (AbsoluteURLString part1) ∧ (part2 = "" ∨ (∃ (part : String), (URLFragmentString part) ∧ part2 = "#" ++ part)) ∧ input = part1 ++ part2

/-- Compiled from `url.bs`:L2395 (`#path-relative-url-string`). -/
def PathRelativeURLString (input : String) : Prop :=
  (∃ segments : List String, segments.length ≥ 1 ∧ (∀ segment ∈ segments, URLPathSegmentString segment) ∧ input = String.ofList (List.intercalate ['/'] (segments.map String.toList))) ∧ input.startsWith "/" = false

/-- Compiled from `url.bs`:L2400 (`#path-relative-scheme-less-url-string`). -/
def PathRelativeSchemeLessURLString (input : String) : Prop :=
  (PathRelativeURLString input) ∧ ¬(∃ (leading : String) (rest : String), (∃ (part : String), (URLSchemeString part) ∧ leading = part ++ ":") ∧ input = leading ++ rest)

/-- Compiled from `url.bs`:L2334 (`#relative-url-string`). -/
def RelativeURLString (base : Option URLRecord) (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), ((PathAbsoluteNonAuthorityURLString part1) ∨ (PathRelativeSchemeLessURLString part1) ∨ ((∃ ctxVal, base = some ctxVal ∧ (isSpecialScheme ctxVal.scheme = true ∧ ctxVal.scheme.val ≠ "file") ∧ (SchemeRelativeSpecialURLString part1))) ∨ ((∃ ctxVal, base = some ctxVal ∧ (ctxVal.scheme.val = "file") ∧ (SchemeRelativeFileURLString part1))) ∨ ((∃ ctxVal, base = some ctxVal ∧ (¬(isSpecialScheme ctxVal.scheme = true ∧ ctxVal.scheme.val ≠ "file") ∧ ¬(ctxVal.scheme.val = "file")) ∧ (SchemeRelativeURLString part1)))) ∧ (part2 = "" ∨ (∃ (part : String), (URLQueryString part) ∧ part2 = "?" ++ part)) ∧ input = part1 ++ part2

/-- Compiled from `url.bs`:L2324 (`#relative-url-with-fragment-string`). -/
def RelativeURLWithFragmentString (base : Option URLRecord) (input : String) : Prop :=
  base.isSome = true ∧ (((∃ ctxVal, base = some ctxVal ∧ (URLRecord.opaquePath ctxVal = true) ∧ (∃ (part : String), (URLFragmentString part) ∧ input = "#" ++ part))) ∨ ((∃ ctxVal, base = some ctxVal ∧ (URLRecord.opaquePath ctxVal = false) ∧ (∃ (part1 : String) (part2 : String), (RelativeURLString base part1) ∧ (part2 = "" ∨ (∃ (part : String), (URLFragmentString part) ∧ part2 = "#" ++ part)) ∧ input = part1 ++ part2))))

/-- Compiled from `url.bs`:L2291 (`#valid-url-string`). -/
def ValidURLString (base : Option URLRecord) (input : String) : Prop :=
  (AbsoluteURLWithFragmentString input) ∨ (base.isSome = true ∧ (RelativeURLWithFragmentString base input))

end URL

end
