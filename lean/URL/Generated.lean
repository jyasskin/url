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

/-- Compiled from `url.bs`:L191. -/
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

/-- Compiled from `url.bs`:L497 (`#percent-encoded-byte`). -/
def hasPercentEncodedByteList (chars : List Char) : Bool :=
  Bikeshed2Lean.hasPairMatching '%' Infra.isASCIIHexDigit chars

def hasPercentEncodedByte (str : String) : Bool :=
  hasPercentEncodedByteList str.toList

/-- Compiled from `url.bs`:L514 (`#parse-two-hex-bytes`). -/
def parseTwoHexBytes (first : UInt8) (second : UInt8) : Option UInt8 := Id.run do
  let firstCP := (Char.ofNat (Infra.byteValue first))
  let secondCP := (Char.ofNat (Infra.byteValue second))
  if (!(Infra.isASCIIHexDigit firstCP)) || (!(Infra.isASCIIHexDigit secondCP)) then
    return none
  let high := (Bikeshed2Lean.hexDigitVal firstCP)
  let low := (Bikeshed2Lean.hexDigitVal secondCP)
  return (some ((UInt8.ofNat ((high * 16) + low))))

/-- Compiled from `url.bs`:L537 (`#percent-decode`). -/
def percentDecodeBytes (input : Infra.ByteSequence) : Infra.ByteSequence := Id.run do
  let output := (Bikeshed2Lean.SeqLike.empty : Infra.ByteSequence)
  let i := 0
  let rec loop (i : Nat) (output : Infra.ByteSequence) : Bikeshed2Lean.LoopOutcome (Nat × Infra.ByteSequence) (Infra.ByteSequence) := Id.run do
    if (i < (Infra.byteSequenceLength input)) then
      let mut output := output
      let byte := ((Bikeshed2Lean.SeqLike.toList input)[i]!)
      if (Bikeshed2Lean.isIdentical (byte) (0x25)) && ((i + 2) < (Infra.byteSequenceLength input)) then
        let decoded := (parseTwoHexBytes ((Bikeshed2Lean.SeqLike.toList input)[(i + 1)]!) ((Bikeshed2Lean.SeqLike.toList input)[(i + 2)]!))
        if branchCondition : ((decoded.isSome)) then
          let decodedVal := decoded.get branchCondition
          output := (Bikeshed2Lean.SeqLike.push output (decodedVal))
          let i := i + 3
          return loop i output
        else
          output := (Bikeshed2Lean.SeqLike.push output (byte))
          let i := i + 1
          return loop i output
      else
        output := (Bikeshed2Lean.SeqLike.push output (byte))
        let i := i + 1
        return loop i output
    else
      return Bikeshed2Lean.LoopOutcome.completed (i, output)
  termination_by (Infra.byteSequenceLength input) - i
  decreasing_by all_goals (try simp_all; try omega)
  match loop i output with
  | .earlyReturn value => return value
  | .completed (_, output) => return output

/-- Compiled from `url.bs`:L587 (`#string-percent-decode`). -/
def percentDecodeString (input : String) : Infra.ByteSequence := Id.run do
  let bytes := (Encoding.utf8Encode (input.toList))
  return (percentDecodeBytes (Bikeshed2Lean.SeqLike.ofList bytes))

/-- Compiled from `url.bs`:L604 (`#c0-control-percent-encode-set`). -/
def inC0EncodeSet (char : Char) : Bool :=
  Infra.isC0Control char || char.toNat > 0x007E

/-- Compiled from `url.bs`:L608 (`#fragment-percent-encode-set`). -/
def inFragmentEncodeSet (char : Char) : Bool :=
  inC0EncodeSet char || char == ' ' || char == '"' || char == '<' || char == '>' || char == '`'

/-- Compiled from `url.bs`:L612 (`#query-percent-encode-set`). -/
def inQueryEncodeSet (char : Char) : Bool :=
  inC0EncodeSet char || char == ' ' || char == '"' || char == '#' || char == '<' || char == '>'

/-- Compiled from `url.bs`:L619 (`#special-query-percent-encode-set`). -/
def inSpecialQueryEncodeSet (char : Char) : Bool :=
  inQueryEncodeSet char || char == '\''

/-- Compiled from `url.bs`:L622 (`#path-percent-encode-set`). -/
def inPathEncodeSet (char : Char) : Bool :=
  inQueryEncodeSet char || char == '?' || char == '^' || char == '`' || char == '{' || char == '}'

/-- Compiled from `url.bs`:L626 (`#userinfo-percent-encode-set`). -/
def inUserinfoEncodeSet (char : Char) : Bool :=
  inPathEncodeSet char || char == '/' || char == ':' || char == ';' || char == '=' || char == '@'
    || (0x005B ≤ char.toNat && char.toNat ≤ 0x005D) || char == '|'

/-- Compiled from `url.bs`:L630 (`#component-percent-encode-set`). -/
def inComponentEncodeSet (char : Char) : Bool :=
  inUserinfoEncodeSet char || (0x0024 ≤ char.toNat && char.toNat ≤ 0x0026) || char == '+'
    || char == ','

/-- Compiled from `url.bs`:L641 (`#application-x-www-form-urlencoded-percent-encode-set`). -/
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

/-- Compiled from `url.bs`:L650 (`#string-percent-encode-after-encoding`). -/
def stringPercentEncodeAfterEncoding (encoding : Encoding.Encoding) (input : String) (percentEncodeSet : PercentEncodeSet) (_precondition : Bikeshed2Lean.isIdentical (encoding) (Encoding.utf8) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.specialQuery) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.formUrlencoded) = true) : Infra.ASCIIString := Id.run do
  let spaceAsPlus := (if (Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.formUrlencoded)) then true else false)
  let encoder := (Encoding.getEncoder encoding)
  let inputQueue := (input.toList)
  let output : Infra.ASCIIString := ⟨"", rfl⟩
  let potentialError : Option Nat := some 0
  let rec loop inputQueue (output : Infra.ASCIIString) (potentialError : Option Nat) : Bikeshed2Lean.LoopOutcome _ (Infra.ASCIIString) := Id.run do
    if (potentialError.isSome) then
      let mut output := output
      let encodeOutput := []
      let queueResult := (encoder).run inputQueue
      have := ((encoder).progress inputQueue).1
      have := ((encoder).progress inputQueue).2
      let encodeOutput := encodeOutput ++ queueResult.1
      let potentialError := queueResult.2.1
      let inputQueue := queueResult.2.2
      for byte in Bikeshed2Lean.SeqLike.toList (((Bikeshed2Lean.SeqLike.ofList (encodeOutput)) : Infra.ByteSequence)) do
        if (Bikeshed2Lean.isIdentical (spaceAsPlus) (true)) && (Bikeshed2Lean.isIdentical (byte) (0x20)) then
          output := ⟨(output).val.push ('+'), by have targetValid := (output).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; refine ⟨targetValid, ?_⟩; decide⟩
          continue
        let isomorph := (Char.ofNat (Infra.byteValue byte))
        have assertProof : ∀ char : Char, !(Infra.isASCIICodePoint char) = true → percentEncodeSet.contains char = true := by
          intro char charMem
          cases percentEncodeSet <;> simp [PercentEncodeSet.contains, Infra.isASCIICodePoint, inC0EncodeSet, inFragmentEncodeSet, inQueryEncodeSet, inSpecialQueryEncodeSet, inPathEncodeSet, inUserinfoEncodeSet, inComponentEncodeSet, inFormUrlencodedEncodeSet, Infra.isC0Control, Bikeshed2Lean.CharLike.toNat_char] at charMem ⊢ <;> omega
        if branchCondition : (!(percentEncodeSet.contains isomorph)) then
          output := ⟨(output).val.push (isomorph), by have targetValid := (output).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; refine ⟨targetValid, ?_⟩; exact Decidable.byContradiction fun notValid => by have inSet := assertProof (isomorph) (by simp [notValid]); simp_all⟩
        else
          output := ⟨(output).val ++ ((URL.percentEncodeByte byte)).val, by have targetValid := (output).valid; have valValid := ((URL.percentEncodeByte byte)).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩
      if branchCondition : ((potentialError.isSome)) then
        let potentialErrorVal := potentialError.get branchCondition
        output := ⟨output.val ++ "%26%23" ++ (URL.serializeAnInteger potentialErrorVal).val ++ "%3B", by have partValid0 := output.valid; have partValid1 := (URL.serializeAnInteger potentialErrorVal).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at partValid0 partValid1 ⊢; exact ⟨⟨⟨partValid0, by decide⟩, partValid1⟩, by decide⟩⟩
      return loop inputQueue output potentialError
    else
      return Bikeshed2Lean.LoopOutcome.completed (inputQueue, output, potentialError)
  termination_by inputQueue.length + (if potentialError.isSome then 1 else 0)
  decreasing_by all_goals (try simp_all +zetaDelta [Option.isSome_iff_ne_none]; try (split <;> simp_all); try omega)
  match loop inputQueue output potentialError with
  | .earlyReturn value => return value
  | .completed (_, output, _) => return output

/-- Compiled from `url.bs`:L730 (`#utf-8-percent-encode`). -/
def utf8PercentEncodeScalar (scalarValue : Char) (percentEncodeSet : PercentEncodeSet) : Infra.ASCIIString :=
  (stringPercentEncodeAfterEncoding Encoding.utf8 (String.singleton scalarValue) percentEncodeSet (Or.inl rfl))

/-- Compiled from `url.bs`:L737 (`#string-utf-8-percent-encode`). -/
def utf8PercentEncodeSpec (input : String) (percentEncodeSet : PercentEncodeSet) : Infra.ASCIIString :=
  (stringPercentEncodeAfterEncoding Encoding.utf8 input percentEncodeSet (Or.inl rfl))

/-- Compiled from `url.bs`:L924 (`#concept-domain`). -/
def isDomain (input : Infra.ASCIIString) : Bool :=
  input.val != ""

/-- Refinement type compiled from `url.bs`:L924 (`#concept-domain`). -/
structure Domain where
  val : Infra.ASCIIString
  valid : isDomain val = true := by decide

@[ext] theorem Domain.ext {left right : Domain} (eqVal : left.val = right.val) : left = right := by
  cases left; cases right; cases eqVal; rfl

instance : DecidableEq Domain := fun left right =>
  match decEq left.val right.val with
  | isTrue eqVal => isTrue (by cases left; cases right; cases eqVal; rfl)
  | isFalse neqVal => isFalse (fun eqProof => neqVal (congrArg Domain.val eqProof))

instance : Bikeshed2Lean.ValueIdentity Domain where

instance : Repr Domain where
  reprPrec value prec := reprPrec value.val prec

instance : Coe Domain Infra.ASCIIString := ⟨Domain.val⟩

def Domain.of? (value : Infra.ASCIIString) : Option Domain :=
  if valid : isDomain value = true then some ⟨value, valid⟩ else none

@[simp] def Domain.toList (str : Domain) : List Char :=
  str.val.toList

/-- Compiled from `url.bs`:L955 (`#opaque-host`). -/
def isOpaqueHost (input : Infra.ASCIIString) : Bool :=
  input.val != ""

/-- Refinement type compiled from `url.bs`:L955 (`#opaque-host`). -/
structure OpaqueHost where
  val : Infra.ASCIIString
  valid : isOpaqueHost val = true := by decide

@[ext] theorem OpaqueHost.ext {left right : OpaqueHost} (eqVal : left.val = right.val) : left = right := by
  cases left; cases right; cases eqVal; rfl

instance : DecidableEq OpaqueHost := fun left right =>
  match decEq left.val right.val with
  | isTrue eqVal => isTrue (by cases left; cases right; cases eqVal; rfl)
  | isFalse neqVal => isFalse (fun eqProof => neqVal (congrArg OpaqueHost.val eqProof))

instance : Bikeshed2Lean.ValueIdentity OpaqueHost where

instance : Repr OpaqueHost where
  reprPrec value prec := reprPrec value.val prec

instance : Coe OpaqueHost Infra.ASCIIString := ⟨OpaqueHost.val⟩

def OpaqueHost.of? (value : Infra.ASCIIString) : Option OpaqueHost :=
  if valid : isOpaqueHost value = true then some ⟨value, valid⟩ else none

@[simp] def OpaqueHost.toList (str : OpaqueHost) : List Char :=
  str.val.toList

/-- Compiled from `url.bs`:L903 (`#concept-host`). -/
inductive Host where
  | domain (val : Domain)
  | ipv4Address (val : UInt32)
  | ipv6Address (val : List UInt16)
  | opaque (val : OpaqueHost)
  | empty
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity Host where

instance : Inhabited Host := ⟨.empty⟩

instance : Coe Domain Host := ⟨Host.domain⟩

instance : Coe UInt32 Host := ⟨Host.ipv4Address⟩

instance : Coe (List UInt16) Host := ⟨Host.ipv6Address⟩

instance : Coe OpaqueHost Host := ⟨Host.opaque⟩

def Host.isDomain : Host → Bool
  | .domain _ => true
  | _ => false
@[simp] theorem Host.isDomain_domain (value : Domain) : Host.isDomain (.domain value) = true := rfl
@[simp] theorem Host.isDomain_ipv4Address (value : UInt32) : Host.isDomain (.ipv4Address value) = false := rfl
@[simp] theorem Host.isDomain_ipv6Address (value : List UInt16) : Host.isDomain (.ipv6Address value) = false := rfl
@[simp] theorem Host.isDomain_opaque (value : OpaqueHost) : Host.isDomain (.opaque value) = false := rfl
@[simp] theorem Host.isDomain_empty : Host.isDomain .empty = false := rfl

def Host.isIpv4Address : Host → Bool
  | .ipv4Address _ => true
  | _ => false
@[simp] theorem Host.isIpv4Address_domain (value : Domain) : Host.isIpv4Address (.domain value) = false := rfl
@[simp] theorem Host.isIpv4Address_ipv4Address (value : UInt32) : Host.isIpv4Address (.ipv4Address value) = true := rfl
@[simp] theorem Host.isIpv4Address_ipv6Address (value : List UInt16) : Host.isIpv4Address (.ipv6Address value) = false := rfl
@[simp] theorem Host.isIpv4Address_opaque (value : OpaqueHost) : Host.isIpv4Address (.opaque value) = false := rfl
@[simp] theorem Host.isIpv4Address_empty : Host.isIpv4Address .empty = false := rfl

def Host.isIpv6Address : Host → Bool
  | .ipv6Address _ => true
  | _ => false
@[simp] theorem Host.isIpv6Address_domain (value : Domain) : Host.isIpv6Address (.domain value) = false := rfl
@[simp] theorem Host.isIpv6Address_ipv4Address (value : UInt32) : Host.isIpv6Address (.ipv4Address value) = false := rfl
@[simp] theorem Host.isIpv6Address_ipv6Address (value : List UInt16) : Host.isIpv6Address (.ipv6Address value) = true := rfl
@[simp] theorem Host.isIpv6Address_opaque (value : OpaqueHost) : Host.isIpv6Address (.opaque value) = false := rfl
@[simp] theorem Host.isIpv6Address_empty : Host.isIpv6Address .empty = false := rfl

def Host.isOpaque : Host → Bool
  | .opaque _ => true
  | _ => false
@[simp] theorem Host.isOpaque_domain (value : Domain) : Host.isOpaque (.domain value) = false := rfl
@[simp] theorem Host.isOpaque_ipv4Address (value : UInt32) : Host.isOpaque (.ipv4Address value) = false := rfl
@[simp] theorem Host.isOpaque_ipv6Address (value : List UInt16) : Host.isOpaque (.ipv6Address value) = false := rfl
@[simp] theorem Host.isOpaque_opaque (value : OpaqueHost) : Host.isOpaque (.opaque value) = true := rfl
@[simp] theorem Host.isOpaque_empty : Host.isOpaque .empty = false := rfl

def Host.isEmpty : Host → Bool
  | .empty => true
  | _ => false
@[simp] theorem Host.isEmpty_domain (value : Domain) : Host.isEmpty (.domain value) = false := rfl
@[simp] theorem Host.isEmpty_ipv4Address (value : UInt32) : Host.isEmpty (.ipv4Address value) = false := rfl
@[simp] theorem Host.isEmpty_ipv6Address (value : List UInt16) : Host.isEmpty (.ipv6Address value) = false := rfl
@[simp] theorem Host.isEmpty_opaque (value : OpaqueHost) : Host.isEmpty (.opaque value) = false := rfl
@[simp] theorem Host.isEmpty_empty : Host.isEmpty .empty = true := rfl

/-- Compiled from `url.bs`:L976 (`#forbidden-host-code-point`). -/
def isForbiddenHostCodePoint (char : Char) : Bool :=
  char == '\x00' || char == '\t' || char == '\n' || char == '\r' || char == ' ' || char == '#'
    || char == '/' || char == ':' || char == '<' || char == '>' || char == '?' || char == '@'
    || char == '[' || char == '\\' || char == ']' || char == '^' || char == '|'

/-- Compiled from `url.bs`:L980 (`#forbidden-domain-code-point`). -/
def isForbiddenDomainCodePoint (char : Char) : Bool :=
  isForbiddenHostCodePoint char || Infra.isC0Control char || char == '%' || char.toNat == 0x007F

/-- Invariant `Host.Invariant` for `Host`, compiled from `url.bs`:L963 (`#invariant-host-invariants`; clauses: `#invariant-domain`, `#invariant-ipv6-address`, `#invariant-opaque-host`). -/
def Host.Invariant : Host → Prop
  | .domain payload => ∀ char ∈ payload.val.toList, isForbiddenDomainCodePoint char = false
  | .ipv4Address _ => True
  | .ipv6Address payload => Infra.listSize payload = 8
  | .opaque payload => ∀ char ∈ payload.val.toList, isForbiddenHostCodePoint char = false
  | .empty => True

/-- Compiled from `url.bs`:L1098 (`#concept-domain-to-ascii`). -/
def domainParser (domain : String) (beStrict : Bool) : Bikeshed2Lean.ParseOutcome ValidationError Domain :=
  Bikeshed2Lean.runParseM (do
    let strictResult := (URL.domainParserToASCII domain true)
    if (strictResult.isNone) then
      Bikeshed2Lean.MonadParse.recordError .domainToASCII
    if (Bikeshed2Lean.isIdentical (beStrict) (true)) then
      match strictResult with
      | none =>
        Bikeshed2Lean.MonadParse.fail
      | some strictResult =>
        return (⟨strictResult.val, strictResult.property⟩)
    let result ← if branchCondition : (Infra.isASCIIString domain) then
      let result := (Infra.asciiLowercase (⟨domain, branchCondition⟩ : Infra.ASCIIString))
      pure result
    else
      match (URL.domainParserToASCII domain false) with
      | none =>
        Bikeshed2Lean.MonadParse.fail
      | some result =>
        pure result
    if branchCondition : ((Bikeshed2Lean.isIdentical (result.val) (""))) then
      Bikeshed2Lean.MonadParse.fail
    else
      if (result.toList.any isForbiddenDomainCodePoint) then
        Bikeshed2Lean.MonadParse.fail
      return ((Domain.mk result (by simpa [isDomain, Bikeshed2Lean.isIdentical, bne_iff_ne] using branchCondition)))
  ) domain.toList

/-- Compiled from `url.bs`:L1449 (`#ipv4-number-parser`). -/
def parseIPv4Number (input : Infra.ASCIIString) : Option (Nat × Bool) := Id.run do
  let mut input := input
  if (Bikeshed2Lean.isIdentical (input.val) ("")) then
    return none
  let mut validationError := false
  let mut R := 10
  if (input.toList.length ≥ 2) && ((Bikeshed2Lean.isIdentical ((String.ofList (input.toList.take 2))) ("0X")) || (Bikeshed2Lean.isIdentical ((String.ofList (input.toList.take 2))) ("0x"))) then
    validationError := true
    input := (⟨String.ofList (input.val.toList.drop 2), by have valueValid := (input).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList] at valueValid ⊢; exact Bikeshed2Lean.all_drop _ _ 2 valueValid⟩ : Infra.ASCIIString)
    R := 16
  else if (input.toList.length ≥ 2) && (Bikeshed2Lean.isIdentical ((input.toList[0]?)) ((some ('0')))) then
    validationError := true
    input := (⟨String.ofList (input.val.toList.drop 1), by have valueValid := (input).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList] at valueValid ⊢; exact Bikeshed2Lean.all_drop _ _ 1 valueValid⟩ : Infra.ASCIIString)
    R := 8
  if (Bikeshed2Lean.isIdentical (input.val) ("")) then
    return some ((0, true))
  if (input.toList.any (fun char => !(Bikeshed2Lean.isRadixDigit R char))) then
    return none
  let output := (Bikeshed2Lean.parseRadixNat R input.toList)
  return some ((output, validationError))

/-- Compiled from `url.bs`:L1341 (`#ends-in-a-number-checker`). -/
def endsInNumber (input : Infra.ASCIIString) (_precondition : Bikeshed2Lean.isIdentical (input.val) ("") = false) : Bool := Id.run do
  let mut parts := (Infra.strictlySplit input (CharLike.ofChar '.'))
  if (Bikeshed2Lean.isIdentical ((parts.getLast!).val) ("")) then
    parts := (Infra.listRemove parts (fun idx _ => idx == parts.length - 1)).2
  let last := (parts.getLast!)
  if (!(Bikeshed2Lean.isIdentical (last.val) (""))) && (last.toList.all Infra.isASCIIDigit) then
    return true
  if ((parseIPv4Number last).isSome) then
    return true
  return false

/-- Compiled from `url.bs`:L1202 (`#valid-domain`). -/
def isValidDomain (input : Infra.JSString) : Bool := Id.run do
  if !(Infra.isScalarValueString input) then
    return false
  let parseResult := (domainParser (Bikeshed2Lean.StringLike.toString input) true)
  match parseResult.value with
  | none => return false
  | some domain =>
    if (endsInNumber domain (by simpa [isDomain, bne_iff_ne, Bikeshed2Lean.isIdentical] using domain.valid)) then
      return false
    return true

/-- Compiled from `url.bs`:L1374 (`#concept-ipv4-parser`). -/
def ipv4Parser (input : Infra.ASCIIString) : Bikeshed2Lean.ParseOutcome ValidationError UInt32 :=
  Bikeshed2Lean.runParseM (do
    let mut parts := (Infra.strictlySplit input (CharLike.ofChar '.'))
    if (Bikeshed2Lean.isIdentical ((parts.getLast!).val) ("")) then
      Bikeshed2Lean.MonadParse.recordError .ipv4EmptyPart
      if ((Infra.listSize parts) > 1) then
        parts := (Infra.listRemove parts (fun idx _ => idx == parts.length - 1)).2
    if ((Infra.listSize parts) < 4) then
      Bikeshed2Lean.MonadParse.recordError .ipv4TooFewParts
    if ((Infra.listSize parts) > 4) then
      Bikeshed2Lean.MonadParse.recordError .ipv4TooManyParts
      Bikeshed2Lean.MonadParse.fail
    let mut numbers : List Nat := []
    for part in parts do
      match (parseIPv4Number part) with
      | none =>
        Bikeshed2Lean.MonadParse.recordError .ipv4NonNumericPart
        Bikeshed2Lean.MonadParse.fail
      | some result =>
        if (Bikeshed2Lean.isIdentical ((result.2)) (true)) then
          Bikeshed2Lean.MonadParse.recordError .ipv4NonDecimalPart
        numbers := (Infra.listAppend numbers ((result.1)))
    if (numbers.any (fun item => (item > 255))) then
      Bikeshed2Lean.MonadParse.recordError .ipv4OutOfRangePart
    if ((numbers.dropLast).any (fun item => (item > 255))) then
      Bikeshed2Lean.MonadParse.fail
    if ((numbers.getLast!) ≥ (256 ^ (5 - (Infra.listSize numbers)))) then
      Bikeshed2Lean.MonadParse.fail
    let mut ipv4 := (numbers.getLast!)
    numbers := (Infra.listRemove numbers (fun idx _ => idx == numbers.length - 1)).2
    let mut counter := 0
    for n in numbers do
      ipv4 := ipv4 + (n * (256 ^ (3 - counter)))
      counter := counter + 1
    return ((UInt32.ofNat ipv4))
  ) input.toList

/-- Compiled from `url.bs`:L1504 (`#concept-ipv6-parser`). -/
def ipv6Parser (input : String) : Bikeshed2Lean.ParseOutcome ValidationError (List UInt16) :=
  Bikeshed2Lean.runParseM (do
    let mut address := (List.replicate 8 (0 : UInt16))
    let pieceIndex := 0
    let mut compress : Option Nat := none
    let inputChars : List Char := input.toList
    let mut pointer : Int := 0
    let ⟨pieceIndex, boundProof⟩ : { nextState : Nat // nextState ≤ 8 } ← if (Bikeshed2Lean.isIdentical ((if pointer < 0 then none else inputChars[pointer.toNat]?)) ((some (':')))) then
      if branchCondition : (!((if pointer < 0 then inputChars else inputChars.drop (pointer.toNat + 1)).head? == some ':')) then
        Bikeshed2Lean.MonadParse.recordError .ipv6InvalidCompression
        Bikeshed2Lean.MonadParse.fail
      else
        pointer := pointer + (2 : Int)
        let pieceIndex := pieceIndex + 1
        compress := (some (pieceIndex))
        pure ⟨pieceIndex, by (try simp_all +zetaDelta); try omega⟩
    else
      pure ⟨pieceIndex, by (try simp_all +zetaDelta); try omega⟩
    let rec loop (address : List UInt16) (compress : Option Nat) (pieceIndex : Nat) (pointer : Int) (boundProof : pieceIndex ≤ 8) : Bikeshed2Lean.ParseM ValidationError ((List UInt16) × (Option Nat) × Nat × Int) := do
      if _loopCondition : (((if pointer < 0 then none else inputChars[pointer.toNat]?).isSome)) then
        let mut pointer := pointer
        if branchCondition : ((Bikeshed2Lean.isIdentical (pieceIndex) (8))) then
          Bikeshed2Lean.MonadParse.recordError .ipv6TooManyPieces
          Bikeshed2Lean.MonadParse.fail
        else
          if branchCondition : ((Bikeshed2Lean.isIdentical ((if pointer < 0 then none else inputChars[pointer.toNat]?)) ((some (':'))))) then
            if branchCondition : ((compress.isSome)) then
              Bikeshed2Lean.MonadParse.recordError .ipv6MultipleCompression
              Bikeshed2Lean.MonadParse.fail
            else
              pointer := pointer + (1 : Int)
              let pieceIndex := pieceIndex + 1
              let compress := (some (pieceIndex))
              loop address compress pieceIndex pointer (by (try simp_all +zetaDelta); try omega)
          else
            let value := 0
            let length := 0
            let rec innerLoop (length : Nat) (pointer : Int) (value : Nat) : Bikeshed2Lean.ParseM ValidationError (Nat × Int × Nat) := do
              if _loopCondition : ((length < 4) && (match (if pointer < 0 then none else inputChars[pointer.toNat]?) with | some char => Infra.isASCIIHexDigit char | none => false)) then
                let value := ((value * (0x10 : Nat)) + (Bikeshed2Lean.hexDigitVal ((if pointer < 0 then none else inputChars[pointer.toNat]?).getD '\x00')))
                let pointer : Int := pointer + (1 : Int)
                let length := length + 1
                innerLoop length pointer value
              else
                pure (length, pointer, value)
            termination_by 4 - length
            decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
            let (length, afterPointer, value) ← innerLoop length pointer value
            pointer := afterPointer
            if branchCondition : ((Bikeshed2Lean.isIdentical ((if pointer < 0 then none else inputChars[pointer.toNat]?)) ((some ('.'))))) then
              if branchCondition : ((Bikeshed2Lean.isIdentical (length) (0))) then
                Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                Bikeshed2Lean.MonadParse.fail
              else
                pointer := pointer - (length : Int)
                if branchCondition : ((pieceIndex > 6)) then
                  Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6TooManyPieces
                  Bikeshed2Lean.MonadParse.fail
                else
                  let numbersSeen := 0
                  let rec innerLoop2 (address : List UInt16) (numbersSeen : Nat) (pieceIndex : Nat) (pointer : Int) (boundProof : numbersSeen ≤ 4) : Bikeshed2Lean.ParseM ValidationError ((List UInt16) × Nat × Nat × Int) := do
                    if _loopCondition : (((if pointer < 0 then none else inputChars[pointer.toNat]?).isSome)) then
                      let mut pieceIndex := pieceIndex
                      let mut pointer := pointer
                      let ipv4Piece : Option Nat := none
                      let ⟨(), boundProof⟩ : { _nextState : Unit // numbersSeen < 4 } ← if branchCondition : ((numbersSeen > 0)) then
                        if branchCondition : ((Bikeshed2Lean.isIdentical ((if pointer < 0 then none else inputChars[pointer.toNat]?)) ((some ('.')))) && (numbersSeen < 4)) then
                          pointer := pointer + (1 : Int)
                          pure ⟨(), by (try simp_all +zetaDelta); try omega⟩
                        else
                          Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                          Bikeshed2Lean.MonadParse.fail
                      else
                        pure ⟨(), by (try simp_all +zetaDelta); try omega⟩
                      if branchCondition : (!(match (if pointer < 0 then none else inputChars[pointer.toNat]?) with | some char => Infra.isASCIIDigit char | none => false)) then
                        Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                        Bikeshed2Lean.MonadParse.fail
                      else
                        let rec nestedLoop (ipv4Piece : Option Nat) (pointer : Int) : Bikeshed2Lean.ParseM ValidationError ((Option Nat) × Int) := do
                          if _pointerProof : (0 ≤ pointer ∧ pointer < (List.length input.toList : Int)) then
                            if _loopCondition : ((match (if pointer < 0 then none else inputChars[pointer.toNat]?) with | some char => Infra.isASCIIDigit char | none => false)) then
                              let mut ipv4Piece := ipv4Piece
                              let number := (Bikeshed2Lean.decDigitVal ((if pointer < 0 then none else inputChars[pointer.toNat]?).getD '\x00'))
                              if branchCondition : ((ipv4Piece.isNone)) then
                                ipv4Piece := (some (number))
                              else if branchCondition : ((Bikeshed2Lean.isIdentical (ipv4Piece) ((some (0))))) then
                                Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6InvalidCodePoint
                                Bikeshed2Lean.MonadParse.fail
                              else
                                ipv4Piece := (some ((((ipv4Piece.getD 0) * 10) + number)))
                              if branchCondition : (((ipv4Piece.getD 0) > 255)) then
                                Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6OutOfRangePart
                                Bikeshed2Lean.MonadParse.fail
                              else
                                let pointer : Int := pointer + (1 : Int)
                                nestedLoop ipv4Piece pointer
                            else
                              pure (ipv4Piece, pointer)
                          else
                            pure (ipv4Piece, pointer)
                        termination_by ((List.length input.toList : Int) - pointer).toNat
                        decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
                        let (ipv4Piece, afterPointer) ← nestedLoop ipv4Piece pointer
                        pointer := afterPointer
                        let address := address.set (pieceIndex) ((UInt16.ofNat ((((address[pieceIndex]!).toNat) * 0x100) + (ipv4Piece.getD 0))))
                        let numbersSeen := numbersSeen + 1
                        if branchCondition : ((Bikeshed2Lean.isIdentical (numbersSeen) (2)) || (Bikeshed2Lean.isIdentical (numbersSeen) (4))) then
                          pieceIndex := pieceIndex + 1
                        innerLoop2 address numbersSeen pieceIndex pointer (by (try simp_all +zetaDelta); try omega)
                    else
                      pure (address, numbersSeen, pieceIndex, pointer)
                  termination_by 4 - numbersSeen
                  decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
                  let (address, numbersSeen, pieceIndex, afterPointer) ← innerLoop2 address numbersSeen pieceIndex pointer (by (try simp_all +zetaDelta); try omega)
                  pointer := afterPointer
                  if branchCondition : (!(Bikeshed2Lean.isIdentical (numbersSeen) (4))) then
                    Bikeshed2Lean.MonadParse.recordError .ipv4InIPv6TooFewParts
                    Bikeshed2Lean.MonadParse.fail
                  else
                    return (address, compress, pieceIndex, pointer)
            else
              if branchCondition : ((Bikeshed2Lean.isIdentical ((if pointer < 0 then none else inputChars[pointer.toNat]?)) ((some (':'))))) then
                pointer := pointer + (1 : Int)
                if branchCondition : (((if pointer < 0 then none else inputChars[pointer.toNat]?).isNone)) then
                  Bikeshed2Lean.MonadParse.recordError .ipv6InvalidCodePoint
                  Bikeshed2Lean.MonadParse.fail
              else if branchCondition : (((if pointer < 0 then none else inputChars[pointer.toNat]?).isSome)) then
                Bikeshed2Lean.MonadParse.recordError .ipv6InvalidCodePoint
                Bikeshed2Lean.MonadParse.fail
              if branchCondition : ((length > 1) && (value < ((0x10 : Nat) ^ (length - 1)))) then
                Bikeshed2Lean.MonadParse.recordError .ipv6PieceLeadingZero
              let address := address.set (pieceIndex) ((UInt16.ofNat value))
              let pieceIndex := pieceIndex + 1
              loop address compress pieceIndex pointer (by (try simp_all +zetaDelta); try omega)
      else
        pure (address, compress, pieceIndex, pointer)
    termination_by 8 - pieceIndex
    decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
    let (afterAddress, afterCompress, pieceIndex, _) ← loop address compress pieceIndex pointer (by (try simp_all +zetaDelta); try omega)
    address := afterAddress
    compress := afterCompress
    if branchCondition : ((compress.isSome)) then
      let compressVal := compress.get branchCondition
      let swaps := (pieceIndex - compressVal)
      let pieceIndex := 7
      let rec loop2 (address : List UInt16) (pieceIndex : Nat) (swaps : Nat) : Bikeshed2Lean.ParseM ValidationError ((List UInt16) × Nat × Nat) := do
        if _loopCondition : ((!(Bikeshed2Lean.isIdentical (pieceIndex) (0))) && (swaps > 0)) then
          let address := Bikeshed2Lean.swapAt address (pieceIndex) (((compressVal + swaps) - 1))
          let pieceIndex := pieceIndex - 1
          let swaps := swaps - 1
          loop2 address pieceIndex swaps
        else
          pure (address, pieceIndex, swaps)
      termination_by swaps
      decreasing_by all_goals ((try simp_all +zetaDelta); try omega)
      let (afterAddress, _, _) ← loop2 address pieceIndex swaps
      address := afterAddress
    else if (compress.isNone) && (!(Bikeshed2Lean.isIdentical (pieceIndex) (8))) then
      Bikeshed2Lean.MonadParse.recordError .ipv6TooFewPieces
      Bikeshed2Lean.MonadParse.fail
    return (address)
  ) input.toList

/-- Compiled from `url.bs`:L1817 (`#concept-ipv4-serializer`). -/
def ipv4Serializer (address : UInt32) : Infra.ASCIIString := Id.run do
  let mut output : Infra.ASCIIString := ⟨"", rfl⟩
  let mut n := (address.toNat)
  for i in (Infra.rangeInclusive 1 4) do
    output := ⟨((URL.serializeAnInteger (n % 256))).val ++ (output).val, by have targetValid := (output).valid; have valValid := ((URL.serializeAnInteger (n % 256))).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨valValid, targetValid⟩⟩
    if !(Bikeshed2Lean.isIdentical (i) (4)) then
      output := ⟨(String.singleton ('.') ++ (output).val), by have targetValid := (output).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, String.toList_singleton, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; refine ⟨?_, targetValid⟩; decide⟩
    n := (n / 256)
  return output

/-- Compiled from `url.bs`:L1894 (`#find-the-ipv6-address-compressed-piece-index`). -/
def findTheIPv6AddressCompressedPieceIndex (address : List UInt16) : Option Nat := Id.run do
  let mut longestIndex := none
  let mut longestSize := 1
  let mut foundIndex := none
  let mut foundSize := 0
  for pieceIndex in (Infra.listIndices address) do
    if !(Bikeshed2Lean.isIdentical ((address[pieceIndex]!)) (0)) then
      if (foundSize > longestSize) then
        longestIndex := foundIndex
        longestSize := foundSize
      foundIndex := none
      foundSize := 0
    else
      if (foundIndex.isNone) then
        foundIndex := pieceIndex
      foundSize := foundSize + 1
  if (foundSize > longestSize) then
    return foundIndex
  return longestIndex

/-- Compiled from `url.bs`:L1844 (`#concept-ipv6-serializer`). -/
def ipv6Serializer (address : List UInt16) : Infra.ASCIIString := Id.run do
  let mut output : Infra.ASCIIString := ⟨"", rfl⟩
  let compress := (findTheIPv6AddressCompressedPieceIndex address)
  let mut ignore0 := false
  for pieceIndex in (Infra.listIndices address) do
    if (Bikeshed2Lean.isIdentical (ignore0) (true)) && (Bikeshed2Lean.isIdentical ((address[pieceIndex]!)) ((UInt16.ofNat 0))) then
      continue
    else if (Bikeshed2Lean.isIdentical (ignore0) (true)) then
      ignore0 := false
    if (Bikeshed2Lean.isIdentical (compress) ((some (pieceIndex)))) then
      let separator := (if (Bikeshed2Lean.isIdentical (pieceIndex) (0)) then "::" else ":")
      output := ⟨output.val ++ separator, by have partValid0 := output.valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at partValid0 ⊢; exact ⟨partValid0, by dsimp only [separator]; split <;> decide⟩⟩
      ignore0 := true
      continue
    output := ⟨(output).val ++ ((URL.natToLowercaseHex ((address[pieceIndex]!).toNat))).val, by have targetValid := (output).valid; have valValid := ((URL.natToLowercaseHex ((address[pieceIndex]!).toNat))).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩
    if !(Bikeshed2Lean.isIdentical (pieceIndex) (7)) then
      output := ⟨(output).val ++ ":", by have targetValid := (output).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid ⊢; exact ⟨targetValid, by decide⟩⟩
  return output

/-- Compiled from `url.bs`:L1787 (`#concept-host-serializer`). -/
def hostSerializer (host : Host) : Infra.ASCIIString := Id.run do
  match host with
  | .ipv4Address ipv4Address =>
    return (ipv4Serializer ipv4Address)
  | .ipv6Address ipv6Address =>
    return ⟨"[" ++ (ipv6Serializer ipv6Address).val ++ "]", by have partValid0 := (ipv6Serializer ipv6Address).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at partValid0 ⊢; exact ⟨⟨by decide, partValid0⟩, by decide⟩⟩
  | .domain domain =>
    return domain
  | .opaque opaque_ =>
    return opaque_
  | .empty =>
    return ⟨"", rfl⟩

/-- Compiled from `url.bs`:L2315 (`#url-path`). -/
inductive URLPath where
  | opaque (val : Infra.ASCIIString)
  | list (val : List Infra.ASCIIString)
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity URLPath where

instance : Inhabited URLPath := ⟨.list []⟩

instance : Coe Infra.ASCIIString URLPath := ⟨URLPath.opaque⟩

instance : Coe (List Infra.ASCIIString) URLPath := ⟨URLPath.list⟩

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

/-- Compiled from `url.bs`:L2112. -/
structure URLRecord where
  scheme : Infra.ASCIIString := Infra.ASCIIString.empty
  username : Infra.ASCIIString := Infra.ASCIIString.empty
  password : Infra.ASCIIString := Infra.ASCIIString.empty
  host : Option Host := none
  port : Option UInt16 := none
  path : URLPath := .list []
  query : Option Infra.ASCIIString := none
  fragment : Option Infra.ASCIIString := none
  deriving Repr, Inhabited

/-- Compiled from `url.bs`:L2374 (`#default-port`). -/
def defaultPort (key : Infra.ASCIIString) : Option UInt16 :=
  match key.val with
  | "ftp" => some 21
  | "file" => none
  | "http" => some 80
  | "https" => some 443
  | "ws" => some 80
  | "wss" => some 443
  | _ => none

/-- Compiled from `url.bs`:L2374 (`#special-scheme`). -/
def isSpecialScheme (key : Infra.ASCIIString) : Bool :=
  key.val == "ftp" || key.val == "file" || key.val == "http" || key.val == "https"
    || key.val == "ws" || key.val == "wss"

/-- Compiled from `url.bs`:L2385 (`#is-special`). -/
def URLRecord.isSpecial (value : URLRecord) : Bool :=
  (isSpecialScheme value.scheme)

/-- Compiled from `url.bs`:L2386 (`#is-not-special`). -/
def URLRecord.isNotSpecial (value : URLRecord) : Bool :=
  !(URLRecord.isSpecial value)

/-- Compiled from `url.bs`:L2390 (`#include-credentials`). -/
def URLRecord.includesCredentials (value : URLRecord) : Bool :=
  (!(Bikeshed2Lean.isIdentical (value.username.val) (""))) || (!(Bikeshed2Lean.isIdentical (value.password.val) ("")))

/-- Compiled from `url.bs`:L2394 (`#url-opaque-path`). -/
def URLRecord.opaquePath (value : URLRecord) : Bool :=
  (URLPath.isOpaque value.path)

/-- Compiled from `url.bs`:L2397 (`#cannot-have-a-username-password-port`). -/
def cannotHaveUsernamePasswordPort (value : URLRecord) : Bool :=
  ((value.host.isNone) || (match value.host with | some _v => Host.isEmpty _v | none => false)) || (Bikeshed2Lean.isIdentical (value.scheme.val) ("file"))

/-- Compiled from `url.bs`:L2606 (`#url-code-points`). -/
def isURLCodePoint (char : Char) : Bool :=
  Infra.isASCIIAlphanumeric char || char == '!' || char == '$' || char == '&' || char == '\''
    || char == '(' || char == ')' || char == '*' || char == '+' || char == ',' || char == '-'
    || char == '.' || char == '/' || char == ':' || char == ';' || char == '=' || char == '?'
    || char == '@' || char == '_' || char == '~'
    || (0x00A0 ≤ char.toNat && char.toNat ≤ 0x10FFFD && !(Infra.isSurrogate char) && !(Infra.isNoncharacter char))

/-- Compiled from `url.bs`:L1703 (`#concept-opaque-host-parser`). -/
def opaqueHostParser (input : String) : Bikeshed2Lean.ParseOutcome ValidationError Host :=
  Bikeshed2Lean.runParseM (do
    if (input.toList.any isForbiddenHostCodePoint) then
      Bikeshed2Lean.MonadParse.recordError .hostInvalidCodePoint
      Bikeshed2Lean.MonadParse.fail
    if (input.toList.any (fun char => !(isURLCodePoint char) && char != '%')) then
      Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
    if Bikeshed2Lean.hasFollowingPairViolation '%' Infra.isASCIIHexDigit input.toList then
      Bikeshed2Lean.MonadParse.recordError .invalidURLUnit
    let output := (utf8PercentEncodeSpec input PercentEncodeSet.c0Control)
    if branchCondition : ((Bikeshed2Lean.isIdentical (output.val) (""))) then
      return (Host.empty)
    else
      return ((OpaqueHost.mk output (by simpa [isOpaqueHost, Bikeshed2Lean.isIdentical, bne_iff_ne] using branchCondition)))
  ) input.toList

/-- Compiled from `url.bs`:L1285 (`#concept-host-parser`). -/
def hostParser (input : String) (isOpaque : Bool := false) : Bikeshed2Lean.ParseOutcome ValidationError Host :=
  Bikeshed2Lean.runParseM (do
    if (input.startsWith "[") then
      if !(input.endsWith "]") then
        Bikeshed2Lean.MonadParse.recordError .ipv6Unclosed
        Bikeshed2Lean.MonadParse.fail
      let input := String.ofList (input.toList.drop 1)
      let input := String.ofList (input.toList.dropLast)
      let parseResult := (ipv6Parser input)
      Bikeshed2Lean.recordErrors parseResult.errors
      match parseResult.value with
      | none => Bikeshed2Lean.MonadParse.fail
      | some value => return value
    else
      if (Bikeshed2Lean.isIdentical (isOpaque) (true)) then
        let parseResult := (opaqueHostParser input)
        Bikeshed2Lean.recordErrors parseResult.errors
        match parseResult.value with
        | none => Bikeshed2Lean.MonadParse.fail
        | some value => return value
      if hasPercentEncodedByte input then
        Bikeshed2Lean.MonadParse.recordError .domainPercentEncoded
      let domain := (Encoding.utf8DecodeWithoutBOM (Bikeshed2Lean.SeqLike.toList (percentDecodeString input)))
      let parseResult := (domainParser (String.ofList domain) false)
      Bikeshed2Lean.recordErrors parseResult.errors
      match parseResult.value with
      | none => Bikeshed2Lean.MonadParse.fail
      | some asciiDomain =>
        if endsInNumber asciiDomain (by simpa [isDomain, bne_iff_ne, Bikeshed2Lean.isIdentical] using asciiDomain.valid) then
          if !(Infra.isASCIIString input) then
            Bikeshed2Lean.MonadParse.recordError .ipv4NonASCIIInput
          let parseResult := (ipv4Parser asciiDomain)
          Bikeshed2Lean.recordErrors parseResult.errors
          match parseResult.value with
          | none => Bikeshed2Lean.MonadParse.fail
          | some value => return value
        return (asciiDomain)
  ) input.toList

/-- Compiled from `url.bs`:L2654 (`#url-units`). -/
def isURLUnitsList (excluded : Char → Bool) (chars : List Char) : Bool :=
  Bikeshed2Lean.matchesEscapedUnits isURLCodePoint '%' Infra.isASCIIHexDigit excluded chars

/-- Compiled from `url.bs`:L3654 (`#set-the-username`). -/
def setTheUsername (url : URLRecord) (username : String) : URLRecord := Id.run do
  let url := { url with username := (utf8PercentEncodeSpec username PercentEncodeSet.userinfo) }
  return url

/-- Compiled from `url.bs`:L3662 (`#set-the-password`). -/
def setThePassword (url : URLRecord) (password : String) : URLRecord := Id.run do
  let url := { url with password := (utf8PercentEncodeSpec password PercentEncodeSet.userinfo) }
  return url

/-- Compiled from `url.bs`:L3768 (`#serialize-a-url-path`). -/
def serializeAURLPath (path : URLPath) : Infra.ASCIIString := Id.run do
  match path with
  | .opaque opaque_ =>
    return opaque_
  | .list list =>
    let mut output : Infra.ASCIIString := ⟨"", rfl⟩
    for segment in list do
      output := ⟨output.val ++ "/" ++ segment.val, by have partValid0 := output.valid; have partValid1 := segment.valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at partValid0 partValid1 ⊢; exact ⟨⟨partValid0, by decide⟩, partValid1⟩⟩
    return output

/-- Compiled from `url.bs`:L3798 (`#url-path-serializer`). -/
def urlPathSerializer (urlOrPath : Sum URLRecord URLPath) : Infra.ASCIIString := Id.run do
  let path := (match urlOrPath with | .inl urlOrPath => urlOrPath.path | .inr urlOrPath => urlOrPath)
  return (serializeAURLPath path)

/-- Compiled from `url.bs`:L3684 (`#concept-url-serializer`). -/
def urlSerializer (url : URLRecord) (excludeScheme : Bool := false) (excludeFragment : Bool := false) : Infra.ASCIIString := Id.run do
  let mut output : Infra.ASCIIString := ⟨"", rfl⟩
  if (Bikeshed2Lean.isIdentical (excludeScheme) (false)) then
    output := ⟨output.val ++ url.scheme.val ++ ":", by have partValid0 := output.valid; have partValid1 := url.scheme.valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at partValid0 partValid1 ⊢; exact ⟨⟨partValid0, partValid1⟩, by decide⟩⟩
  if branchCondition : ((url.host.isSome)) then
    let urlHost := url.host.get branchCondition
    output := ⟨(output).val ++ "//", by have targetValid := (output).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid ⊢; exact ⟨targetValid, by decide⟩⟩
    if URLRecord.includesCredentials url then
      output := ⟨(output).val ++ (url.username).val, by have targetValid := (output).valid; have valValid := (url.username).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩
      if !(Bikeshed2Lean.isIdentical (url.password.val) ("")) then
        output := ⟨output.val ++ ":" ++ url.password.val, by have partValid0 := output.valid; have partValid1 := url.password.valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at partValid0 partValid1 ⊢; exact ⟨⟨partValid0, by decide⟩, partValid1⟩⟩
      output := ⟨(output).val.push ('@'), by have targetValid := (output).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; refine ⟨targetValid, ?_⟩; decide⟩
    output := ⟨(output).val ++ ((hostSerializer urlHost)).val, by have targetValid := (output).valid; have valValid := ((hostSerializer urlHost)).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩
    if branchCondition : ((url.port.isSome)) then
      let urlPort := url.port.get branchCondition
      output := ⟨output.val ++ ":" ++ (URL.serializeAnInteger (urlPort.toNat)).val, by have partValid0 := output.valid; have partValid1 := (URL.serializeAnInteger (urlPort.toNat)).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at partValid0 partValid1 ⊢; exact ⟨⟨partValid0, by decide⟩, partValid1⟩⟩
  if (url.host.isNone) && (!(URLRecord.opaquePath url)) && (match url.path with | .list items => ((Infra.listSize items) > 1) | _ => false) && (match url.path with | .list items => (Bikeshed2Lean.isIdentical ((items[0]!).val) ("")) | _ => false) then
    output := ⟨output.val ++ "/" ++ ".", by have partValid0 := output.valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at partValid0 ⊢; exact ⟨⟨partValid0, by decide⟩, by decide⟩⟩
  output := ⟨(output).val ++ ((urlPathSerializer (Sum.inl url))).val, by have targetValid := (output).valid; have valValid := ((urlPathSerializer (Sum.inl url))).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩
  if branchCondition : ((url.query.isSome)) then
    let urlQuery := url.query.get branchCondition
    output := ⟨output.val ++ "?" ++ urlQuery.val, by have partValid0 := output.valid; have partValid1 := urlQuery.valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at partValid0 partValid1 ⊢; exact ⟨⟨partValid0, by decide⟩, partValid1⟩⟩
  if branchCondition : ((Bikeshed2Lean.isIdentical (excludeFragment) (false)) && (url.fragment.isSome)) then
    let urlFragment := url.fragment.get (by simp only [Bool.and_eq_true] at branchCondition; simp_all)
    output := ⟨output.val ++ "#" ++ urlFragment.val, by have partValid0 := output.valid; have partValid1 := urlFragment.valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at partValid0 partValid1 ⊢; exact ⟨⟨partValid0, by decide⟩, partValid1⟩⟩
  return output

/-- Compiled from `url.bs`:L4362 (`#usernameSetter`). -/
def setUsername (targetURL : URLRecord) (newValue : String) : URLRecord := Id.run do
  if cannotHaveUsernamePasswordPort targetURL then
    return targetURL
  let targetURL := (setTheUsername targetURL newValue)
  return targetURL

/-- Compiled from `url.bs`:L4378 (`#passwordSetter`). -/
def setPassword (targetURL : URLRecord) (newValue : String) : URLRecord := Id.run do
  if cannotHaveUsernamePasswordPort targetURL then
    return targetURL
  let targetURL := (setThePassword targetURL newValue)
  return targetURL

/-- Compiled from `url.bs`:L1225 (`#valid-domain-string`). -/
def ValidDomainString (input : String) : Prop :=
  isValidDomain input = true

/-- Compiled from `url.bs`:L1194 (`#valid-host-string`). -/
def ValidHostString (input : String) : Prop :=
  (ValidDomainString input) ∨ (URL.ValidIPv4AddressString input) ∨ (∃ (part : String), (URL.ValidIPv6AddressString part) ∧ input = "[" ++ part ++ "]")

/-- Compiled from `url.bs`:L1267 (`#valid-opaque-host-string`). -/
def ValidOpaqueHostString (input : String) : Prop :=
  (isURLUnitsList isForbiddenHostCodePoint input.toList = true ∧ input ≠ "") ∨ (∃ (part : String), (URL.ValidIPv6AddressString part) ∧ input = "[" ++ part ++ "]")

/-- Compiled from `url.bs`:L2502 (`#url-scheme-string`). -/
def URLSchemeString (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), (∃ char : Char, part1 = String.singleton char ∧ (Infra.isASCIIAlpha char) = true) ∧ (∀ char ∈ part2.toList, (Infra.isASCIIAlphanumeric char || char == '+' || char == '-' || char == '.') = true) ∧ input = part1 ++ part2

/-- Invariant `URLRecord.Invariant` for `URLRecord`, compiled from `url.bs`:L2346 (`#invariant-url-representation-invariants`; clauses: `#invariant-url-scheme`, `#invariant-url-credentials`, `#invariant-url-host`, `#invariant-url-special-host`, `#invariant-url-non-special-host`, `#invariant-url-port`, `#invariant-url-special-path`, `#invariant-url-opaque-path`). -/
def URLRecord.Invariant (record : URLRecord) : Prop :=
  URLSchemeString record.scheme.val ∧ Infra.asciiLowercase record.scheme.val = record.scheme.val ∧ (cannotHaveUsernamePasswordPort record = true → (record.username.val = "") ∧ (record.password.val = "")) ∧ Option.elim record.host True Host.Invariant ∧ (URLRecord.isSpecial record = true → (record.host ≠ none) ∧ ((match record.host with | some (.opaque _) => False | _ => True)) ∧ (((match record.host with | some .empty => True | _ => False) → record.scheme.val = "file"))) ∧ (URLRecord.isNotSpecial record = true → ((match record.host with | some (.domain _) => False | _ => True)) ∧ ((match record.host with | some (.ipv4Address _) => False | _ => True))) ∧ (record.port ≠ none → (URLRecord.opaquePath record = false) ∧ (cannotHaveUsernamePasswordPort record = false) ∧ (record.port ≠ defaultPort record.scheme)) ∧ (URLRecord.isSpecial record = true → URLRecord.opaquePath record = false) ∧ (URLRecord.opaquePath record = true → (record.host = none) ∧ (record.username.val = "") ∧ (record.password.val = "") ∧ (record.port = none))

/-- Invariant `BaseURLInvariant` for `URLRecord`, compiled from `url.bs`:L2406 (`#invariant-base-url-invariants`; clauses: `#invariant-url-representation-invariants`, `#invariant-base-url-file-path`). -/
def BaseURLInvariant (record : URLRecord) : Prop :=
  URLRecord.Invariant record ∧ (record.scheme.val = "file" → (∃ items, record.path = .list items ∧ items ≠ []))

/-- Compiled from `url.bs`:L2456 (`#shorten-a-urls-path`). -/
def URLRecord.shortenPath (url : URLRecord) (_precondition : URLRecord.opaquePath url = false) : URLRecord := Id.run do
  match caseProof : url.path with
  | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done))
  | .list path =>
    if (Bikeshed2Lean.isIdentical (url.scheme.val) ("file")) && (Bikeshed2Lean.isIdentical ((Infra.listSize path)) (1)) && (URL.isNormalizedWindowsDriveLetter ((path[0]!)).val) then
      return url
    let path := (Infra.listRemove path (fun idx _ => idx == path.length - 1)).2
    let url := { url with path := .list path }
    return url

theorem URLRecord.shortenPath_preserves_opaquePath (url : URLRecord) (precondition : URLRecord.opaquePath url = false) :
    URLRecord.opaquePath (URLRecord.shortenPath url precondition) = false := by
  have := precondition
  unfold URLRecord.shortenPath
  repeat (first | (focus (simp_all +zetaDelta [Id.run, pure, Pure.pure]; done)) | (focus (simp_all +zetaDelta [Id.run, pure, Pure.pure, URLRecord.opaquePath]; done)) | (focus split))

/-- State enum for `basicURLParserWith` (`url.bs`:L2697). -/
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

/-- Mutable state threaded through `basicURLParserWith` steps. -/
structure URLParserEnv where
  encoding : Encoding.Encoding := Encoding.utf8
  url : URLRecord := ({} : URLRecord)
  buffer : String := ""
  atSignSeen : Bool := false
  insideBrackets : Bool := false
  passwordTokenSeen : Bool := false
  deriving Repr

/-- Per-state preconditions compiled from leading `Assert:` steps in `basicURLParserWith`. -/
def basicURLParserWith_stateAssert (base : Option URLRecord) : URLParserState → URLParserEnv → Prop
  | .scheme, env => Infra.isASCIIString env.buffer = true
  | .relative, _ => base.isSome = true ∧ Bikeshed2Lean.isIdentical ((base.getD default).scheme.val) ("file") = false ∧ URLRecord.opaquePath (base.getD default) = false
  | .host, env => URLRecord.opaquePath env.url = false
  | .hostname, env => URLRecord.opaquePath env.url = false
  | .fileSlash, env => URLRecord.opaquePath env.url = false
  | .pathStart, env => URLRecord.opaquePath env.url = false
  | .path, env => URLRecord.opaquePath env.url = false ∧ Infra.isASCIIString env.buffer = true
  | .opaquePath, env => URLRecord.opaquePath env.url = true
  | _, _ => True

/-- Step invariant maintained across every transition of `basicURLParserWith`. -/
def basicURLParserWith_inv (base : Option URLRecord) (state : URLParserState) (env : URLParserEnv) : Prop :=
  Option.elim base True URLRecord.Invariant ∧ basicURLParserWith_stateAssert base state env

/-- Initial precondition established before `basicURLParserWith` enters its state-machine loop. -/
def basicURLParserWith_initPre (base : Option URLRecord) (url : Option URLRecord) (stateOverride : Option URLParserState) (state : URLParserState) (env : URLParserEnv) : Prop :=
  basicURLParserWith_inv base state env ∧ Option.elim url True URLRecord.Invariant ∧ (stateOverride = none ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true) ∧ ((stateOverride = none) → (url = none)) ∧ state = (stateOverride.getD URLParserState.schemeStart) ∧ env.url = url.getD ({} : URLRecord) ∧ env.buffer = "" ∧ env.atSignSeen = false ∧ env.insideBrackets = false ∧ env.passwordTokenSeen = false

def basicURLParserWith_step_schemeStart (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (_stateValid : basicURLParserWith_inv base .schemeStart env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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

theorem basicURLParserWith_step_schemeStart_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .schemeStart (basicURLParserWith_step_schemeStart base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_schemeStart
  spec_advances

def basicURLParserWith_step_scheme (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .scheme env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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
        if ((Bikeshed2Lean.isIdentical (env.url.scheme.val) ("file")) && (match env.url.host with | some _v => Host.isEmpty _v | none => false)) then do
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
          have : (URLRecord.isSpecial (base.getD default)) = true := by first | (simp_all +zetaDelta [URLRecord.isSpecial]; done) | (simp_all +zetaDelta [URLRecord.isSpecial, URLRecord.Invariant]; done)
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

theorem basicURLParserWith_step_scheme_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .scheme (basicURLParserWith_step_scheme base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_scheme
  spec_advances

def basicURLParserWith_step_noScheme (base : Option URLRecord) (env : URLParserEnv) (_stateValid : basicURLParserWith_inv base .noScheme env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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

theorem basicURLParserWith_step_noScheme_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .noScheme (basicURLParserWith_step_noScheme base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_noScheme
  spec_advances

def basicURLParserWith_step_specialRelativeOrAuthority (base : Option URLRecord) (_env : URLParserEnv) (_stateValid : basicURLParserWith_inv base .specialRelativeOrAuthority _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let remainingChars ← Bikeshed2Lean.remaining
  if ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) && (remainingChars.head? == some '/')) then do
    Bikeshed2Lean.setState URLParserState.specialAuthorityIgnoreSlashes
    Bikeshed2Lean.increasePointer (1)
  else do
    Bikeshed2Lean.MonadParse.recordError .specialSchemeMissingFollowingSolidus
    Bikeshed2Lean.setState URLParserState.relative
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserWith_step_specialRelativeOrAuthority_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .specialRelativeOrAuthority (basicURLParserWith_step_specialRelativeOrAuthority base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_specialRelativeOrAuthority
  spec_advances

def basicURLParserWith_step_pathOrAuthority (base : Option URLRecord) (_env : URLParserEnv) (_stateValid : basicURLParserWith_inv base .pathOrAuthority _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if ((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) then do
    Bikeshed2Lean.setState URLParserState.authority
  else do
    Bikeshed2Lean.setState URLParserState.path
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserWith_step_pathOrAuthority_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .pathOrAuthority (basicURLParserWith_step_pathOrAuthority base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_pathOrAuthority
  spec_advances

def basicURLParserWith_step_relative (base : Option URLRecord) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .relative env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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
            have argProof : URLRecord.opaquePath env.url = false := (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.opaquePath]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); (try simp_all +zetaDelta); done))))
            let env := { env with url := (URLRecord.shortenPath env.url argProof) }
            Bikeshed2Lean.setEnv env
            Bikeshed2Lean.setState URLParserState.path
            Bikeshed2Lean.decreasePointer (1)
          else do
            pure ()

theorem basicURLParserWith_step_relative_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .relative (basicURLParserWith_step_relative base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_relative
  spec_advances

def basicURLParserWith_step_relativeSlash (base : Option URLRecord) (env : URLParserEnv) (_stateValid : basicURLParserWith_inv base .relativeSlash env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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

theorem basicURLParserWith_step_relativeSlash_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .relativeSlash (basicURLParserWith_step_relativeSlash base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_relativeSlash
  spec_advances

def basicURLParserWith_step_specialAuthoritySlashes (base : Option URLRecord) (_env : URLParserEnv) (_stateValid : basicURLParserWith_inv base .specialAuthoritySlashes _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let remainingChars ← Bikeshed2Lean.remaining
  if ((Bikeshed2Lean.isIdentical (c) ((some ('/')))) && (remainingChars.head? == some '/')) then do
    Bikeshed2Lean.setState URLParserState.specialAuthorityIgnoreSlashes
    Bikeshed2Lean.increasePointer (1)
  else do
    Bikeshed2Lean.MonadParse.recordError .specialSchemeMissingFollowingSolidus
    Bikeshed2Lean.setState URLParserState.specialAuthorityIgnoreSlashes
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserWith_step_specialAuthoritySlashes_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .specialAuthoritySlashes (basicURLParserWith_step_specialAuthoritySlashes base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_specialAuthoritySlashes
  spec_advances

def basicURLParserWith_step_specialAuthorityIgnoreSlashes (base : Option URLRecord) (_env : URLParserEnv) (_stateValid : basicURLParserWith_inv base .specialAuthorityIgnoreSlashes _env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if ((!(Bikeshed2Lean.isIdentical (c) ((some ('/'))))) && (!(Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
    Bikeshed2Lean.setState URLParserState.authority
    Bikeshed2Lean.decreasePointer (1)
  else do
    Bikeshed2Lean.MonadParse.recordError .specialSchemeMissingFollowingSolidus

theorem basicURLParserWith_step_specialAuthorityIgnoreSlashes_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .specialAuthorityIgnoreSlashes (basicURLParserWith_step_specialAuthorityIgnoreSlashes base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_specialAuthorityIgnoreSlashes
  spec_advances

def basicURLParserWith_step_authority (base : Option URLRecord) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .authority env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  if ((Bikeshed2Lean.isIdentical (c) ((some ('@'))))) then do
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
        pure (Bikeshed2Lean.LoopStep.continue_ ())
      else do
        let encodedCodePoints ← pure ((utf8PercentEncodeScalar codePoint PercentEncodeSet.userinfo))
        if (Bikeshed2Lean.isIdentical (env.passwordTokenSeen) (true)) then do
          Bikeshed2Lean.modifyEnv fun env => { env with url := { env.url with password := ⟨(env.url.password).val ++ (encodedCodePoints).val, by have targetValid := (env.url.password).valid; have valValid := (encodedCodePoints).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩ } }
          pure (Bikeshed2Lean.LoopStep.continue_ ())
        else do
          Bikeshed2Lean.modifyEnv fun env => { env with url := { env.url with username := ⟨(env.url.username).val ++ (encodedCodePoints).val, by have targetValid := (env.url.username).valid; have valValid := (encodedCodePoints).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩ } }
          pure (Bikeshed2Lean.LoopStep.continue_ ())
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

theorem basicURLParserWith_step_authority_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .authority (basicURLParserWith_step_authority base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_authority
  spec_advances

def basicURLParserWith_step_host (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (_stateValid : basicURLParserWith_inv base .host env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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
      let parseResult ← pure ((hostParser env.buffer (URLRecord.isNotSpecial env.url)))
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
        let parseResult ← pure ((hostParser env.buffer (URLRecord.isNotSpecial env.url)))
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

theorem basicURLParserWith_step_host_advances (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .host env) : Bikeshed2Lean.AdvancesAtMost URLParserState.rank 13 (basicURLParserWith_step_host base stateOverride env stateValid) := by
  unfold basicURLParserWith_step_host
  spec_advances

theorem basicURLParserWith_step_host_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .host (basicURLParserWith_step_host base stateOverride) := by
  exact Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost URLParserState.rank (basicURLParserWith_inv base) .host (basicURLParserWith_step_host base stateOverride) (fun env stateValid => basicURLParserWith_step_host_advances base stateOverride env stateValid)

def basicURLParserWith_step_hostname (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .hostname env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit :=
  basicURLParserWith_step_host base stateOverride env stateValid

theorem basicURLParserWith_step_hostname_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .hostname (basicURLParserWith_step_hostname base stateOverride) := by
  exact Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost URLParserState.rank (basicURLParserWith_inv base) .hostname (basicURLParserWith_step_hostname base stateOverride) (fun env stateValid => basicURLParserWith_step_host_advances base stateOverride env stateValid)

def basicURLParserWith_step_port (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (_stateValid : basicURLParserWith_inv base .port env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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

theorem basicURLParserWith_step_port_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .port (basicURLParserWith_step_port base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_port
  spec_advances

def basicURLParserWith_step_file (base : Option URLRecord) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .file env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  let machineState ← Bikeshed2Lean.getMachineState
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  let env := { env with url := { env.url with scheme := ⟨"file", rfl⟩ } }
  Bikeshed2Lean.setEnv env
  let env := { env with url := { env.url with host := (some (Host.empty)) } }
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
            if branchCondition : (!(URL.startsWithWindowsDriveLetter (Infra.codePointSubstringToEnd (start := (machineState.pointer.toNat)) (string := (String.ofList machineState.input))))) then do
              have argProof : URLRecord.opaquePath env.url = false := (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.opaquePath]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); (try simp_all +zetaDelta); done))))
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

theorem basicURLParserWith_step_file_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .file (basicURLParserWith_step_file base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_file
  spec_advances

def basicURLParserWith_step_fileSlash (base : Option URLRecord) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .fileSlash env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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
      if branchCondition : ((!(URL.startsWithWindowsDriveLetter (Infra.codePointSubstringToEnd (start := (machineState.pointer.toNat)) (string := (String.ofList machineState.input))))) && (match (base.getD default).path with | .list items => ((Infra.listSize items) > 0) | _ => false) && (match (base.getD default).path with | .list items => URL.isNormalizedWindowsDriveLetter ((items[0]!)).val | _ => false)) then do
        let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .list items => .list (Infra.listAppend items (((match caseProof : (base.getD default).path with | .list items => items | .opaque _ => False.elim (by cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done)))[0]!))) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
        Bikeshed2Lean.setEnv env
      else do
        pure ()
    else do
      pure ()
    Bikeshed2Lean.setState URLParserState.path
    Bikeshed2Lean.decreasePointer (1)

theorem basicURLParserWith_step_fileSlash_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .fileSlash (basicURLParserWith_step_fileSlash base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_fileSlash
  spec_advances

def basicURLParserWith_step_fileHost (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .fileHost env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  have : Option.elim base True URLRecord.Invariant := stateValid.1
  if ((c.isNone) || (Bikeshed2Lean.isIdentical (c) ((some ('/')))) || (Bikeshed2Lean.isIdentical (c) ((some ('\\')))) || (Bikeshed2Lean.isIdentical (c) ((some ('?')))) || (Bikeshed2Lean.isIdentical (c) ((some ('#'))))) then do
    Bikeshed2Lean.decreasePointer (1)
    if ((stateOverride.isNone) && (URL.isWindowsDriveLetter env.buffer)) then do
      Bikeshed2Lean.MonadParse.recordError .fileInvalidWindowsDriveLetterHost
      Bikeshed2Lean.setState URLParserState.path
    else do
      if ((Bikeshed2Lean.isIdentical (env.buffer) (""))) then do
        let env := { env with url := { env.url with host := (some (Host.empty)) } }
        Bikeshed2Lean.setEnv env
        if (stateOverride.isSome) then do
          Bikeshed2Lean.finish
        else do
          pure ()
        Bikeshed2Lean.setState URLParserState.pathStart
      else do
        let parseResult ← pure ((hostParser env.buffer (URLRecord.isNotSpecial env.url)))
        Bikeshed2Lean.recordErrors parseResult.errors
        match parseResult.value with
        | none => Bikeshed2Lean.MonadParse.fail
        | some host => do
          let host ← if (Bikeshed2Lean.isIdentical (host) ((Domain.mk ⟨"localhost", rfl⟩ (by decide)))) then pure (Host.empty) else pure host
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

theorem basicURLParserWith_step_fileHost_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .fileHost (basicURLParserWith_step_fileHost base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_fileHost
  spec_advances

def basicURLParserWith_step_pathStart (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .pathStart env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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
            let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .list items => .list (Infra.listAppend items (⟨"", rfl⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
            Bikeshed2Lean.setEnv env
          else do
            pure ()

theorem basicURLParserWith_step_pathStart_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .pathStart (basicURLParserWith_step_pathStart base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_pathStart
  spec_advances

def basicURLParserWith_step_path (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .path env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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
    let env ← if branchCondition : (URL.isDoubleDotSegment ⟨env.buffer, bufferValid⟩) then do
      have argProof : URLRecord.opaquePath env.url = false := (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.opaquePath]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, defaultPort, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath, URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); (try simp_all +zetaDelta); done))))
      have : URLRecord.opaquePath (URLRecord.shortenPath env.url argProof) = false := URLRecord.shortenPath_preserves_opaquePath env.url argProof
      let env := { env with url := (URLRecord.shortenPath env.url argProof) }
      Bikeshed2Lean.setEnv env
      if innerBranchCondition : (!((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) && !((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\')))))) then do
        let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .list items => .list (Infra.listAppend items (⟨"", rfl⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
        Bikeshed2Lean.setEnv env
        pure env
      else do
        pure env
    else do
      if innerBranchCondition : ((URL.isSingleDotSegment ⟨env.buffer, bufferValid⟩) && (!((Bikeshed2Lean.isIdentical (c) ((some ('/'))))) && !((URLRecord.isSpecial env.url) && (Bikeshed2Lean.isIdentical (c) ((some ('\\'))))))) then do
        let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .list items => .list (Infra.listAppend items (⟨"", rfl⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
        Bikeshed2Lean.setEnv env
        pure env
      else do
        if innerBranchCondition : (!(URL.isSingleDotSegment ⟨env.buffer, bufferValid⟩)) then do
          let ⟨env, joinProof⟩ : { nextEnv : URLParserEnv // Infra.isASCIIString nextEnv.buffer = true ∧ nextEnv.url = env.url } ←
            if ((Bikeshed2Lean.isIdentical (env.url.scheme.val) ("file")) && ((match caseProof : env.url.path with | .list items => items | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done))).isEmpty) && (URL.isWindowsDriveLetter env.buffer)) then do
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
          let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .list items => .list (Infra.listAppend items (⟨env.buffer, bufferValid⟩)) | .opaque _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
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

theorem basicURLParserWith_step_path_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .path (basicURLParserWith_step_path base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_path
  spec_advances

def basicURLParserWith_step_opaquePath (base : Option URLRecord) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .opaquePath env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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
          let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .opaque strVal => .opaque (⟨(strVal).val ++ "%20", by have targetValid := (strVal).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid ⊢; exact ⟨targetValid, by decide⟩⟩) | .list _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
          Bikeshed2Lean.setEnv env
        else do
          let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .opaque strVal => .opaque (⟨(strVal).val.push (' '), by have targetValid := (strVal).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; refine ⟨targetValid, ?_⟩; decide⟩) | .list _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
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
          let env := { env with url := { env.url with path := (match caseProof : env.url.path with | .opaque strVal => .opaque (⟨(strVal).val ++ ((utf8PercentEncodeScalar (c.getD '\x00') PercentEncodeSet.c0Control)).val, by have targetValid := (strVal).valid; have valValid := ((utf8PercentEncodeScalar (c.getD '\x00') PercentEncodeSet.c0Control)).valid; simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; exact ⟨targetValid, valValid⟩⟩) | .list _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.opaquePath]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.opaquePath] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.Invariant, defaultPort, URLRecord.opaquePath, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, isSpecialScheme] at *); simp_all +zetaDelta; done))) } }
          Bikeshed2Lean.setEnv env
        else do
          pure ()

theorem basicURLParserWith_step_opaquePath_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .opaquePath (basicURLParserWith_step_opaquePath base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_opaquePath
  spec_advances

def basicURLParserWith_step_query (base : Option URLRecord) (stateOverride : Option URLParserState) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base .query env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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
    let env := { env with url := { env.url with query := Bikeshed2Lean.appendOption env.url.query ((stringPercentEncodeAfterEncoding env.encoding env.buffer queryPercentEncodeSet (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [URLRecord.isNotSpecial]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, URLRecord.isSpecial, isSpecialScheme] at *); (try simp_all +zetaDelta); done))) | (cases base with | none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) | some value => (first | (simp_all +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control]; done) | (dup_prop_hyps; (try simp +zetaDelta [URLRecord.isNotSpecial, URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control] at *); (try simp_all +zetaDelta); done))) | ((cases caseEq : env.encoding) <;> (try simp_all +zetaDelta) <;> (try split) <;> (first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [BEq.beq]; done) | (simp_all +zetaDelta [URLRecord.isNotSpecial]; done) | (simp_all +zetaDelta [URLRecord.isNotSpecial, BEq.beq]; done) | (simp_all +zetaDelta [bne, BEq.beq]; done) | (simp_all +zetaDelta [URLRecord.isNotSpecial, bne, BEq.beq]; done)))))) } }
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

theorem basicURLParserWith_step_query_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .query (basicURLParserWith_step_query base stateOverride) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_query
  spec_advances

def basicURLParserWith_step_fragment (base : Option URLRecord) (env : URLParserEnv) (_stateValid : basicURLParserWith_inv base .fragment env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit := do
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

theorem basicURLParserWith_step_fragment_progress (base : Option URLRecord) : Bikeshed2Lean.StateStepProgressInv URLParserState.rank (basicURLParserWith_inv base) .fragment (basicURLParserWith_step_fragment base) := by
  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost
  intro env stateValid
  unfold basicURLParserWith_step_fragment
  spec_advances

def basicURLParserWith_dispatch (base : Option URLRecord) (stateOverride : Option URLParserState) (state : URLParserState) (env : URLParserEnv) (stateValid : basicURLParserWith_inv base state env) : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit :=
  match state, stateValid with
  | .schemeStart, stateValid => basicURLParserWith_step_schemeStart base stateOverride env stateValid
  | .scheme, stateValid => basicURLParserWith_step_scheme base stateOverride env stateValid
  | .noScheme, stateValid => basicURLParserWith_step_noScheme base env stateValid
  | .specialRelativeOrAuthority, stateValid => basicURLParserWith_step_specialRelativeOrAuthority base env stateValid
  | .pathOrAuthority, stateValid => basicURLParserWith_step_pathOrAuthority base env stateValid
  | .relative, stateValid => basicURLParserWith_step_relative base env stateValid
  | .relativeSlash, stateValid => basicURLParserWith_step_relativeSlash base env stateValid
  | .specialAuthoritySlashes, stateValid => basicURLParserWith_step_specialAuthoritySlashes base env stateValid
  | .specialAuthorityIgnoreSlashes, stateValid => basicURLParserWith_step_specialAuthorityIgnoreSlashes base env stateValid
  | .authority, stateValid => basicURLParserWith_step_authority base env stateValid
  | .host, stateValid => basicURLParserWith_step_host base stateOverride env stateValid
  | .hostname, stateValid => basicURLParserWith_step_hostname base stateOverride env stateValid
  | .port, stateValid => basicURLParserWith_step_port base stateOverride env stateValid
  | .file, stateValid => basicURLParserWith_step_file base env stateValid
  | .fileSlash, stateValid => basicURLParserWith_step_fileSlash base env stateValid
  | .fileHost, stateValid => basicURLParserWith_step_fileHost base stateOverride env stateValid
  | .pathStart, stateValid => basicURLParserWith_step_pathStart base stateOverride env stateValid
  | .path, stateValid => basicURLParserWith_step_path base stateOverride env stateValid
  | .opaquePath, stateValid => basicURLParserWith_step_opaquePath base env stateValid
  | .query, stateValid => basicURLParserWith_step_query base stateOverride env stateValid
  | .fragment, stateValid => basicURLParserWith_step_fragment base env stateValid

theorem basicURLParserWith_progress (base : Option URLRecord) (stateOverride : Option URLParserState) : Bikeshed2Lean.StepProgressInv URLParserState.rank (basicURLParserWith_inv base) (basicURLParserWith_dispatch base stateOverride) := by
  apply Bikeshed2Lean.stepProgressInv_dispatch
  intro state
  cases state
  · exact basicURLParserWith_step_schemeStart_progress base stateOverride
  · exact basicURLParserWith_step_scheme_progress base stateOverride
  · exact basicURLParserWith_step_noScheme_progress base
  · exact basicURLParserWith_step_specialRelativeOrAuthority_progress base
  · exact basicURLParserWith_step_pathOrAuthority_progress base
  · exact basicURLParserWith_step_relative_progress base
  · exact basicURLParserWith_step_relativeSlash_progress base
  · exact basicURLParserWith_step_specialAuthoritySlashes_progress base
  · exact basicURLParserWith_step_specialAuthorityIgnoreSlashes_progress base
  · exact basicURLParserWith_step_authority_progress base
  · exact basicURLParserWith_step_host_progress base stateOverride
  · exact basicURLParserWith_step_hostname_progress base stateOverride
  · exact basicURLParserWith_step_port_progress base stateOverride
  · exact basicURLParserWith_step_file_progress base
  · exact basicURLParserWith_step_fileSlash_progress base
  · exact basicURLParserWith_step_fileHost_progress base stateOverride
  · exact basicURLParserWith_step_pathStart_progress base stateOverride
  · exact basicURLParserWith_step_path_progress base stateOverride
  · exact basicURLParserWith_step_opaquePath_progress base
  · exact basicURLParserWith_step_query_progress base stateOverride
  · exact basicURLParserWith_step_fragment_progress base

/-- Invariant witness family (`Bikeshed2Lean.InvWitness`) for `basicURLParserWith`, supplying the proof that `basicURLParserWith_inv` holds across every state transition. -/
abbrev basicURLParserWith_Invariants : Type :=
  ∀ (base : Option URLRecord) (stateOverride : Option URLParserState) (url : Option URLRecord),
    Bikeshed2Lean.InvWitness (basicURLParserWith_initPre base url stateOverride) (basicURLParserWith_inv base) (fun _ => True) (basicURLParserWith_dispatch base stateOverride)

/-- State-indexed invariant-carrying driver compiled from `url.bs`:L2697 (`#concept-basic-url-parser`), taking `basicURLParserWith_Invariants` in `invariants`. -/
def basicURLParserWith (invariants : basicURLParserWith_Invariants) (input : String) (base : Option URLRecord := none) (encoding : Encoding.Encoding := Encoding.utf8) (url : Option URLRecord := none) (stateOverride : Option URLParserState := none) (precondition1 : stateOverride = none ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true := by simp) (precondition2 : (stateOverride = none) → (url = none) := by simp) (baseValid : Option.elim base True URLRecord.Invariant := by trivial) (urlValid : Option.elim url True URLRecord.Invariant := by trivial) (entryStateValid : Option.elim stateOverride True (fun overrideState => basicURLParserWith_stateAssert base overrideState ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "", atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) : Bikeshed2Lean.StateMachineResult ValidationError URLParserEnv :=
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
  Bikeshed2Lean.runStateMachineInv URLParserState.rank (basicURLParserWith_progress base stateOverride) (invariants base stateOverride url)
    { state := state, env := { encoding := encoding, url := resolvedUrl, buffer := buffer, atSignSeen := atSignSeen, insideBrackets := insideBrackets, passwordTokenSeen := passwordTokenSeen }, input := input.toList, pointer := 0, errors := initErrors }
    (by cases stateOverride with | none => cases url <;> (first | (simp_all +zetaDelta [basicURLParserWith_initPre, basicURLParserWith_inv, basicURLParserWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserWith_initPre, basicURLParserWith_inv, basicURLParserWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | (simp_all +zetaDelta [basicURLParserWith_initPre, basicURLParserWith_inv, basicURLParserWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control]; done) | decide) | some overrideState => cases overrideState <;> cases url <;> (first | (simp_all +zetaDelta [basicURLParserWith_initPre, basicURLParserWith_inv, basicURLParserWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserWith_initPre, basicURLParserWith_inv, basicURLParserWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | (simp_all +zetaDelta [basicURLParserWith_initPre, basicURLParserWith_inv, basicURLParserWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control]; done) | decide))

/-- Compiled from `url.bs`:L4318 (`#hrefSetter`). -/
def setHrefWith (invariants : basicURLParserWith_Invariants) (_targetURL : URLRecord) (newValue : String) : Except (List ValidationError) (URLRecord × List ValidationError) := Id.run do
  let machineResult := (basicURLParserWith invariants newValue)
  if !machineResult.succeeded then
    return Except.error machineResult.errors
  let parsedURL := machineResult.env.url
  let targetURL := parsedURL
  return Except.ok (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4350 (`#protocolSetter`). -/
def setProtocolWith (invariants : basicURLParserWith_Invariants) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError := Id.run do
  let machineResult := (basicURLParserWith invariants (newValue ++ ":") (url := some targetURL) (stateOverride := some URLParserState.schemeStart) (urlValid := targetURLValid))
  let targetURL := machineResult.env.url
  return (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4406 (`#hostSetter`). -/
def setHostWith (invariants : basicURLParserWith_Invariants) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError := Id.run do
  if branchCondition : (URLRecord.opaquePath targetURL) then
    return (targetURL, [])
  else
    let machineResult := (basicURLParserWith invariants newValue (url := some targetURL) (stateOverride := some URLParserState.host) (urlValid := targetURLValid) (entryStateValid := by first | (simp_all +zetaDelta [basicURLParserWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let targetURL := machineResult.env.url
    return (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4435 (`#hostnameSetter`). -/
def setHostnameWith (invariants : basicURLParserWith_Invariants) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError := Id.run do
  if branchCondition : (URLRecord.opaquePath targetURL) then
    return (targetURL, [])
  else
    let machineResult := (basicURLParserWith invariants newValue (url := some targetURL) (stateOverride := some URLParserState.hostname) (urlValid := targetURLValid) (entryStateValid := by first | (simp_all +zetaDelta [basicURLParserWith_stateAssert]; done) | (simp_all +zetaDelta [basicURLParserWith_stateAssert, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [basicURLParserWith_stateAssert, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string]; done) | decide))
    let targetURL := machineResult.env.url
    return (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4459 (`#portSetter`). -/
def setPortWith (invariants : basicURLParserWith_Invariants) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError := Id.run do
  if cannotHaveUsernamePasswordPort targetURL then
    return (targetURL, [])
  if (Bikeshed2Lean.isIdentical (newValue) ("")) then
    let targetURL := { targetURL with port := none }
    return (targetURL, [])
  else
    let machineResult := (basicURLParserWith invariants newValue (url := some targetURL) (stateOverride := some URLParserState.port) (urlValid := targetURLValid))
    let targetURL := machineResult.env.url
    return (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4480 (`#pathnameSetter`). -/
def setPathnameWith (invariants : basicURLParserWith_Invariants) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError := Id.run do
  if branchCondition : (URLRecord.opaquePath targetURL) then
    return (targetURL, [])
  else
    let targetURL := { targetURL with path := .list [] }
    let machineResult := (basicURLParserWith invariants newValue (url := some targetURL) (stateOverride := some URLParserState.pathStart) (urlValid := by have := targetURLValid; first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.Invariant]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control]; done)))
    let targetURL := machineResult.env.url
    return (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L4505 (`#searchSetter`). -/
def setSearchWith (invariants : basicURLParserWith_Invariants) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError := Id.run do
  let url := targetURL
  if branchCondition : ((Bikeshed2Lean.isIdentical (newValue) (""))) then
    let url := { url with query := none }
    return (url, [])
  else
    let mut input := newValue
    if (input.startsWith "?") then
      input := String.ofList (input.toList.drop 1)
    let url := { url with query := (some ⟨"", rfl⟩) }
    let machineResult := (basicURLParserWith invariants input (url := some url) (stateOverride := some URLParserState.query) (urlValid := by have := targetURLValid; first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.Invariant]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control]; done)))
    let url := machineResult.env.url
    return (url, machineResult.errors)

/-- Compiled from `url.bs`:L4547 (`#hashSetter`). -/
def setHashWith (invariants : basicURLParserWith_Invariants) (targetURL : URLRecord) (newValue : String) (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError := Id.run do
  if branchCondition : ((Bikeshed2Lean.isIdentical (newValue) (""))) then
    let targetURL := { targetURL with fragment := none }
    return (targetURL, [])
  else
    let mut input := newValue
    if (input.startsWith "#") then
      input := String.ofList (input.toList.drop 1)
    let targetURL := { targetURL with fragment := (some ⟨"", rfl⟩) }
    let machineResult := (basicURLParserWith invariants input (url := some targetURL) (stateOverride := some URLParserState.fragment) (urlValid := by have := targetURLValid; first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [URLRecord.Invariant]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath]; done) | (simp_all +zetaDelta [URLRecord.Invariant, cannotHaveUsernamePasswordPort, Host.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial, URLRecord.opaquePath, defaultPort, isForbiddenDomainCodePoint, isForbiddenHostCodePoint, isSpecialScheme, Infra.isC0Control]; done)))
    let targetURL := machineResult.env.url
    return (targetURL, machineResult.errors)

/-- Compiled from `url.bs`:L2545 (`#url-port-string`). -/
def URLPortString (input : String) : Prop :=
  (input = "") ∨ (Bikeshed2Lean.isRadixInRange 10 0 65535 input = true)

/-- Compiled from `url.bs`:L2591 (`#url-path-segment-string`). -/
def URLPathSegmentString (input : String) : Prop :=
  ((isURLUnitsList (fun char => char == '/' || char == '?') input.toList = true) ∧ (if isValid : Infra.isASCIIString (input) = true then URL.isSingleDotSegment ⟨input, isValid⟩ else false) = false ∧ (if isValid : Infra.isASCIIString (input) = true then URL.isDoubleDotSegment ⟨input, isValid⟩ else false) = false) ∨ ((if isValid : Infra.isASCIIString (input) = true then URL.isSingleDotSegment ⟨input, isValid⟩ else false) = true) ∨ ((if isValid : Infra.isASCIIString (input) = true then URL.isDoubleDotSegment ⟨input, isValid⟩ else false) = true)

/-- Compiled from `url.bs`:L2573 (`#path-absolute-url-string`). -/
def PathAbsoluteURLString (input : String) : Prop :=
  ∃ (part : String), (∃ segments : List String, segments.length ≥ 1 ∧ (∀ segment ∈ segments, URLPathSegmentString segment) ∧ part = String.ofList (List.intercalate ['/'] (segments.map String.toList))) ∧ input = "/" ++ part

/-- Compiled from `url.bs`:L2541 (`#scheme-relative-special-url-string`). -/
def SchemeRelativeSpecialURLString (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String) (part3 : String), (ValidHostString part1) ∧ (part2 = "" ∨ (∃ (part : String), (URLPortString part) ∧ part2 = ":" ++ part)) ∧ (part3 = "" ∨ (PathAbsoluteURLString part3)) ∧ input = "//" ++ part1 ++ part2 ++ part3

/-- Compiled from `url.bs`:L2557 (`#opaque-host-and-port-string`). -/
def OpaqueHostAndPortString (input : String) : Prop :=
  (input = "") ∨ (∃ (part1 : String) (part2 : String), (ValidOpaqueHostString part1) ∧ (part2 = "" ∨ (∃ (part : String), (URLPortString part) ∧ part2 = ":" ++ part)) ∧ input = part1 ++ part2)

/-- Compiled from `url.bs`:L2553 (`#scheme-relative-url-string`). -/
def SchemeRelativeURLString (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), (OpaqueHostAndPortString part1) ∧ (part2 = "" ∨ (PathAbsoluteURLString part2)) ∧ input = "//" ++ part1 ++ part2

/-- Compiled from `url.bs`:L2576 (`#path-absolute-non-authority-url-string`). -/
def PathAbsoluteNonAuthorityURLString (input : String) : Prop :=
  (PathAbsoluteURLString input) ∧ input.startsWith "//" = false

/-- Compiled from `url.bs`:L2588 (`#opaque-path-url-string`). -/
def OpaquePathURLString (input : String) : Prop :=
  (isURLUnitsList (fun char => char == '?') input.toList = true) ∧ input.startsWith "/" = false

/-- Compiled from `url.bs`:L2565 (`#scheme-relative-file-url-string`). -/
def SchemeRelativeFileURLString (input : String) : Prop :=
  ∃ (part : String), (part = "" ∨ ((∃ (part1 : String) (part2 : String), (ValidHostString part1) ∧ (part2 = "" ∨ (PathAbsoluteURLString part2)) ∧ part = part1 ++ part2) ∨ (PathAbsoluteURLString part))) ∧ input = "//" ++ part

/-- Compiled from `url.bs`:L2601 (`#url-query-string`). -/
def URLQueryString (input : String) : Prop :=
  isURLUnitsList (fun _ => false) input.toList = true

/-- Compiled from `url.bs`:L2488 (`#absolute-url-string`). -/
def AbsoluteURLString (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), ((∃ (part3 : String) (part4 : String), (URLSchemeString part3 ∧ (if isValid : Infra.isASCIIString ((Infra.asciiLowercase part3)) = true then isSpecialScheme ⟨(Infra.asciiLowercase part3), isValid⟩ else false) = true ∧ Infra.isASCIICaseInsensitive part3 "file" = false) ∧ (SchemeRelativeSpecialURLString part4) ∧ part1 = part3 ++ ":" ++ part4) ∨ (∃ (part3 : String) (part4 : String), (URLSchemeString part3 ∧ (if isValid : Infra.isASCIIString ((Infra.asciiLowercase part3)) = true then isSpecialScheme ⟨(Infra.asciiLowercase part3), isValid⟩ else false) = false) ∧ ((SchemeRelativeURLString part4) ∨ (PathAbsoluteNonAuthorityURLString part4) ∨ (OpaquePathURLString part4)) ∧ part1 = part3 ++ ":" ++ part4) ∨ (∃ (part3 : String) (part4 : String), (URLSchemeString part3 ∧ Infra.isASCIICaseInsensitive part3 "file" = true) ∧ (SchemeRelativeFileURLString part4) ∧ part1 = part3 ++ ":" ++ part4)) ∧ (part2 = "" ∨ (∃ (part : String), (URLQueryString part) ∧ part2 = "?" ++ part)) ∧ input = part1 ++ part2

/-- Compiled from `url.bs`:L2603 (`#url-fragment-string`). -/
def URLFragmentString (input : String) : Prop :=
  isURLUnitsList (fun _ => false) input.toList = true

/-- Compiled from `url.bs`:L2485 (`#absolute-url-with-fragment-string`). -/
def AbsoluteURLWithFragmentString (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), (AbsoluteURLString part1) ∧ (part2 = "" ∨ (∃ (part : String), (URLFragmentString part) ∧ part2 = "#" ++ part)) ∧ input = part1 ++ part2

/-- Compiled from `url.bs`:L2579 (`#path-relative-url-string`). -/
def PathRelativeURLString (input : String) : Prop :=
  (∃ segments : List String, segments.length ≥ 1 ∧ (∀ segment ∈ segments, URLPathSegmentString segment) ∧ input = String.ofList (List.intercalate ['/'] (segments.map String.toList))) ∧ input.startsWith "/" = false

/-- Compiled from `url.bs`:L2584 (`#path-relative-scheme-less-url-string`). -/
def PathRelativeSchemeLessURLString (input : String) : Prop :=
  (PathRelativeURLString input) ∧ ¬(∃ (leading : String) (rest : String), (∃ (part : String), (URLSchemeString part) ∧ leading = part ++ ":") ∧ input = leading ++ rest)

/-- Compiled from `url.bs`:L2519 (`#relative-url-string`). -/
def RelativeURLString (base : Option URLRecord) (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), ((PathAbsoluteNonAuthorityURLString part1) ∨ (PathRelativeSchemeLessURLString part1) ∨ ((∃ ctxVal, base = some ctxVal ∧ (isSpecialScheme ctxVal.scheme = true ∧ ctxVal.scheme.val ≠ "file") ∧ (SchemeRelativeSpecialURLString part1))) ∨ ((∃ ctxVal, base = some ctxVal ∧ (ctxVal.scheme.val = "file") ∧ (SchemeRelativeFileURLString part1))) ∨ ((∃ ctxVal, base = some ctxVal ∧ (¬(isSpecialScheme ctxVal.scheme = true ∧ ctxVal.scheme.val ≠ "file") ∧ ¬(ctxVal.scheme.val = "file")) ∧ (SchemeRelativeURLString part1)))) ∧ (part2 = "" ∨ (∃ (part : String), (URLQueryString part) ∧ part2 = "?" ++ part)) ∧ input = part1 ++ part2

/-- Compiled from `url.bs`:L2509 (`#relative-url-with-fragment-string`). -/
def RelativeURLWithFragmentString (base : Option URLRecord) (input : String) : Prop :=
  base.isSome = true ∧ (((∃ ctxVal, base = some ctxVal ∧ (URLRecord.opaquePath ctxVal = true) ∧ (∃ (part : String), (URLFragmentString part) ∧ input = "#" ++ part))) ∨ ((∃ ctxVal, base = some ctxVal ∧ (URLRecord.opaquePath ctxVal = false) ∧ (∃ (part1 : String) (part2 : String), (RelativeURLString base part1) ∧ (part2 = "" ∨ (∃ (part : String), (URLFragmentString part) ∧ part2 = "#" ++ part)) ∧ input = part1 ++ part2))))

/-- Compiled from `url.bs`:L2477 (`#valid-url-string`). -/
def ValidURLString (base : Option URLRecord) (input : String) : Prop :=
  (AbsoluteURLWithFragmentString input) ∨ (base.isSome = true ∧ (RelativeURLWithFragmentString base input))

end URL

end
