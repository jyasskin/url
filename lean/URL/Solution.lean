module

public import URL.Prelude
public import URL.Generated
public import URL.Spec
import URL.Proofs.Compat
import URL.Proofs.Infra
import URL.Proofs.SpecBridge
import URL.Proofs.StateInvariants
import URL.Proofs.HostEquiv
import URL.Proofs.Termination
import URL.Proofs.Invariants
import URL.Proofs.Equiv
import URL.Proofs.Serializer
import URL.Proofs.Counterexamples

/-!
# Curated Public Interface and Theorems for the WHATWG URL Standard

Exposes the curated public theorem interface, unparameterized `basicURLParserFull` driver,
and URL attribute setters (`setHref`..`setHash`, `applyURLSetter`) of `URL` while keeping
internal proof helpers and algebraic models in `URL.Proofs.*` hidden behind private
`import`s (ADR 0010).
-/

namespace URL

public section

/-! ## Unparameterized Parser Driver & URL Attribute Setters -/

/-- Complete state-invariant witness bundle for `basicURLParserFullWith` parameterized by any `hostFn`. -/
def urlMachineInvWitness
    (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host) :
    basicURLParserFullWith_Invariants hostFn :=
  URL.Proofs.urlMachineInvWitness hostFn

/-- Unparameterized WHATWG `basic URL parser` backed by `basicURLParserFullWith` and `urlMachineInvWitness`. -/
def basicURLParserFull (input : String)
    (base : Option URLRecord := none) (encoding : Encoding.Encoding := Encoding.utf8)
    (url : Option URLRecord := none) (stateOverride : Option URLParserState := none)
    (precondition1 : stateOverride = none ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true := by simp)
    (precondition2 : (stateOverride = none) → (url = none) := by simp)
    (baseValid : Option.elim base True URLRecord.Invariant := by trivial)
    (urlValid : Option.elim url True URLRecord.Invariant := by trivial)
    (entryStateValid : Option.elim stateOverride True (fun overrideState =>
      basicURLParserFullWith_stateAssert base overrideState
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) :
    URLStepResult :=
  URL.Proofs.basicURLParserFull input base encoding url stateOverride
    precondition1 precondition2 baseValid urlValid entryStateValid

def setHref (targetURL : URLRecord) (newValue : String) :
    Except (List ValidationError) (URLRecord × List ValidationError) :=
  URL.Proofs.setHref targetURL newValue

def setProtocol (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  URL.Proofs.setProtocol targetURL newValue targetURLValid

def setHost (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  URL.Proofs.setHost targetURL newValue targetURLValid

def setHostname (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  URL.Proofs.setHostname targetURL newValue targetURLValid

def setPort (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  URL.Proofs.setPort targetURL newValue targetURLValid

def setPathname (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  URL.Proofs.setPathname targetURL newValue targetURLValid

def setSearch (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  URL.Proofs.setSearch targetURL newValue targetURLValid

def setHash (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  URL.Proofs.setHash targetURL newValue targetURLValid

/-- Dispatch a WPT/WebIDL URL attribute setter to the compiled `url.bs` setter definitions. -/
def applyURLSetter (setter newValue : String) (targetURL : URLRecord)
    (targetURLValid : URLRecord.Invariant targetURL) :
    Except (List ValidationError) (URLRecord × List ValidationError) :=
  match setter with
  | "href" => setHref targetURL newValue
  | "protocol" => .ok (setProtocol targetURL newValue targetURLValid)
  | "username" => .ok (setUsernameAttr targetURL newValue, [])
  | "password" => .ok (setPasswordAttr targetURL newValue, [])
  | "host" => .ok (setHost targetURL newValue targetURLValid)
  | "hostname" => .ok (setHostname targetURL newValue targetURLValid)
  | "port" => .ok (setPort targetURL newValue targetURLValid)
  | "pathname" => .ok (setPathname targetURL newValue targetURLValid)
  | "search" => .ok (setSearch targetURL newValue targetURLValid)
  | "hash" => .ok (setHash targetURL newValue targetURLValid)
  | _ => .error []

/-! ## Utility, Percent-Encoding & State-Machine Postcondition Theorems -/

theorem splitOnChar_intercalate (separator : Char) (chars : List Char) :
    List.intercalate [separator] (splitOnChar separator chars) = chars :=
  URL.Proofs.splitOnChar_intercalate separator chars

theorem strictlySplit_eq_splitOnChar (input : String) (separator : Char) :
    Infra.strictlySplit input separator = (splitOnChar separator input.toList).map String.ofList :=
  URL.Proofs.strictlySplit_eq_splitOnChar input separator

theorem percentEncodeAfterEncoding_isASCII (encoding : Encoding.Encoding) (input : String)
    (percentEncodeSet : PercentEncodeSet)
    (precondition : Bikeshed2Lean.isIdentical (encoding) (Encoding.utf8) = true ∨
      Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.specialQuery) = true ∨
      Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.formUrlencoded) = true) :
    Infra.isASCIIString (percentEncodeAfterEncoding encoding input percentEncodeSet precondition).val = true :=
  URL.Proofs.percentEncodeAfterEncoding_isASCII encoding input percentEncodeSet precondition

theorem urlInvariant_non_opaque_of_special {url : URLRecord} (urlValid : URLRecord.Invariant url)
    (isSpecial : url.isSpecial = true) : url.opaquePath = false :=
  URL.Proofs.urlInvariant_non_opaque_of_special urlValid isSpecial

theorem base_invariant_of_all {base : Option URLRecord}
    (baseValidAll : ∀ baseURL, base = some baseURL → URLRecord.Invariant baseURL) :
    Option.elim base True URLRecord.Invariant :=
  URL.Proofs.base_invariant_of_all baseValidAll

/-- Witness existence: `basicURLParserFullWith_Invariants` for `hostParser` is inhabited. -/
theorem urlMachineInvWitness_exists :
    Nonempty (basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) :=
  ⟨URL.Proofs.urlMachineInvWitness (fun input isOpaque => hostParser input isOpaque)⟩

/-- Every execution of `basicURLParserFullWith` preserves that a special URL's path is a list. -/
theorem basicURLParserFullWith_post_invariant
    (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host)
    (invariants : basicURLParserFullWith_Invariants hostFn)
    (input : String) (base : Option URLRecord) (encoding : Encoding.Encoding)
    (url : Option URLRecord) (stateOverride : Option URLParserState)
    (precondition1 : stateOverride = none ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true)
    (precondition2 : (stateOverride = none) → (url = none))
    (baseValid : Option.elim base True URLRecord.Invariant)
    (urlValid : Option.elim url True URLRecord.Invariant)
    (entryStateValid : Option.elim stateOverride True (fun overrideState =>
      basicURLParserFullWith_stateAssert base overrideState
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv))) :
    URLRecord.isSpecial (basicURLParserFullWith hostFn invariants input base encoding url stateOverride
      precondition1 precondition2 baseValid urlValid entryStateValid).env.url = true →
      URLPath.isList (basicURLParserFullWith hostFn invariants input base encoding url stateOverride
        precondition1 precondition2 baseValid urlValid entryStateValid).env.url.path = true :=
  URL.Proofs.basicURLParserFullWith_post_invariant hostFn invariants input base encoding url stateOverride
    precondition1 precondition2 baseValid urlValid entryStateValid

/-- Every execution of `basicURLParserFull` preserves that a special URL's path is a list. -/
theorem basicURLParserFull_post_invariant
    (input : String) (base : Option URLRecord := none)
    (encoding : Encoding.Encoding := Encoding.utf8) (url : Option URLRecord := none)
    (stateOverride : Option URLParserState := none)
    (precondition1 : stateOverride = none ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true := by simp)
    (precondition2 : (stateOverride = none) → (url = none) := by simp)
    (baseValid : Option.elim base True URLRecord.Invariant := by trivial)
    (urlValid : Option.elim url True URLRecord.Invariant := by trivial)
    (entryStateValid : Option.elim stateOverride True (fun overrideState =>
      basicURLParserFullWith_stateAssert base overrideState
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) :
    URLRecord.isSpecial (basicURLParserFull input base encoding url stateOverride
      precondition1 precondition2 baseValid urlValid entryStateValid).env.url = true →
      URLPath.isList (basicURLParserFull input base encoding url stateOverride
        precondition1 precondition2 baseValid urlValid entryStateValid).env.url.path = true :=
  URL.Proofs.basicURLParserFull_post_invariant input base encoding url stateOverride
    precondition1 precondition2 baseValid urlValid entryStateValid

/-! ## Host Grammar ↔ Host Parser Equivalence & Invariants (`#host-writing`, `#host-parsing`) -/

/-- Exact zero-error acceptance for `ipv4Parser` against Bikeshed-compiled `ValidIPv4AddressString`. -/
theorem ipv4Parser_zero_errors_iff_validIPv4AddressString (input : Infra.ASCIIString) :
    (∃ parsed, ipv4Parser input = ⟨some parsed, []⟩) ↔ ValidIPv4AddressString input.val := by
  rw [URL.Proofs.validIPv4AddressString_iff]
  constructor
  · rintro ⟨parsed, hp⟩
    rcases URL.Proofs.ipv4Grammar_complete hp with ⟨derivation, hd, _⟩
    exact ⟨derivation, hd⟩
  · rintro ⟨derivation, hd⟩
    refine ⟨derivation.eval, ?_⟩
    have hs : input = ⟨derivation.render, derivation.isASCIIString⟩ := Infra.ASCIIString.ext hd.symm
    rw [hs]
    exact URL.Proofs.ipv4Grammar_sound derivation

/-- Every valid IPv4-address string has a unique grammar derivation. -/
theorem validIPv4AddressString_unique_derivation (input : String) (isValid : ValidIPv4AddressString input) :
    ∃ derivation : ValidIPv4Derivation,
      derivation.render = input ∧
      ∀ otherDerivation : ValidIPv4Derivation, otherDerivation.render = input → otherDerivation = derivation := by
  rcases (URL.Proofs.validIPv4AddressString_iff input).mp isValid with ⟨derivation, hd⟩
  exact ⟨derivation, hd, fun otherDerivation hd' => ValidIPv4Derivation.render_injective (hd'.trans hd.symm)⟩

/-- Exact zero-error acceptance for `ipv6Parser` against Bikeshed-compiled `ValidIPv6AddressString`. -/
theorem ipv6Parser_zero_errors_iff_validIPv6AddressString (input : String) :
    (∃ parsed, ipv6Parser input = ⟨some parsed, []⟩) ↔ ValidIPv6AddressString input := by
  rw [URL.Proofs.validIPv6AddressString_iff]
  constructor
  · rintro ⟨parsed, hp⟩
    rcases URL.Proofs.ipv6Grammar_complete hp with ⟨derivation, hd, _⟩
    exact ⟨derivation, hd⟩
  · rintro ⟨derivation, rfl⟩
    exact ⟨derivation.eval, URL.Proofs.ipv6Grammar_sound derivation⟩

/-- Every valid IPv6-address string has a unique grammar derivation. -/
theorem validIPv6AddressString_unique_derivation (input : String) (isValid : ValidIPv6AddressString input) :
    ∃ derivation : ValidIPv6Derivation,
      derivation.render = input ∧
      ∀ otherDerivation : ValidIPv6Derivation, otherDerivation.render = input → otherDerivation = derivation := by
  rcases (URL.Proofs.validIPv6AddressString_iff input).mp isValid with ⟨derivation, hd⟩
  exact ⟨derivation, hd, fun otherDerivation hd' => ValidIPv6Derivation.render_injective (hd'.trans hd.symm)⟩

/-- Exact zero-error acceptance for `hostParser` (non-opaque) against Bikeshed-compiled `ValidHostString`. -/
theorem hostParser_zero_errors_iff_validHostString (input : String) :
    (∃ parsed, hostParser input false = ⟨some parsed, []⟩) ↔
      ValidHostString input :=
  URL.Proofs.hostParser_patched_zero_errors_iff_validHostString input

/-- Every valid host string has a unique grammar derivation. -/
theorem validHostString_unique_derivation (input : String) (isValid : ValidHostString input) :
    ∃ derivation : ValidHostDerivation,
      renderHost derivation = input ∧
      ∀ otherDerivation : ValidHostDerivation, renderHost otherDerivation = input → otherDerivation = derivation := by
  rcases (URL.Proofs.validHostString_iff input).mp isValid with ⟨derivation, hd⟩
  exact ⟨derivation, hd, fun otherDerivation hd' => URL.Proofs.hostGrammar_unique (hd'.trans hd.symm)⟩

/-- Exact zero-error acceptance for `hostParser` (opaque) against Bikeshed-compiled `ValidOpaqueHostString`. -/
theorem opaqueHostParser_zero_errors_iff_validOpaqueHostString (input : String) :
    (∃ parsed, hostParser input true = ⟨some parsed, []⟩) ↔
      input = "" ∨ ValidOpaqueHostString input :=
  URL.Proofs.opaqueHostParser_zero_errors_iff_validOpaqueHostString input

/-- Every valid opaque-host string has a unique grammar derivation. -/
theorem validOpaqueHostString_unique_derivation (input : String) (isValid : ValidOpaqueHostString input) :
    ∃ derivation : ValidOpaqueHostDerivation,
      renderOpaqueHost derivation = input ∧
      ∀ otherDerivation : ValidOpaqueHostDerivation,
        renderOpaqueHost otherDerivation = input → otherDerivation = derivation := by
  rcases (URL.Proofs.validOpaqueHostString_iff input).mp isValid with ⟨derivation, hd⟩
  exact ⟨derivation, hd, fun otherDerivation hd' => URL.Proofs.opaqueHostGrammar_unique (hd'.trans hd.symm)⟩

/-- `hostParser` satisfies the `#host-representation` invariant contract `HostFnValid`. -/
theorem hostParser_valid : HostFnValid (fun input isOpaque => hostParser input isOpaque) :=
  URL.Proofs.hostParser_patched_valid

/-! ## URL Parser Invariant Preservation & Grammar Equivalence (`#url-writing`, `#url-parsing`) -/

/-- Every non-failure execution of `basicURLParserFullWith` with `hostParser` (with or without
    validation errors) preserves `BaseURLInvariant` (and hence `URLRecord.Invariant`). -/
theorem basicURLParserFullWith_preserves_invariants
    (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque))
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (baseIsValid : ∀ baseURL, base = some baseURL → BaseURLInvariant baseURL)
    {url : URLRecord} {errors : List ValidationError}
    (baseValid : Option.elim base True URLRecord.Invariant)
    (parseSucceeds : URLStepResult.toParseOutcome (basicURLParserFullWith
        (fun input isOpaque => hostParser input isOpaque)
        invariants input base encoding none none
        (Or.inl rfl) (fun _ => rfl) baseValid trivial trivial) = ⟨some url, errors⟩) :
    BaseURLInvariant url := by
  have hp := URL.Proofs.basicURLParserFull_no_override (fun input isOpaque => hostParser input isOpaque)
    invariants encoding input base baseValid
  rw [parseSucceeds] at hp
  exact URL.Proofs.basicURLParser_patched_preserves_invariants
    (Encoding.getOutputEncoding encoding).toCheckedQueryEncoder input base baseIsValid hp.symm

/-- Every non-failure execution of `basicURLParserFull` (with or without validation errors)
    preserves `BaseURLInvariant` (and hence `URLRecord.Invariant`). -/
theorem basicURLParserFull_preserves_invariants
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (baseIsValid : ∀ baseURL, base = some baseURL → BaseURLInvariant baseURL)
    {url : URLRecord} {errors : List ValidationError}
    (baseValid : Option.elim base True URLRecord.Invariant :=
      base_invariant_of_all (fun baseURL hb => (baseIsValid baseURL hb).1))
    (parseSucceeds : URLStepResult.toParseOutcome (basicURLParserFull input base encoding none none
        (by simp) (by simp) baseValid (by trivial) (by trivial)) = ⟨some url, errors⟩) :
    BaseURLInvariant url :=
  URL.Proofs.basicURLParserFull_preserves_invariants encoding input base baseIsValid baseValid parseSucceeds

/-- **Main Equivalence Theorem (`basicURLParserFullWith`, `#url-writing` ↔ `#concept-basic-url-parser`)**:
    For any invariant witness bundle `invariants`, `basicURLParserFullWith` with `hostParser` accepts `input` with
    zero validation errors iff `input` satisfies the Bikeshed-compiled writing grammar `ValidURLString base input`. -/
theorem basicURLParserFullWith_zero_errors_iff_validURLString
    (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque))
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (baseValid : Option.elim base True URLRecord.Invariant) :
    (∃ url, URLStepResult.toParseOutcome (basicURLParserFullWith
        (fun input isOpaque => hostParser input isOpaque)
        invariants input base encoding none none
        (Or.inl rfl) (fun _ => rfl) baseValid trivial trivial) = ⟨some url, []⟩) ↔
      ValidURLString base input := by
  have hbase : ∀ baseURL, base = some baseURL → URLRecord.Invariant baseURL := by
    intro baseURL hb; subst hb; exact baseValid
  have hp := URL.Proofs.basicURLParserFull_no_override (fun input isOpaque => hostParser input isOpaque)
    invariants encoding input base baseValid
  rw [hp]
  exact URL.Proofs.basicURLParser_patched_zero_errors_iff_validURLString
    (Encoding.getOutputEncoding encoding).toQueryEncoder input base hbase

/-- **Unique Derivation (`basicURLParserFullWith`)**:
    Every zero-error parse of `basicURLParserFullWith` with `hostParser` determines a unique
    `ValidURLDerivation base` rendering to `input`. -/
theorem basicURLParserFullWith_unique_derivation
    (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque))
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    {url : URLRecord}
    (baseValid : Option.elim base True URLRecord.Invariant)
    (parseSucceeds : URLStepResult.toParseOutcome (basicURLParserFullWith
        (fun input isOpaque => hostParser input isOpaque)
        invariants input base encoding none none
        (Or.inl rfl) (fun _ => rfl) baseValid trivial trivial) = ⟨some url, []⟩) :
    ∃ derivation : ValidURLDerivation base,
      renderURLGrammar derivation = input ∧
      ∀ otherDerivation : ValidURLDerivation base,
        renderURLGrammar otherDerivation = input → otherDerivation = derivation := by
  have hbase : ∀ baseURL, base = some baseURL → URLRecord.Invariant baseURL := by
    intro baseURL hb; subst hb; exact baseValid
  have hno := URL.Proofs.basicURLParserFull_no_override (fun input isOpaque => hostParser input isOpaque)
    invariants encoding input base baseValid
  rw [parseSucceeds] at hno
  rcases URL.Proofs.basicURLParser_patched_unique_derivation
      (Encoding.getOutputEncoding encoding).toQueryEncoder input base hbase hno.symm with
    ⟨derivation, ⟨hrend, _⟩, huniq⟩
  exact ⟨derivation, hrend, huniq⟩

/-- **Main Equivalence Theorem (`#url-writing` ↔ `#concept-basic-url-parser`)**:
    `basicURLParserFull` accepts `input` with zero validation errors iff `input` satisfies
    the Bikeshed-compiled writing grammar `ValidURLString base input`. -/
theorem basicURLParserFull_zero_errors_iff_validURLString
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord := none)
    (baseValidAll : ∀ baseURL, base = some baseURL → URLRecord.Invariant baseURL)
    (baseValid : Option.elim base True URLRecord.Invariant := base_invariant_of_all baseValidAll) :
    (∃ url, URLStepResult.toParseOutcome (basicURLParserFull input base encoding none none
        (by simp) (by simp) baseValid (by trivial) (by trivial)) = ⟨some url, []⟩) ↔
      ValidURLString base input :=
  URL.Proofs.basicURLParserFull_zero_errors_iff_validURLString encoding input base baseValidAll baseValid

/-! ## Serializer ASCII Preservation Theorems (`#host-serializing`, `#url-serializing`) -/

theorem ipv4Serializer_isASCII (address : UInt32) :
    Infra.isASCIIString (ipv4Serializer address).val = true :=
  URL.Proofs.ipv4Serializer_isASCII address

theorem ipv6Serializer_isASCII (pieces : List UInt16) :
    Infra.isASCIIString (ipv6Serializer pieces).val = true :=
  URL.Proofs.ipv6Serializer_isASCII pieces

theorem hostSerializer_isASCII (host : Host) :
    Infra.isASCIIString (hostSerializer host).val = true :=
  URL.Proofs.hostSerializer_isASCII host

theorem urlPathSerializer_isASCII (url : URLRecord) :
    Infra.isASCIIString (urlPathSerializer url).val = true :=
  URL.Proofs.urlPathSerializer_isASCII url

theorem urlSerializer_isASCII (url : URLRecord) (excludeScheme excludeFragment : Bool) :
    Infra.isASCIIString (urlSerializer url excludeScheme excludeFragment).val = true :=
  URL.Proofs.urlSerializer_isASCII url excludeScheme excludeFragment

/-! ## Key Spec Counterexamples -/

theorem no_valid_host_bom_ipv4 :
    ¬ ValidHostString "\uFEFF1.2.3.4" := by
  rw [URL.Proofs.validHostString_iff]
  exact URL.Proofs.no_valid_host_bom_ipv4

theorem hostParser_bom_ipv4_records_error :
    hostParser "\uFEFF1.2.3.4" false = ⟨some (.ipv4 0x01020304), [.ipv4NonASCIIInput]⟩ ∧
    ¬ ValidHostString "\uFEFF1.2.3.4" :=
  ⟨URL.Proofs.hostParser_bom_ipv4_records_error.2.1, no_valid_host_bom_ipv4⟩

theorem opaque_empty_host_counterexample :
    hostParser "" true = ⟨some .empty, []⟩ ∧
    ¬ ValidOpaqueHostString "" := by
  rcases URL.Proofs.opaque_empty_host_counterexample with ⟨_, hpat, hno⟩
  refine ⟨hpat, ?_⟩
  rw [URL.Proofs.validOpaqueHostString_iff]
  exact hno

theorem urlInvariant_file_empty_path_counterexample (encoding : Encoding.Encoding) :
    let badFileBase : URLRecord := { scheme := ⟨"file", rfl⟩, host := some .empty, path := .list [] }
    URLRecord.Invariant badFileBase ∧
    ¬ BaseURLInvariant badFileBase ∧
    badFileBase.path = .list [] ∧
    (URLStepResult.toParseOutcome
      (basicURLParserFull "file:/a" none encoding)).value.map (·.path) =
      some (.list [⟨"a", rfl⟩]) := by
  rcases URL.Proofs.urlInvariant_file_empty_path_counterexample (Encoding.getOutputEncoding encoding).toQueryEncoder with
    ⟨h1, h2, h3, h4⟩
  have hno := URL.Proofs.basicURLParserFull_no_override URL.Proofs.hostParser_patched
    (URL.Proofs.urlMachineInvWitness URL.Proofs.hostParser_patched)
    encoding "file:/a" none trivial
  refine ⟨h1, h2, h3, ?_⟩
  simpa [basicURLParserFull, URL.Proofs.basicURLParserFull, URL.Proofs.basicURLParser_patched, hno] using h4

end

end URL
