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

Exposes the curated public theorem interface, unparameterized `basicURLParser` driver,
and URL attribute setters (`setHref`..`setHash`, `applyURLSetter`) of `URL` while keeping
internal proof helpers and algebraic models in `URL.Proofs.*` hidden behind private
`import`s (ADR 0010).
-/

namespace URL

public section

/-! ## Unparameterized Parser Driver & URL Attribute Setters -/

/-- Complete state-invariant witness bundle for `basicURLParserWith`. -/
def urlMachineInvWitness : basicURLParserWith_Invariants :=
  URL.Proofs.urlMachineInvWitness

/-- Unparameterized WHATWG `basic URL parser` backed by `basicURLParserWith` and `urlMachineInvWitness`. -/
def basicURLParser (input : String)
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
      basicURLParserWith_stateAssert base overrideState
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) :
    URLStepResult :=
  URL.Proofs.basicURLParser input base encoding url stateOverride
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
  | "username" => .ok (setUsername targetURL newValue, [])
  | "password" => .ok (setPassword targetURL newValue, [])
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

theorem stringPercentEncodeAfterEncoding_returns_ascii (encoding : Encoding.Encoding) (input : String)
    (percentEncodeSet : PercentEncodeSet)
    (precondition : Bikeshed2Lean.isIdentical (encoding) (Encoding.utf8) = true ∨
      Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.specialQuery) = true ∨
      Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.formUrlencoded) = true) :
    let result := (stringPercentEncodeAfterEncoding encoding input percentEncodeSet precondition)
    Infra.isASCIIString result.val = true :=
  URL.Proofs.stringPercentEncodeAfterEncoding_returns_ascii encoding input percentEncodeSet precondition

theorem urlInvariant_non_opaque_of_special {url : URLRecord} (urlValid : URLRecord.Invariant url)
    (isSpecial : url.isSpecial = true) : url.opaquePath = false :=
  URL.Proofs.urlInvariant_non_opaque_of_special urlValid isSpecial

theorem base_invariant_of_all {base : Option URLRecord}
    (baseValidAll : ∀ baseURL, base = some baseURL → URLRecord.Invariant baseURL) :
    Option.elim base True URLRecord.Invariant :=
  URL.Proofs.base_invariant_of_all baseValidAll

/-- Witness existence: `basicURLParserWith_Invariants` is inhabited. -/
theorem basicURLParserWith_state_assertions_hold :
    Nonempty basicURLParserWith_Invariants :=
  ⟨URL.Proofs.urlMachineInvWitness⟩

/-- Every execution of `basicURLParserWith` preserves that a special URL's path is not opaque. -/
theorem basicURLParserWith_special_url_never_opaque
    (invariants : basicURLParserWith_Invariants)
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
      basicURLParserWith_stateAssert base overrideState
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv))) :
    let result := basicURLParserWith invariants input base encoding url stateOverride
      precondition1 precondition2 baseValid urlValid entryStateValid
    URLRecord.isSpecial result.env.url = true → URLRecord.opaquePath result.env.url = false := by
  intro result hsp
  have hlist := URL.Proofs.basicURLParserWith_special_url_never_opaque invariants input base encoding url stateOverride
    precondition1 precondition2 baseValid urlValid entryStateValid hsp
  unfold URLRecord.opaquePath
  cases h : result.env.url.path with
  | list _ => rfl
  | «opaque» _ => simp [result, h, URLPath.isList] at hlist

/-- Every execution of `basicURLParser` preserves that a special URL's path is a list. -/
theorem basicURLParser_special_url_never_opaque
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
      basicURLParserWith_stateAssert base overrideState
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) :
    URLRecord.isSpecial (basicURLParser input base encoding url stateOverride
      precondition1 precondition2 baseValid urlValid entryStateValid).env.url = true →
      URLPath.isList (basicURLParser input base encoding url stateOverride
        precondition1 precondition2 baseValid urlValid entryStateValid).env.url.path = true :=
  URL.Proofs.basicURLParser_special_url_never_opaque input base encoding url stateOverride
    precondition1 precondition2 baseValid urlValid entryStateValid

/-! ## Host Grammar ↔ Host Parser Equivalence & Invariants (`#host-writing`, `#host-parsing`) -/

/-- Exact zero-error acceptance for `ipv4Parser` against Bikeshed-compiled `ValidIPv4AddressString`. -/
theorem ipv4Parser_zero_errors_iff_validIPv4AddressString (input : Infra.ASCIIString) :
    (∃ parsed, ipv4Parser input = ⟨some parsed, []⟩) ↔ ValidIPv4AddressString input.val := by
  rw [URL.Proofs.validIPv4AddressString_iff]
  constructor
  · rintro ⟨parsed, hp⟩
    rcases URL.Proofs.ipv4Grammar_complete hp with ⟨tree, hd, _⟩
    exact ⟨tree, hd⟩
  · rintro ⟨tree, hd⟩
    refine ⟨tree.eval, ?_⟩
    have hs : input = ⟨tree.render, tree.isASCIIString⟩ := Infra.ASCIIString.ext hd.symm
    rw [hs]
    exact URL.Proofs.ipv4Grammar_sound tree

/-- Every valid IPv4-address string has a unique grammar parse tree. -/
theorem validIPv4AddressString_has_unique_parse_tree (input : String) (inputValid : ValidIPv4AddressString input) :
    ∃! tree : ValidIPv4AddressParseTree, tree.render = input := by
  rcases (URL.Proofs.validIPv4AddressString_iff input).mp inputValid with ⟨tree, hd⟩
  exact ⟨tree, hd, fun otherTree hd' => ValidIPv4AddressParseTree.render_injective (hd'.trans hd.symm)⟩

/-- Exact zero-error acceptance for `ipv6Parser` against Bikeshed-compiled `ValidIPv6AddressString`. -/
theorem ipv6Parser_zero_errors_iff_validIPv6AddressString (input : String) :
    (∃ parsed, ipv6Parser input = ⟨some parsed, []⟩) ↔ ValidIPv6AddressString input := by
  rw [URL.Proofs.validIPv6AddressString_iff]
  constructor
  · rintro ⟨parsed, hp⟩
    rcases URL.Proofs.ipv6Grammar_complete hp with ⟨tree, hd, _⟩
    exact ⟨tree, hd⟩
  · rintro ⟨tree, rfl⟩
    exact ⟨tree.eval, URL.Proofs.ipv6Grammar_sound tree⟩

/-- Every valid IPv6-address string has a unique grammar parse tree. -/
theorem validIPv6AddressString_has_unique_parse_tree (input : String) (inputValid : ValidIPv6AddressString input) :
    ∃! tree : ValidIPv6AddressParseTree, tree.render = input := by
  rcases (URL.Proofs.validIPv6AddressString_iff input).mp inputValid with ⟨tree, hd⟩
  exact ⟨tree, hd, fun otherTree hd' => ValidIPv6AddressParseTree.render_injective (hd'.trans hd.symm)⟩

/-- Exact zero-error acceptance for `hostParser` (non-opaque) against Bikeshed-compiled `ValidHostString`. -/
theorem hostParser_zero_errors_iff_validHostString (input : String) :
    (∃ parsed, hostParser input false = ⟨some parsed, []⟩) ↔
      ValidHostString input :=
  URL.Proofs.hostParser_patched_zero_errors_iff_validHostString input

/-- Every valid host string has a unique grammar parse tree. -/
theorem validHostString_has_unique_parse_tree (input : String) (inputValid : ValidHostString input) :
    ∃! tree : ValidHostParseTree, tree.render = input := by
  rcases (URL.Proofs.validHostString_iff input).mp inputValid with ⟨tree, hd⟩
  exact ⟨tree, hd, fun otherTree hd' => URL.Proofs.hostGrammar_unique (hd'.trans hd.symm)⟩

/-- Exact zero-error acceptance for `hostParser` (opaque) against Bikeshed-compiled `ValidOpaqueHostString`. -/
theorem opaqueHostParser_zero_errors_iff_validOpaqueHostString (input : String) :
    (∃ parsed, hostParser input true = ⟨some parsed, []⟩) ↔
      input = "" ∨ ValidOpaqueHostString input :=
  URL.Proofs.opaqueHostParser_zero_errors_iff_validOpaqueHostString input

/-- Every valid opaque-host string has a unique grammar parse tree. -/
theorem validOpaqueHostString_has_unique_parse_tree (input : String) (inputValid : ValidOpaqueHostString input) :
    ∃! tree : ValidOpaqueHostParseTree, tree.render = input := by
  rcases (URL.Proofs.validOpaqueHostString_iff input).mp inputValid with ⟨tree, hd⟩
  exact ⟨tree, hd, fun otherTree hd' => URL.Proofs.opaqueHostGrammar_unique (hd'.trans hd.symm)⟩

/-- `hostParser` satisfies the `#host-representation` invariant contract. -/
theorem hostParser_produces_valid_hosts (input : String) (isOpaque : Bool) (host : Host) :
    (∃ errors, hostParser input isOpaque = ⟨some host, errors⟩) →
      (Host.Invariant host) ∧
      (isOpaque = false → (Host.isOpaque host = false) ∧ (Host.isEmpty host = false)) ∧
      (isOpaque = true → (Host.isDomain host = false) ∧ (Host.isIpv4Address host = false)) ∧
      (input ≠ "" → Host.isEmpty host = false) := by
  rintro ⟨errors, hp⟩
  have ⟨hinv, hno, hop, hne⟩ := URL.Proofs.hostParser_patched_valid input isOpaque host errors hp
  refine ⟨hinv, ?_, ?_, ?_⟩
  · intro hf
    have ⟨h1, h2⟩ := hno hf
    cases host <;> simp_all [Host.isOpaque, Host.isEmpty]
  · intro ht
    have ⟨h1, h2⟩ := hop ht
    cases host <;> simp_all [Host.isDomain, Host.isIpv4Address]
  · intro hni
    have h2 := hne hni
    cases host <;> simp_all [Host.isEmpty]

/-! ## URL Parser Invariant Preservation & Grammar Equivalence (`#url-writing`, `#url-parsing`) -/

/-- Every non-failure execution of `basicURLParserWith` (with or without
    validation errors) preserves `BaseURLInvariant` (and hence `URLRecord.Invariant`). -/
theorem basicURLParserWith_preserves_base_url_invariant
    (invariants : basicURLParserWith_Invariants)
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (result : URLRecord) (precondition : Option.elim base True BaseURLInvariant) :
    (∃ errors, Bikeshed2Lean.StateMachineResult.toParseOutcome (·.url) (basicURLParserWith
        invariants input base encoding none none
        (Or.inl rfl)
        (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done))
        (match base, precondition with | none, _ => trivial | some _, hv => hv.1)
        trivial trivial) = ⟨some result, errors⟩) →
    BaseURLInvariant result := by
  rintro ⟨errors, parseSucceeds⟩
  have baseIsValid : ∀ baseURL, base = some baseURL → BaseURLInvariant baseURL := by
    intro baseURL hb; subst hb; exact precondition
  have baseValid : Option.elim base True URLRecord.Invariant :=
    match base, precondition with | none, _ => trivial | some _, hv => hv.1
  have hp := URL.Proofs.basicURLParser_no_override invariants encoding input base baseValid
  change URLStepResult.toParseOutcome _ = _ at parseSucceeds
  rw [parseSucceeds] at hp
  exact URL.Proofs.basicURLParser_patched_preserves_invariants
    (Encoding.getOutputEncoding encoding).toCheckedQueryEncoder input base baseIsValid hp.symm

/-- Every non-failure execution of `basicURLParser` (with or without validation errors)
    preserves `BaseURLInvariant` (and hence `URLRecord.Invariant`). -/
theorem basicURLParser_preserves_base_url_invariant
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (baseIsValid : ∀ baseURL, base = some baseURL → BaseURLInvariant baseURL)
    {url : URLRecord} {errors : List ValidationError}
    (baseValid : Option.elim base True URLRecord.Invariant :=
      base_invariant_of_all (fun baseURL hb => (baseIsValid baseURL hb).1))
    (parseSucceeds : URLStepResult.toParseOutcome (basicURLParser input base encoding none none
        (by simp) (by simp) baseValid (by trivial) (by trivial)) = ⟨some url, errors⟩) :
    BaseURLInvariant url :=
  URL.Proofs.basicURLParser_preserves_base_url_invariant encoding input base baseIsValid baseValid parseSucceeds

/-- **Main Equivalence Theorem (`basicURLParserWith`, `#url-writing` ↔ `#concept-basic-url-parser`)**:
    For any invariant witness bundle `invariants`, `basicURLParserWith` accepts `input` with
    zero validation errors iff `input` satisfies the Bikeshed-compiled writing grammar `ValidURLString base input`. -/
theorem basicURLParserWith_zero_errors_iff_validURLString
    (invariants : basicURLParserWith_Invariants)
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (precondition : Option.elim base True URLRecord.Invariant) :
    (∃ parsed, Bikeshed2Lean.StateMachineResult.toParseOutcome (·.url) (basicURLParserWith
        invariants input base encoding none none
        (Or.inl rfl)
        (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done))
        precondition trivial trivial) = ⟨some parsed, []⟩) ↔
      ValidURLString base input := by
  have hbase : ∀ baseURL, base = some baseURL → URLRecord.Invariant baseURL := by
    intro baseURL hb; subst hb; exact precondition
  have hp := URL.Proofs.basicURLParser_no_override invariants encoding input base precondition
  change (∃ parsed, URLStepResult.toParseOutcome _ = _) ↔ _
  rw [hp]
  exact URL.Proofs.basicURLParser_patched_zero_errors_iff_validURLString
    (Encoding.getOutputEncoding encoding).toQueryEncoder input base hbase

/-- **Unique Parse Tree (`#url-writing`)**:
    Every valid URL string relative to `base` has a unique `ValidURLParseTree base` rendering to `input`. -/
theorem validURLString_has_unique_parse_tree
    (base : Option URLRecord) (input : String) (inputValid : ValidURLString base input) :
    ∃! tree : ValidURLParseTree base, tree.render = input := by
  rcases (URL.Proofs.validURLString_iff base input).mp inputValid with ⟨tree, hrend⟩
  exact ⟨tree, hrend, fun otherTree hrend' => ValidURLParseTree.unambiguous (hrend'.trans hrend.symm)⟩

/-- **Main Equivalence Theorem (`#url-writing` ↔ `#concept-basic-url-parser`)**:
    `basicURLParser` accepts `input` with zero validation errors iff `input` satisfies
    the Bikeshed-compiled writing grammar `ValidURLString base input`. -/
theorem basicURLParser_zero_errors_iff_validURLString
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord := none)
    (baseValidAll : ∀ baseURL, base = some baseURL → URLRecord.Invariant baseURL)
    (baseValid : Option.elim base True URLRecord.Invariant := base_invariant_of_all baseValidAll) :
    (∃ url, URLStepResult.toParseOutcome (basicURLParser input base encoding none none
        (by simp) (by simp) baseValid (by trivial) (by trivial)) = ⟨some url, []⟩) ↔
      ValidURLString base input :=
  URL.Proofs.basicURLParser_zero_errors_iff_validURLString encoding input base baseValidAll baseValid

/-! ## Serializer ASCII Preservation Theorems (`#host-serializing`, `#url-serializing`) -/

theorem ipv4Serializer_returns_ascii (address : UInt32) :
    Infra.isASCIIString (ipv4Serializer address).val = true :=
  URL.Proofs.ipv4Serializer_returns_ascii address

theorem ipv6Serializer_returns_ascii (pieces : List UInt16) :
    Infra.isASCIIString (ipv6Serializer pieces).val = true :=
  URL.Proofs.ipv6Serializer_returns_ascii pieces

theorem hostSerializer_returns_ascii (host : Host) :
    Infra.isASCIIString (hostSerializer host).val = true :=
  URL.Proofs.hostSerializer_returns_ascii host

theorem urlPathSerializer_returns_ascii (urlOrPath : Sum URLRecord URLPath) :
    Infra.isASCIIString (urlPathSerializer urlOrPath).val = true :=
  URL.Proofs.urlPathSerializer_returns_ascii urlOrPath

theorem urlSerializer_returns_ascii (url : URLRecord) (excludeScheme excludeFragment : Bool) :
    Infra.isASCIIString (urlSerializer url excludeScheme excludeFragment).val = true :=
  URL.Proofs.urlSerializer_returns_ascii url excludeScheme excludeFragment

/-! ## Key Spec Counterexamples -/

theorem no_valid_host_bom_ipv4 :
    ¬ ValidHostString "\uFEFF1.2.3.4" := by
  rw [URL.Proofs.validHostString_iff]
  exact URL.Proofs.no_valid_host_bom_ipv4

theorem hostParser_bom_ipv4_records_error :
    hostParser "\uFEFF1.2.3.4" false = ⟨some (.ipv4Address 0x01020304), [.ipv4NonASCIIInput]⟩ ∧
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
      (basicURLParser "file:/a" none encoding)).value.map (·.path) =
      some (.list [⟨"a", rfl⟩]) := by
  rcases URL.Proofs.urlInvariant_file_empty_path_counterexample (Encoding.getOutputEncoding encoding).toQueryEncoder with
    ⟨h1, h2, h3, h4⟩
  have hno := URL.Proofs.basicURLParser_no_override
    URL.Proofs.urlMachineInvWitness
    encoding "file:/a" none trivial
  refine ⟨h1, h2, h3, ?_⟩
  simpa [basicURLParser, URL.Proofs.basicURLParser, URL.Proofs.basicURLParser_patched, hno] using h4

end

end URL
