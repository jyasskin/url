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
    basicURLParserFullWith_InvBundle hostFn :=
  URL.Proofs.urlMachineInvWitness hostFn

/-- Unparameterized WHATWG `basic URL parser` backed by `basicURLParserFullWith` and `urlMachineInvWitness`. -/
def basicURLParserFull (input : String)
    (base : Option URLRecord := none) (encoding : Encoding.Encoding := Encoding.utf8)
    (url : Option URLRecord := none) (stateOverride : Option URLParserState := none)
    (h_assert_1 : stateOverride = none ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true := by simp)
    (h_assert_2 : (stateOverride = none) → (url = none) := by simp)
    (h_base_inv : Option.elim base True URLRecord.Invariant := by trivial)
    (h_url_inv : Option.elim url True URLRecord.Invariant := by trivial)
    (h_entry : Option.elim stateOverride True (fun _st =>
      basicURLParserFullWith_stateAssert base _st
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) :
    URLStepResult :=
  URL.Proofs.basicURLParserFull input base encoding url stateOverride
    h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry

def setHref (u0 : URLRecord) (newValue : String) :
    Except (List ValidationError) (URLRecord × List ValidationError) :=
  URL.Proofs.setHref u0 newValue

def setProtocol (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setProtocol u0 newValue hinv

def setHost (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setHost u0 newValue hinv

def setHostname (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setHostname u0 newValue hinv

def setPort (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setPort u0 newValue hinv

def setPathname (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setPathname u0 newValue hinv

def setSearch (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setSearch u0 newValue hinv

def setHash (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setHash u0 newValue hinv

/-- Dispatch a WPT/WebIDL URL attribute setter to the compiled `url.bs` setter definitions. -/
def applyURLSetter (setter newValue : String) (u0 : URLRecord)
    (hinv : URLRecord.Invariant u0) :
    Except (List ValidationError) (URLRecord × List ValidationError) :=
  match setter with
  | "href" => setHref u0 newValue
  | "protocol" => .ok (setProtocol u0 newValue hinv)
  | "username" => .ok (setUsernameAttr u0 newValue, [])
  | "password" => .ok (setPasswordAttr u0 newValue, [])
  | "host" => .ok (setHost u0 newValue hinv)
  | "hostname" => .ok (setHostname u0 newValue hinv)
  | "port" => .ok (setPort u0 newValue hinv)
  | "pathname" => .ok (setPathname u0 newValue hinv)
  | "search" => .ok (setSearch u0 newValue hinv)
  | "hash" => .ok (setHash u0 newValue hinv)
  | _ => .error []

/-! ## Utility, Percent-Encoding & State-Machine Postcondition Theorems -/

theorem splitOnChar_intercalate (sep : Char) (cs : List Char) :
    List.intercalate [sep] (splitOnChar sep cs) = cs :=
  URL.Proofs.splitOnChar_intercalate sep cs

theorem strictlySplit_eq_splitOnChar (input : String) (sep : Char) :
    Infra.strictlySplit input sep = (splitOnChar sep input.toList).map String.ofList :=
  URL.Proofs.strictlySplit_eq_splitOnChar input sep

theorem percentEncodeAfterEncoding_isASCII (encoding : Encoding.Encoding) (input : String)
    (set : PercentEncodeSet)
    (h_assert : Bikeshed2Lean.isIdentical (encoding) (Encoding.utf8) = true ∨
      Bikeshed2Lean.isIdentical (set) (PercentEncodeSet.specialQuery) = true ∨
      Bikeshed2Lean.isIdentical (set) (PercentEncodeSet.formUrlencoded) = true) :
    Infra.isASCIIString (percentEncodeAfterEncoding encoding input set h_assert).val = true :=
  URL.Proofs.percentEncodeAfterEncoding_isASCII encoding input set h_assert

theorem urlInvariant_non_opaque_of_special {b : URLRecord} (hb : URLRecord.Invariant b)
    (hsp : b.isSpecial = true) : b.opaquePath = false :=
  URL.Proofs.urlInvariant_non_opaque_of_special hb hsp

theorem base_invariant_of_all {base : Option URLRecord}
    (hbase : ∀ b, base = some b → URLRecord.Invariant b) :
    Option.elim base True URLRecord.Invariant :=
  URL.Proofs.base_invariant_of_all hbase

/-- Witness existence: `basicURLParserFullWith_InvBundle` for `hostParser` is inhabited. -/
theorem urlMachineInvWitness_exists :
    Nonempty (basicURLParserFullWith_InvBundle (fun inp isOpaque => hostParser inp isOpaque)) :=
  ⟨URL.Proofs.urlMachineInvWitness (fun inp isOpaque => hostParser inp isOpaque)⟩

/-- Every execution of `basicURLParserFullWith` preserves that a special URL's path is a list. -/
theorem basicURLParserFullWith_post_invariant
    (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host)
    (w : basicURLParserFullWith_InvBundle hostFn)
    (input : String) (base : Option URLRecord) (encoding : Encoding.Encoding)
    (url : Option URLRecord) (stateOverride : Option URLParserState)
    (h_assert_1 : stateOverride = none ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true)
    (h_assert_2 : (stateOverride = none) → (url = none))
    (h_base_inv : Option.elim base True URLRecord.Invariant)
    (h_url_inv : Option.elim url True URLRecord.Invariant)
    (h_entry : Option.elim stateOverride True (fun _st =>
      basicURLParserFullWith_stateAssert base _st
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv))) :
    URLRecord.isSpecial (basicURLParserFullWith hostFn w input base encoding url stateOverride
      h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url = true →
      URLPath.isList (basicURLParserFullWith hostFn w input base encoding url stateOverride
        h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url.path = true :=
  URL.Proofs.basicURLParserFullWith_post_invariant hostFn w input base encoding url stateOverride
    h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry

/-- Every execution of `basicURLParserFull` preserves that a special URL's path is a list. -/
theorem basicURLParserFull_post_invariant
    (input : String) (base : Option URLRecord := none)
    (encoding : Encoding.Encoding := Encoding.utf8) (url : Option URLRecord := none)
    (stateOverride : Option URLParserState := none)
    (h_assert_1 : stateOverride = none ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true := by simp)
    (h_assert_2 : (stateOverride = none) → (url = none) := by simp)
    (h_base_inv : Option.elim base True URLRecord.Invariant := by trivial)
    (h_url_inv : Option.elim url True URLRecord.Invariant := by trivial)
    (h_entry : Option.elim stateOverride True (fun _st =>
      basicURLParserFullWith_stateAssert base _st
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) :
    URLRecord.isSpecial (basicURLParserFull input base encoding url stateOverride
      h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url = true →
      URLPath.isList (basicURLParserFull input base encoding url stateOverride
        h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url.path = true :=
  URL.Proofs.basicURLParserFull_post_invariant input base encoding url stateOverride
    h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry

/-! ## Host Grammar ↔ Host Parser Equivalence & Invariants (`#host-writing`, `#host-parsing`) -/

/-- Exact zero-error acceptance for `ipv4Parser` against Bikeshed-compiled `ValidIPv4AddressString`. -/
theorem ipv4Parser_zero_errors_iff_validIPv4AddressString (s : Infra.ASCIIString) :
    (∃ a, ipv4Parser s = ⟨some a, []⟩) ↔ ValidIPv4AddressString s.val := by
  rw [URL.Proofs.validIPv4AddressString_iff]
  constructor
  · rintro ⟨a, hp⟩
    rcases URL.Proofs.ipv4Grammar_complete hp with ⟨d, hd, _⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    refine ⟨d.eval, ?_⟩
    have hs : s = ⟨d.render, d.isASCIIString⟩ := Infra.ASCIIString.ext hd.symm
    rw [hs]
    exact URL.Proofs.ipv4Grammar_sound d

/-- Every valid IPv4-address string has a unique grammar derivation. -/
theorem validIPv4AddressString_unique_derivation (s : String) (h : ValidIPv4AddressString s) :
    ∃ d : ValidIPv4Derivation,
      d.render = s ∧ ∀ d' : ValidIPv4Derivation, d'.render = s → d' = d := by
  rcases (URL.Proofs.validIPv4AddressString_iff s).mp h with ⟨d, hd⟩
  exact ⟨d, hd, fun d' hd' => ValidIPv4Derivation.render_injective (hd'.trans hd.symm)⟩

/-- Exact zero-error acceptance for `ipv6Parser` against Bikeshed-compiled `ValidIPv6AddressString`. -/
theorem ipv6Parser_zero_errors_iff_validIPv6AddressString (s : String) :
    (∃ ps, ipv6Parser s = ⟨some ps, []⟩) ↔ ValidIPv6AddressString s := by
  rw [URL.Proofs.validIPv6AddressString_iff]
  constructor
  · rintro ⟨ps, hp⟩
    rcases URL.Proofs.ipv6Grammar_complete hp with ⟨d, hd, _⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d.eval, URL.Proofs.ipv6Grammar_sound d⟩

/-- Every valid IPv6-address string has a unique grammar derivation. -/
theorem validIPv6AddressString_unique_derivation (s : String) (h : ValidIPv6AddressString s) :
    ∃ d : ValidIPv6Derivation,
      d.render = s ∧ ∀ d' : ValidIPv6Derivation, d'.render = s → d' = d := by
  rcases (URL.Proofs.validIPv6AddressString_iff s).mp h with ⟨d, hd⟩
  exact ⟨d, hd, fun d' hd' => ValidIPv6Derivation.render_injective (hd'.trans hd.symm)⟩

/-- Exact zero-error acceptance for `hostParser` (non-opaque) against Bikeshed-compiled `ValidHostString`. -/
theorem hostParser_zero_errors_iff_validHostString (inp : String) :
    (∃ h, hostParser inp false = ⟨some h, []⟩) ↔
      ValidHostString inp :=
  URL.Proofs.hostParser_patched_zero_errors_iff_validHostString inp

/-- Every valid host string has a unique grammar derivation. -/
theorem validHostString_unique_derivation (inp : String) (h : ValidHostString inp) :
    ∃ d : ValidHostDerivation,
      renderHost d = inp ∧ ∀ d' : ValidHostDerivation, renderHost d' = inp → d' = d := by
  rcases (URL.Proofs.validHostString_iff inp).mp h with ⟨d, hd⟩
  exact ⟨d, hd, fun d' hd' => URL.Proofs.hostGrammar_unique (hd'.trans hd.symm)⟩

/-- Exact zero-error acceptance for `hostParser` (opaque) against Bikeshed-compiled `ValidOpaqueHostString`. -/
theorem opaqueHostParser_zero_errors_iff_validOpaqueHostString (inp : String) :
    (∃ h, hostParser inp true = ⟨some h, []⟩) ↔
      inp = "" ∨ ValidOpaqueHostString inp :=
  URL.Proofs.opaqueHostParser_zero_errors_iff_validOpaqueHostString inp

/-- Every valid opaque-host string has a unique grammar derivation. -/
theorem validOpaqueHostString_unique_derivation (inp : String) (h : ValidOpaqueHostString inp) :
    ∃ d : ValidOpaqueHostDerivation,
      renderOpaqueHost d = inp ∧ ∀ d' : ValidOpaqueHostDerivation, renderOpaqueHost d' = inp → d' = d := by
  rcases (URL.Proofs.validOpaqueHostString_iff inp).mp h with ⟨d, hd⟩
  exact ⟨d, hd, fun d' hd' => URL.Proofs.opaqueHostGrammar_unique (hd'.trans hd.symm)⟩

/-- `hostParser` satisfies the `#host-representation` invariant contract `HostFnValid`. -/
theorem hostParser_valid : HostFnValid (fun inp isOpaque => hostParser inp isOpaque) :=
  URL.Proofs.hostParser_patched_valid

/-! ## URL Parser Invariant Preservation & Grammar Equivalence (`#url-writing`, `#url-parsing`) -/

/-- Every non-failure execution of `basicURLParserFullWith` with `hostParser` (with or without
    validation errors) preserves `BaseURLInvariant` (and hence `URLRecord.Invariant`). -/
theorem basicURLParserFullWith_preserves_invariants
    (w : basicURLParserFullWith_InvBundle (fun inp isOpaque => hostParser inp isOpaque))
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h_base_inv : Option.elim base True URLRecord.Invariant)
    (h : URLStepResult.toParseOutcome (basicURLParserFullWith (fun inp isOpaque => hostParser inp isOpaque)
        w input base encoding none none
        (Or.inl rfl) (fun _ => rfl) h_base_inv trivial trivial) = ⟨some u, errs⟩) :
    BaseURLInvariant u := by
  have hp := URL.Proofs.basicURLParserFull_no_override (fun inp isOpaque => hostParser inp isOpaque)
    w encoding input base h_base_inv
  rw [h] at hp
  exact URL.Proofs.basicURLParser_patched_preserves_invariants
    (Encoding.getOutputEncoding encoding).toCheckedQueryEncoder input base hbase hp.symm

/-- Every non-failure execution of `basicURLParserFull` (with or without validation errors)
    preserves `BaseURLInvariant` (and hence `URLRecord.Invariant`). -/
theorem basicURLParserFull_preserves_invariants
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h_base_inv : Option.elim base True URLRecord.Invariant :=
      base_invariant_of_all (fun b hb => (hbase b hb).1))
    (h : URLStepResult.toParseOutcome (basicURLParserFull input base encoding none none
        (by simp) (by simp) h_base_inv (by trivial) (by trivial)) = ⟨some u, errs⟩) :
    BaseURLInvariant u :=
  URL.Proofs.basicURLParserFull_preserves_invariants encoding input base hbase h_base_inv h

/-- **Main Equivalence Theorem (`basicURLParserFullWith`, `#url-writing` ↔ `#concept-basic-url-parser`)**:
    For any invariant witness bundle `w`, `basicURLParserFullWith` with `hostParser` accepts `input` with
    zero validation errors iff `input` satisfies the Bikeshed-compiled writing grammar `ValidURLString base input`. -/
theorem basicURLParserFullWith_zero_errors_iff_validURLString
    (w : basicURLParserFullWith_InvBundle (fun inp isOpaque => hostParser inp isOpaque))
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (h_base_inv : Option.elim base True URLRecord.Invariant) :
    (∃ u, URLStepResult.toParseOutcome (basicURLParserFullWith (fun inp isOpaque => hostParser inp isOpaque)
        w input base encoding none none
        (Or.inl rfl) (fun _ => rfl) h_base_inv trivial trivial) = ⟨some u, []⟩) ↔
      ValidURLString base input := by
  have hbase : ∀ b, base = some b → URLRecord.Invariant b := by
    intro b hb; subst hb; exact h_base_inv
  have hp := URL.Proofs.basicURLParserFull_no_override (fun inp isOpaque => hostParser inp isOpaque)
    w encoding input base h_base_inv
  rw [hp]
  exact URL.Proofs.basicURLParser_patched_zero_errors_iff_validURLString
    (Encoding.getOutputEncoding encoding).toQueryEncoder input base hbase

/-- **Unique Derivation (`basicURLParserFullWith`)**:
    Every zero-error parse of `basicURLParserFullWith` with `hostParser` determines a unique
    `ValidURLDerivation base` rendering to `input`. -/
theorem basicURLParserFullWith_unique_derivation
    (w : basicURLParserFullWith_InvBundle (fun inp isOpaque => hostParser inp isOpaque))
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    {u : URLRecord}
    (h_base_inv : Option.elim base True URLRecord.Invariant)
    (hp : URLStepResult.toParseOutcome (basicURLParserFullWith (fun inp isOpaque => hostParser inp isOpaque)
        w input base encoding none none
        (Or.inl rfl) (fun _ => rfl) h_base_inv trivial trivial) = ⟨some u, []⟩) :
    ∃ d : ValidURLDerivation base,
      renderURLGrammar d = input ∧
      ∀ d' : ValidURLDerivation base, renderURLGrammar d' = input → d' = d := by
  have hbase : ∀ b, base = some b → URLRecord.Invariant b := by
    intro b hb; subst hb; exact h_base_inv
  have hno := URL.Proofs.basicURLParserFull_no_override (fun inp isOpaque => hostParser inp isOpaque)
    w encoding input base h_base_inv
  rw [hp] at hno
  rcases URL.Proofs.basicURLParser_patched_unique_derivation
      (Encoding.getOutputEncoding encoding).toQueryEncoder input base hbase hno.symm with
    ⟨d, ⟨hrend, _⟩, huniq⟩
  exact ⟨d, hrend, huniq⟩

/-- **Main Equivalence Theorem (`#url-writing` ↔ `#concept-basic-url-parser`)**:
    `basicURLParserFull` accepts `input` with zero validation errors iff `input` satisfies
    the Bikeshed-compiled writing grammar `ValidURLString base input`. -/
theorem basicURLParserFull_zero_errors_iff_validURLString
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLRecord.Invariant b)
    (h_base_inv : Option.elim base True URLRecord.Invariant := base_invariant_of_all hbase) :
    (∃ u, URLStepResult.toParseOutcome (basicURLParserFull input base encoding none none
        (by simp) (by simp) h_base_inv (by trivial) (by trivial)) = ⟨some u, []⟩) ↔
      ValidURLString base input :=
  URL.Proofs.basicURLParserFull_zero_errors_iff_validURLString encoding input base hbase h_base_inv

/-! ## Serializer ASCII Preservation Theorems (`#host-serializing`, `#url-serializing`) -/

theorem ipv4Serializer_isASCII (address : UInt32) :
    Infra.isASCIIString (ipv4Serializer address).val = true :=
  URL.Proofs.ipv4Serializer_isASCII address

theorem ipv6Serializer_isASCII (pieces : List UInt16) :
    Infra.isASCIIString (ipv6Serializer pieces).val = true :=
  URL.Proofs.ipv6Serializer_isASCII pieces

theorem hostSerializer_isASCII (h : Host) :
    Infra.isASCIIString (hostSerializer h).val = true :=
  URL.Proofs.hostSerializer_isASCII h

theorem urlPathSerializer_isASCII (u : URLRecord) :
    Infra.isASCIIString (urlPathSerializer u).val = true :=
  URL.Proofs.urlPathSerializer_isASCII u

theorem urlSerializer_isASCII (u : URLRecord) (excludeScheme excludeFragment : Bool) :
    Infra.isASCIIString (urlSerializer u excludeScheme excludeFragment).val = true :=
  URL.Proofs.urlSerializer_isASCII u excludeScheme excludeFragment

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
