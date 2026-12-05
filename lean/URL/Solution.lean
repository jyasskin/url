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
    (hostFn : UTS46Oracle → String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host)
    (uts : UTS46Oracle) : basicURLParserFullWith_InvBundle hostFn uts :=
  URL.Proofs.urlMachineInvWitness hostFn uts

/-- Unparameterized WHATWG `basic URL parser` backed by `basicURLParserFullWith` and `urlMachineInvWitness`. -/
def basicURLParserFull (uts : UTS46Oracle) (input : String)
    (base : Option URLRecord := none) (encoding : Encoding.Encoding := Encoding.utf8)
    (url : Option URLRecord := none) (stateOverride : Option URLParserState := none)
    (h_assert_1 : stateOverride = none ∨ stateOverride = some URLParserState.schemeStart ∨
      stateOverride = some URLParserState.host ∨ stateOverride = some URLParserState.hostname ∨
      stateOverride = some URLParserState.port ∨ stateOverride = some URLParserState.pathStart ∨
      stateOverride = some URLParserState.query ∨ stateOverride = some URLParserState.fragment := by simp)
    (h_assert_2 : (stateOverride = none) → (url = none) := by simp)
    (h_base_inv : Option.elim base True URLRecord.Invariant := by trivial)
    (h_url_inv : Option.elim url True URLRecord.Invariant := by trivial)
    (h_entry : Option.elim stateOverride True (fun _st =>
      basicURLParserFullWith_stateAssert base _st
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) :
    URLStepResult :=
  URL.Proofs.basicURLParserFull uts input base encoding url stateOverride
    h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry

def setHref (uts : UTS46Oracle) (u0 : URLRecord) (newValue : String) :
    Except (List ValidationError) (URLRecord × List ValidationError) :=
  URL.Proofs.setHref uts u0 newValue

def setProtocol (uts : UTS46Oracle) (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setProtocol uts u0 newValue hinv

def setHost (uts : UTS46Oracle) (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setHost uts u0 newValue hinv

def setHostname (uts : UTS46Oracle) (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setHostname uts u0 newValue hinv

def setPort (uts : UTS46Oracle) (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setPort uts u0 newValue hinv

def setPathname (uts : UTS46Oracle) (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setPathname uts u0 newValue hinv

def setSearch (uts : UTS46Oracle) (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setSearch uts u0 newValue hinv

def setHash (uts : UTS46Oracle) (u0 : URLRecord) (newValue : String)
    (hinv : URLRecord.Invariant u0) : URLRecord × List ValidationError :=
  URL.Proofs.setHash uts u0 newValue hinv

/-- Dispatch a WPT/WebIDL URL attribute setter to the compiled `url.bs` setter definitions. -/
def applyURLSetter (uts : UTS46Oracle) (setter newValue : String) (u0 : URLRecord)
    (hinv : URLRecord.Invariant u0) :
    Except (List ValidationError) (URLRecord × List ValidationError) :=
  match setter with
  | "href" => setHref uts u0 newValue
  | "protocol" => .ok (setProtocol uts u0 newValue hinv)
  | "username" => .ok (setUsernameAttr u0 newValue, [])
  | "password" => .ok (setPasswordAttr u0 newValue, [])
  | "host" => .ok (setHost uts u0 newValue hinv)
  | "hostname" => .ok (setHostname uts u0 newValue hinv)
  | "port" => .ok (setPort uts u0 newValue hinv)
  | "pathname" => .ok (setPathname uts u0 newValue hinv)
  | "search" => .ok (setSearch uts u0 newValue hinv)
  | "hash" => .ok (setHash uts u0 newValue hinv)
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
    (h_assert : encoding = Encoding.utf8 ∨ set = PercentEncodeSet.specialQuery ∨
      set = PercentEncodeSet.formUrlencoded) :
    Infra.isASCIIString (percentEncodeAfterEncoding encoding input set h_assert).val = true :=
  URL.Proofs.percentEncodeAfterEncoding_isASCII encoding input set h_assert

theorem validSchemeHost_hostInvariant {scheme : Infra.ASCIIString} {h : Host}
    (hv : ValidSchemeHost scheme (some h)) : HostInvariant h :=
  URL.Proofs.validSchemeHost_hostInvariant hv

theorem urlInvariant_non_opaque_of_special {b : URLRecord} (hb : URLInvariant b)
    (hsp : b.isSpecial = true) : b.opaquePath = false :=
  URL.Proofs.urlInvariant_non_opaque_of_special hb hsp

theorem base_invariant_of_non_opaque {base : Option URLRecord}
    (hbase : ∀ b, base = some b → b.isSpecial = true → b.opaquePath = false) :
    Option.elim base True URLRecord.Invariant :=
  URL.Proofs.base_invariant_of_non_opaque hbase

/-- Every execution of `basicURLParserFullWith` preserves `URLRecord.Invariant` on its resulting URL. -/
theorem basicURLParserFullWith_post_invariant
    (hostFn : UTS46Oracle → String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host)
    (uts : UTS46Oracle) (w : basicURLParserFullWith_InvBundle hostFn uts)
    (input : String) (base : Option URLRecord) (encoding : Encoding.Encoding)
    (url : Option URLRecord) (stateOverride : Option URLParserState)
    (h_assert_1 : stateOverride = none ∨ stateOverride = some URLParserState.schemeStart ∨
      stateOverride = some URLParserState.host ∨ stateOverride = some URLParserState.hostname ∨
      stateOverride = some URLParserState.port ∨ stateOverride = some URLParserState.pathStart ∨
      stateOverride = some URLParserState.query ∨ stateOverride = some URLParserState.fragment)
    (h_assert_2 : (stateOverride = none) → (url = none))
    (h_base_inv : Option.elim base True URLRecord.Invariant)
    (h_url_inv : Option.elim url True URLRecord.Invariant)
    (h_entry : Option.elim stateOverride True (fun _st =>
      basicURLParserFullWith_stateAssert base _st
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv))) :
    URLRecord.Invariant (basicURLParserFullWith hostFn uts w input base encoding url stateOverride
      h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url :=
  URL.Proofs.basicURLParserFullWith_post_invariant hostFn uts w input base encoding url stateOverride
    h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry

/-- Every execution of `basicURLParserFull` preserves `URLRecord.Invariant` on its resulting URL. -/
theorem basicURLParserFull_post_invariant
    (uts : UTS46Oracle) (input : String) (base : Option URLRecord := none)
    (encoding : Encoding.Encoding := Encoding.utf8) (url : Option URLRecord := none)
    (stateOverride : Option URLParserState := none)
    (h_assert_1 : stateOverride = none ∨ stateOverride = some URLParserState.schemeStart ∨
      stateOverride = some URLParserState.host ∨ stateOverride = some URLParserState.hostname ∨
      stateOverride = some URLParserState.port ∨ stateOverride = some URLParserState.pathStart ∨
      stateOverride = some URLParserState.query ∨ stateOverride = some URLParserState.fragment := by simp)
    (h_assert_2 : (stateOverride = none) → (url = none) := by simp)
    (h_base_inv : Option.elim base True URLRecord.Invariant := by trivial)
    (h_url_inv : Option.elim url True URLRecord.Invariant := by trivial)
    (h_entry : Option.elim stateOverride True (fun _st =>
      basicURLParserFullWith_stateAssert base _st
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) :
    URLRecord.Invariant (basicURLParserFull uts input base encoding url stateOverride
      h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url :=
  URL.Proofs.basicURLParserFull_post_invariant uts input base encoding url stateOverride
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

/-- Exact zero-error acceptance for `hostParser` (non-opaque) against Bikeshed-compiled `ValidHostString`. -/
theorem hostParser_zero_errors_iff_validHostString (uts : UTS46) (inp : String) :
    (∃ h, hostParser uts.toUTS46Oracle inp false = ⟨some h, []⟩) ↔
      ValidHostString uts.toUTS46Oracle inp :=
  URL.Proofs.hostParser_patched_zero_errors_iff_validHostString uts inp

/-- Exact zero-error acceptance for `hostParser` (opaque) against Bikeshed-compiled `ValidOpaqueHostString`. -/
theorem opaqueHostParser_zero_errors_iff_validOpaqueHostString (uts : UTS46) (inp : String) :
    (∃ h, hostParser uts.toUTS46Oracle inp true = ⟨some h, []⟩) ↔
      inp = "" ∨ ValidOpaqueHostString inp :=
  URL.Proofs.opaqueHostParser_zero_errors_iff_validOpaqueHostString uts inp

/-- `hostParser` satisfies the `#host-representation` invariant contract `HostFnValid`. -/
theorem hostParser_valid : HostFnValid (fun uts inp isOpaque => hostParser uts inp isOpaque) :=
  URL.Proofs.hostParser_patched_valid

/-! ## URL Parser Invariant Preservation & Grammar Equivalence (`#url-writing`, `#url-parsing`) -/

/-- Every non-failure execution of `basicURLParserFull` (with or without validation errors)
    preserves `BaseURLInvariant` (and hence `URLInvariant`). -/
theorem basicURLParserFull_preserves_invariants
    (uts : UTS46Oracle) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h_base_inv : Option.elim base True URLRecord.Invariant :=
      base_invariant_of_non_opaque (fun b hb hsp => urlInvariant_non_opaque_of_special (hbase b hb).1 hsp))
    (h : URLStepResult.toParseOutcome (basicURLParserFull uts input base encoding none none
        (by simp) (by simp) h_base_inv (by trivial) (by trivial)) = ⟨some u, errs⟩) :
    BaseURLInvariant u :=
  URL.Proofs.basicURLParserFull_preserves_invariants uts encoding input base hbase h_base_inv h

/-- **Main Equivalence Theorem (`#url-writing` ↔ `#concept-basic-url-parser`)**:
    `basicURLParserFull` accepts `input` with zero validation errors iff `input` satisfies
    the Bikeshed-compiled writing grammar `ValidURLString uts.toUTS46Oracle base input`. -/
theorem basicURLParserFull_zero_errors_iff_validURLString
    (uts : UTS46) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (h_base_inv : Option.elim base True URLRecord.Invariant :=
      base_invariant_of_non_opaque (fun b hb hsp => urlInvariant_non_opaque_of_special (hbase b hb) hsp)) :
    (∃ u, URLStepResult.toParseOutcome (basicURLParserFull uts.toUTS46Oracle input base encoding none none
        (by simp) (by simp) h_base_inv (by trivial) (by trivial)) = ⟨some u, []⟩) ↔
      ValidURLString uts.toUTS46Oracle base input :=
  URL.Proofs.basicURLParserFull_zero_errors_iff_validURLString uts encoding input base hbase h_base_inv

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

/-! ## UTS #46 Satisfiability & Key Spec Counterexamples -/

theorem uts46_satisfiable : Nonempty UTS46 :=
  URL.Proofs.uts46_satisfiable

theorem no_valid_host_bom_ipv4 (uts : UTS46) :
    ¬ ValidHostString uts.toUTS46Oracle "\uFEFF1.2.3.4" := by
  rw [URL.Proofs.validHostString_iff]
  exact URL.Proofs.no_valid_host_bom_ipv4 uts

theorem hostParser_bom_ipv4_records_error (uts : UTS46) :
    hostParser uts.toUTS46Oracle "\uFEFF1.2.3.4" false = ⟨some (.ipv4 0x01020304), [.ipv4NonASCIIInput]⟩ ∧
    ¬ ValidHostString uts.toUTS46Oracle "\uFEFF1.2.3.4" :=
  ⟨(URL.Proofs.hostParser_bom_ipv4_records_error uts).2.1, no_valid_host_bom_ipv4 uts⟩

theorem opaque_empty_host_counterexample (uts : UTS46) :
    hostParser uts.toUTS46Oracle "" true = ⟨some .empty, []⟩ ∧
    ¬ ValidOpaqueHostString "" := by
  rcases URL.Proofs.opaque_empty_host_counterexample uts with ⟨_, hpat, hno⟩
  refine ⟨hpat, ?_⟩
  rw [URL.Proofs.validOpaqueHostString_iff]
  exact hno

theorem urlInvariant_file_empty_path_counterexample (uts : UTS46) (encoding : Encoding.Encoding) :
    let badFileBase : URLRecord := { scheme := ⟨"file", rfl⟩, host := some .empty, path := .list [] }
    URLInvariant badFileBase ∧
    ¬ BaseURLInvariant badFileBase ∧
    badFileBase.path = .list [] ∧
    (URLStepResult.toParseOutcome
      (basicURLParserFull uts.toUTS46Oracle "file:/a" none encoding)).value.map (·.path) =
      some (.list [⟨"a", rfl⟩]) := by
  rcases URL.Proofs.urlInvariant_file_empty_path_counterexample uts (Encoding.getOutputEncoding encoding).toQueryEncoder with
    ⟨h1, h2, h3, h4⟩
  have hno := URL.Proofs.basicURLParserFull_no_override URL.Proofs.hostParser_patched uts.toUTS46Oracle
    (URL.Proofs.urlMachineInvWitness URL.Proofs.hostParser_patched uts.toUTS46Oracle)
    encoding "file:/a" none (fun _ hb => by cases hb) trivial
  refine ⟨h1, h2, h3, ?_⟩
  simpa [basicURLParserFull, URL.Proofs.basicURLParserFull, URL.Proofs.basicURLParser_patched, hno] using h4

end

end URL
