module

public import URL.Spec

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `url.bs`.
-/

-- Challenge files intentionally carry `sorry` proof obligations checked by `lake comparator`;
-- silence only `warn.sorry` so package-level `warningAsError = true` still catches other warnings.
set_option warn.sorry false

namespace URL

public section

/-- Compiled from `url.bs`:L604. -/
public theorem percentEncodeAfterEncoding_isASCII (encoding : Encoding.Encoding) (input : String) (percentEncodeSet : PercentEncodeSet) (h_assert_1 : Bikeshed2Lean.isIdentical (encoding) (Encoding.utf8) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.specialQuery) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.formUrlencoded) = true) : Infra.isASCIIString (percentEncodeAfterEncoding encoding input percentEncodeSet h_assert_1).val = true := by
  sorry

/-- Compiled from `url.bs`:L1194. -/
public theorem hostParser_zero_errors_iff_validHostString (s : String) : (∃ v, hostParser s false = ⟨some v, []⟩) ↔ ValidHostString s := by
  sorry

/-- Compiled from `url.bs`:L1197. -/
public theorem validHostString_unique_derivation (inp : String) (h : ValidHostString inp) : ∃ d : ValidHostDerivation, renderHost d = inp ∧ ∀ d' : ValidHostDerivation, renderHost d' = inp → d' = d := by
  sorry

/-- Compiled from `url.bs`:L1197. -/
public theorem opaqueHostParser_zero_errors_iff_validOpaqueHostString (s : String) : (∃ v, hostParser s true = ⟨some v, []⟩) ↔ s = "" ∨ ValidOpaqueHostString s := by
  sorry

/-- Compiled from `url.bs`:L1199. -/
public theorem validOpaqueHostString_unique_derivation (inp : String) (h : ValidOpaqueHostString inp) : ∃ d : ValidOpaqueHostDerivation, renderOpaqueHost d = inp ∧ ∀ d' : ValidOpaqueHostDerivation, renderOpaqueHost d' = inp → d' = d := by
  sorry

/-- Compiled from `url.bs`:L1202. -/
public theorem hostParser_valid : HostFnValid (fun inp isOpaque => hostParser inp isOpaque) := by
  sorry

/-- Compiled from `url.bs`:L1320. -/
public theorem ipv4Parser_zero_errors_iff_validIPv4AddressString (s : Infra.ASCIIString) : (∃ v, ipv4Parser s = ⟨some v, []⟩) ↔ ValidIPv4AddressString s.val := by
  sorry

/-- Compiled from `url.bs`:L1322. -/
public theorem validIPv4AddressString_unique_derivation (s : String) (h : ValidIPv4AddressString s) : ∃ d : ValidIPv4Derivation, d.render = s ∧ ∀ d' : ValidIPv4Derivation, d'.render = s → d' = d := by
  sorry

/-- Compiled from `url.bs`:L1573. -/
public theorem ipv6Parser_zero_errors_iff_validIPv6AddressString (s : String) : (∃ v, ipv6Parser s = ⟨some v, []⟩) ↔ ValidIPv6AddressString s := by
  sorry

/-- Compiled from `url.bs`:L1575. -/
public theorem validIPv6AddressString_unique_derivation (s : String) (h : ValidIPv6AddressString s) : ∃ d : ValidIPv6Derivation, d.render = s ∧ ∀ d' : ValidIPv6Derivation, d'.render = s → d' = d := by
  sorry

/-- Compiled from `url.bs`:L1622. -/
public theorem hostSerializer_isASCII (h : Host) : Infra.isASCIIString (hostSerializer h).val = true := by
  sorry

/-- Compiled from `url.bs`:L1622. -/
public theorem ipv4Serializer_isASCII (address : UInt32) : Infra.isASCIIString (ipv4Serializer address).val = true := by
  sorry

/-- Compiled from `url.bs`:L1622. -/
public theorem ipv6Serializer_isASCII (pieces : List UInt16) : Infra.isASCIIString (ipv6Serializer pieces).val = true := by
  sorry

/-- Compiled from `url.bs`:L3344. -/
public theorem urlMachineInvWitness_exists : Nonempty (basicURLParserFullWith_InvBundle (fun inp isOpaque => hostParser inp isOpaque)) := by
  sorry

/-- Compiled from `url.bs`:L3346. -/
public theorem basicURLParserFullWith_post_invariant (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host) (w : basicURLParserFullWith_InvBundle hostFn) (input : String) (base : Option URLRecord) (encoding : Encoding.Encoding) (url : Option URLRecord) (stateOverride : Option URLParserState) (h_assert_1 : stateOverride = none ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true) (h_assert_2 : (stateOverride = none) → (url = none)) (h_base_inv : Option.elim base True URLRecord.Invariant) (h_url_inv : Option.elim url True URLRecord.Invariant) (h_entry : Option.elim stateOverride True (fun _st => basicURLParserFullWith_stateAssert base _st (URLParserEnv.mk encoding (url.getD ({} : URLRecord)) "" false false false))) : URLRecord.isSpecial (basicURLParserFullWith hostFn w input base encoding url stateOverride h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url = true → URLPath.isList (basicURLParserFullWith hostFn w input base encoding url stateOverride h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url.path = true := by
  sorry

/-- Compiled from `url.bs`:L3350. -/
public theorem basicURLParserFullWith_preserves_invariants (w : basicURLParserFullWith_InvBundle (fun inp isOpaque => hostParser inp isOpaque)) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord) (hbase : ∀ b, base = some b → BaseURLInvariant b) {u : URLRecord} {errs : List ValidationError} (h_base_inv : Option.elim base True URLRecord.Invariant) (h : URLStepResult.toParseOutcome (basicURLParserFullWith (fun inp isOpaque => hostParser inp isOpaque) w input base encoding none none (Or.inl rfl) (fun _ => rfl) h_base_inv trivial trivial) = ⟨some u, errs⟩) : BaseURLInvariant u := by
  sorry

/-- Compiled from `url.bs`:L3357. -/
public theorem basicURLParserFullWith_zero_errors_iff_validURLString (w : basicURLParserFullWith_InvBundle (fun inp isOpaque => hostParser inp isOpaque)) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord) (h_base_inv : Option.elim base True URLRecord.Invariant) : (∃ u, URLStepResult.toParseOutcome (basicURLParserFullWith (fun inp isOpaque => hostParser inp isOpaque) w input base encoding none none (Or.inl rfl) (fun _ => rfl) h_base_inv trivial trivial) = ⟨some u, []⟩) ↔ ValidURLString base input := by
  sorry

/-- Compiled from `url.bs`:L3362. -/
public theorem basicURLParserFullWith_unique_derivation (w : basicURLParserFullWith_InvBundle (fun inp isOpaque => hostParser inp isOpaque)) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord) {u : URLRecord} (h_base_inv : Option.elim base True URLRecord.Invariant) (hp : URLStepResult.toParseOutcome (basicURLParserFullWith (fun inp isOpaque => hostParser inp isOpaque) w input base encoding none none (Or.inl rfl) (fun _ => rfl) h_base_inv trivial trivial) = ⟨some u, []⟩) : ∃ d : ValidURLDerivation base, renderURLGrammar d = input ∧ ∀ d' : ValidURLDerivation base, renderURLGrammar d' = input → d' = d := by
  sorry

/-- Compiled from `url.bs`:L3485. -/
public theorem urlSerializer_isASCII (u : URLRecord) (excludeScheme excludeFragment : Bool) : Infra.isASCIIString (urlSerializer u excludeScheme excludeFragment).val = true := by
  sorry

/-- Compiled from `url.bs`:L3487. -/
public theorem urlPathSerializer_isASCII (u : URLRecord) : Infra.isASCIIString (urlPathSerializer u).val = true := by
  sorry

end

end URL
