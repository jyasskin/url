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
public theorem percentEncodeAfterEncoding_isASCII (encoding : Encoding.Encoding) (input : String) (percentEncodeSet : PercentEncodeSet) (precondition : Bikeshed2Lean.isIdentical (encoding) (Encoding.utf8) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.specialQuery) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.formUrlencoded) = true) : Infra.isASCIIString (percentEncodeAfterEncoding encoding input percentEncodeSet precondition).val = true := by
  sorry

/-- Compiled from `url.bs`:L1194. -/
public theorem hostParser_zero_errors_iff_validHostString (input : String) : (∃ parsed, hostParser input false = ⟨some parsed, []⟩) ↔ ValidHostString input := by
  sorry

/-- Compiled from `url.bs`:L1197. -/
public theorem validHostString_unique_derivation (input : String) (isValid : ValidHostString input) : ∃ derivation : ValidHostDerivation, renderHost derivation = input ∧ ∀ otherDerivation : ValidHostDerivation, renderHost otherDerivation = input → otherDerivation = derivation := by
  sorry

/-- Compiled from `url.bs`:L1197. -/
public theorem opaqueHostParser_zero_errors_iff_validOpaqueHostString (input : String) : (∃ parsed, hostParser input true = ⟨some parsed, []⟩) ↔ input = "" ∨ ValidOpaqueHostString input := by
  sorry

/-- Compiled from `url.bs`:L1199. -/
public theorem validOpaqueHostString_unique_derivation (input : String) (isValid : ValidOpaqueHostString input) : ∃ derivation : ValidOpaqueHostDerivation, renderOpaqueHost derivation = input ∧ ∀ otherDerivation : ValidOpaqueHostDerivation, renderOpaqueHost otherDerivation = input → otherDerivation = derivation := by
  sorry

/-- Compiled from `url.bs`:L1202. -/
public theorem hostParser_valid : HostFnValid (fun input isOpaque => hostParser input isOpaque) := by
  sorry

/-- Compiled from `url.bs`:L1320. -/
public theorem ipv4Parser_zero_errors_iff_validIPv4AddressString (input : Infra.ASCIIString) : (∃ parsed, ipv4Parser input = ⟨some parsed, []⟩) ↔ ValidIPv4AddressString input.val := by
  sorry

/-- Compiled from `url.bs`:L1322. -/
public theorem validIPv4AddressString_unique_derivation (input : String) (isValid : ValidIPv4AddressString input) : ∃ derivation : ValidIPv4Derivation, derivation.render = input ∧ ∀ otherDerivation : ValidIPv4Derivation, otherDerivation.render = input → otherDerivation = derivation := by
  sorry

/-- Compiled from `url.bs`:L1573. -/
public theorem ipv6Parser_zero_errors_iff_validIPv6AddressString (input : String) : (∃ parsed, ipv6Parser input = ⟨some parsed, []⟩) ↔ ValidIPv6AddressString input := by
  sorry

/-- Compiled from `url.bs`:L1575. -/
public theorem validIPv6AddressString_unique_derivation (input : String) (isValid : ValidIPv6AddressString input) : ∃ derivation : ValidIPv6Derivation, derivation.render = input ∧ ∀ otherDerivation : ValidIPv6Derivation, otherDerivation.render = input → otherDerivation = derivation := by
  sorry

/-- Compiled from `url.bs`:L1622. -/
public theorem hostSerializer_isASCII (host : Host) : Infra.isASCIIString (hostSerializer host).val = true := by
  sorry

/-- Compiled from `url.bs`:L1622. -/
public theorem ipv4Serializer_isASCII (address : UInt32) : Infra.isASCIIString (ipv4Serializer address).val = true := by
  sorry

/-- Compiled from `url.bs`:L1622. -/
public theorem ipv6Serializer_isASCII (pieces : List UInt16) : Infra.isASCIIString (ipv6Serializer pieces).val = true := by
  sorry

/-- Compiled from `url.bs`:L3344. -/
public theorem urlMachineInvWitness_exists : Nonempty (basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) := by
  sorry

/-- Compiled from `url.bs`:L3346. -/
public theorem basicURLParserFullWith_post_invariant (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host) (invariants : basicURLParserFullWith_Invariants hostFn) (input : String) (base : Option URLRecord) (encoding : Encoding.Encoding) (url : Option URLRecord) (stateOverride : Option URLParserState) (precondition1 : stateOverride = none ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true) (precondition2 : (stateOverride = none) → (url = none)) (baseValid : Option.elim base True URLRecord.Invariant) (urlValid : Option.elim url True URLRecord.Invariant) (entryStateValid : Option.elim stateOverride True (fun overrideState => basicURLParserFullWith_stateAssert base overrideState (URLParserEnv.mk encoding (url.getD ({} : URLRecord)) "" false false false))) : URLRecord.isSpecial (basicURLParserFullWith hostFn invariants input base encoding url stateOverride precondition1 precondition2 baseValid urlValid entryStateValid).env.url = true → URLPath.isList (basicURLParserFullWith hostFn invariants input base encoding url stateOverride precondition1 precondition2 baseValid urlValid entryStateValid).env.url.path = true := by
  sorry

/-- Compiled from `url.bs`:L3350. -/
public theorem basicURLParserFullWith_preserves_invariants (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord) (baseIsValid : ∀ baseURL, base = some baseURL → BaseURLInvariant baseURL) {url : URLRecord} {errors : List ValidationError} (baseValid : Option.elim base True URLRecord.Invariant) (parseSucceeds : URLStepResult.toParseOutcome (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants input base encoding none none (Or.inl rfl) (fun _ => rfl) baseValid trivial trivial) = ⟨some url, errors⟩) : BaseURLInvariant url := by
  sorry

/-- Compiled from `url.bs`:L3357. -/
public theorem basicURLParserFullWith_zero_errors_iff_validURLString (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord) (baseValid : Option.elim base True URLRecord.Invariant) : (∃ url, URLStepResult.toParseOutcome (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants input base encoding none none (Or.inl rfl) (fun _ => rfl) baseValid trivial trivial) = ⟨some url, []⟩) ↔ ValidURLString base input := by
  sorry

/-- Compiled from `url.bs`:L3362. -/
public theorem basicURLParserFullWith_unique_derivation (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord) {url : URLRecord} (baseValid : Option.elim base True URLRecord.Invariant) (parseSucceeds : URLStepResult.toParseOutcome (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants input base encoding none none (Or.inl rfl) (fun _ => rfl) baseValid trivial trivial) = ⟨some url, []⟩) : ∃ derivation : ValidURLDerivation base, renderURLGrammar derivation = input ∧ ∀ otherDerivation : ValidURLDerivation base, renderURLGrammar otherDerivation = input → otherDerivation = derivation := by
  sorry

/-- Compiled from `url.bs`:L3485. -/
public theorem urlSerializer_isASCII (url : URLRecord) (excludeScheme excludeFragment : Bool) : Infra.isASCIIString (urlSerializer url excludeScheme excludeFragment).val = true := by
  sorry

/-- Compiled from `url.bs`:L3487. -/
public theorem urlPathSerializer_isASCII (url : URLRecord) : Infra.isASCIIString (urlPathSerializer url).val = true := by
  sorry

end

end URL
