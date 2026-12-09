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

/--
Whenever the precondition of percent-encode after encoding holds (the encoding is UTF-8, or the
percent-encode set is the special-query percent-encode set or
`application/x-www-form-urlencoded` percent-encode set), the result is always an ASCII string.

Compiled from `url.bs`:L690 (`#theorem-percent-encode-after-encoding-ascii`).
-/
public theorem percentEncodeAfterEncoding_isASCII (encoding : Encoding.Encoding) (input : String) (percentEncodeSet : PercentEncodeSet) (precondition : Bikeshed2Lean.isIdentical (encoding) (Encoding.utf8) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.specialQuery) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.formUrlencoded) = true) : Infra.isASCIIString (percentEncodeAfterEncoding encoding input percentEncodeSet precondition).val = true := by
  sorry

/--
For any scalar value string, running the host parser with isOpaque set to false succeeds with no
validation errors if and only if the input is a valid host string (and every such input has a
unique derivation). Running it with isOpaque set to true succeeds with no validation errors if
and only if the input is the empty string or a valid opaque-host string (and every non-empty
such input has a unique derivation).

Compiled from `url.bs`:L1280 (`#theorem-host-parser-grammar-equivalence`).
-/
public theorem hostParser_zero_errors_iff_validHostString (input : String) : (∃ parsed, hostParser input false = ⟨some parsed, []⟩) ↔ ValidHostString input := by
  sorry

/--
For any scalar value string, running the host parser with isOpaque set to false succeeds with no
validation errors if and only if the input is a valid host string (and every such input has a
unique derivation). Running it with isOpaque set to true succeeds with no validation errors if
and only if the input is the empty string or a valid opaque-host string (and every non-empty
such input has a unique derivation).

Compiled from `url.bs`:L1283 (`#theorem-host-parser-grammar-equivalence`).
-/
public theorem validHostString_unique_derivation (input : String) (isValid : ValidHostString input) : ∃ derivation : ValidHostDerivation, renderHost derivation = input ∧ ∀ otherDerivation : ValidHostDerivation, renderHost otherDerivation = input → otherDerivation = derivation := by
  sorry

/--
For any scalar value string, running the host parser with isOpaque set to false succeeds with no
validation errors if and only if the input is a valid host string (and every such input has a
unique derivation). Running it with isOpaque set to true succeeds with no validation errors if
and only if the input is the empty string or a valid opaque-host string (and every non-empty
such input has a unique derivation).

Compiled from `url.bs`:L1283 (`#theorem-host-parser-grammar-equivalence`).
-/
public theorem opaqueHostParser_zero_errors_iff_validOpaqueHostString (input : String) : (∃ parsed, hostParser input true = ⟨some parsed, []⟩) ↔ input = "" ∨ ValidOpaqueHostString input := by
  sorry

/--
For any scalar value string, running the host parser with isOpaque set to false succeeds with no
validation errors if and only if the input is a valid host string (and every such input has a
unique derivation). Running it with isOpaque set to true succeeds with no validation errors if
and only if the input is the empty string or a valid opaque-host string (and every non-empty
such input has a unique derivation).

Compiled from `url.bs`:L1285 (`#theorem-host-parser-grammar-equivalence`).
-/
public theorem validOpaqueHostString_unique_derivation (input : String) (isValid : ValidOpaqueHostString input) : ∃ derivation : ValidOpaqueHostDerivation, renderOpaqueHost derivation = input ∧ ∀ otherDerivation : ValidOpaqueHostDerivation, renderOpaqueHost otherDerivation = input → otherDerivation = derivation := by
  sorry

/--
Whenever the host parser returns a host (with or without validation errors): a domain is a
non-empty ASCII string containing no forbidden domain code points, an IPv6 address has 8 pieces,
an opaque host is a non-empty ASCII string containing no forbidden host code points, isOpaque
set to false never produces an opaque host or empty host, isOpaque set to true never produces a
domain or IPv4 address, and a non-empty input never produces an empty host.

Compiled from `url.bs`:L1288 (`#theorem-host-parser-valid`).
-/
public theorem hostParser_valid : HostFnValid (fun input isOpaque => hostParser input isOpaque) := by
  sorry

/--
For any ASCII string, the IPv4 parser succeeds with no validation errors if and only if the
input is a valid IPv4-address string, and every such input has a unique grammar derivation.

Compiled from `url.bs`:L1406 (`#theorem-ipv4-parser-grammar-equivalence`).
-/
public theorem ipv4Parser_zero_errors_iff_validIPv4AddressString (input : Infra.ASCIIString) : (∃ parsed, ipv4Parser input = ⟨some parsed, []⟩) ↔ ValidIPv4AddressString input.val := by
  sorry

/--
For any ASCII string, the IPv4 parser succeeds with no validation errors if and only if the
input is a valid IPv4-address string, and every such input has a unique grammar derivation.

Compiled from `url.bs`:L1408 (`#theorem-ipv4-parser-grammar-equivalence`).
-/
public theorem validIPv4AddressString_unique_derivation (input : String) (isValid : ValidIPv4AddressString input) : ∃ derivation : ValidIPv4Derivation, derivation.render = input ∧ ∀ otherDerivation : ValidIPv4Derivation, otherDerivation.render = input → otherDerivation = derivation := by
  sorry

/--
For any scalar value string, the IPv6 parser succeeds with no validation errors if and only if
the input is a valid IPv6-address string, and every such input has a unique grammar derivation.

Compiled from `url.bs`:L1659 (`#theorem-ipv6-parser-grammar-equivalence`).
-/
public theorem ipv6Parser_zero_errors_iff_validIPv6AddressString (input : String) : (∃ parsed, ipv6Parser input = ⟨some parsed, []⟩) ↔ ValidIPv6AddressString input := by
  sorry

/--
For any scalar value string, the IPv6 parser succeeds with no validation errors if and only if
the input is a valid IPv6-address string, and every such input has a unique grammar derivation.

Compiled from `url.bs`:L1661 (`#theorem-ipv6-parser-grammar-equivalence`).
-/
public theorem validIPv6AddressString_unique_derivation (input : String) (isValid : ValidIPv6AddressString input) : ∃ derivation : ValidIPv6Derivation, derivation.render = input ∧ ∀ otherDerivation : ValidIPv6Derivation, otherDerivation.render = input → otherDerivation = derivation := by
  sorry

/-- The host serializer, IPv4 serializer, and IPv6 serializer always return an ASCII string.
Compiled from `url.bs`:L1708 (`#theorem-host-serializers-ascii`). -/
public theorem hostSerializer_isASCII (host : Host) : Infra.isASCIIString (hostSerializer host).val = true := by
  sorry

/-- The host serializer, IPv4 serializer, and IPv6 serializer always return an ASCII string.
Compiled from `url.bs`:L1708 (`#theorem-host-serializers-ascii`). -/
public theorem ipv4Serializer_isASCII (address : UInt32) : Infra.isASCIIString (ipv4Serializer address).val = true := by
  sorry

/-- The host serializer, IPv4 serializer, and IPv6 serializer always return an ASCII string.
Compiled from `url.bs`:L1708 (`#theorem-host-serializers-ascii`). -/
public theorem ipv6Serializer_isASCII (pieces : List UInt16) : Infra.isASCIIString (ipv6Serializer pieces).val = true := by
  sorry

/--
Every execution of the basic URL parser that satisfies its entry assertions (with any non-null
base URL or URL parameter satisfying the URL representation invariants) preserves that a special
URL's path is never opaque on its resulting URL.

Compiled from `url.bs`:L3430 (`#theorem-basic-url-parser-entry-invariants`).
-/
public theorem urlMachineInvWitness_exists : Nonempty (basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) := by
  sorry

/--
Every execution of the basic URL parser that satisfies its entry assertions (with any non-null
base URL or URL parameter satisfying the URL representation invariants) preserves that a special
URL's path is never opaque on its resulting URL.

Compiled from `url.bs`:L3432 (`#theorem-basic-url-parser-entry-invariants`).
-/
public theorem basicURLParserFullWith_post_invariant (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host) (invariants : basicURLParserFullWith_Invariants hostFn) (input : String) (base : Option URLRecord) (encoding : Encoding.Encoding) (url : Option URLRecord) (stateOverride : Option URLParserState) (precondition1 : stateOverride = none ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true) (precondition2 : (stateOverride = none) → (url = none)) (baseValid : Option.elim base True URLRecord.Invariant) (urlValid : Option.elim url True URLRecord.Invariant) (entryStateValid : Option.elim stateOverride True (fun overrideState => basicURLParserFullWith_stateAssert base overrideState (URLParserEnv.mk encoding (url.getD ({} : URLRecord)) "" false false false))) : URLRecord.isSpecial (basicURLParserFullWith hostFn invariants input base encoding url stateOverride precondition1 precondition2 baseValid urlValid entryStateValid).env.url = true → URLPath.isList (basicURLParserFullWith hostFn invariants input base encoding url stateOverride precondition1 precondition2 baseValid urlValid entryStateValid).env.url.path = true := by
  sorry

/--
When the basic URL parser is invoked with no URL and no state override, and any non-null base
URL satisfies the URL representation invariants (valid lowercase scheme, ASCII components,
scheme/host compatibility, credentials/port guards, valid path) together with a non-empty path
list when its scheme is "`file`", every non-failure result (with or without validation errors)
satisfies those same invariants.

Compiled from `url.bs`:L3436 (`#theorem-basic-url-parser-preserves-invariants`).
-/
public theorem basicURLParserFullWith_preserves_invariants (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord) (baseIsValid : ∀ baseURL, base = some baseURL → BaseURLInvariant baseURL) {url : URLRecord} {errors : List ValidationError} (baseValid : Option.elim base True URLRecord.Invariant) (parseSucceeds : URLStepResult.toParseOutcome (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants input base encoding none none (Or.inl rfl) (fun _ => rfl) baseValid trivial trivial) = ⟨some url, errors⟩) : BaseURLInvariant url := by
  sorry

/--
When the basic URL parser is invoked with no URL and no state override, for any encoding, scalar
value string, and base URL (null or satisfying the URL representation invariants), it succeeds
with no validation errors if and only if the input is a valid URL string relative to that base
URL, and every such zero-error parse determines a unique grammar derivation.

Compiled from `url.bs`:L3443 (`#theorem-basic-url-parser-grammar-equivalence`).
-/
public theorem basicURLParserFullWith_zero_errors_iff_validURLString (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord) (baseValid : Option.elim base True URLRecord.Invariant) : (∃ url, URLStepResult.toParseOutcome (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants input base encoding none none (Or.inl rfl) (fun _ => rfl) baseValid trivial trivial) = ⟨some url, []⟩) ↔ ValidURLString base input := by
  sorry

/--
When the basic URL parser is invoked with no URL and no state override, for any encoding, scalar
value string, and base URL (null or satisfying the URL representation invariants), it succeeds
with no validation errors if and only if the input is a valid URL string relative to that base
URL, and every such zero-error parse determines a unique grammar derivation.

Compiled from `url.bs`:L3448 (`#theorem-basic-url-parser-grammar-equivalence`).
-/
public theorem basicURLParserFullWith_unique_derivation (invariants : basicURLParserFullWith_Invariants (fun input isOpaque => hostParser input isOpaque)) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord) {url : URLRecord} (baseValid : Option.elim base True URLRecord.Invariant) (parseSucceeds : URLStepResult.toParseOutcome (basicURLParserFullWith (fun input isOpaque => hostParser input isOpaque) invariants input base encoding none none (Or.inl rfl) (fun _ => rfl) baseValid trivial trivial) = ⟨some url, []⟩) : ∃ derivation : ValidURLDerivation base, renderURLGrammar derivation = input ∧ ∀ otherDerivation : ValidURLDerivation base, renderURLGrammar otherDerivation = input → otherDerivation = derivation := by
  sorry

/--
For any URL, both the URL serializer (for any values of exclude scheme and exclude fragment) and
the URL path serializer always return an ASCII string.

Compiled from `url.bs`:L3571 (`#theorem-url-serializers-ascii`).
-/
public theorem urlSerializer_isASCII (url : URLRecord) (excludeScheme excludeFragment : Bool) : Infra.isASCIIString (urlSerializer url excludeScheme excludeFragment).val = true := by
  sorry

/--
For any URL, both the URL serializer (for any values of exclude scheme and exclude fragment) and
the URL path serializer always return an ASCII string.

Compiled from `url.bs`:L3573 (`#theorem-url-serializers-ascii`).
-/
public theorem urlPathSerializer_isASCII (url : URLRecord) : Infra.isASCIIString (urlPathSerializer url).val = true := by
  sorry

end

end URL
