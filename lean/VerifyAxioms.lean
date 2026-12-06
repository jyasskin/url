import UTS46
import URL

/-!
Axiom audit for the standalone `UTS46` (Unicode 18.0.0) library and the compiled
WHATWG URL Standard (`URL.Prelude` + `URL.Generated` + `URL.Spec` + `URL.Solution`).
Every public definition and curated theorem must depend only on standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`, or a subset thereof).
-/

-- Standalone UTS #46 definitions and public theorems (`UTS46.Spec` & `UTS46.Solution`)
#print axioms UTS46.processing
#print axioms UTS46.toASCII
#print axioms UTS46.toASCII_isASCII
#print axioms UTS46.strict_nonempty
#print axioms UTS46.strict_std3_chars
#print axioms UTS46.strict_no_nonComposing_input
#print axioms UTS46.strict_ascii_eq_lower
#print axioms UTS46.strict_implies_relaxed
#print axioms UTS46.strict_idempotent
#print axioms UTS46.strict_ipv4
#print axioms UTS46.leading_bom_ignored

-- Compiled spec definitions (`URL.Prelude`, `URL.Generated` & `URL.Spec`)
#print axioms URL.domainParserToASCII
#print axioms URL.percentDecodeBytes
#print axioms URL.percentEncodeAfterEncoding
#print axioms URL.utf8PercentEncodeSpec
#print axioms URL.domainParser
#print axioms URL.endsInNumber
#print axioms URL.ipv4Parser
#print axioms URL.ipv6Parser
#print axioms URL.opaqueHostParser
#print axioms URL.hostParser
#print axioms URL.basicURLParserFullWith_progress
#print axioms URL.basicURLParserFullWith
#print axioms URL.ipv4Serializer
#print axioms URL.ipv6Serializer
#print axioms URL.hostSerializer
#print axioms URL.urlPathSerializer
#print axioms URL.urlSerializer
#print axioms URL.Host.Invariant
#print axioms URL.URLRecord.Invariant
#print axioms URL.BaseURLInvariant
#print axioms URL.ValidDomainString
#print axioms URL.ValidIPv4AddressString
#print axioms URL.ValidIPv6AddressString
#print axioms URL.ValidHostString
#print axioms URL.ValidOpaqueHostString
#print axioms URL.ValidURLString

-- Unparameterized parser driver & URL attribute setters (`URL.Solution`)
#print axioms URL.urlMachineInvWitness
#print axioms URL.basicURLParserFull
#print axioms URL.setHref
#print axioms URL.setProtocol
#print axioms URL.setHost
#print axioms URL.setHostname
#print axioms URL.setPort
#print axioms URL.setPathname
#print axioms URL.setSearch
#print axioms URL.setHash
#print axioms URL.applyURLSetter

-- Utility, percent-encoding & state-machine postcondition theorems (`URL.Solution`)
#print axioms URL.splitOnChar_intercalate
#print axioms URL.strictlySplit_eq_splitOnChar
#print axioms URL.percentEncodeAfterEncoding_isASCII
#print axioms URL.urlInvariant_non_opaque_of_special
#print axioms URL.base_invariant_of_all
#print axioms URL.basicURLParserFullWith_post_invariant
#print axioms URL.basicURLParserFull_post_invariant

-- Host grammar ↔ parser equivalence & invariants (`URL.Solution`)
#print axioms URL.ipv4Parser_zero_errors_iff_validIPv4AddressString
#print axioms URL.ipv6Parser_zero_errors_iff_validIPv6AddressString
#print axioms URL.hostParser_zero_errors_iff_validHostString
#print axioms URL.opaqueHostParser_zero_errors_iff_validOpaqueHostString
#print axioms URL.hostParser_valid

-- URL parser invariant preservation & grammar equivalence (`URL.Solution`)
#print axioms URL.basicURLParserFull_preserves_invariants
#print axioms URL.basicURLParserFull_zero_errors_iff_validURLString

-- Serializer ASCII preservation (`URL.Solution`)
#print axioms URL.ipv4Serializer_isASCII
#print axioms URL.ipv6Serializer_isASCII
#print axioms URL.hostSerializer_isASCII
#print axioms URL.urlPathSerializer_isASCII
#print axioms URL.urlSerializer_isASCII

-- Key spec counterexamples (`URL.Solution`)
#print axioms URL.no_valid_host_bom_ipv4
#print axioms URL.hostParser_bom_ipv4_records_error
#print axioms URL.opaque_empty_host_counterexample
#print axioms URL.urlInvariant_file_empty_path_counterexample
