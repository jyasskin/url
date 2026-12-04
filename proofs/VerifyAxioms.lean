import URL

/-!
Axiom audit for the Bikeshed-to-Lean WHATWG URL proof suite (`bikeshed2lean/url`).
Every key theorem must depend only on standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`, or a subset thereof).
-/

-- Spec-bridge & compiled grammar equivalences (`URL.Proofs.SpecBridge`)
#print axioms URL.percentDecodeBytes_eq_clean
#print axioms URL.utf8PercentEncodeSpec_eq
#print axioms URL.utf8PercentEncodeScalar_eq
#print axioms URL.percentEncodeAfterEncoding_isASCII
#print axioms URL.utf8QueryEncoder_encodeQuery_eq
#print axioms URL.isURLUnitsList_eq_parseURLUnitsList_isSome
#print axioms URL.ipv4Parser_eq_clean
#print axioms URL.ipv6Parser_eq_clean
#print axioms URL.opaqueHostParser_eq_clean
#print axioms URL.validDomainString_iff
#print axioms URL.validIPv4AddressString_iff
#print axioms URL.validIPv6AddressString_iff
#print axioms URL.validHostString_iff
#print axioms URL.validOpaqueHostString_iff
#print axioms URL.validURLString_iff

-- Host grammar & parser equivalence (`URL.Proofs.HostEquiv`)
#print axioms URL.ValidIPv4Derivation.render_injective
#print axioms URL.ipv4Grammar_sound
#print axioms URL.ipv4Grammar_complete
#print axioms URL.ValidIPv6Derivation.render_injective
#print axioms URL.ipv6Grammar_sound
#print axioms URL.ipv6Grammar_complete
#print axioms URL.hostGrammar_sound
#print axioms URL.hostGrammar_complete
#print axioms URL.hostParser_valid_iff
#print axioms URL.hostGrammar_unique
#print axioms URL.hostParser_patched_zero_errors_iff_validHostString
#print axioms URL.opaqueHostGrammar_sound
#print axioms URL.opaqueHostGrammar_complete
#print axioms URL.opaqueHostParser_valid_iff
#print axioms URL.opaqueHostGrammar_unique
#print axioms URL.opaqueHostParser_zero_errors_iff_validOpaqueHostString

-- State-indexed parser invariants & URL attribute setters (`URL.Proofs.StateInvariants`)
#print axioms URL.urlMachineInvWitness
#print axioms URL.basicURLParserFullWith_post_invariant
#print axioms URL.basicURLParserFull_post_invariant
#print axioms URL.setHref
#print axioms URL.setProtocol
#print axioms URL.setHost
#print axioms URL.setHostname
#print axioms URL.setPort
#print axioms URL.setPathname
#print axioms URL.setSearch
#print axioms URL.setHash

-- Big-step phased decomposition equivalence & termination (`URL.Generated`, `URL.Proofs.Termination`, `URL.Proofs.PhaseParser`)
#print axioms URL.basicURLParserFullWith_progress
#print axioms URL.basicURLParserFullWith
#print axioms URL.basicURLParserFull
#print axioms URL.dispatch_matches_clean
#print axioms URL.preprocessInputList_errors_nil_iff
#print axioms URL.preprocessInputList_eq_of_errors_nil
#print axioms URL.basicURLParserWith_eq_phasedParserWith
#print axioms URL.basicURLParser_patched_eq_phasedParser
#print axioms URL.basicURLParserFull_no_override

-- Parser invariants (`URL.Proofs.Invariants`)
#print axioms URL.hostParser_patched_valid
#print axioms URL.phasedParserWith_preserves_invariants
#print axioms URL.basicURLParserWith_preserves_invariants
#print axioms URL.basicURLParser_patched_preserves_invariants
#print axioms URL.basicURLParserFull_preserves_invariants

-- Top-level URL grammar equivalence & unambiguity (`URL.Proofs.Equiv`)
#print axioms URL.ValidURLDerivation.unambiguous
#print axioms URL.phasedParser_patched_sound
#print axioms URL.phasedParser_patched_complete
#print axioms URL.basicURLParser_patched_sound
#print axioms URL.basicURLParser_patched_complete
#print axioms URL.basicURLParser_patched_zero_errors_iff
#print axioms URL.basicURLParser_patched_zero_errors_iff_validURLString
#print axioms URL.basicURLParser_patched_unique_derivation
#print axioms URL.basicURLParserFull_sound
#print axioms URL.basicURLParserFull_complete
#print axioms URL.basicURLParserFull_zero_errors_iff
#print axioms URL.basicURLParserFull_zero_errors_iff_validURLString
#print axioms URL.basicURLParserFull_unique_derivation

-- Serializer ASCII preservation (`URL.Proofs.Serializer`)
#print axioms URL.ipv4Serializer_isASCII
#print axioms URL.ipv6Serializer_isASCII
#print axioms URL.hostSerializer_isASCII
#print axioms URL.urlPathSerializer_isASCII
#print axioms URL.urlSerializer_isASCII

-- Counterexamples & examples (`URL.Proofs.Counterexamples`, `URL.Proofs.Examples`)
#print axioms URL.uts46_satisfiable
#print axioms URL.basicURLParser_unmodified_eq_phasedParser
#print axioms URL.no_valid_host_bom_ipv4
#print axioms URL.hostParser_bom_ipv4_records_error
#print axioms URL.urlParser_bom_ipv4_records_error
#print axioms URL.unmodified_grammar_no_base_counterexample
#print axioms URL.opaque_empty_host_counterexample
#print axioms URL.urlInvariant_file_empty_path_counterexample
#print axioms URL.exampleUTS46
