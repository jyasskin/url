import URL

/-!
Axiom audit for Strategy 1a (`ws-prose-to-lean-natural`).
Every theorem must depend only on standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`, or a subset thereof).
-/

-- Generated spec & termination (`URL.Spec.Generated`)
#print axioms URL.urlStepFull_decreases

-- Host grammar & parser equivalence (`URL.Proofs.HostEquiv`)
#print axioms URL.ipv4Grammar_sound
#print axioms URL.ipv4Grammar_complete
#print axioms URL.ipv4Grammar_unique
#print axioms URL.ipv6Grammar_sound
#print axioms URL.ipv6Grammar_complete
#print axioms URL.ValidIPv6Derivation.render_injective
#print axioms URL.ipv6Grammar_unique
#print axioms URL.hostGrammar_sound
#print axioms URL.hostGrammar_complete
#print axioms URL.hostParser_valid_iff
#print axioms URL.hostGrammar_unique
#print axioms URL.opaqueHostGrammar_sound
#print axioms URL.opaqueHostGrammar_complete
#print axioms URL.opaqueHostParser_valid_iff
#print axioms URL.opaqueHostGrammar_unique

-- Big-step phased decomposition (`URL.Proofs.PhaseParser`)
#print axioms URL.preprocessInputList_errors_nil_iff
#print axioms URL.preprocessInputList_eq_of_errors_nil
#print axioms URL.basicURLParserFull_eq_phasedParser
#print axioms URL.basicURLParserFull_uts_eq_phasedParser

-- Parser invariants (`URL.Proofs.Invariants`)
#print axioms URL.hostParser_valid
#print axioms URL.phasedParserWith_preserves_invariants
#print axioms URL.basicURLParserFull_preserves_invariants
#print axioms URL.basicURLParserFull_uts_preserves_invariants

-- Top-level URL grammar equivalence & unambiguity (`URL.Proofs.Equiv`)
#print axioms URL.ValidURLDerivation.unambiguous
#print axioms URL.phasedParser_sound
#print axioms URL.phasedParser_complete
#print axioms URL.basicURLParserFull_sound
#print axioms URL.basicURLParserFull_complete
#print axioms URL.basicURLParserFull_zero_errors_iff
#print axioms URL.basicURLParserFull_unique_derivation
#print axioms URL.basicURLParser_sound
#print axioms URL.basicURLParser_complete
#print axioms URL.basicURLParser_zero_errors_iff
#print axioms URL.basicURLParserFull_uts_unique_derivation

-- Serializer ASCII preservation (`URL.Proofs.Serializer`)
#print axioms URL.ipv4Serializer_isASCII
#print axioms URL.ipv6Serializer_isASCII
#print axioms URL.hostSerializer_isASCII_of
#print axioms URL.urlPathSerializer_isASCII
#print axioms URL.urlSerializer_isASCII

-- Edge cases & examples (`URL.Proofs.Counterexamples`, `URL.Proofs.Examples`)
#print axioms URL.uts46_satisfiable
#print axioms URL.no_valid_host_bom_ipv4
#print axioms URL.hostParser_bom_ipv4_counterexample
#print axioms URL.urlParser_bom_ipv4_counterexample
#print axioms URL.no_base_rejected_counterexample
#print axioms URL.opaque_empty_host_counterexample
#print axioms URL.urlInvariant_file_empty_path_counterexample
#print axioms URL.exampleUTS46
