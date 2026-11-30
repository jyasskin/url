import URL

/-!
Axiom audit for Strategy 2b (`ws-lean-to-prose-uniform/lean/`).
Every key theorem must depend only on standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`, or a subset thereof).
-/

-- Percent-encoding & infra AST equivalence (`URL.Proofs.PercentEncoding`)
#print axioms URL.inC0EncodeSet_def
#print axioms URL.inFragmentEncodeSet_def
#print axioms URL.inQueryEncodeSet_def
#print axioms URL.inSpecialQueryEncodeSet_def
#print axioms URL.inPathEncodeSet_def
#print axioms URL.inUserinfoEncodeSet_def
#print axioms URL.percentDecodeBytes_eq_ref
#print axioms URL.utf8DecodeWithoutBOM_percentDecode_of_no_pct

-- Host grammar & parser equivalence (`URL.Proofs.HostBridge`, `URL.Proofs.HostEquiv`)
#print axioms URL.domainParser_eq_ref
#print axioms URL.ipv4Parser_eq_ref
#print axioms URL.ipv6Parser_eq_ref
#print axioms URL.opaqueHostParser_eq_ref
#print axioms URL.hostParser_patched_eq_ref
#print axioms URL.acceptsHostSpec_iff_exists_derivation
#print axioms URL.acceptsOpaqueHostSpec_iff_exists_derivation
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
#print axioms URL.opaqueHostGrammar_sound
#print axioms URL.opaqueHostGrammar_complete
#print axioms URL.opaqueHostParser_valid_iff
#print axioms URL.opaqueHostGrammar_unique
#print axioms URL.hostParser_patched_isSome_iff_acceptsHostSpec
#print axioms URL.hostParser_patched_opaque_iff_acceptsOpaqueHostSpec

-- Parser & setter AST equivalence and phased decomposition (`URL.Proofs.ParserBridge`, `URL.Proofs.PhaseParser`)
#print axioms URL.basicURLParserFullLoopSpec_eq
#print axioms URL.basicURLParserFullWithSpec_none_eq
#print axioms URL.basicURLParserWithSpec_eq
#print axioms URL.basicURLParserFullWithSpec_override_eq
#print axioms URL.applyURLSetterSpec_eq
#print axioms URL.preprocessInputList_errors_nil_iff
#print axioms URL.preprocessInputList_eq_of_errors_nil
#print axioms URL.basicURLParserWith_eq_phasedParserWith
#print axioms URL.basicURLParserWithSpec_eq_phasedParserWith
#print axioms URL.basicURLParser_patched_eq_phasedParser
#print axioms URL.basicURLParser_unmodified_eq_phasedParser
#print axioms URL.basicURLParserFull_no_override

-- Parser invariants (`URL.Proofs.Invariants`)
#print axioms URL.hostParser_valid
#print axioms URL.phasedParserWith_preserves_invariants
#print axioms URL.basicURLParserWith_preserves_invariants
#print axioms URL.basicURLParserWithSpec_preserves_invariants
#print axioms URL.basicURLParser_patched_preserves_invariants
#print axioms URL.basicURLParser_unmodified_preserves_invariants

-- Top-level URL grammar equivalence & Spec AST bridge (`URL.Proofs.Equiv`, `URL.Proofs.SpecBridge`)
#print axioms URL.ValidURLDerivation.unambiguous
#print axioms URL.phasedParser_patched_sound
#print axioms URL.phasedParser_patched_complete
#print axioms URL.basicURLParser_patched_sound
#print axioms URL.basicURLParser_patched_complete
#print axioms URL.basicURLParser_patched_zero_errors_iff
#print axioms URL.basicURLParser_patched_unique_derivation
#print axioms URL.basicURLParserWithSpec_patched_sound
#print axioms URL.basicURLParserWithSpec_patched_complete
#print axioms URL.basicURLParserWithSpec_patched_zero_errors_iff
#print axioms URL.acceptsUrlSpec_true_iff_exists_derivation
#print axioms URL.acceptsUrlSpec_false_iff_exists_derivation
#print axioms URL.basicURLParserWithSpec_patched_zero_errors_iff_acceptsUrlSpec

-- Serializer ASCII preservation (`URL.Proofs.Serializer`)
#print axioms URL.ipv4Serializer_isASCII
#print axioms URL.ipv6Serializer_isASCII
#print axioms URL.hostSerializer_isASCII_of
#print axioms URL.urlPathSerializer_isASCII
#print axioms URL.urlSerializer_isASCII

-- Counterexamples & examples (`URL.Proofs.Counterexamples`, `URL.Proofs.Examples`)
#print axioms URL.uts46_satisfiable
#print axioms URL.no_valid_host_bom_ipv4
#print axioms URL.hostParser_bom_ipv4_counterexample
#print axioms URL.urlParser_bom_ipv4_counterexample
#print axioms URL.unmodified_grammar_no_base_counterexample
#print axioms URL.opaque_empty_host_counterexample
#print axioms URL.urlInvariant_file_empty_path_counterexample
#print axioms URL.exampleUTS46
