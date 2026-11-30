import URL

open URL

-- Core parser/spec equivalence & AST invariants
#print axioms URL.basicURLParser_patched_sound
#print axioms URL.basicURLParser_patched_complete
#print axioms URL.basicURLParser_patched_zero_errors_iff
#print axioms URL.basicURLParser_patched_unique_derivation
#print axioms URL.ValidURLDerivation.unambiguous

-- Direct spec AST linkage (`#host-writing`, `#url-writing`)
#print axioms URL.hostSpecTree_valid_iff
#print axioms URL.hostSpecTree_unique
#print axioms URL.hostSpecTree_opaque_valid_iff
#print axioms URL.basicURLParser_patched_specTree_iff
#print axioms URL.urlSpecTree_unique

-- Host parser / grammar equivalence
#print axioms URL.hostParser_valid_iff
#print axioms URL.hostGrammar_unique
#print axioms URL.opaqueHostParser_valid_iff
#print axioms URL.opaqueHostGrammar_unique
#print axioms URL.ipv6Grammar_sound
#print axioms URL.ipv6Grammar_complete

-- Phased parser & machine step equivalence (`StateDef` AST)
#print axioms URL.Proofs.ParserSteps.urlStepFull_eq_dispatch
#print axioms URL.Proofs.ParserSteps.urlStep_eq_dispatch
#print axioms URL.basicURLParserWith_eq_phasedParserWith
#print axioms URL.basicURLParser_patched_eq_phasedParser
#print axioms URL.basicURLParser_unmodified_eq_phasedParser
#print axioms URL.preprocessInputList_errors_nil_iff

-- Machine invariants & setter safety
#print axioms URL.basicURLParser_patched_preserves_invariants
#print axioms URL.basicURLParser_unmodified_preserves_invariants
#print axioms URL.basicURLParserFull_no_override
#print axioms URL.basicURLParserFull_preserves_invariants
#print axioms URL.setUsername_preserves_invariants
#print axioms URL.setPassword_preserves_invariants
#print axioms URL.applyURLSetter_preserves_urlInvariant

-- Percent encoding & serializer ASCII safety
#print axioms URL.utf8DecodeWithoutBOM_percentDecode_of_no_pct
#print axioms URL.encodeQueryForScheme_isASCII
#print axioms URL.ipv4Serializer_isASCII
#print axioms URL.ipv6Serializer_isASCII
#print axioms URL.hostSerializer_isASCII_of
#print axioms URL.urlPathSerializer_isASCII
#print axioms URL.urlSerializer_isASCII

-- Counterexamples & spec discrepancy witnesses
#print axioms URL.uts46_satisfiable
#print axioms URL.no_valid_host_bom_ipv4
#print axioms URL.hostParser_bom_ipv4_counterexample
#print axioms URL.urlParser_bom_ipv4_counterexample
#print axioms URL.unmodified_grammar_no_base_counterexample
#print axioms URL.opaque_empty_host_counterexample
#print axioms URL.urlInvariant_file_empty_path_counterexample
