import URL

/-!
# Axiom Verification for All Main Theorems (`VerifyAxioms.lean`)

Verifies via `#print axioms` that every theorem in the project depends solely on the
standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) plus explicit
function/structure parameters (`UTS46`, `QueryEncoder`), with zero `sorryAx`,
`native_decide`, or `Lean.trustCompiler`.
-/

-- Host grammar & equivalence
#print axioms URL.ValidHostDerivation.unambiguous
#print axioms URL.ValidOpaqueHostDerivation.unambiguous
#print axioms URL.hostParser_patched_sound
#print axioms URL.hostParser_patched_complete
#print axioms URL.hostParser_patched_zero_errors_iff
#print axioms URL.opaqueHostParser_sound
#print axioms URL.opaqueHostParser_complete
#print axioms URL.opaqueHostParser_zero_errors_iff_nonempty
#print axioms URL.hostParser_patched_opaque_sound
#print axioms URL.hostParser_patched_opaque_or_ipv6_complete
#print axioms URL.hostParser_patched_opaque_empty

-- URL invariants, setters & full parser override consistency
#print axioms URL.basicURLParserCore_preserves_invariants
#print axioms URL.basicURLParser_preserves_invariants
#print axioms URL.basicURLParser_unmodified_preserves_invariants
#print axioms URL.basicURLParserFull_no_override
#print axioms URL.basicURLParserFull_preserves_invariants
#print axioms URL.setUsername_preserves_invariants
#print axioms URL.setPassword_preserves_invariants
#print axioms URL.setHrefAttr_preserves_invariants
#print axioms URL.setHrefAttr_eq_basicURLParser

-- URL grammar & equivalence
#print axioms URL.ValidURLDerivation.unambiguous
#print axioms URL.basicURLParser_patched_sound
#print axioms URL.basicURLParser_patched_complete
#print axioms URL.basicURLParser_patched_zero_errors_iff
#print axioms URL.basicURLParser_patched_unique_derivation

-- Counterexamples & specification gap witnesses
#print axioms URL.counterexample_bom_hostParser_unmodified
#print axioms URL.counterexample_bom_hostParser_patched
#print axioms URL.counterexample_bom_no_host_derivation
#print axioms URL.counterexample_bom_url_unmodified
#print axioms URL.counterexample_bom_url_patched
#print axioms URL.counterexample_bom_no_url_derivation
#print axioms URL.counterexample_unmodified_grammar_accepts_empty
#print axioms URL.counterexample_unmodified_grammar_accepts_frag
#print axioms URL.counterexample_unmodified_grammar_accepts_slash_a
#print axioms URL.counterexample_unmodified_parser_rejects_empty
#print axioms URL.counterexample_unmodified_parser_rejects_frag
#print axioms URL.counterexample_unmodified_parser_rejects_slash_a
#print axioms URL.counterexample_patched_no_derivation_empty
#print axioms URL.counterexample_patched_no_derivation_frag
#print axioms URL.counterexample_patched_no_derivation_slash_a
#print axioms URL.counterexample_empty_opaque_host_unmodified
#print axioms URL.counterexample_empty_opaque_host_no_derivation
#print axioms URL.counterexample_invalidFileBase_satisfies_other_invariants
#print axioms URL.counterexample_invalidFileBase_violates_URLInvariant
#print axioms URL.counterexample_invalidFileBase_no_path0

-- Checked UTS #46 adapter & Windows drive letter examples
#print axioms URL.mkCheckedUTS46
#print axioms URL.examplesUTS46
#print axioms URL.example_windows_drive_c_colon
#print axioms URL.example_windows_drive_c_colon_slash
#print axioms URL.example_windows_drive_c_colon_a

-- Clean restructured grammar bijection & equivalence
#print axioms URL.cleanToThreeWaySeg_threeWayToCleanSeg
#print axioms URL.threeWayToCleanSeg_cleanToThreeWaySeg
#print axioms URL.minimalToClean_cleanToMinimal
#print axioms URL.cleanToMinimal_minimalToClean
#print axioms URL.CleanURLDerivation.unambiguous
#print axioms URL.basicURLParser_patched_zero_errors_iff_clean
