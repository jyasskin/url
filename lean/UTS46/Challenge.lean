module

public import UTS46.Spec

set_option warn.sorry false

/-!
# Challenge Theorems for Standalone `UTS46` (ADR 0010)

Standalone challenge contract (`sorry` stubs — NOT imported by `UTS46.lean` or `UTS46.Solution`).
Every theorem signature here matches `UTS46.Solution` 1-for-1 and is proved sorry-free in
`UTS46/Proofs/*.lean`.
-/

namespace UTS46

public section

/-- Every `UTS46.toASCII` output (strict or relaxed) is an ASCII string. -/
theorem toASCII_isASCII (domain : String) (beStrict : Bool) (output : String)
    (succeeds : toASCII domain beStrict = some output) :
    Infra.isASCIIString output = true := by
  sorry

/-- Every strict `UTS46.toASCII` output is non-empty (`VerifyDnsLength`). -/
theorem strict_nonempty (domain : String) (output : String)
    (succeeds : toASCII domain true = some output) :
    output ≠ "" := by
  sorry

/-- Every character in a strict `UTS46.toASCII` output is an STD3 host character
    (`-`, `.`, `0`..`9`, or `a`..`z`). -/
theorem strict_std3_chars (domain : String) (output : String)
    (succeeds : toASCII domain true = some output) :
    ∀ char ∈ output.toList, isSTD3HostChar char = true := by
  sorry

/-- No non-composing STD3-disallowed ASCII character (in particular, no URL host delimiter)
    can appear anywhere in an input that succeeds under strict `UTS46.toASCII`. -/
theorem strict_no_nonComposing_input (domain : String) (output : String)
    (succeeds : toASCII domain true = some output) :
    ∀ char ∈ domain.toList, isNonComposingNonSTD3ASCII char = false := by
  sorry

/-- Any ASCII input that succeeds under strict `UTS46.toASCII` equals its ASCII lowercase form. -/
theorem strict_ascii_eq_lower (domain : String) (output : String)
    (domainIsASCII : Infra.isASCIIString domain = true)
    (succeeds : toASCII domain true = some output) :
    output = Infra.asciiLowercase domain := by
  sorry

/-- Strict `UTS46.toASCII` success implies identical relaxed `UTS46.toASCII` output. -/
theorem strict_implies_relaxed (domain : String) (output : String)
    (succeeds : toASCII domain true = some output) :
    toASCII domain false = some output := by
  sorry

/-- Strict `UTS46.toASCII` is idempotent on all succeeding outputs. -/
theorem strict_idempotent (domain : String) (output : String)
    (succeeds : toASCII domain true = some output) :
    toASCII output true = some output := by
  sorry

/-- Any non-empty DNS-length-valid string whose `.`-separated labels consist solely of
    ASCII digits and lowercase ASCII letters (covering all canonical IPv4 addresses)
    is fixed by strict `UTS46.toASCII`. -/
theorem strict_alphanumeric_labels (domain : String)
    (domainNonEmpty : domain ≠ "")
    (domainLengthValid : domain.toList.length ≤ 253)
    (labelsValid : ∀ label ∈ splitDot domain.toList,
      1 ≤ label.length ∧ label.length ≤ 63 ∧
      ∀ char ∈ label, Infra.isASCIIDigit char = true ∨ Infra.isASCIILowerAlpha char = true) :
    toASCII domain true = some domain := by
  sorry

/-- Leading U+FEFF (BOM) is ignored identically in both strict and relaxed `UTS46.toASCII`. -/
theorem leading_bom_ignored (domain : String) (beStrict : Bool) :
    toASCII ("\uFEFF" ++ domain) beStrict = toASCII domain beStrict := by
  sorry

end

end UTS46
