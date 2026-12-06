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
theorem toASCII_isASCII (domain : String) (beStrict : Bool) (out : String)
    (h : toASCII domain beStrict = some out) :
    Infra.isASCIIString out = true := by
  sorry

/-- Every strict `UTS46.toASCII` output is non-empty (`VerifyDnsLength`). -/
theorem strict_nonempty (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    out ≠ "" := by
  sorry

/-- Every character in a strict `UTS46.toASCII` output is an STD3 host character
    (`-`, `.`, `0`..`9`, or `a`..`z`). -/
theorem strict_std3_chars (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    ∀ c ∈ out.toList, isSTD3HostChar c = true := by
  sorry

/-- No non-composing STD3-disallowed ASCII character (in particular, no URL host delimiter)
    can appear anywhere in an input that succeeds under strict `UTS46.toASCII`. -/
theorem strict_no_nonComposing_input (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    ∀ c ∈ domain.toList, isNonComposingNonSTD3ASCII c = false := by
  sorry

/-- Any ASCII input that succeeds under strict `UTS46.toASCII` equals its ASCII lowercase form. -/
theorem strict_ascii_eq_lower (domain : String) (out : String)
    (hasc : Infra.isASCIIString domain = true) (h : toASCII domain true = some out) :
    out = Infra.asciiLowercase domain := by
  sorry

/-- Strict `UTS46.toASCII` success implies identical relaxed `UTS46.toASCII` output. -/
theorem strict_implies_relaxed (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    toASCII domain false = some out := by
  sorry

/-- Strict `UTS46.toASCII` is idempotent on all succeeding outputs. -/
theorem strict_idempotent (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    toASCII out true = some out := by
  sorry

/-- Any non-empty DNS-length-valid string whose `.`-separated labels consist solely of
    ASCII digits and lowercase ASCII letters (covering all canonical IPv4 addresses)
    is fixed by strict `UTS46.toASCII`. -/
theorem strict_ipv4 (domain : String)
    (hnonempty : domain ≠ "")
    (hlen : domain.toList.length ≤ 253)
    (hlabels : ∀ lbl ∈ splitDot domain.toList,
      1 ≤ lbl.length ∧ lbl.length ≤ 63 ∧
      ∀ c ∈ lbl, Infra.isASCIIDigit c = true ∨ Infra.isASCIILowerAlpha c = true) :
    toASCII domain true = some domain := by
  sorry

/-- Leading U+FEFF (BOM) is ignored identically in both strict and relaxed `UTS46.toASCII`. -/
theorem leading_bom_ignored (domain : String) (beStrict : Bool) :
    toASCII ("\uFEFF" ++ domain) beStrict = toASCII domain beStrict := by
  sorry

end

end UTS46
