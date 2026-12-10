module

public import UTS46.Spec
import UTS46.Proofs.Basic
import UTS46.Proofs.Punycode

/-!
# Public Theorem Exports for Standalone `UTS46` (ADR 0010)

Exports the 9 curated public theorems matching `UTS46/Challenge.lean` 1-for-1 while
keeping `UTS46.Proofs.*` private behind the Lean v4.36 `module` boundary.
-/

namespace UTS46

public section

/-- Every `UTS46.toASCII` output (strict or relaxed) is an ASCII string. -/
theorem toASCII_returns_ascii (domain : String) (beStrict : Bool) (output : String)
    (succeeds : toASCII domain beStrict = some output) :
    Infra.isASCIIString output = true :=
  UTS46.Proofs.toASCII_returns_ascii domain beStrict output succeeds

/-- Every strict `UTS46.toASCII` output is non-empty (`VerifyDnsLength`). -/
theorem strict_toASCII_returns_nonempty (domain : String) (output : String)
    (succeeds : toASCII domain true = some output) :
    output ≠ "" :=
  UTS46.Proofs.strict_toASCII_returns_nonempty domain output succeeds

/-- Every character in a strict `UTS46.toASCII` output is an STD3 host character
    (`-`, `.`, `0`..`9`, or `a`..`z`). -/
theorem strict_toASCII_returns_std3_host_chars (domain : String) (output : String)
    (succeeds : toASCII domain true = some output) :
    ∀ char ∈ output.toList, isSTD3HostChar char = true :=
  UTS46.Proofs.strict_toASCII_returns_std3_host_chars domain output succeeds

/-- No non-composing STD3-disallowed ASCII character (in particular, no URL host delimiter)
    can appear anywhere in an input that succeeds under strict `UTS46.toASCII`. -/
theorem strict_toASCII_rejects_non_composing_disallowed_ascii (domain : String) (output : String)
    (succeeds : toASCII domain true = some output) :
    ∀ char ∈ domain.toList, isNonComposingNonSTD3ASCII char = false :=
  UTS46.Proofs.strict_toASCII_rejects_non_composing_disallowed_ascii domain output succeeds

/-- Any ASCII input that succeeds under strict `UTS46.toASCII` equals its ASCII lowercase form. -/
theorem strict_toASCII_lowercases_ascii (domain : String) (output : String)
    (domainIsASCII : Infra.isASCIIString domain = true)
    (succeeds : toASCII domain true = some output) :
    output = Infra.asciiLowercase domain :=
  UTS46.Proofs.strict_toASCII_lowercases_ascii domain output domainIsASCII succeeds

/-- Strict `UTS46.toASCII` success implies identical relaxed `UTS46.toASCII` output. -/
theorem strict_toASCII_matches_relaxed (domain : String) (output : String)
    (succeeds : toASCII domain true = some output) :
    toASCII domain false = some output :=
  UTS46.Proofs.strict_toASCII_matches_relaxed domain output succeeds

/-- Strict `UTS46.toASCII` is idempotent on all succeeding outputs. -/
theorem strict_toASCII_is_idempotent (domain : String) (output : String)
    (succeeds : toASCII domain true = some output) :
    toASCII output true = some output :=
  UTS46.Proofs.strict_toASCII_is_idempotent domain output succeeds

/-- Any non-empty DNS-length-valid string whose `.`-separated labels consist solely of
    ASCII digits and lowercase ASCII letters (covering all canonical IPv4 addresses)
    is fixed by strict `UTS46.toASCII`. -/
theorem strict_toASCII_preserves_alphanumeric_labels (domain : String)
    (domainNonEmpty : domain ≠ "")
    (domainLengthValid : domain.toList.length ≤ 253)
    (labelsValid : ∀ label ∈ splitDot domain.toList,
      1 ≤ label.length ∧ label.length ≤ 63 ∧
      ∀ char ∈ label, Infra.isASCIIDigit char = true ∨ Infra.isASCIILowerAlpha char = true) :
    toASCII domain true = some domain :=
  UTS46.Proofs.strict_toASCII_preserves_alphanumeric_labels domain domainNonEmpty domainLengthValid labelsValid

/-- Leading U+FEFF (BOM) is ignored identically in both strict and relaxed `UTS46.toASCII`. -/
theorem toASCII_ignores_leading_bom (domain : String) (beStrict : Bool) :
    toASCII ("\uFEFF" ++ domain) beStrict = toASCII domain beStrict :=
  UTS46.Proofs.toASCII_ignores_leading_bom domain beStrict

end

end UTS46
