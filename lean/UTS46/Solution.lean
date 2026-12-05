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
theorem toASCII_isASCII (domain : String) (beStrict : Bool) (out : String)
    (h : toASCII domain beStrict = some out) :
    Infra.isASCIIString out = true :=
  UTS46.Proofs.toASCII_isASCII domain beStrict out h

/-- Every strict `UTS46.toASCII` output is non-empty (`VerifyDnsLength`). -/
theorem strict_nonempty (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    out ≠ "" :=
  UTS46.Proofs.strict_nonempty domain out h

/-- Every character in a strict `UTS46.toASCII` output is an STD3 host character
    (`-`, `.`, `0`..`9`, or `a`..`z`). -/
theorem strict_std3_chars (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    ∀ c ∈ out.toList, isSTD3HostChar c = true :=
  UTS46.Proofs.strict_std3_chars domain out h

/-- No non-composing STD3-disallowed ASCII character (in particular, no URL host delimiter)
    can appear anywhere in an input that succeeds under strict `UTS46.toASCII`. -/
theorem strict_no_nonComposing_input (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    ∀ c ∈ domain.toList, isNonComposingNonSTD3ASCII c = false :=
  UTS46.Proofs.strict_no_nonComposing_input domain out h

/-- Any ASCII input that succeeds under strict `UTS46.toASCII` equals its ASCII lowercase form. -/
theorem strict_ascii_eq_lower (domain : String) (out : String)
    (hasc : Infra.isASCIIString domain = true) (h : toASCII domain true = some out) :
    out = Infra.asciiLowercase domain :=
  UTS46.Proofs.strict_ascii_eq_lower domain out hasc h

/-- Strict `UTS46.toASCII` success implies identical relaxed `UTS46.toASCII` output. -/
theorem strict_implies_relaxed (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    toASCII domain false = some out :=
  UTS46.Proofs.strict_implies_relaxed domain out h

/-- Strict `UTS46.toASCII` is idempotent on all succeeding outputs. -/
theorem strict_idempotent (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    toASCII out true = some out :=
  UTS46.Proofs.strict_idempotent domain out h

/-- Any non-empty DNS-length-valid string whose `.`-separated labels consist solely of
    ASCII digits and lowercase ASCII letters (covering all canonical IPv4 addresses)
    is fixed by strict `UTS46.toASCII`. -/
theorem strict_ipv4 (domain : String)
    (hnonempty : domain ≠ "")
    (hlen : domain.toList.length ≤ 253)
    (hlabels : ∀ lbl ∈ splitDot domain.toList,
      1 ≤ lbl.length ∧ lbl.length ≤ 63 ∧
      ∀ c ∈ lbl, Infra.isASCIIDigit c = true ∨ Infra.isASCIILowerAlpha c = true) :
    toASCII domain true = some domain :=
  UTS46.Proofs.strict_ipv4 domain hnonempty hlen hlabels

/-- Leading U+FEFF (BOM) is ignored identically in both strict and relaxed `UTS46.toASCII`. -/
theorem leading_bom_ignored (domain : String) (beStrict : Bool) :
    toASCII ("\uFEFF" ++ domain) beStrict = toASCII domain beStrict :=
  UTS46.Proofs.leading_bom_ignored domain beStrict

end

end UTS46
