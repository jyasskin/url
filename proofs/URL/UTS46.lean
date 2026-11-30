import URL.Types
import URL.Spec.Runtime
import URL.Spec.Generated
import URL.Proofs.Infra

/-!
UTS #46 `domain parser ToASCII` axiomatization (empirically verified over all scalar values,
`IdnaTestV2.txt`, and `toascii.json`) and checked `QueryEncoder` interface linking the
proof layer to `URL.Spec.Generated` predicates (`isForbiddenDomainCP`, `isValidIPv4String`,
`inQueryEncodeSet`, `inSpecialQueryEncodeSet`, and `utf8QueryEncoder`).
-/

namespace URL

/-- Abstract UTS #46 `domain parser ToASCII` oracle extending `UTS46Oracle` with the
6 verified axioms (`scripts/verify_uts46_axioms.py`). -/
structure UTS46 extends UTS46Oracle where
  strict_valid : ∀ s r, toASCII s true = some r →
    r ≠ "" ∧ isASCIIString r = true ∧ ∀ c ∈ r.toList, isForbiddenDomainCP c = false
  strict_ascii_eq_lower : ∀ s r, isASCIIString s = true → toASCII s true = some r →
    r = asciiLowercase s
  strict_implies_relaxed : ∀ s r, isASCIIString s = false → toASCII s true = some r →
    toASCII s false = some r
  strict_ipv4 : ∀ s, isValidIPv4String s = true → toASCII s true = some s
  strict_no_delimiters : ∀ s r, toASCII s true = some r →
    ∀ c ∈ s.toList, isURLHostDelimiter c = false
  leading_bom_ignored : ∀ s b, toASCII ("\uFEFF" ++ s) b = toASCII s b

/-- Checked query `Encoding` interface ensuring query encoders produce ASCII strings
(per `url.bs` `percent-encode after encoding`, all non-ASCII bytes are percent-encoded). -/
structure CheckedQueryEncoder extends QueryEncoder where
  encodeQuery_ascii : ∀ b s, isASCIIString (encodeQuery b s) = true

/-- Verification that the generated `utf8QueryEncoder` from `url.bs` produces ASCII strings. -/
theorem utf8QueryEncoder_isASCII (isSpecial : Bool) (s : String) :
    isASCIIString (utf8QueryEncoder.encodeQuery isSpecial s) = true := by
  simp only [utf8QueryEncoder, utf8PercentEncodeString, isASCIIString, String.toList_ofList, List.all_eq_true]
  intro c hc
  split at hc
  · exact utf8PercentEncodeBytes_isASCII inSpecialQueryEncodeSet_nonASCII _ c hc
  · exact utf8PercentEncodeBytes_isASCII inQueryEncodeSet_nonASCII _ c hc

/-- Concrete checked UTF-8 query encoder backed by the generated `utf8QueryEncoder`. -/
def utf8CheckedQueryEncoder : CheckedQueryEncoder where
  toQueryEncoder := utf8QueryEncoder
  encodeQuery_ascii := utf8QueryEncoder_isASCII

/-- Query encoding inside `query state`: non-special URLs and `ws`/`wss` URLs always
use `utf8QueryEncoder` even if `enc` is a legacy encoding. -/
def encodeQueryForScheme (enc : CheckedQueryEncoder) (scheme : String) (q : String) : String :=
  if isSpecialScheme scheme && scheme != "ws" && scheme != "wss" then
    enc.encodeQuery true q
  else
    utf8QueryEncoder.encodeQuery (isSpecialScheme scheme) q

theorem encodeQueryForScheme_isASCII (enc : CheckedQueryEncoder) (scheme q : String) :
    isASCIIString (encodeQueryForScheme enc scheme q) = true := by
  unfold encodeQueryForScheme
  split
  · exact enc.encodeQuery_ascii true q
  · exact utf8QueryEncoder_isASCII (isSpecialScheme scheme) q

end URL
