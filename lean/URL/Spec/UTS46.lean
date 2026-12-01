import URL.Spec.PercentEncoding

/-!
UTS #46 `domain parser ToASCII` axiomatization (empirically verified over all scalar values,
`IdnaTestV2.txt`, and `toascii.json` via `scripts/verify_uts46_axioms.py`) and the abstract
`QueryEncoder` encoding interface.
-/

namespace URL

/-- Abstract UTS #46 `domain parser ToASCII` oracle (`url/url.bs` lines 991–997) with the
6 verified axioms (`scripts/verify_uts46_axioms.py`). -/
structure UTS46 where
  toASCII : String → Bool → Option String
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

/-- Abstract query `Encoding` interface (`url/url.bs` lines 518–578, 2260, 3114–3150).
`encodeQuery isSpecial rawQuery` runs `percent-encode after encoding` with the document encoding
using `special-query percent-encode set` (if `isSpecial`) or `query percent-encode set`.
Per `url/url.bs` line 560, all non-ASCII bytes are always percent-encoded so the result is ASCII. -/
structure QueryEncoder where
  encodeQuery : Bool → String → String
  encodeQuery_ascii : ∀ b s, isASCIIString (encodeQuery b s) = true

/-- Query encoding inside `query state` (`url/url.bs` lines 3114–3150):
non-special URLs and `ws`/`wss` URLs always use UTF-8 even if `enc` is a legacy encoding. -/
def encodeQueryForScheme (utf8Enc enc : QueryEncoder) (scheme : String) (q : String) : String :=
  if isSpecialScheme scheme && scheme != "ws" && scheme != "wss" then
    enc.encodeQuery true q
  else
    utf8Enc.encodeQuery (isSpecialScheme scheme) q

theorem encodeQueryForScheme_isASCII (utf8Enc enc : QueryEncoder) (scheme q : String) :
    isASCIIString (encodeQueryForScheme utf8Enc enc scheme q) = true := by
  unfold encodeQueryForScheme
  split
  · exact enc.encodeQuery_ascii true q
  · exact utf8Enc.encodeQuery_ascii (isSpecialScheme scheme) q

end URL
