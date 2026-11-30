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

/-- Abstract query `Encoding` interface (`url/url.bs` lines 518–577, 2290, 3078–3120). -/
structure QueryEncoder where
  encodeQuery : Bool → String → String
  encodeQuery_ascii : ∀ b s, isASCIIString (encodeQuery b s) = true

/-- UTF-8 query encoding (`url/url.bs` lines 2264–2265, 3103–3109). -/
def utf8EncodeQuery (isSpecial : Bool) (q : String) : String :=
  utf8PercentEncodeString q (if isSpecial then inSpecialQueryEncodeSet else inQueryEncodeSet)

/-- Schemes that force UTF-8 encoding even when a legacy document encoding is given (`url/url.bs` line 3086). -/
def forceUTF8QuerySchemes : List String := ["ws", "wss"]

/-- Query encoding inside `query state` (`url/url.bs` lines 3082–3110). -/
def encodeQueryForScheme (enc : QueryEncoder) (scheme : String) (q : String) : String :=
  if isSpecialScheme scheme && !forceUTF8QuerySchemes.contains scheme then
    enc.encodeQuery true q
  else
    utf8EncodeQuery (isSpecialScheme scheme) q

end URL
