import URL.Manual
import URL.Generated
import URL.Proofs.Compat
import URL.Proofs.Infra
import URL.Proofs.SpecBridge

/-!
UTS #46 `domain parser ToASCII` axiomatization (empirically verified over all scalar values,
`IdnaTestV2.txt`, and `toascii.json`) and checked `QueryEncoder` interface linking the
proof layer to `URL.Generated` predicates (`isForbiddenDomainCP`, `isValidIPv4String`,
`inQueryEncodeSet`, `inSpecialQueryEncodeSet`, `percentEncodeAfterEncoding`, and `utf8QueryEncoder`).
-/

namespace URL

/-- Abstract UTS #46 `domain parser ToASCII` oracle extending `UTS46Oracle` with the
6 verified axioms (`scripts/verify_uts46_axioms.py`). Note that under Option B,
`r : Domain` already enforces `r.val.val ≠ ""` (`r.nonEmpty`) and `isASCIIString r.val.val = true`
(`r.val.valid`). -/
structure UTS46 extends UTS46Oracle where
  strict_valid : ∀ s (r : Domain), toASCII s true = some r →
    ∀ c ∈ r.val.val.toList, isForbiddenDomainCP c = false
  strict_ascii_eq_lower : ∀ s (r : Domain), isASCIIString s = true → toASCII s true = some r →
    r.val.val = asciiLowercase s
  strict_implies_relaxed : ∀ s (r : Domain), isASCIIString s = false → toASCII s true = some r →
    toASCII s false = some r.val
  strict_ipv4 : ∀ s, isValidIPv4String s = true →
    ∃ r : Domain, toASCII s true = some r ∧ r.val.val = s
  strict_no_delimiters : ∀ s (r : Domain), toASCII s true = some r →
    ∀ c ∈ s.toList, isURLHostDelimiter c = false
  leading_bom_ignored : ∀ s b, toASCII ("\uFEFF" ++ s) b = toASCII s b

/-- Checked query `Encoding` interface (under Option B, `QueryEncoder.encodeQuery` already
returns `Infra.ASCIIString` by construction). -/
structure CheckedQueryEncoder extends QueryEncoder where
  encodeQuery_ascii : ∀ b s, isASCIIString (encodeQuery b s).val = true :=
    fun b s => (encodeQuery b s).valid

/-- Every WHATWG `Encoding`'s `QueryEncoder` adapter produces ASCII strings. -/
theorem encoding_toQueryEncoder_isASCII (encoding : Encoding.Encoding) (isSpecial : Bool) (s : String) :
    isASCIIString (encoding.toQueryEncoder.encodeQuery isSpecial s).val = true :=
  (encoding.toQueryEncoder.encodeQuery isSpecial s).valid

/-- Concrete checked query encoder for any WHATWG `Encoding`, backed by compiled
`percentEncodeAfterEncoding`. -/
def _root_.Encoding.Encoding.toCheckedQueryEncoder (encoding : Encoding.Encoding) : CheckedQueryEncoder where
  toQueryEncoder := encoding.toQueryEncoder

/-- Verification that the generated `utf8QueryEncoder` from `url.bs` produces ASCII strings. -/
theorem utf8QueryEncoder_isASCII (isSpecial : Bool) (s : String) :
    isASCIIString (utf8QueryEncoder.encodeQuery isSpecial s).val = true :=
  (utf8QueryEncoder.encodeQuery isSpecial s).valid

/-- Concrete checked UTF-8 query encoder backed by the generated `utf8QueryEncoder`. -/
def utf8CheckedQueryEncoder : CheckedQueryEncoder :=
  Encoding.utf8.toCheckedQueryEncoder

/-- Query encoding inside `query state`: non-special URLs and `ws`/`wss` URLs always
use `utf8QueryEncoder` even if `enc` is a legacy encoding. -/
def encodeQueryForScheme (enc : CheckedQueryEncoder) (scheme : Infra.ASCIIString) (q : String) :
    Infra.ASCIIString :=
  if isSpecialScheme scheme && scheme.val != "ws" && scheme.val != "wss" then
    enc.encodeQuery true q
  else
    utf8QueryEncoder.encodeQuery (isSpecialScheme scheme) q

theorem encodeQueryForScheme_isASCII (enc : CheckedQueryEncoder) (scheme : Infra.ASCIIString) (q : String) :
    isASCIIString (encodeQueryForScheme enc scheme q).val = true :=
  (encodeQueryForScheme enc scheme q).valid

end URL
