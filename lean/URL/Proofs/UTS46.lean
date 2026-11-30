import URL.Spec.UTS46
import URL.Proofs.PercentEncoding

/-!
`utf8QueryEncoder` and ASCII-preservation proofs for `encodeQueryForScheme`.
-/

namespace URL

/-- Concrete UTF-8 query encoder (`url/url.bs` lines 2264–2265, 3103–3109). -/
def utf8QueryEncoder : QueryEncoder where
  encodeQuery isSpecial s := utf8EncodeQuery isSpecial s
  encodeQuery_ascii isSpecial s := by
    simp only [utf8EncodeQuery, utf8PercentEncodeString, isASCIIString, String.toList_ofList,
      List.all_eq_true]
    intro c hc
    split at hc
    · exact utf8PercentEncodeBytes_isASCII inSpecialQueryEncodeSet_nonASCII _ c hc
    · exact utf8PercentEncodeBytes_isASCII inQueryEncodeSet_nonASCII _ c hc

theorem encodeQueryForScheme_isASCII (enc : QueryEncoder) (scheme q : String) :
    isASCIIString (encodeQueryForScheme enc scheme q) = true := by
  unfold encodeQueryForScheme
  split
  · exact enc.encodeQuery_ascii true q
  · exact utf8QueryEncoder.encodeQuery_ascii (isSpecialScheme scheme) q

end URL
