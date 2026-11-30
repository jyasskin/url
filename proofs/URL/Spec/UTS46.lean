import URL.Spec.PercentEncoding

/-!
# IPv4 String Grammar & Abstract UTS #46 / Query Encoder Interfaces (`URL/Spec/UTS46.lean`)

Pure normative definitions for `valid IPv4-address string`, `domain parser ToASCII` (`UTS46`),
and `percent-encode after encoding` (`QueryEncoder`). All lemmas and `utf8QueryEncoder` live in
`URL/Proofs/UTS46.lean`.
-/

namespace URL

/-! ## Shortest decimal octet & `valid IPv4-address string` (`url.bs` lines 1051-1053) -/

/-- Parse a list of ASCII digits in base 10. -/
def parseDecimalDigits : List Char → Nat
  | [] => 0
  | c :: cs => cs.foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) (c.toNat - '0'.toNat)

-- #region valid-ipv4-address-string
/-- Shortest decimal representation of an integer in `[0, 255]`. -/
def isShortestDecimalOctet (s : String) : Bool :=
  match s.toList with
  | [] => false
  | ['0'] => true
  | '0' :: _ => false
  | cs => cs.all isAsciiDigit && (parseDecimalDigits cs ≤ 255)

/-- `valid IPv4-address string` (`url.bs` lines 1051-1053). -/
def isValidIPv4String (s : String) : Bool :=
  match strSplitOnChar '.' s with
  | [p1, p2, p3, p4] =>
    isShortestDecimalOctet p1 && isShortestDecimalOctet p2 &&
    isShortestDecimalOctet p3 && isShortestDecimalOctet p4
  | _ => false

def IsValidIPv4String (s : String) : Prop :=
  isValidIPv4String s = true
-- #endregion valid-ipv4-address-string

/-! ## `UTS46` Oracle Structure (`url.bs` lines 990-998) -/

-- #region domain-parser-toascii
/-- Abstract UTS #46 `domain parser ToASCII` oracle (`url.bs` lines 991-997),
    carrying the 6 verified axioms from `scripts/verify_uts46_axioms.py`. -/
structure UTS46 where
  toASCII : String → Bool → Option String
  strict_valid :
    ∀ {s r}, toASCII s true = some r →
      r ≠ "" ∧ isAsciiString r = true ∧ ∀ c ∈ r.toList, isForbiddenDomainCodePoint c = false
  strict_ascii_eq_lower :
    ∀ {s r}, isAsciiString s = true → toASCII s true = some r → r = asciiLowercase s
  strict_implies_relaxed :
    ∀ {s r}, isAsciiString s = false → toASCII s true = some r → toASCII s false = some r
  strict_ipv4 :
    ∀ {s}, IsValidIPv4String s → toASCII s true = some s
  strict_no_delimiters :
    ∀ {s r}, toASCII s true = some r → ∀ c ∈ s.toList, isURLHostDelimiter c = false
  leading_bom_ignored :
    ∀ s b, toASCII ("\uFEFF" ++ s) b = toASCII s b
-- #endregion domain-parser-toascii

/-! ## `QueryEncoder` Structure (`url.bs` lines 517-587) -/

-- #region percent-encode-after-encoding
/-- Abstract `percent-encode after encoding` interface over `isSpecial` and raw query string
    (`url.bs` lines 517-587, 3092-3118), instantiated by `utf8QueryEncoder` for UTF-8. -/
structure QueryEncoder where
  encodeQuery : Bool → String → String
  encode_ascii : ∀ isSpecial s, isAsciiString (encodeQuery isSpecial s) = true
-- #endregion percent-encode-after-encoding

end URL
