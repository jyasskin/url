import URL.Spec.HostGrammar
import URL.Spec.Dialect

/-!
Verified UTS #46 `DomainOracle` extension (`UTS46`) and `QueryCodec` extension (`QueryEncoder`)
used by `URL.Proofs.*`.
-/

namespace URL.Proofs

open URL.Spec

/-- Abstract UTS #46 `domain parser ToASCII` oracle (`#domain-parser-toascii`)
    equipped with the 6 axioms verified empirically in `scripts/verify_uts46_axioms.py`. -/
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

def UTS46.toOracle (u : UTS46) : DomainOracle :=
  ⟨u.toASCII⟩

/-- Abstract query `Encoding` interface (`#query-state`) guaranteeing ASCII output. -/
structure QueryEncoder where
  encodeQuery : Bool → String → String
  encodeQuery_ascii : ∀ b s, isASCIIString (encodeQuery b s) = true

def QueryEncoder.toCodec (q : QueryEncoder) : QueryCodec :=
  ⟨q.encodeQuery⟩

/-! ## Small `UInt8` / `Char` & Percent-Encode ASCII Lemmas -/

theorem char_toNat_valid (c : Char) :
    c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := by
  have h := c.valid
  simpa only [isValidChar, UInt32.lt_iff_toNat_lt, Char.toNat, UInt32.toNat_ofNat] using h

theorem uint8_ofNat_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.ofNat, UInt8.toNat_ofNat]

theorem char_ofNat_toNat_lt {n : Nat} (h : n < 0xD800 ∨ (0xDFFF < n ∧ n < 0x110000)) :
    (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := by simp [Nat.isValidChar]; omega
  simp [Char.ofNat, hv, Char.ofNatAux]

theorem char_ofNat_uint8_toNat {c : Char} (h : c.toNat ≤ 0x7F) :
    Char.ofNat (UInt8.ofNat c.toNat).toNat = c := by
  rw [show (UInt8.ofNat c.toNat).toNat = c.toNat from by rw [uint8_ofNat_toNat]; omega]
  exact Char.ofNat_toNat c

theorem upperHexDigitChar_isASCII (n : Nat) (hn : n < 16) :
    isASCII (upperHexDigitChar n) = true := by
  unfold upperHexDigitChar isASCII
  simp only [decide_eq_true_eq]
  split
  · have hlt : (0x30 + n) < 0xD800 := by omega
    rw [char_ofNat_toNat_lt (Or.inl hlt)]
    omega
  · have hlt : (0x41 + (n - 10)) < 0xD800 := by omega
    rw [char_ofNat_toNat_lt (Or.inl hlt)]
    omega

theorem percentEncodeByteList_isASCII (b : UInt8) :
    ∀ c ∈ percentEncodeByteList b, isASCII c = true := by
  intro c hc
  simp only [percentEncodeByteList, List.mem_cons, List.not_mem_nil, or_false] at hc
  have h16a : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  have h16b : b.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
  rcases hc with rfl | rfl | rfl
  · decide
  · exact upperHexDigitChar_isASCII _ h16a
  · exact upperHexDigitChar_isASCII _ h16b

theorem utf8PercentEncodeBytes_isASCII {set : UInt8 → Bool}
    (hNonASCII : ∀ b : UInt8, b > 0x7E → set b = true) (bs : List UInt8) :
    ∀ c ∈ utf8PercentEncodeBytes set bs, isASCII c = true := by
  intro c hc
  simp only [utf8PercentEncodeBytes, List.mem_flatMap] at hc
  rcases hc with ⟨b, _, hcb⟩
  simp only [utf8PercentEncodeByte] at hcb
  cases hset : set b
  · rw [hset] at hcb
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hcb
    subst hcb
    have hle : b ≤ 0x7E := by
      cases Decidable.em (b > 0x7E) with
      | inl hgt => have := hNonASCII b hgt; simp [hset] at this
      | inr hng => exact UInt8.not_lt.mp hng
    have hlt : b.toNat ≤ 0x7E := hle
    have hvalid : b.toNat < 0xD800 := by omega
    simp only [isASCII, decide_eq_true_eq]
    rw [char_ofNat_toNat_lt (Or.inl hvalid)]
    omega
  · rw [hset] at hcb
    simp only [↓reduceIte] at hcb
    exact percentEncodeByteList_isASCII b c hcb

theorem inC0ControlEncodeSet_nonASCII (b : UInt8) (h : b > 0x7E) :
    inC0ControlEncodeSet b = true := by
  simp [inC0ControlEncodeSet, h]

theorem inFragmentEncodeSet_nonASCII (b : UInt8) (h : b > 0x7E) :
    inFragmentEncodeSet b = true := by
  simp [inFragmentEncodeSet, inC0ControlEncodeSet, h]

theorem inQueryEncodeSet_nonASCII (b : UInt8) (h : b > 0x7E) :
    inQueryEncodeSet b = true := by
  simp [inQueryEncodeSet, inC0ControlEncodeSet, h]

theorem inSpecialQueryEncodeSet_nonASCII (b : UInt8) (h : b > 0x7E) :
    inSpecialQueryEncodeSet b = true := by
  simp [inSpecialQueryEncodeSet, inQueryEncodeSet, inC0ControlEncodeSet, h]

theorem inPathEncodeSet_nonASCII (b : UInt8) (h : b > 0x7E) :
    inPathEncodeSet b = true := by
  simp [inPathEncodeSet, inQueryEncodeSet, inC0ControlEncodeSet, h]

theorem inUserinfoEncodeSet_nonASCII (b : UInt8) (h : b > 0x7E) :
    inUserinfoEncodeSet b = true := by
  simp [inUserinfoEncodeSet, inPathEncodeSet, inQueryEncodeSet, inC0ControlEncodeSet, h]

theorem utf8PercentEncodeString_eq_ofList (s : String) (set : UInt8 → Bool) :
    utf8PercentEncodeString s set = String.ofList (utf8PercentEncodeList set s.toList) := by
  simp only [utf8PercentEncodeString, percentEncodeAfterEncoding, encodeStepChars,
    utf8PercentEncodeList, utf8PercentEncodeBytes, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Bool.false_and]
  congr 2
  funext b
  cases h : set b <;> simp [utf8PercentEncodeByte, h]

/-- Concrete UTF-8 query encoder (`#query-state`). -/
def utf8QueryEncoder : QueryEncoder where
  encodeQuery isSpecial s :=
    utf8PercentEncodeString s (if isSpecial then inSpecialQueryEncodeSet else inQueryEncodeSet)
  encodeQuery_ascii isSpecial s := by
    rw [utf8PercentEncodeString_eq_ofList]
    simp only [isASCIIString, String.toList_ofList, List.all_eq_true]
    intro c hc
    split at hc
    · exact utf8PercentEncodeBytes_isASCII inSpecialQueryEncodeSet_nonASCII _ c hc
    · exact utf8PercentEncodeBytes_isASCII inQueryEncodeSet_nonASCII _ c hc

theorem encodeQueryForScheme_isASCII (enc : QueryEncoder) (scheme q : String) :
    isASCIIString (encodeQueryForScheme enc.toCodec scheme q) = true := by
  unfold encodeQueryForScheme
  split
  · exact enc.encodeQuery_ascii true q
  · rw [utf8PercentEncodeString_eq_ofList]
    simp only [isASCIIString, String.toList_ofList, List.all_eq_true]
    intro c hc
    split at hc
    · exact utf8PercentEncodeBytes_isASCII inSpecialQueryEncodeSet_nonASCII _ c hc
    · exact utf8PercentEncodeBytes_isASCII inQueryEncodeSet_nonASCII _ c hc

end URL.Proofs
