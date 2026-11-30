import URL.Spec.UTS46
import URL.Proofs.PercentEncoding

/-!
# UTS #46 and Query Encoder Proofs (`URL/Proofs/UTS46.lean`)
-/

namespace URL

private theorem parseDecimalDigits_cons_aux (acc : Nat) (cs : List Char) :
    cs.foldl (fun a d => a * 10 + (d.toNat - '0'.toNat)) acc =
      acc * 10 ^ cs.length + parseDecimalDigits cs := by
  induction cs generalizing acc with
  | nil => simp [parseDecimalDigits]
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [ih]
    conv => rhs; simp only [parseDecimalDigits]
    rw [ih, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ cs.length), Nat.add_assoc]


theorem isShortestDecimalOctet_nonempty_digits {s : String} (h : isShortestDecimalOctet s = true) :
    s ≠ "" ∧ s.toList.all isAsciiDigit = true ∧ parseDecimalDigits s.toList ≤ 255 ∧
    ¬(s.toList.length ≥ 2 ∧ s.toList.head? = some '0') := by
  unfold isShortestDecimalOctet at h
  cases hm : s.toList with
  | nil => simp [hm] at h
  | cons c cs =>
    rw [hm] at h
    have hne : s ≠ "" := by
      intro heq; rw [heq] at hm; simp at hm
    cases h0 : c == '0' with
    | true =>
      have hc0 : c = '0' := beq_iff_eq.mp h0
      subst hc0
      cases cs with
      | nil =>
        refine ⟨hne, by simp; decide, by simp [parseDecimalDigits], ?_⟩
        simp
      | cons d ds =>
        simp at h
    | false =>
      have hc_ne : c ≠ '0' := fun heq => by subst heq; simp at h0
      cases cs with
      | nil =>
        simp [hc_ne] at h
        exact ⟨hne, by simp [h.1], h.2, by simp⟩
      | cons d ds =>
        simp [hc_ne] at h
        refine ⟨hne, ?_, h.2, ?_⟩
        · simp [h.1.1, h.1.2.1]; exact h.1.2.2
        · simp [hc_ne]

theorem isValidIPv4String_isAscii {s : String} (h : IsValidIPv4String s) :
    isAsciiString s = true := by
  unfold IsValidIPv4String isValidIPv4String strSplitOnChar at h
  cases hsp : splitOnChar '.' s.toList with
  | nil => exact absurd hsp (splitOnChar_nonempty '.' s.toList)
  | cons p1 r1 =>
    cases r1 with
    | nil => simp [hsp] at h
    | cons p2 r2 =>
      cases r2 with
      | nil => simp [hsp] at h
      | cons p3 r3 =>
        cases r3 with
        | nil => simp [hsp] at h
        | cons p4 r4 =>
          cases r4 with
          | cons _ _ => simp [hsp] at h
          | nil =>
            rw [hsp] at h
            simp only [List.map_cons, List.map_nil, Bool.and_eq_true] at h
            have hd1 := (isShortestDecimalOctet_nonempty_digits h.1.1.1).2.1
            have hd2 := (isShortestDecimalOctet_nonempty_digits h.1.1.2).2.1
            have hd3 := (isShortestDecimalOctet_nonempty_digits h.1.2).2.1
            have hd4 := (isShortestDecimalOctet_nonempty_digits h.2).2.1
            simp only [String.toList_ofList, List.all_eq_true] at hd1 hd2 hd3 hd4
            unfold isAsciiString
            apply splitOnChar_all_char (by decide : isAsciiChar '.' = true)
            intro seg hmem
            rw [hsp] at hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            simp only [List.all_eq_true]
            rcases hmem with rfl | rfl | rfl | rfl <;> intro c hc
            · exact isAsciiChar_of_isAsciiDigit (hd1 c hc)
            · exact isAsciiChar_of_isAsciiDigit (hd2 c hc)
            · exact isAsciiChar_of_isAsciiDigit (hd3 c hc)
            · exact isAsciiChar_of_isAsciiDigit (hd4 c hc)


namespace UTS46

theorem strict_empty (u : UTS46) : u.toASCII "" true = none := by
  cases h : u.toASCII "" true with
  | none => rfl
  | some r =>
    have hv := (u.strict_valid h).1
    have hl := u.strict_ascii_eq_lower rfl h
    rw [hl] at hv
    exact absurd rfl hv

theorem strict_bom_empty (u : UTS46) : u.toASCII "\uFEFF" true = none := by
  have h := u.leading_bom_ignored "" true
  have heq : "\uFEFF" ++ "" = "\uFEFF" := by decide
  rw [heq] at h
  rw [h, u.strict_empty]

theorem strict_no_percent_chars {u : UTS46} {s r : String} (h : u.toASCII s true = some r) :
    hasPercentEncodedByte s = false := by
  have hnodelim := u.strict_no_delimiters h
  unfold hasPercentEncodedByte
  suffices hs : ∀ cs : List Char, (∀ c ∈ cs, c ≠ '%') → hasPercentEncodedByteChars cs = false by
    apply hs
    intro c hc heq
    subst heq
    exact absurd (hnodelim '%' hc) (by decide)
  intro cs hnopct
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hnopct c (by simp)
    have hcs := ih (fun x hx => hnopct x (by simp [hx]))
    have hne : (c == '%') = false := beq_false_of_ne hc
    unfold hasPercentEncodedByteChars
    simp [hne, hcs]

theorem strict_domain_bom_equiv (u : UTS46) {s : String}
    (hnopct : hasPercentEncodedByte s = false) (b : Bool) :
    u.toASCII (utf8DecodeWithoutBOM (percentDecodeString s)) b = u.toASCII s b := by
  rw [percentDecodeString_no_pct hnopct]
  cases hlist : s.toList with
  | nil =>
    have hs : s = "" := by rw [← String.ofList_toList (s := s), hlist]
    subst hs
    have hdec : utf8DecodeWithoutBOM (utf8EncodeString "") = "" :=
      utf8DecodeWithoutBOM_utf8EncodeString_no_bom (by simp)
    rw [hdec]
  | cons c rest =>
    by_cases hbom : c = '\uFEFF'
    · subst hbom
      have hs : s = "\uFEFF" ++ String.ofList rest := by
        apply String.toList_inj.mp
        simp [String.toList_append, hlist]
      have hdec : utf8DecodeWithoutBOM (utf8EncodeString s) = String.ofList rest := by
        unfold utf8EncodeString
        rw [hlist]
        exact utf8DecodeWithoutBOM_utf8Encode_bom rest
      rw [hdec, hs, u.leading_bom_ignored]
    · have hdec : utf8DecodeWithoutBOM (utf8EncodeString s) = s := by
        apply utf8DecodeWithoutBOM_utf8EncodeString_no_bom
        rw [hlist]; simp [hbom]
      rw [hdec]

end UTS46

/-! ## `utf8QueryEncoder` (`URL/Spec/UTS46.lean`) -/

/-- Canonical UTF-8 query encoder (`url.bs` lines 597-601, 3097-3103). -/
def utf8QueryEncoder : QueryEncoder where
  encodeQuery isSpecial q :=
    utf8PercentEncode q (if isSpecial then inSpecialQueryEncodeSet else inQueryEncodeSet)
  encode_ascii isSpecial s := by
    apply utf8PercentEncode_isAscii
    intro b hb
    cases isSpecial
    · exact inQueryEncodeSet_gt_7E hb
    · exact inSpecialQueryEncodeSet_gt_7E hb

end URL
