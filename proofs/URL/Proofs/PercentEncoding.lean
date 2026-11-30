import URL.Spec.PercentEncoding
import URL.Proofs.Infra

/-!
# Percent-Encoding Proofs (`URL/Proofs/PercentEncoding.lean`)
-/

namespace URL

theorem inC0ControlEncodeSet_gt_7E {b : UInt8} (h : b > 0x7E) :
    inC0ControlEncodeSet b = true := by
  simp [inC0ControlEncodeSet, h]

theorem inFragmentEncodeSet_gt_7E {b : UInt8} (h : b > 0x7E) :
    inFragmentEncodeSet b = true := by
  simp [inFragmentEncodeSet, inC0ControlEncodeSet_gt_7E h]

theorem inQueryEncodeSet_gt_7E {b : UInt8} (h : b > 0x7E) :
    inQueryEncodeSet b = true := by
  simp [inQueryEncodeSet, inC0ControlEncodeSet_gt_7E h]

theorem inSpecialQueryEncodeSet_gt_7E {b : UInt8} (h : b > 0x7E) :
    inSpecialQueryEncodeSet b = true := by
  simp [inSpecialQueryEncodeSet, inQueryEncodeSet_gt_7E h]

theorem inPathEncodeSet_gt_7E {b : UInt8} (h : b > 0x7E) :
    inPathEncodeSet b = true := by
  simp [inPathEncodeSet, inQueryEncodeSet_gt_7E h]

theorem inUserinfoEncodeSet_gt_7E {b : UInt8} (h : b > 0x7E) :
    inUserinfoEncodeSet b = true := by
  simp [inUserinfoEncodeSet, inPathEncodeSet_gt_7E h]

/-! ## Structural characterization of `String.utf8EncodeChar` -/

theorem utf8EncodeChar_spec (c : Char) :
    (c.toNat ≤ 127 ∧ String.utf8EncodeChar c = [UInt8.ofNat c.toNat]) ∨
    (c.toNat > 127 ∧ ∃ b0 bs, String.utf8EncodeChar c = b0 :: bs ∧ ∀ b ∈ b0 :: bs, b ≥ 0x80) := by
  have hc_valid := c.valid
  unfold Nat.isValidChar UInt32.isValidChar at hc_valid
  have hc_lt : c.val.toNat < 0x110000 := by rcases hc_valid with h | ⟨_, h⟩ <;> omega
  unfold String.utf8EncodeChar
  dsimp only
  by_cases h1 : c.val.toNat ≤ 127
  · left; exact ⟨h1, by simp only [h1, ↓reduceIte]; rfl⟩
  · right
    have hgt : c.toNat > 127 := by change c.val.toNat > 127; omega
    refine ⟨hgt, ?_⟩
    by_cases h2 : c.val.toNat ≤ 2047
    · simp only [h1, h2, ↓reduceIte]
      refine ⟨_, _, rfl, ?_⟩
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> change (0x80 : UInt8).toNat ≤ _ <;> simp <;> omega
    · by_cases h3 : c.val.toNat ≤ 65535
      · simp only [h1, h2, h3, ↓reduceIte]
        refine ⟨_, _, rfl, ?_⟩
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> change (0x80 : UInt8).toNat ≤ _ <;> simp <;> omega
      · simp only [h1, h2, h3, ↓reduceIte]
        refine ⟨_, _, rfl, ?_⟩
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> change (0x80 : UInt8).toNat ≤ _ <;> simp <;> omega

theorem utf8EncodeChar_ascii_eq {c : Char} (ha : isAsciiChar c = true) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  have hc_le : c.toNat ≤ 127 := by simpa [isAsciiChar] using ha
  rcases utf8EncodeChar_spec c with ⟨_, h⟩ | ⟨hgt, _⟩
  · exact h
  · omega

theorem utf8EncodeChar_nonascii_ge_80 {c : Char} (hc : c.toNat > 0x7F) :
    ∀ b ∈ String.utf8EncodeChar c, b ≥ 0x80 := by
  rcases utf8EncodeChar_spec c with ⟨hle, _⟩ | ⟨_, b0, bs, heq, hall⟩
  · omega
  · rw [heq]; exact hall

theorem utf8EncodeChar_ne_nil (c : Char) : String.utf8EncodeChar c ≠ [] := by
  rcases utf8EncodeChar_spec c with ⟨_, h⟩ | ⟨_, b0, bs, h, _⟩ <;> simp [h]


theorem utf8PercentEncode_append (a b : String) (pred : UInt8 → Bool) :
    utf8PercentEncode (a ++ b) pred = utf8PercentEncode a pred ++ utf8PercentEncode b pred := by
  unfold utf8PercentEncode utf8EncodeString utf8EncodeChars percentEncodeBytes
  rw [String.toList_append, List.flatMap_append, List.flatMap_append, String.ofList_append]

theorem utf8PercentEncode_cons (c : Char) (cs : List Char) (pred : UInt8 → Bool) :
    utf8PercentEncode (String.ofList (c :: cs)) pred =
      utf8PercentEncodeChar c pred ++ utf8PercentEncode (String.ofList cs) pred := by
  unfold utf8PercentEncode utf8PercentEncodeChar utf8EncodeString utf8EncodeChars percentEncodeBytes
  simp only [String.toList_ofList, List.flatMap_cons, List.flatMap_append, String.ofList_append]

private theorem upperHexDigit_mod_eq (n : Nat) : upperHexDigit n = upperHexDigit (n % 16) := by
  unfold upperHexDigit
  simp

private theorem upperHexDigit_table :
    (List.range 16).all (fun d => isAsciiChar (upperHexDigit d) && upperHexDigit d != '/') = true := by
  decide

private theorem isAsciiChar_upperHexDigit (n : Nat) :
    isAsciiChar (upperHexDigit n) = true := by
  rw [upperHexDigit_mod_eq]
  have hmem : n % 16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt n (by decide))
  have h := List.all_eq_true.mp upperHexDigit_table (n % 16) hmem
  simp only [Bool.and_eq_true] at h
  exact h.1

private theorem upperHexDigit_ne_slash (n : Nat) : upperHexDigit n ≠ '/' := by
  rw [upperHexDigit_mod_eq]
  have hmem : n % 16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt n (by decide))
  have h := List.all_eq_true.mp upperHexDigit_table (n % 16) hmem
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h.2

theorem percentEncodeBytes_isAscii {pred : UInt8 → Bool}
    (hnonascii : ∀ b : UInt8, b > 0x7E → pred b = true) (bs : List UInt8) :
    (percentEncodeBytes pred bs).all isAsciiChar = true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [percentEncodeBytes, List.flatMap_cons, List.all_append, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    split
    · simp only [percentEncodeByteChars, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨by decide, isAsciiChar_upperHexDigit _, isAsciiChar_upperHexDigit _⟩
    · rename_i hnot
      have hle : b.toNat ≤ 0x7E := by
        by_cases hgt : b > 0x7E
        · exact absurd (hnonascii b hgt) hnot
        · change ¬(b.toNat > 0x7E) at hgt; omega
      have hv : Nat.isValidChar b.toNat := by unfold Nat.isValidChar; left; omega
      simp only [List.all_cons, List.all_nil, Bool.and_true, isAsciiChar,
        char_ofNat_toNat_eq hv, decide_eq_true_eq]
      omega

theorem utf8PercentEncode_isAscii {pred : UInt8 → Bool}
    (hnonascii : ∀ b : UInt8, b > 0x7E → pred b = true) (s : String) :
    isAsciiString (utf8PercentEncode s pred) = true := by
  simp only [isAsciiString, utf8PercentEncode, String.toList_ofList]
  exact percentEncodeBytes_isAscii hnonascii (utf8EncodeString s)

theorem utf8PercentEncodeChar_nonempty (c : Char) (pred : UInt8 → Bool) :
    (percentEncodeBytes pred (String.utf8EncodeChar c)) ≠ [] := by
  have hne := utf8EncodeChar_ne_nil c
  cases hbs : String.utf8EncodeChar c with
  | nil => exact absurd hbs hne
  | cons b bs =>
    simp only [percentEncodeBytes, List.flatMap_cons]
    intro heq
    have hhd := (List.append_eq_nil_iff.mp heq).1
    split at hhd <;> simp [percentEncodeByteChars] at hhd

theorem utf8PercentEncode_nonempty {s : String} (hs : s ≠ "") (pred : UInt8 → Bool) :
    utf8PercentEncode s pred ≠ "" := by
  intro heq
  have hlist := congrArg String.toList heq
  simp only [utf8PercentEncode, String.toList_ofList] at hlist
  have hnil : percentEncodeBytes pred (utf8EncodeString s) = [] := by
    rw [hlist]; rfl
  cases hslist : s.toList with
  | nil =>
    apply hs
    rw [← String.ofList_toList (s := s), hslist]
  | cons c cs =>
    simp only [utf8EncodeString, utf8EncodeChars, hslist, List.flatMap_cons,
      percentEncodeBytes, List.flatMap_append, List.append_eq_nil_iff] at hnil
    exact utf8PercentEncodeChar_nonempty c pred hnil.1

theorem percentEncodeBytes_no_slash {pred : UInt8 → Bool} {bs : List UInt8}
    (hno : (0x2F : UInt8) ∉ bs) :
    '/' ∉ percentEncodeBytes pred bs := by
  induction bs with
  | nil => simp [percentEncodeBytes]
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at hno
    simp only [percentEncodeBytes, List.flatMap_cons, List.mem_append, not_or]
    refine ⟨?_, ih hno.2⟩
    split
    · simp only [percentEncodeByteChars, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨by decide, (upperHexDigit_ne_slash _).symm, (upperHexDigit_ne_slash _).symm⟩
    · simp only [List.mem_singleton]
      intro heq
      have hc := congrArg Char.toNat heq
      have hsl : ('/' : Char).toNat = 0x2F := rfl
      have hbl : b.toNat < 256 := b.toBitVec.isLt
      have hv : Nat.isValidChar b.toNat := by unfold Nat.isValidChar; left; omega
      rw [hsl, char_ofNat_toNat_eq hv] at hc
      apply hno.1
      have h2f : (0x2F : UInt8).toNat = 0x2F := rfl
      exact UInt8.toNat_inj.mp (by omega)

theorem utf8EncodeChar_no_slash {c : Char} (hc : c ≠ '/') :
    (0x2F : UInt8) ∉ String.utf8EncodeChar c := by
  rcases utf8EncodeChar_spec c with ⟨h1, heq⟩ | ⟨_, b0, bs, heq, hall⟩
  · rw [heq, List.mem_singleton]
    intro h
    apply hc
    apply Char.toNat_inj.mp
    have h0 := congrArg UInt8.toNat h
    have hto : (UInt8.ofNat c.toNat).toNat = c.toNat := by simp; omega
    rw [hto] at h0
    have h2f : (0x2F : UInt8).toNat = ('/' : Char).toNat := rfl
    omega
  · rw [heq]
    intro hmem
    have hge := hall 0x2F hmem
    revert hge; decide

theorem utf8PercentEncodeChar_no_slash {c : Char} (hc : c ≠ '/') (pred : UInt8 → Bool) :
    '/' ∉ (utf8PercentEncodeChar c pred).toList := by
  simp only [utf8PercentEncodeChar, String.toList_ofList]
  exact percentEncodeBytes_no_slash (utf8EncodeChar_no_slash hc)

/-! ## `URLUnit` preservation under `utf8PercentEncode` -/

private theorem toList_singleton (c : Char) : (String.singleton c).toList = [c] := by
  have h : String.singleton c = "".push c := rfl
  rw [h, String.toList_push]
  simp

theorem utf8PercentEncodeChar_ascii_unencoded {c : Char} (ha : isAsciiChar c = true)
    {pred : UInt8 → Bool} (hp : pred (UInt8.ofNat c.toNat) = false) :
    utf8PercentEncodeChar c pred = String.singleton c := by
  unfold utf8PercentEncodeChar
  rw [utf8EncodeChar_ascii_eq ha]
  simp only [percentEncodeBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    hp, Bool.false_eq_true, ↓reduceIte]
  have hc_le : c.toNat ≤ 127 := by simpa [isAsciiChar] using ha
  have hto : (UInt8.ofNat c.toNat).toNat = c.toNat := by simp; omega
  have hc_eq : Char.ofNat (UInt8.ofNat c.toNat).toNat = c :=
    Char.toNat_inj.mp (by rw [hto]; exact char_ofNat_toNat_eq c.valid)
  rw [hc_eq]
  exact String.toList_inj.mp (by rw [String.toList_ofList, toList_singleton])

private theorem ascii_encode_table_check :
    (List.range 128).all (fun n =>
      let c := Char.ofNat n
      let b := UInt8.ofNat n
      (!isURLCodePoint c || !inC0ControlEncodeSet b) &&
      (!isURLCodePoint c || !inFragmentEncodeSet b) &&
      (!isURLCodePoint c || c == '?' || !inPathEncodeSet b)) = true := by
  decide

private theorem ascii_encode_check_inst {c : Char} (ha : isAsciiChar c = true) :
    let b := UInt8.ofNat c.toNat
    (!isURLCodePoint c || !inC0ControlEncodeSet b) = true ∧
    (!isURLCodePoint c || !inFragmentEncodeSet b) = true ∧
    (!isURLCodePoint c || c == '?' || !inPathEncodeSet b) = true := by
  have hc_le : c.toNat ≤ 127 := by simpa [isAsciiChar] using ha
  have hmem : c.toNat ∈ List.range 128 := List.mem_range.mpr (Nat.lt_succ_of_le hc_le)
  have hall := List.all_eq_true.mp ascii_encode_table_check c.toNat hmem
  have hchar : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
  simp only [hchar, Bool.and_eq_true] at hall
  exact ⟨hall.1.1, hall.1.2, hall.2⟩

theorem inC0ControlEncodeSet_ascii_urlcp {c : Char}
    (ha : isAsciiChar c = true) (hurl : isURLCodePoint c = true) :
    inC0ControlEncodeSet (UInt8.ofNat c.toNat) = false := by
  have h := (ascii_encode_check_inst ha).1
  simpa [hurl] using h

theorem inFragmentEncodeSet_ascii_urlcp {c : Char}
    (ha : isAsciiChar c = true) (hurl : isURLCodePoint c = true) :
    inFragmentEncodeSet (UInt8.ofNat c.toNat) = false := by
  have h := (ascii_encode_check_inst ha).2.1
  simpa [hurl] using h

theorem inPathEncodeSet_ascii_urlcp {c : Char}
    (ha : isAsciiChar c = true) (hurl : isURLCodePoint c = true) (hneq : c ≠ '?') :
    inPathEncodeSet (UInt8.ofNat c.toNat) = false := by
  have h := (ascii_encode_check_inst ha).2.2
  have hq : (c == '?') = false := beq_false_of_ne hneq
  simpa [hurl, hq] using h

theorem utf8PercentEncodeChar_path_ascii {c : Char}
    (ha : isAsciiChar c = true) (hurl : isURLCodePoint c = true) (hneq : c ≠ '?') :
    utf8PercentEncodeChar c inPathEncodeSet = String.singleton c :=
  utf8PercentEncodeChar_ascii_unencoded ha (inPathEncodeSet_ascii_urlcp ha hurl hneq)

theorem utf8PercentEncodeChar_c0_ascii {c : Char}
    (ha : isAsciiChar c = true) (hurl : isURLCodePoint c = true) :
    utf8PercentEncodeChar c inC0ControlEncodeSet = String.singleton c :=
  utf8PercentEncodeChar_ascii_unencoded ha (inC0ControlEncodeSet_ascii_urlcp ha hurl)

theorem utf8PercentEncodeChar_fragment_ascii {c : Char}
    (ha : isAsciiChar c = true) (hurl : isURLCodePoint c = true) :
    utf8PercentEncodeChar c inFragmentEncodeSet = String.singleton c :=
  utf8PercentEncodeChar_ascii_unencoded ha (inFragmentEncodeSet_ascii_urlcp ha hurl)

/-- Characters that can appear in single-dot or double-dot path segments. -/
private def isDotSegChar (c : Char) : Bool :=
  c == '.' || c == '%' || c == '2' || c == 'e' || c == 'E'

private theorem utf8EncodeChar_nonascii_cont (c : Char) (hc : c.toNat > 127) :
    ∃ b0 b1 rest, String.utf8EncodeChar c = b0 :: b1 :: rest ∧
      b0 ≥ 0x80 ∧ 0x80 ≤ b1 ∧ b1 ≤ 0xBF := by
  have hc_valid := c.valid
  unfold Nat.isValidChar UInt32.isValidChar at hc_valid
  have hc_lt : c.val.toNat < 0x110000 := by rcases hc_valid with h | ⟨_, h⟩ <;> omega
  have h1 : ¬(c.val.toNat ≤ 127) := by change ¬(c.toNat ≤ 127); omega
  unfold String.utf8EncodeChar
  dsimp only
  by_cases h2 : c.val.toNat ≤ 2047
  · simp only [h1, h2, ↓reduceIte]
    refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩ <;>
      first
      | (change (0x80 : UInt8).toNat ≤ _; simp; omega)
      | (change _ ≤ (0xBF : UInt8).toNat; simp; omega)
  · by_cases h3 : c.val.toNat ≤ 65535
    · simp only [h1, h2, h3, ↓reduceIte]
      refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩ <;>
        first
        | (change (0x80 : UInt8).toNat ≤ _; simp; omega)
        | (change _ ≤ (0xBF : UInt8).toNat; simp; omega)
    · simp only [h1, h2, h3, ↓reduceIte]
      refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩ <;>
        first
        | (change (0x80 : UInt8).toNat ≤ _; simp; omega)
        | (change _ ≤ (0xBF : UInt8).toNat; simp; omega)

private theorem upperHexDigit_8_11_table :
    (List.range 16).all (fun n => !(decide (8 ≤ n ∧ n ≤ 11)) || !isDotSegChar (upperHexDigit n)) = true := by
  decide

private theorem upperHexDigit_cont_not_dot {n : Nat} (hlo : 8 ≤ n) (hhi : n ≤ 11) :
    isDotSegChar (upperHexDigit n) = false := by
  have h := List.all_eq_true.mp upperHexDigit_8_11_table n (List.mem_range.mpr (by omega))
  simpa [hlo, hhi] using h

private theorem pathEncode_nonascii_has_non_dot {c : Char} (hna : isAsciiChar c = false) :
    ∃ x ∈ (utf8PercentEncodeChar c inPathEncodeSet).toList, isDotSegChar x = false := by
  have hgt : c.toNat > 0x7F := by
    unfold isAsciiChar at hna
    exact Nat.lt_of_not_le (of_decide_eq_false hna)
  obtain ⟨b0, b1, rest, hbs, _, hb1_ge, hb1_le⟩ := utf8EncodeChar_nonascii_cont c hgt
  have h80 : (0x80 : UInt8).toNat = 128 := rfl
  have hbf : (0xBF : UInt8).toNat = 191 := rfl
  have hb1_lo : 128 ≤ b1.toNat := by change (0x80 : UInt8).toNat ≤ b1.toNat at hb1_ge; omega
  have hb1_hi : b1.toNat ≤ 191 := by change b1.toNat ≤ (0xBF : UInt8).toNat at hb1_le; omega
  have hb1_7e : b1 > 0x7E := by change b1.toNat > 0x7E; omega
  have hpred1 : inPathEncodeSet b1 = true := inPathEncodeSet_gt_7E hb1_7e
  have hdiv : 8 ≤ b1.toNat / 16 ∧ b1.toNat / 16 ≤ 11 := by omega
  refine ⟨upperHexDigit (b1.toNat / 16), ?_, upperHexDigit_cont_not_dot hdiv.1 hdiv.2⟩
  simp [utf8PercentEncodeChar, hbs, percentEncodeBytes, hpred1, percentEncodeByteChars]

private theorem hex_urlcp_table :
    (List.range 128).all (fun n =>
      let c := Char.ofNat n
      !isAsciiHexDigit c || (isURLCodePoint c && c != '?')) = true := by
  decide

theorem utf8PercentEncode_path_eq_raw_of_dotChars {us : List URLUnit}
    (hv : ValidURLUnits (fun c => c == '/' || c == '?') us = true)
    (hdot : (utf8PercentEncode (URLUnit.toString us) inPathEncodeSet).toList.all isDotSegChar = true ∨
            (URLUnit.flatten us).all isDotSegChar = true) :
    utf8PercentEncode (URLUnit.toString us) inPathEncodeSet = URLUnit.toString us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at hv
    cases u with
    | char c =>
      have hv1 := hv.1
      simp only [URLUnit.Valid, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
        Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv1
      have hcp := hv1.1.1
      have hneq := hv1.2.2
      have hsplit : URLUnit.toString (URLUnit.char c :: us) =
          String.singleton c ++ URLUnit.toString us := by
        apply String.toList_inj.mp
        rw [String.toList_append, toList_singleton]
        simp [URLUnit.toString, URLUnit.flatten, URLUnit.toChars]
      have hsing_enc : utf8PercentEncode (String.singleton c) inPathEncodeSet =
          utf8PercentEncodeChar c inPathEncodeSet := by
        have hsing : String.singleton c = String.ofList [c] :=
          String.toList_inj.mp (by rw [toList_singleton, String.toList_ofList])
        rw [hsing, utf8PercentEncode_cons]
        have henil : utf8PercentEncode (String.ofList []) inPathEncodeSet = "" := rfl
        rw [henil, String.append_empty]
      have henc : utf8PercentEncode (URLUnit.toString (URLUnit.char c :: us)) inPathEncodeSet =
          utf8PercentEncodeChar c inPathEncodeSet ++
          utf8PercentEncode (URLUnit.toString us) inPathEncodeSet := by
        rw [hsplit, utf8PercentEncode_append, hsing_enc]
      have ha : isAsciiChar c = true := by
        cases hna' : isAsciiChar c with
        | true => rfl
        | false =>
          exfalso
          rcases hdot with hd | hd
          · rw [henc, String.toList_append, List.all_append, Bool.and_eq_true] at hd
            obtain ⟨x, hxmem, hxf⟩ := pathEncode_nonascii_has_non_dot hna'
            rw [List.all_eq_true.mp hd.1 x hxmem] at hxf; contradiction
          · simp only [URLUnit.flatten, List.flatMap_cons, URLUnit.toChars, List.cons_append,
              List.nil_append, List.all_cons, Bool.and_eq_true] at hd
            have hd1 := hd.1
            have hdisj : (((c = '.' ∨ c = '%') ∨ c = '2') ∨ c = 'e') ∨ c = 'E' := by
              simpa [isDotSegChar, Bool.or_eq_true, beq_iff_eq] using hd1
            rcases hdisj with (((rfl | rfl) | rfl) | rfl) | rfl <;> exact absurd hna' (by decide)
      have hsingle := utf8PercentEncodeChar_path_ascii ha hcp hneq
      have hdot_tl : (utf8PercentEncode (URLUnit.toString us) inPathEncodeSet).toList.all isDotSegChar = true ∨
          (URLUnit.flatten us).all isDotSegChar = true := by
        rcases hdot with hd | hd
        · left
          rw [henc, String.toList_append, List.all_append, Bool.and_eq_true] at hd
          exact hd.2
        · right
          simp only [URLUnit.flatten, List.flatMap_cons, URLUnit.toChars, List.cons_append,
            List.nil_append, List.all_cons, Bool.and_eq_true] at hd
          exact hd.2
      rw [henc, hsingle, ih hv.2 hdot_tl, hsplit]
    | pct h1 h2 =>
      have hv1 := hv.1
      simp only [URLUnit.Valid, Bool.and_eq_true] at hv1
      have hsplit : URLUnit.toString (URLUnit.pct h1 h2 :: us) =
          String.ofList ['%', h1, h2] ++ URLUnit.toString us := by
        apply String.toList_inj.mp
        rw [String.toList_append]
        simp [URLUnit.toString, URLUnit.flatten, URLUnit.toChars]
      have hhex_urlcp : ∀ {d : Char}, isAsciiHexDigit d = true →
          isURLCodePoint d = true ∧ d ≠ '?' := by
        intro d hd
        have ha := isAsciiChar_of_isAsciiHexDigit hd
        have hle : d.toNat ≤ 127 := of_decide_eq_true (by simpa [isAsciiChar] using ha)
        have hall := List.all_eq_true.mp hex_urlcp_table d.toNat (List.mem_range.mpr (Nat.lt_succ_of_le hle))
        have hch : Char.ofNat d.toNat = d := Char.toNat_inj.mp (char_ofNat_toNat_eq d.valid)
        simp only [hch, hd, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hall
        exact hall
      have henc_pct : utf8PercentEncode (String.ofList ['%', h1, h2]) inPathEncodeSet =
          String.ofList ['%', h1, h2] := by
        rw [utf8PercentEncode_cons, utf8PercentEncode_cons, utf8PercentEncode_cons]
        have he0 : utf8PercentEncodeChar '%' inPathEncodeSet = "%" := by decide
        have hh1 := hhex_urlcp hv1.1.2
        have hh2 := hhex_urlcp hv1.2
        have he1 := utf8PercentEncodeChar_path_ascii (isAsciiChar_of_isAsciiHexDigit hv1.1.2) hh1.1 hh1.2
        have he2 := utf8PercentEncodeChar_path_ascii (isAsciiChar_of_isAsciiHexDigit hv1.2) hh2.1 hh2.2
        have he3 : utf8PercentEncode (String.ofList []) inPathEncodeSet = "" := rfl
        rw [he0, he1, he2, he3, String.append_empty]
        apply String.toList_inj.mp
        simp [String.toList_append]
      have henc : utf8PercentEncode (URLUnit.toString (URLUnit.pct h1 h2 :: us)) inPathEncodeSet =
          String.ofList ['%', h1, h2] ++ utf8PercentEncode (URLUnit.toString us) inPathEncodeSet := by
        rw [hsplit, utf8PercentEncode_append, henc_pct]
      have hdot_tl : (utf8PercentEncode (URLUnit.toString us) inPathEncodeSet).toList.all isDotSegChar = true ∨
          (URLUnit.flatten us).all isDotSegChar = true := by
        rcases hdot with hd | hd
        · left
          rw [henc, String.toList_append, List.all_append, Bool.and_eq_true] at hd
          exact hd.2
        · right
          simp only [URLUnit.flatten, List.flatMap_cons, URLUnit.toChars, List.cons_append,
            List.nil_append, List.all_cons, Bool.and_eq_true] at hd
          exact hd.2.2.2
      rw [henc, ih hv.2 hdot_tl, hsplit]

private theorem isDotSegChar_ascii_table :
    (List.range 128).all (fun n =>
      let c := Char.ofNat n
      isDotSegChar (asciiLowerChar c) == isDotSegChar c) = true := by
  decide

private theorem isDotSegChar_asciiLowerChar (c : Char) :
    isDotSegChar (asciiLowerChar c) = isDotSegChar c := by
  by_cases ha : isAsciiChar c = true
  · have hc_le : c.toNat ≤ 127 := by simpa [isAsciiChar] using ha
    have hmem : c.toNat ∈ List.range 128 := List.mem_range.mpr (Nat.lt_succ_of_le hc_le)
    have h := List.all_eq_true.mp isDotSegChar_ascii_table c.toNat hmem
    have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
    simpa [hch, beq_iff_eq] using h
  · have hc_gt : c.toNat > 0x7F := by
      simp only [isAsciiChar, decide_eq_true_eq] at ha; omega
    have hu : isAsciiUpperAlpha c = false := by
      simp only [isAsciiUpperAlpha, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right
      change ¬(c.toNat ≤ 'Z'.toNat)
      have : 'Z'.toNat = 90 := rfl; omega
    simp [asciiLowerChar, hu]

private theorem dot_seg_all_chars {s : String}
    (h : isSingleDotSegment s = true ∨ isDoubleDotSegment s = true) :
    s.toList.all isDotSegChar = true := by
  have hlow_all : (asciiLowercase s).toList.all isDotSegChar = s.toList.all isDotSegChar := by
    simp only [asciiLowercase, String.toList_ofList, List.all_map]
    congr 1; funext c; exact isDotSegChar_asciiLowerChar c
  rw [← hlow_all]
  rcases h with h | h
  · simp only [isSingleDotSegment, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | heq
    · decide
    · rw [heq]; decide
  · simp only [isDoubleDotSegment, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((heq | heq) | heq) | heq <;> rw [heq] <;> decide

theorem isSingleDotSegment_utf8PercentEncode_path {us : List URLUnit}
    (hv : ValidURLUnits (fun c => c == '/' || c == '?') us = true) :
    isSingleDotSegment (utf8PercentEncode (URLUnit.toString us) inPathEncodeSet) =
      isSingleDotSegment (URLUnit.toString us) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have hd := dot_seg_all_chars (Or.inl h)
    have heq := utf8PercentEncode_path_eq_raw_of_dotChars hv (Or.inl hd)
    rwa [heq] at h
  · intro h
    have hd := dot_seg_all_chars (Or.inl h)
    have heq := utf8PercentEncode_path_eq_raw_of_dotChars hv (Or.inr (by simpa [URLUnit.toString] using hd))
    rwa [heq]

theorem isDoubleDotSegment_utf8PercentEncode_path {us : List URLUnit}
    (hv : ValidURLUnits (fun c => c == '/' || c == '?') us = true) :
    isDoubleDotSegment (utf8PercentEncode (URLUnit.toString us) inPathEncodeSet) =
      isDoubleDotSegment (URLUnit.toString us) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have hd := dot_seg_all_chars (Or.inr h)
    have heq := utf8PercentEncode_path_eq_raw_of_dotChars hv (Or.inl hd)
    rwa [heq] at h
  · intro h
    have hd := dot_seg_all_chars (Or.inr h)
    have heq := utf8PercentEncode_path_eq_raw_of_dotChars hv (Or.inr (by simpa [URLUnit.toString] using hd))
    rwa [heq]


private theorem utf8EncodeChar_pct_iff {c : Char} :
    (0x25 : UInt8) ∈ String.utf8EncodeChar c ↔ c = '%' := by
  rcases utf8EncodeChar_spec c with ⟨h1, heq⟩ | ⟨hgt, b0, bs, heq, hall⟩
  · rw [heq, List.mem_singleton]
    constructor
    · intro h
      have h0 := congrArg UInt8.toNat h
      have hto : (UInt8.ofNat c.toNat).toNat = c.toNat := by simp; omega
      rw [hto] at h0
      exact Char.toNat_inj.mp h0.symm
    · rintro rfl; decide
  · rw [heq]
    constructor
    · intro h
      exact absurd (hall 0x25 h) (by decide)
    · rintro rfl
      have hle : ('%' : Char).toNat ≤ 127 := by decide
      omega

private theorem percentDecodeBytes_cons_ne {b : UInt8} (hb : b ≠ 0x25) (rest : List UInt8) :
    percentDecodeBytes (b :: rest) = b :: percentDecodeBytes rest := by
  cases rest with
  | nil => simp [percentDecodeBytes]
  | cons b1 r1 =>
    cases r1 with
    | nil => simp [percentDecodeBytes]
    | cons b2 r2 =>
      have hne : (b == 0x25) = false := beq_false_of_ne hb
      simp [percentDecodeBytes, hne]

private theorem percentDecodeBytes_append_no_25 {bs1 bs2 : List UInt8}
    (hno : (0x25 : UInt8) ∉ bs1) :
    percentDecodeBytes (bs1 ++ bs2) = bs1 ++ percentDecodeBytes bs2 := by
  induction bs1 with
  | nil => rfl
  | cons b bs1 ih =>
    simp only [List.mem_cons, not_or] at hno
    rw [List.cons_append, percentDecodeBytes_cons_ne (fun h => hno.1 h.symm), ih hno.2,
      List.cons_append]

private theorem hasPercentEncodedByteChars_tail {c : Char} {cs : List Char}
    (h : hasPercentEncodedByteChars (c :: cs) = false) :
    hasPercentEncodedByteChars cs = false := by
  unfold hasPercentEncodedByteChars at h
  by_cases hp : c = '%'
  · subst hp
    simp only [beq_self_eq_true, ↓reduceIte] at h
    cases cs with
    | nil => rfl
    | cons h1 r1 =>
      cases r1 with
      | nil => exact h
      | cons h2 r2 =>
        dsimp only at h
        split at h
        · contradiction
        · exact h
  · have hne : (c == '%') = false := beq_false_of_ne hp
    simpa [hne] using h

private theorem utf8EncodeChars_head_hex_false {c : Char} {rest : List Char}
    (hnot : isAsciiHexDigit c = false) :
    ∀ b0 bs, utf8EncodeChars (c :: rest) = b0 :: bs →
      isAsciiHexDigit (Char.ofNat b0.toNat) = false := by
  intro b0 bs heq
  simp only [utf8EncodeChars, List.flatMap_cons] at heq
  rcases utf8EncodeChar_spec c with ⟨h1, hc_eq⟩ | ⟨_, b0', bs', hc_eq, hall⟩
  · rw [hc_eq] at heq
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    have hb0 : b0 = UInt8.ofNat c.toNat := heq.1.symm
    subst hb0
    have hto : (UInt8.ofNat c.toNat).toNat = c.toNat := by simp; omega
    have hch : Char.ofNat (UInt8.ofNat c.toNat).toNat = c :=
      Char.toNat_inj.mp (by rw [hto]; exact char_ofNat_toNat_eq c.valid)
    rw [hch]; exact hnot
  · rw [hc_eq] at heq
    simp only [List.cons_append, List.cons.injEq] at heq
    have hb0_eq : b0 = b0' := heq.1.symm
    subst hb0_eq
    have hge : b0 ≥ 0x80 := hall b0 (by simp)
    have hlt : b0.toNat < 256 := b0.toBitVec.isLt
    have hv : Nat.isValidChar b0.toNat := by unfold Nat.isValidChar; left; omega
    have hto : (Char.ofNat b0.toNat).toNat = b0.toNat := char_ofNat_toNat_eq hv
    cases hhex : isAsciiHexDigit (Char.ofNat b0.toNat) with
    | false => rfl
    | true =>
      exfalso
      have ha := isAsciiChar_of_isAsciiHexDigit hhex
      simp only [isAsciiChar, hto, decide_eq_true_eq] at ha
      have h80 : 128 ≤ b0.toNat := hge
      omega

theorem percentDecodeBytes_no_pct :
    ∀ cs : List Char, hasPercentEncodedByteChars cs = false →
      percentDecodeBytes (utf8EncodeChars cs) = utf8EncodeChars cs
  | [], _ => by simp [utf8EncodeChars, percentDecodeBytes]
  | c :: rest, hno => by
    have hno_tl := hasPercentEncodedByteChars_tail hno
    have ih := percentDecodeBytes_no_pct rest hno_tl
    by_cases hpct : c = '%'
    · subst hpct
      have henc_pct : String.utf8EncodeChar '%' = [0x25] := by decide
      have hcons : utf8EncodeChars ('%' :: rest) = 0x25 :: utf8EncodeChars rest := by
        simp [utf8EncodeChars, henc_pct]
      rw [hcons]
      cases rest with
      | nil => simp [utf8EncodeChars, percentDecodeBytes]
      | cons c1 r1 =>
        cases hhex1 : isAsciiHexDigit c1 with
        | false =>
          cases heq1 : utf8EncodeChars (c1 :: r1) with
          | nil =>
            exfalso
            simp only [utf8EncodeChars, List.flatMap_cons] at heq1
            exact utf8EncodeChar_ne_nil c1 (List.append_eq_nil_iff.mp heq1).1
          | cons b1 bs1 =>
            cases bs1 with
            | nil => simp [percentDecodeBytes]
            | cons b2 bs2 =>
              have hnot1 := utf8EncodeChars_head_hex_false hhex1 b1 (b2 :: bs2) heq1
              simp only [percentDecodeBytes, beq_self_eq_true, hnot1, Bool.true_and,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              rw [← heq1, ih]
        | true =>
          have hc1_enc := utf8EncodeChar_ascii_eq (isAsciiChar_of_isAsciiHexDigit hhex1)
          cases r1 with
          | nil =>
            simp [utf8EncodeChars, hc1_enc, percentDecodeBytes]
          | cons c2 r2 =>
            unfold hasPercentEncodedByteChars at hno
            simp only [beq_self_eq_true, ↓reduceIte, hhex1, Bool.true_and] at hno
            have hhex2 : isAsciiHexDigit c2 = false := by
              cases hc2 : isAsciiHexDigit c2 with
              | false => rfl
              | true => simp [hc2] at hno
            cases heq2 : utf8EncodeChars (c2 :: r2) with
            | nil =>
              exfalso
              simp only [utf8EncodeChars, List.flatMap_cons] at heq2
              exact utf8EncodeChar_ne_nil c2 (List.append_eq_nil_iff.mp heq2).1
            | cons b2 bs2 =>
              have hnot2 := utf8EncodeChars_head_hex_false hhex2 b2 bs2 heq2
              have h12 : utf8EncodeChars (c1 :: c2 :: r2) = UInt8.ofNat c1.toNat :: b2 :: bs2 := by
                unfold utf8EncodeChars
                rw [List.flatMap_cons, hc1_enc, List.cons_append, List.nil_append]
                rw [show List.flatMap String.utf8EncodeChar (c2 :: r2) = utf8EncodeChars (c2 :: r2) from rfl, heq2]
              rw [h12]
              simp only [percentDecodeBytes, beq_self_eq_true, hnot2, Bool.true_and,
                Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              rw [← h12, ih]
    · have hno25 : (0x25 : UInt8) ∉ String.utf8EncodeChar c :=
        fun h => hpct (utf8EncodeChar_pct_iff.mp h)
      have hcons : utf8EncodeChars (c :: rest) = String.utf8EncodeChar c ++ utf8EncodeChars rest :=
        List.flatMap_cons
      rw [hcons, percentDecodeBytes_append_no_25 hno25, ih]

theorem percentDecodeString_no_pct {s : String} (hno : hasPercentEncodedByte s = false) :
    percentDecodeString s = utf8EncodeString s :=
  percentDecodeBytes_no_pct s.toList hno

end URL
