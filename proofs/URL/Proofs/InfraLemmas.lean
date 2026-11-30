import URL.Types
import URL.Infra
import URL.Spec.Generated
import URL.UTS46

namespace URL

/-! ## Basic Char, List, String, Option, and Numeric Lemmas -/

theorem string_ext_list {s₁ s₂ : String} (h : s₁.toList = s₂.toList) : s₁ = s₂ :=
  String.ext h

theorem beq_false_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false :=
  Bool.eq_false_iff.mpr (fun heq => h (eq_of_beq heq))

theorem eq_nil_of_append_eq_nil_prefix {α : Type} {l₁ l₂ : List α}
    (hpref : ∃ extra, l₂ = l₁ ++ extra) (hnil : l₂ = []) : l₁ = [] := by
  rcases hpref with ⟨extra, rfl⟩
  exact (List.append_eq_nil_iff.mp hnil).1

theorem list_getElem_of_append {α : Type} {cs pre post : List α} {x : α}
    (h : cs = pre ++ x :: post) (hptr : pre.length < cs.length) :
    cs[pre.length] = x := by
  subst h
  simp [List.getElem_append_right]

theorem list_getElem_of_append_at {α : Type} {cs pre post : List α} {x : α} {i : Nat}
    (h : cs = pre ++ x :: post) (hi : i = pre.length) (hptr : i < cs.length) :
    cs[i] = x := by
  subst hi
  exact list_getElem_of_append h hptr

theorem dropLast_append_of_getLast?_eq {α : Type} :
    ∀ {xs : List α} {a : α}, xs.getLast? = some a → xs.dropLast ++ [a] = xs
  | [], _, h => by simp at h
  | [x], a, h => by simp at h; subst h; rfl
  | x :: y :: rest, a, h => by
      simp only [List.getLast?_cons_cons] at h
      simp [List.dropLast, dropLast_append_of_getLast?_eq h]

theorem char_toNat_valid (c : Char) :
    c.toNat < 0xD800 ∨ (0xE000 ≤ c.toNat ∧ c.toNat ≤ 0x10FFFF) := by
  have hv := c.valid
  unfold Char.toNat
  simp only [UInt32.isValidChar, Nat.isValidChar] at hv
  omega

theorem uint8_ofNat_toNat (b : UInt8) : b.toNat < 256 := b.toNat_lt

private theorem toUInt8_toNat_of_lt {n : Nat} (hn : n < 256) : n.toUInt8.toNat = n := by
  rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem char_ofNat_toNat_lt {n : Nat} (hn : n < 0xD800 ∨ (0xE000 ≤ n ∧ n ≤ 0x10FFFF)) :
    (Char.ofNat n).toNat = n := by
  have hval : n.isValidChar := by
    rcases hn with h | ⟨h1, h2⟩ <;> simp [Nat.isValidChar] <;> omega
  simp only [Char.ofNat, hval, ↓reduceDIte, Char.toNat, Char.ofNatAux, UInt32.toNat,
    BitVec.toNat_ofNatLT]

theorem char_ofNat_uint8_toNat {c : Char} (hc : c.toNat ≤ 0x7F) :
    Char.ofNat (UInt8.ofNat c.toNat).toNat = c := by
  have hmod : (UInt8.ofNat c.toNat).toNat = c.toNat := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 8)]
  rw [hmod]
  apply Char.toNat_inj.mp
  exact char_ofNat_toNat_lt (Or.inl (by omega))

theorem asciiDigit_bounds {c : Char} (h : isASCIIDigit c = true) :
    0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 := by
  simp only [isASCIIDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem decDigitVal_ge_1 {c : Char} (hc : isASCIIDigit c = true) (hne : c ≠ '0') :
    1 ≤ decDigitVal c := by
  have hb := asciiDigit_bounds hc
  have hneNat : c.toNat ≠ 0x30 := fun heq => hne (Char.toNat_inj.mp (by rw [heq]; rfl))
  unfold decDigitVal
  simp only [hc, ↓reduceIte]
  omega

theorem parseDecNatList_foldl_ge (cs : List Char) (acc : Nat) :
    acc * 10 ^ cs.length ≤ cs.foldl (fun a c => a * 10 + decDigitVal c) acc := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 : acc * 10 ≤ acc * 10 + decDigitVal c := by omega
      have h2 := Nat.le_trans (Nat.mul_le_mul_right (10 ^ cs.length) h1) (ih (acc * 10 + decDigitVal c))
      rw [Nat.pow_succ', ← Nat.mul_assoc]
      exact h2

theorem decDigitVal_lt_10 {c : Char} (hc : isASCIIDigit c = true) : decDigitVal c < 10 := by
  have hb := asciiDigit_bounds hc
  unfold decDigitVal
  simp only [hc, ↓reduceIte]
  omega

theorem parseDecNatList_foldl_lt (cs : List Char) (h : cs.all isASCIIDigit = true) (acc : Nat) :
    cs.foldl (fun a c => a * 10 + decDigitVal c) acc < (acc + 1) * 10 ^ cs.length := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true, List.foldl_cons, List.length_cons] at h ⊢
      have hc := decDigitVal_lt_10 h.1
      have hlt := ih h.2 (acc * 10 + decDigitVal c)
      have h1 : acc * 10 + decDigitVal c + 1 ≤ (acc + 1) * 10 := by omega
      have hmul := Nat.mul_le_mul_right (10 ^ cs.length) h1
      rw [Nat.pow_succ', ← Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le hlt hmul

private theorem decDigitChar_bounds {n : Nat} (hn : n < 10) :
    isASCIIDigit (Char.ofNat (0x30 + n)) = true := by
  have hlt : 0x30 + n < 0xD800 := by omega
  simp [isASCIIDigit, char_ofNat_toNat_lt (Or.inl hlt)]
  omega

private theorem natToDecPosList_all_digits (n : Nat) :
    (natToDecPosList n).all isASCIIDigit = true := by
  match n with
  | 0 => simp [natToDecPosList]
  | k + 1 =>
      rw [natToDecPosList.eq_2]
      have hlt : (k + 1) % 10 < 10 := Nat.mod_lt (k + 1) (by omega)
      have ih := natToDecPosList_all_digits ((k + 1) / 10)
      simp [List.all_append, ih, decDigitChar_bounds hlt]
termination_by n

private theorem natToDecPosList_props : ∀ (k : Nat), k > 0 →
    natToDecPosList k ≠ [] ∧
      ((natToDecPosList k).length == 1 || (natToDecPosList k).head? != some '0') = true
  | 0, hk => by omega
  | k + 1, _ => by
      rw [natToDecPosList.eq_2]
      by_cases hk10 : (k + 1) / 10 = 0
      · have h0 : natToDecPosList ((k + 1) / 10) = [] := by rw [hk10]; exact natToDecPosList.eq_1
        simp [h0]
      · have hkpos : (k + 1) / 10 > 0 := Nat.pos_of_ne_zero hk10
        have ih := natToDecPosList_props ((k + 1) / 10) hkpos
        refine ⟨by simp, ?_⟩
        cases hd : natToDecPosList ((k + 1) / 10) with
        | nil => exact False.elim (ih.1 hd)
        | cons d ds =>
            have hhead := ih.2
            rw [hd] at hhead
            cases ds with
            | nil =>
                have hd_ne : d ≠ '0' := by
                  cases hq : (k + 1) / 10 with
                  | zero => omega
                  | succ m =>
                      rw [hq, natToDecPosList.eq_2] at hd
                      have hq0 : (m + 1) / 10 = 0 := by
                        rcases Nat.eq_zero_or_pos ((m + 1) / 10) with hzero | hpos
                        · exact hzero
                        · exfalso
                          have hne := (natToDecPosList_props ((m + 1) / 10) hpos).1
                          cases h2 : natToDecPosList ((m + 1) / 10) with
                          | nil => exact hne h2
                          | cons _ _ =>
                              have hl := congrArg List.length hd
                              rw [h2] at hl
                              simp at hl
                      have hnil : natToDecPosList ((m + 1) / 10) = [] := by
                        rw [hq0]; exact natToDecPosList.eq_1
                      simp only [hnil, List.nil_append, List.cons.injEq, and_true] at hd
                      subst hd
                      intro heq
                      have hne_m := congrArg Char.toNat heq
                      have hmod_lt : (m + 1) % 10 < 10 := Nat.mod_lt _ (by omega)
                      rw [char_ofNat_toNat_lt (Or.inl (by omega))] at hne_m
                      have hc0 : ('0').toNat = 0x30 := rfl
                      have hm_lt10 : m + 1 < 10 := by omega
                      have hm_mod : (m + 1) % 10 = m + 1 := Nat.mod_eq_of_lt hm_lt10
                      omega
                simp [hd_ne]
            | cons d2 ds2 =>
                simp only [List.length_cons, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hhead
                rcases hhead with h1 | h0
                · omega
                · simp only [List.head?_cons, Option.some.injEq] at h0
                  simp only [List.cons_append, List.length_cons, List.head?_cons, beq_iff_eq,
                    Bool.or_eq_true, bne_iff_ne, ne_eq, Option.some.injEq]
                  exact Or.inr h0

theorem natToDecList_props (n : Nat) :
    natToDecList n ≠ [] ∧ (natToDecList n).all isASCIIDigit = true ∧
      ((natToDecList n).length == 1 || (natToDecList n).head? != some '0') = true := by
  unfold natToDecList
  split
  · simp; decide
  · next hnz =>
    have hn : n > 0 := by
      have : n ≠ 0 := fun h0 => hnz (beq_iff_eq.mpr h0)
      omega
    have hp := natToDecPosList_props n hn
    exact ⟨hp.1, natToDecPosList_all_digits n, hp.2⟩

private theorem lowerHexDigitChar_bounds {n : Nat} (hn : n < 16) :
    isASCIIHexDigit (lowerHexDigitChar n) = true := by
  unfold lowerHexDigitChar isASCIIHexDigit isASCIIDigit
  have hmod : n % 16 = n := Nat.mod_eq_of_lt hn
  rw [hmod]
  dsimp only
  split
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; left
    rw [char_ofNat_toNat_lt (Or.inl (by omega))]
    omega
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right
    rw [char_ofNat_toNat_lt (Or.inl (by omega))]
    omega

theorem natToLowerHexList_props (n : Nat) :
    natToLowerHexList n ≠ [] ∧ (natToLowerHexList n).all isASCIIHexDigit = true ∧
      ((natToLowerHexList n).length == 1 || (natToLowerHexList n).head? != some '0') = true := by
  rw [natToLowerHexList.eq_1]
  split
  · next hlt => simp [lowerHexDigitChar_bounds hlt]
  · next hge =>
    have hdiv : n / 16 > 0 := by omega
    have hmod : n % 16 < 16 := Nat.mod_lt n (by omega)
    have ih := natToLowerHexList_props (n / 16)
    have hne : natToLowerHexList (n / 16) ≠ [] := ih.1
    refine ⟨by simp, by simp [List.all_append, ih.2.1, lowerHexDigitChar_bounds hmod], ?_⟩
    cases hd : natToLowerHexList (n / 16) with
    | nil => exact False.elim (hne hd)
    | cons d ds =>
        have hhead := ih.2.2
        rw [hd] at hhead
        cases ds with
        | nil =>
            have hlt16 : n / 16 < 16 := by
              by_cases hq : n / 16 < 16
              · exact hq
              · exfalso
                rw [natToLowerHexList.eq_1] at hd
                simp only [hq, ↓reduceIte] at hd
                have hne2 := (natToLowerHexList_props (n / 16 / 16)).1
                cases h2 : natToLowerHexList (n / 16 / 16) with
                | nil => exact hne2 h2
                | cons _ _ =>
                    have hlen := congrArg List.length hd
                    rw [h2] at hlen
                    simp at hlen
            rw [natToLowerHexList.eq_1] at hd
            simp only [hlt16, ↓reduceIte, List.cons.injEq, and_true] at hd
            subst hd
            have hd_ne : lowerHexDigitChar (n / 16) ≠ '0' := by
              unfold lowerHexDigitChar
              have hm : (n / 16) % 16 = n / 16 := Nat.mod_eq_of_lt hlt16
              rw [hm]
              dsimp only
              split
              · intro heq
                have hn := congrArg Char.toNat heq
                rw [char_ofNat_toNat_lt (Or.inl (by omega))] at hn
                have hc0 : ('0').toNat = 0x30 := rfl
                omega
              · intro heq
                have hn := congrArg Char.toNat heq
                rw [char_ofNat_toNat_lt (Or.inl (by omega))] at hn
                have hc0 : ('0').toNat = 0x30 := rfl
                omega
            simp [hd_ne]
        | cons d2 ds2 =>
            simp only [List.length_cons, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hhead
            rcases hhead with h1 | h0
            · omega
            · simp only [List.head?_cons, Option.some.injEq] at h0
              simp only [List.cons_append, List.length_cons, List.head?_cons, beq_iff_eq,
                Bool.or_eq_true, bne_iff_ne, ne_eq, Option.some.injEq]
              exact Or.inr h0
termination_by n

/-! ## UTF-8 & Percent-Encoding Lemmas -/

private theorem utf8_lt64_props :
    ∀ x < 64, 128 ≤ (x ||| 0x80) ∧ (x ||| 0x80) ≤ 191 ∧ ((x ||| 0x80) &&& 63) = x := by
  have hdec : (List.range 64).all (fun x =>
      decide (128 ≤ (x ||| 0x80)) && decide ((x ||| 0x80) ≤ 191) && decide (((x ||| 0x80) &&& 63) == x)) = true := by
    decide
  intro x hx
  have hm := List.all_eq_true.mp hdec x (List.mem_range.mpr hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  exact ⟨hm.1.1, hm.1.2, hm.2⟩

private theorem utf8_lt32_props :
    ∀ x < 32, (2 ≤ x → 194 ≤ (x ||| 0xC0) ∧ (x ||| 0xC0) ≤ 223) ∧ ((x ||| 0xC0) &&& 31) = x := by
  have hdec : (List.range 32).all (fun x =>
      (decide (x < 2) || (decide (194 ≤ (x ||| 0xC0)) && decide ((x ||| 0xC0) ≤ 223))) &&
        decide (((x ||| 0xC0) &&& 31) == x)) = true := by
    decide
  intro x hx
  have hm := List.all_eq_true.mp hdec x (List.mem_range.mpr hx)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  refine ⟨fun hge => ?_, hm.2⟩
  rcases hm.1 with hlt | hok
  · omega
  · exact hok

private theorem utf8_lt16_props :
    ∀ x < 16, 224 ≤ (x ||| 0xE0) ∧ (x ||| 0xE0) ≤ 239 ∧ ((x ||| 0xE0) &&& 15) = x ∧
      ((x ||| 0xE0) == 224 ↔ x == 0) ∧ ((x ||| 0xE0) == 237 ↔ x == 13) := by
  have hdec : (List.range 16).all (fun x =>
      decide (224 ≤ (x ||| 0xE0)) && decide ((x ||| 0xE0) ≤ 239) &&
      decide (((x ||| 0xE0) &&& 15) == x) &&
      (((x ||| 0xE0) == 224) == (x == 0)) &&
      (((x ||| 0xE0) == 237) == (x == 13))) = true := by
    decide
  intro x hx
  have hm := List.all_eq_true.mp hdec x (List.mem_range.mpr hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.beq_eq_decide_eq, decide_eq_decide] at hm
  exact ⟨hm.1.1.1.1, hm.1.1.1.2, hm.1.1.2, by simpa [Bool.beq_eq_decide_eq] using hm.1.2,
    by simpa [Bool.beq_eq_decide_eq] using hm.2⟩

private theorem utf8_lt5_props :
    ∀ x < 5, 240 ≤ (x ||| 0xF0) ∧ (x ||| 0xF0) ≤ 244 ∧ ((x ||| 0xF0) &&& 7) = x ∧
      ((x ||| 0xF0) == 240 ↔ x == 0) ∧ ((x ||| 0xF0) == 244 ↔ x == 4) := by
  have hdec : (List.range 5).all (fun x =>
      decide (240 ≤ (x ||| 0xF0)) && decide ((x ||| 0xF0) ≤ 244) &&
      decide (((x ||| 0xF0) &&& 7) == x) &&
      (((x ||| 0xF0) == 240) == (x == 0)) &&
      (((x ||| 0xF0) == 244) == (x == 4))) = true := by
    decide
  intro x hx
  have hm := List.all_eq_true.mp hdec x (List.mem_range.mpr hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.beq_eq_decide_eq, decide_eq_decide] at hm
  exact ⟨hm.1.1.1.1, hm.1.1.1.2, hm.1.1.2, by simpa [Bool.beq_eq_decide_eq] using hm.1.2,
    by simpa [Bool.beq_eq_decide_eq] using hm.2⟩

theorem utf8EncodeCharList_nonempty_and_range (c : Char) :
    utf8EncodeCharList c ≠ [] ∧
      (c.toNat ≤ 0x7F → utf8EncodeCharList c = [c.toNat.toUInt8]) ∧
      (c.toNat > 0x7F → ∀ b ∈ utf8EncodeCharList c, b.toNat > 0x7F) := by
  have hc_val := char_toNat_valid c
  unfold utf8EncodeCharList
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · split
    · simp
    · split
      · simp
      · split <;> simp
  · intro hc
    have hlt : c.toNat < 0x80 := by omega
    simp [hlt]
  · intro hc b hb
    have h1 : ¬ (c.toNat < 0x80) := by omega
    simp only [h1, ↓reduceIte] at hb
    split at hb
    · next h2 =>
      have hsr : c.toNat >>> 6 < 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hsr_ge : 2 ≤ c.toNat >>> 6 := by rw [Nat.shiftRight_eq_div_pow]; omega
      have h63 : (c.toNat &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
      have hb0_r := (utf8_lt32_props _ hsr).1 hsr_ge
      have hb1_l := (utf8_lt64_props _ h63).1
      have hb1_u := (utf8_lt64_props _ h63).2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · rw [toUInt8_toNat_of_lt (by omega)]; omega
      · rw [toUInt8_toNat_of_lt (by omega)]; omega
    · split at hb
      · next h2 h3 =>
        have hsr12 : c.toNat >>> 12 < 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
        have hsr6_63 : (c.toNat >>> 6 &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        have h63 : (c.toNat &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        rcases utf8_lt16_props _ hsr12 with ⟨hb0_l, hb0_u, _⟩
        rcases utf8_lt64_props _ hsr6_63 with ⟨hb1_l, hb1_u, _⟩
        rcases utf8_lt64_props _ h63 with ⟨hb2_l, hb2_u, _⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rw [toUInt8_toNat_of_lt (by omega)]; omega
        · rw [toUInt8_toNat_of_lt (by omega)]; omega
        · rw [toUInt8_toNat_of_lt (by omega)]; omega
      · next h2 h3 =>
        have hc_max : c.toNat ≤ 0x10FFFF := by omega
        have hsr18 : c.toNat >>> 18 < 5 := by rw [Nat.shiftRight_eq_div_pow]; omega
        have hsr12_63 : (c.toNat >>> 12 &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        have hsr6_63 : (c.toNat >>> 6 &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        have h63 : (c.toNat &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        rcases utf8_lt5_props _ hsr18 with ⟨hb0_l, hb0_u, _⟩
        rcases utf8_lt64_props _ hsr12_63 with ⟨hb1_l, hb1_u, _⟩
        rcases utf8_lt64_props _ hsr6_63 with ⟨hb2_l, hb2_u, _⟩
        rcases utf8_lt64_props _ h63 with ⟨hb3_l, hb3_u, _⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · rw [toUInt8_toNat_of_lt (by omega)]; omega
        · rw [toUInt8_toNat_of_lt (by omega)]; omega
        · rw [toUInt8_toNat_of_lt (by omega)]; omega
        · rw [toUInt8_toNat_of_lt (by omega)]; omega

theorem inC0EncodeSet_nonASCII {b : UInt8} (hb : b.toNat > 0x7E) :
    inC0EncodeSet (Char.ofNat b.toNat) = true := by
  have hlt : b.toNat < 0xD800 := by have := b.toNat_lt; omega
  simp [inC0EncodeSet, char_ofNat_toNat_lt (Or.inl hlt), hb]

theorem percentEncodeByteList_isASCII (b : UInt8) :
    (percentEncodeByteList b).all isASCII = true := by
  have hx : ∀ n < 16, isASCII (upperHexDigitChar n) = true := by
    intro n hn
    unfold upperHexDigitChar isASCII
    have hmod : n % 16 = n := Nat.mod_eq_of_lt hn
    rw [hmod]
    dsimp only
    split <;> rw [char_ofNat_toNat_lt (Or.inl (by omega))] <;> simp <;> omega
  have h1 : b.toNat >>> 4 < 16 := by
    rw [Nat.shiftRight_eq_div_pow]
    have := b.toNat_lt
    omega
  have h2 : b.toNat &&& 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  simp [percentEncodeByteList, hx _ h1, hx _ h2, show isASCII '%' = true from by decide]

theorem utf8PercentEncodeBytes_isASCII {inSet : Char → Bool}
    (hnon : ∀ b : UInt8, b.toNat > 0x7E → inSet (Char.ofNat b.toNat) = true)
    (bs : List UInt8) :
    (utf8PercentEncodeBytes inSet bs).all isASCII = true := by
  induction bs with
  | nil => simp [utf8PercentEncodeBytes]
  | cons b bs ih =>
      simp only [utf8PercentEncodeBytes, List.flatMap_cons, List.all_append]
      have hih : (List.flatMap (fun b => if (false && b.toNat == 32) = true then ['+']
          else if (!inSet (Char.ofNat b.toNat)) = true then [Char.ofNat b.toNat]
          else percentEncodeByteList b) bs).all isASCII = true := ih
      simp only [hih, Bool.and_true]
      split
      · decide
      · split
        · next hnot =>
          have hle : b.toNat ≤ 0x7E := by
            by_cases hgt : b.toNat > 0x7E
            · simp [hnon b hgt] at hnot
            · omega
          simp only [List.all_cons, List.all_nil, Bool.and_true, isASCII]
          rw [char_ofNat_toNat_lt (Or.inl (by omega))]
          simp; omega
        · exact percentEncodeByteList_isASCII b

theorem utf8PercentEncodeList_cons (inSet : Char → Bool) (c : Char) (cs : List Char) :
    utf8PercentEncodeCharList inSet (c :: cs) =
      utf8PercentEncodeCharList inSet [c] ++ utf8PercentEncodeCharList inSet cs := by
  simp [utf8PercentEncodeCharList, utf8PercentEncodeBytes, utf8EncodeList, List.flatMap_append]

private theorem hasPercentEncodedByteList_tail {c : Char} {rest : List Char}
    (h : hasPercentEncodedByteList (c :: rest) = false) :
    hasPercentEncodedByteList rest = false := by
  unfold hasPercentEncodedByteList at h
  by_cases hc : c = '%'
  · subst hc
    simp only [beq_self_eq_true, ↓reduceIte] at h
    cases rest with
    | nil => rfl
    | cons h1 rest1 =>
        cases rest1 with
        | nil => simp [hasPercentEncodedByteList]
        | cons h2 tail =>
            simp only at h
            split at h
            · cases h
            · exact h
  · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte] at h
    exact h

theorem hasPercentEncodedByte_false_of_no_pct {s : String} (hno : '%' ∉ s.toList) :
    hasPercentEncodedByte s = false := by
  unfold hasPercentEncodedByte
  have go : ∀ cs : List Char, '%' ∉ cs → hasPercentEncodedByteList cs = false := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
        have hne : c ≠ '%' := fun he => hcs (by rw [he]; simp)
        have hnr : '%' ∉ rest := fun hm => hcs (by simp [hm])
        simp [hasPercentEncodedByteList, beq_false_of_ne hne, ih hnr]
  exact go s.toList hno

private theorem utf8EncodeCharList_first_ne_37 {c : Char} (hc : c ≠ '%')
    (b : UInt8) (hb : b ∈ utf8EncodeCharList c) : b.toNat ≠ 37 := by
  rcases utf8EncodeCharList_nonempty_and_range c with ⟨_, hasc, hnon⟩
  by_cases h7f : c.toNat ≤ 0x7F
  · rw [hasc h7f, List.mem_singleton] at hb
    subst hb
    rw [toUInt8_toNat_of_lt (by omega : c.toNat < 256)]
    intro heq
    exact hc (Char.toNat_inj.mp (by rw [heq]; rfl))
  · have hgt := hnon (by omega) b hb
    omega

private theorem percentDecodeBytes_cons_nonPct (b : UInt8) (bs : List UInt8) (hb : b.toNat ≠ 37) :
    percentDecodeBytes (b :: bs) = b :: percentDecodeBytes bs := by
  cases bs with
  | nil => simp [percentDecodeBytes]
  | cons b1 bs1 =>
      cases bs1 with
      | nil => simp [percentDecodeBytes]
      | cons b2 rest =>
          rw [percentDecodeBytes.eq_4]
          have hne : (b.toNat == 37) = false := beq_false_of_ne hb
          simp [hne]

private theorem isHexByte_utf8_eq_false {b : UInt8} (hb : b.toNat > 0x7F) : isHexByte b = false := by
  unfold isHexByte
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

private theorem isHexByte_of_ascii {c : Char} (hc : c.toNat ≤ 0x7F) :
    isHexByte c.toNat.toUInt8 = isASCIIHexDigit c := by
  simp only [isHexByte, isASCIIHexDigit, isASCIIDigit, toUInt8_toNat_of_lt (by omega : c.toNat < 256)]

private theorem percentDecodeBytes_of_no_pct_aux :
    ∀ (cs : List Char), hasPercentEncodedByteList cs = false →
      percentDecodeBytes (utf8EncodeList cs) = utf8EncodeList cs
  | [], _ => by simp [utf8EncodeList, percentDecodeBytes]
  | c :: cs, h => by
      have htail := hasPercentEncodedByteList_tail h
      have ih := percentDecodeBytes_of_no_pct_aux cs htail
      by_cases hc : c = '%'
      · subst hc
        have h37 : utf8EncodeCharList '%' = [(37 : UInt8)] := rfl
        simp only [utf8EncodeList, List.flatMap_cons, h37, List.singleton_append]
        cases cs with
        | nil => simp [percentDecodeBytes]
        | cons c1 cs1 =>
            by_cases h1 : c1.toNat ≤ 0x7F
            · have he1 := (utf8EncodeCharList_nonempty_and_range c1).2.1 h1
              cases cs1 with
              | nil => simp [he1, percentDecodeBytes]
              | cons c2 cs2 =>
                  have hnhex : !(isASCIIHexDigit c1 && isASCIIHexDigit c2) = true := by
                    simp only [hasPercentEncodedByteList, beq_self_eq_true, ↓reduceIte] at h
                    split at h
                    · cases h
                    · next hh => simp [hh]
                  cases he2 : utf8EncodeCharList c2 with
                  | nil => exact False.elim ((utf8EncodeCharList_nonempty_and_range c2).1 he2)
                  | cons b2 bs2 =>
                      have hfalse : (isHexByte c1.toNat.toUInt8 && isHexByte b2) = false := by
                        by_cases hx1 : isASCIIHexDigit c1 = true
                        · have hx2 : isASCIIHexDigit c2 = false := by
                            cases h2 : isASCIIHexDigit c2 <;> simp_all
                          by_cases h2 : c2.toNat ≤ 0x7F
                          · have he2_eq := (utf8EncodeCharList_nonempty_and_range c2).2.1 h2
                            rw [he2] at he2_eq
                            cases he2_eq
                            rw [isHexByte_of_ascii h2, hx2, Bool.and_false]
                          · have hgt2 := (utf8EncodeCharList_nonempty_and_range c2).2.2 (by omega) b2 (by rw [he2]; simp)
                            rw [isHexByte_utf8_eq_false hgt2, Bool.and_false]
                        · have hxf1 : isHexByte c1.toNat.toUInt8 = false := by
                            rw [isHexByte_of_ascii h1]
                            cases hb : isASCIIHexDigit c1 <;> simp_all
                          rw [hxf1, Bool.false_and]
                      have hcond : ((37 : UInt8).toNat == 37 && isHexByte c1.toNat.toUInt8 && isHexByte b2) = false := by
                        rw [Bool.and_assoc, hfalse, Bool.and_false]
                      have hrest : utf8EncodeList (c1 :: c2 :: cs2) =
                          c1.toNat.toUInt8 :: b2 :: (bs2 ++ utf8EncodeList cs2) := by
                        simp only [utf8EncodeList, List.flatMap_cons, he1, he2,
                          List.nil_append, List.cons_append]
                      have hih2 : percentDecodeBytes (c1.toNat.toUInt8 :: b2 :: (bs2 ++ utf8EncodeList cs2)) =
                          c1.toNat.toUInt8 :: b2 :: (bs2 ++ utf8EncodeList cs2) := by
                        rw [← hrest]; exact ih
                      change percentDecodeBytes (37 :: utf8EncodeList (c1 :: c2 :: cs2)) = 37 :: utf8EncodeList (c1 :: c2 :: cs2)
                      rw [hrest, percentDecodeBytes.eq_4]
                      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                      exact congrArg ((37 : UInt8) :: ·) hih2
            · have hnon1 := (utf8EncodeCharList_nonempty_and_range c1).2.2 (by omega)
              have hexists : ∃ b1 b2 bs2, utf8EncodeCharList c1 = b1 :: b2 :: bs2 := by
                cases he1 : utf8EncodeCharList c1 with
                | nil => exact False.elim ((utf8EncodeCharList_nonempty_and_range c1).1 he1)
                | cons b1 bs1 =>
                    cases bs1 with
                    | nil =>
                        exfalso
                        have hnot80 : ¬ c1.toNat < 0x80 := by omega
                        unfold utf8EncodeCharList at he1
                        dsimp only at he1
                        simp only [hnot80, ↓reduceIte] at he1
                        split at he1
                        · cases he1
                        · split at he1 <;> cases he1
                    | cons b2 bs2 => exact ⟨b1, b2, bs2, rfl⟩
              rcases hexists with ⟨b1, b2, bs2, he1⟩
              have hgtb1 : b1.toNat > 0x7F := hnon1 b1 (by rw [he1]; simp)
              have hrest : utf8EncodeList (c1 :: cs1) = b1 :: b2 :: (bs2 ++ utf8EncodeList cs1) := by
                simp only [utf8EncodeList, List.flatMap_cons, he1, List.cons_append]
              have hih2 : percentDecodeBytes (b1 :: b2 :: (bs2 ++ utf8EncodeList cs1)) =
                  b1 :: b2 :: (bs2 ++ utf8EncodeList cs1) := by
                rw [← hrest]; exact ih
              change percentDecodeBytes (37 :: utf8EncodeList (c1 :: cs1)) = 37 :: utf8EncodeList (c1 :: cs1)
              rw [hrest, percentDecodeBytes.eq_4]
              have h37b : ((37 : UInt8).toNat == 37 && isHexByte b1 && isHexByte b2) = false := by
                simp [isHexByte_utf8_eq_false hgtb1]
              split
              · next ht => rw [ht] at h37b; cases h37b
              · exact congrArg ((37 : UInt8) :: ·) hih2
      · simp only [utf8EncodeList, List.flatMap_cons]
        have recBytes : ∀ bs : List UInt8, (∀ b ∈ bs, b.toNat ≠ 37) →
            percentDecodeBytes (bs ++ utf8EncodeList cs) = bs ++ percentDecodeBytes (utf8EncodeList cs) := by
          intro bs hbs
          induction bs with
          | nil => rfl
          | cons b rest ihb =>
              rw [List.cons_append, percentDecodeBytes_cons_nonPct _ _ (hbs b (by simp))]
              rw [ihb (fun x hx => hbs x (by simp [hx]))]
              rfl
        change percentDecodeBytes (utf8EncodeCharList c ++ utf8EncodeList cs) =
          utf8EncodeCharList c ++ utf8EncodeList cs
        rw [recBytes (utf8EncodeCharList c) (utf8EncodeCharList_first_ne_37 hc), ih]
termination_by cs => cs.length

private theorem two_pow_ge_64 : ∀ {i : Nat}, 6 ≤ i → 64 ≤ 2 ^ i
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, _ => by decide
  | k + 7, _ => by
      have ih := two_pow_ge_64 (by omega : 6 ≤ k + 6)
      have : 2 ^ (k + 7) = 2 ^ (k + 6) * 2 := Nat.pow_succ _ _
      omega

private theorem utf8_recombine2 (n : Nat) :
    ((n >>> 6) <<< 6) ||| (n &&& 63) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hi : i < 6
  · have h6 : decide (6 ≤ i) = false := by simp [hi]
    have hm : (63 : Nat).testBit i = true := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [h6, hm]
  · have h6 : decide (6 ≤ i) = true := by simp [show 6 ≤ i by omega]
    have hpow := two_pow_ge_64 (by omega : 6 ≤ i)
    have hm : (63 : Nat).testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow)
    simp [h6, hm, show 6 + (i - 6) = i by omega]

private theorem utf8_recombine3 (n : Nat) :
    (((n >>> 12) <<< 6 ||| (n >>> 6 &&& 63)) <<< 6) ||| (n &&& 63) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hi6 : i < 6
  · have h6 : decide (6 ≤ i) = false := by simp [hi6]
    have hm : (63 : Nat).testBit i = true := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [h6, hm]
  · have h6 : decide (6 ≤ i) = true := by simp [show 6 ≤ i by omega]
    have hpow6 := two_pow_ge_64 (by omega : 6 ≤ i)
    have hm0 : (63 : Nat).testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow6)
    by_cases hi12 : i < 12
    · have hi_sub : i - 6 < 6 := by omega
      have h12 : decide (6 ≤ i - 6) = false := by simp [hi_sub]
      have hm1 : (63 : Nat).testBit (i - 6) = true := by
        rcases (by omega : i - 6 = 0 ∨ i - 6 = 1 ∨ i - 6 = 2 ∨ i - 6 = 3 ∨ i - 6 = 4 ∨ i - 6 = 5) with
          h | h | h | h | h | h <;> rw [h] <;> decide
      simp [h6, hm0, h12, hm1, show 6 + (i - 6) = i by omega]
    · have h12 : decide (6 ≤ i - 6) = true := by simp [show 6 ≤ i - 6 by omega]
      have hpow12 := two_pow_ge_64 (by omega : 6 ≤ i - 6)
      have hm1 : (63 : Nat).testBit (i - 6) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow12)
      simp [h6, hm0, h12, hm1, show 12 + (i - 6 - 6) = i by omega]

private theorem utf8_recombine4 (n : Nat) :
    (((((n >>> 18) <<< 6 ||| (n >>> 12 &&& 63)) <<< 6 ||| (n >>> 6 &&& 63)) <<< 6) ||| (n &&& 63)) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hi6 : i < 6
  · have h6 : decide (6 ≤ i) = false := by simp [hi6]
    have hm : (63 : Nat).testBit i = true := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [h6, hm]
  · have h6 : decide (6 ≤ i) = true := by simp [show 6 ≤ i by omega]
    have hpow6 := two_pow_ge_64 (by omega : 6 ≤ i)
    have hm0 : (63 : Nat).testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow6)
    by_cases hi12 : i < 12
    · have h12 : decide (6 ≤ i - 6) = false := by simp [show i - 6 < 6 by omega]
      have hm1 : (63 : Nat).testBit (i - 6) = true := by
        rcases (by omega : i - 6 = 0 ∨ i - 6 = 1 ∨ i - 6 = 2 ∨ i - 6 = 3 ∨ i - 6 = 4 ∨ i - 6 = 5) with
          h | h | h | h | h | h <;> rw [h] <;> decide
      simp [h6, hm0, h12, hm1, show 6 + (i - 6) = i by omega]
    · have h12 : decide (6 ≤ i - 6) = true := by simp [show 6 ≤ i - 6 by omega]
      have hpow12 := two_pow_ge_64 (by omega : 6 ≤ i - 6)
      have hm1 : (63 : Nat).testBit (i - 6) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow12)
      by_cases hi18 : i < 18
      · have h18 : decide (6 ≤ i - 6 - 6) = false := by simp [show i - 6 - 6 < 6 by omega]
        have hm2 : (63 : Nat).testBit (i - 6 - 6) = true := by
          rcases (by omega : i - 6 - 6 = 0 ∨ i - 6 - 6 = 1 ∨ i - 6 - 6 = 2 ∨ i - 6 - 6 = 3 ∨ i - 6 - 6 = 4 ∨ i - 6 - 6 = 5) with
            h | h | h | h | h | h <;> rw [h] <;> decide
        simp [h6, hm0, h12, hm1, h18, hm2, show 12 + (i - 6 - 6) = i by omega]
      · have h18 : decide (6 ≤ i - 6 - 6) = true := by simp [show 6 ≤ i - 6 - 6 by omega]
        have hpow18 := two_pow_ge_64 (by omega : 6 ≤ i - 6 - 6)
        have hm2 : (63 : Nat).testBit (i - 6 - 6) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow18)
        simp [h6, hm0, h12, hm1, h18, hm2, show 18 + (i - 6 - 6 - 6) = i by omega]

theorem utf8DecodeAux_empty_encodeChar (c : Char) (rest : List UInt8) :
    utf8DecodeAux {} (utf8EncodeCharList c ++ rest) = c :: utf8DecodeAux {} rest := by
  have hc_val := char_toNat_valid c
  unfold utf8EncodeCharList
  dsimp only
  split
  · next h1 =>
    simp only [List.singleton_append]
    rw [utf8DecodeAux.eq_2]
    have hbn : c.toNat.toUInt8.toNat = c.toNat := toUInt8_toNat_of_lt (by omega)
    have hle127 : c.toNat ≤ 127 := by omega
    simp only [beq_self_eq_true, ↓reduceIte, hbn, hle127, Char.ofNat_toNat]
  · split
    · next h1 h2 =>
      simp only [List.cons_append, List.nil_append]
      have hsr : c.toNat >>> 6 < 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
      have hsr_ge : 2 ≤ c.toNat >>> 6 := by rw [Nat.shiftRight_eq_div_pow]; omega
      have h63 : (c.toNat &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
      rcases utf8_lt32_props _ hsr with ⟨hb0_r, hb0_m⟩
      have hb0_r' := hb0_r hsr_ge
      rcases utf8_lt64_props _ h63 with ⟨hb1_l, hb1_u, hb1_m⟩
      have hb0 := toUInt8_toNat_of_lt (by omega : (c.toNat >>> 6 ||| 0xC0) < 256)
      have hb1 := toUInt8_toNat_of_lt (by omega : (c.toNat &&& 63 ||| 0x80) < 256)
      rw [utf8DecodeAux.eq_2]
      have hnot127 : ¬ ((c.toNat >>> 6) ||| 0xC0) ≤ 127 := by omega
      simp only [beq_self_eq_true, ↓reduceIte, hb0, hnot127,
        show (decide (194 ≤ (c.toNat >>> 6) ||| 0xC0) && decide ((c.toNat >>> 6) ||| 0xC0 ≤ 223)) = true by
          simp [hb0_r']]
      rw [utf8DecodeAux.eq_2]
      have hcp : ((((c.toNat >>> 6) ||| 0xC0) &&& 31) <<< 6 ||| (((c.toNat &&& 0x3F) ||| 0x80) &&& 63)) = c.toNat := by
        rw [hb0_m, hb1_m, utf8_recombine2]
      simp only [beq_false_of_ne (by decide : (1 : Nat) ≠ 0), Bool.false_eq_true, ↓reduceIte,
        hb1, decide_eq_true_eq.mpr hb1_l, decide_eq_true_eq.mpr hb1_u, Bool.and_self, Bool.not_true,
        hcp, ne_eq, not_true_eq_false, Char.ofNat_toNat]
    · split
      · next h1 h2 h3 =>
        simp only [List.cons_append, List.nil_append]
        have hsr12 : c.toNat >>> 12 < 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
        have hsr6_63 : (c.toNat >>> 6 &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        have h63 : (c.toNat &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        rcases utf8_lt16_props _ hsr12 with ⟨hb0_l, hb0_u, hb0_m, h224, h237⟩
        rcases utf8_lt64_props _ hsr6_63 with ⟨hb1_l, hb1_u, hb1_m⟩
        rcases utf8_lt64_props _ h63 with ⟨hb2_l, hb2_u, hb2_m⟩
        have hb0 := toUInt8_toNat_of_lt (by omega : ((c.toNat >>> 12) ||| 0xE0) < 256)
        have hb1 := toUInt8_toNat_of_lt (by omega : (((c.toNat >>> 6) &&& 0x3F) ||| 0x80) < 256)
        have hb2 := toUInt8_toNat_of_lt (by omega : ((c.toNat &&& 0x3F) ||| 0x80) < 256)
        rw [utf8DecodeAux.eq_2]
        have hn127 : ¬ ((c.toNat >>> 12) ||| 0xE0) ≤ 127 := by omega
        have hn223 : ¬ ((c.toNat >>> 12) ||| 0xE0) ≤ 223 := by omega
        simp only [beq_self_eq_true, ↓reduceIte, hb0, hn127,
          show (decide (194 ≤ (c.toNat >>> 12) ||| 0xE0) && decide ((c.toNat >>> 12) ||| 0xE0 ≤ 223)) = false by
            simp [hn223],
          show (decide (224 ≤ (c.toNat >>> 12) ||| 0xE0) && decide ((c.toNat >>> 12) ||| 0xE0 ≤ 239)) = true by
            simp [hb0_l, hb0_u]]
        rw [utf8DecodeAux.eq_2]
        have hlb1 : (if ((c.toNat >>> 12) ||| 0xE0) == 224 then 160 else 128) ≤ (((c.toNat >>> 6) &&& 0x3F) ||| 0x80) := by
          split
          · next h_eq =>
            have hx0 : c.toNat >>> 12 = 0 := beq_iff_eq.mp (h224.mp h_eq)
            rw [Nat.shiftRight_eq_div_pow] at hx0
            have hc_lt : c.toNat < 4096 := by omega
            have hc_ge : c.toNat ≥ 2048 := by omega
            have h6_val : c.toNat >>> 6 = c.toNat / 64 := Nat.shiftRight_eq_div_pow _ _
            have h6_lt : c.toNat >>> 6 < 64 := by omega
            have h6_ge : 32 ≤ c.toNat >>> 6 := by omega
            have hand : (c.toNat >>> 6 &&& 63) = c.toNat >>> 6 := by
              rw [Nat.and_two_pow_sub_one_eq_mod (c.toNat >>> 6) 6, Nat.mod_eq_of_lt h6_lt]
            have hge160 : ∀ y < 64, 32 ≤ y → 160 ≤ (y ||| 0x80) := by
              have hd : (List.range 64).all (fun y => decide (y < 32) || decide (160 ≤ (y ||| 0x80))) = true := by decide
              intro y hy hy32
              have hm := List.all_eq_true.mp hd y (List.mem_range.mpr hy)
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
              rcases hm with hlt | hok
              · omega
              · exact hok
            rw [hand]
            exact hge160 _ h6_lt h6_ge
          · exact hb1_l
        have hub1 : (((c.toNat >>> 6) &&& 0x3F) ||| 0x80) ≤ (if ((c.toNat >>> 12) ||| 0xE0) == 237 then 159 else 191) := by
          split
          · next h_eq =>
            have hx13 : c.toNat >>> 12 = 13 := beq_iff_eq.mp (h237.mp h_eq)
            rw [Nat.shiftRight_eq_div_pow] at hx13
            have hc_range : 0xD000 ≤ c.toNat ∧ c.toNat < 0xD800 := by omega
            have h6_val : c.toNat >>> 6 = c.toNat / 64 := Nat.shiftRight_eq_div_pow _ _
            have hmod : (c.toNat >>> 6 &&& 63) = (c.toNat / 64) % 64 := by
              rw [h6_val]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
            have hmod_lt : (c.toNat / 64) % 64 < 32 := by omega
            have hle159 : ∀ y < 32, (y ||| 0x80) ≤ 159 := by
              have hd : (List.range 32).all (fun y => decide ((y ||| 0x80) ≤ 159)) = true := by decide
              intro y hy
              exact decide_eq_true_eq.mp (List.all_eq_true.mp hd y (List.mem_range.mpr hy))
            rw [hmod]
            exact hle159 _ hmod_lt
          · exact hb1_u
        cases h224b : (c.toNat >>> 12 ||| 0xE0 == 224) <;>
          cases h237b : (c.toNat >>> 12 ||| 0xE0 == 237) <;>
          simp only [h224b, h237b, Bool.false_eq_true, ↓reduceIte] at hlb1 hub1 ⊢ <;>
          (try (exfalso; omega)) <;>
          rw [utf8DecodeAux.eq_2] <;>
          rw [hb1] <;>
          simp only [beq_false_of_ne (by decide : (2 : Nat) ≠ 0), Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq.mpr hlb1, decide_eq_true_eq.mpr hub1, Bool.and_self, Bool.not_true,
            show (1 : Nat) ≠ 2 by omega, ne_eq, not_false_eq_true] <;>
          rw [utf8DecodeAux.eq_2] <;>
          (have hcp : (((((c.toNat >>> 12) ||| 0xE0) &&& 15) <<< 6 ||| (((c.toNat >>> 6) &&& 0x3F) ||| 0x80) &&& 63) <<< 6 |||
              ((c.toNat &&& 0x3F) ||| 0x80) &&& 63) = c.toNat := by
            rw [hb0_m, hb1_m, hb2_m, utf8_recombine3]) <;>
          simp only [beq_false_of_ne (by decide : (2 : Nat) ≠ 0), Bool.false_eq_true, ↓reduceIte,
            hb2, decide_eq_true_eq.mpr hb2_l, decide_eq_true_eq.mpr hb2_u, Bool.and_self, Bool.not_true,
            hcp, ne_eq, not_true_eq_false, Char.ofNat_toNat]
      · next h1 h2 h3 =>
        simp only [List.cons_append, List.nil_append]
        have hc_max : c.toNat ≤ 0x10FFFF := by omega
        have hsr18 : c.toNat >>> 18 < 5 := by rw [Nat.shiftRight_eq_div_pow]; omega
        have hsr12_63 : (c.toNat >>> 12 &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        have hsr6_63 : (c.toNat >>> 6 &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        have h63 : (c.toNat &&& 63) < 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
        rcases utf8_lt5_props _ hsr18 with ⟨hb0_l, hb0_u, hb0_m, h240, h244⟩
        rcases utf8_lt64_props _ hsr12_63 with ⟨hb1_l, hb1_u, hb1_m⟩
        rcases utf8_lt64_props _ hsr6_63 with ⟨hb2_l, hb2_u, hb2_m⟩
        rcases utf8_lt64_props _ h63 with ⟨hb3_l, hb3_u, hb3_m⟩
        have hb0 := toUInt8_toNat_of_lt (by omega : ((c.toNat >>> 18) ||| 0xF0) < 256)
        have hb1 := toUInt8_toNat_of_lt (by omega : (((c.toNat >>> 12) &&& 0x3F) ||| 0x80) < 256)
        have hb2 := toUInt8_toNat_of_lt (by omega : (((c.toNat >>> 6) &&& 0x3F) ||| 0x80) < 256)
        have hb3 := toUInt8_toNat_of_lt (by omega : ((c.toNat &&& 0x3F) ||| 0x80) < 256)
        rw [utf8DecodeAux.eq_2]
        have hn127 : ¬ ((c.toNat >>> 18) ||| 0xF0) ≤ 127 := by omega
        have hn223 : ¬ ((c.toNat >>> 18) ||| 0xF0) ≤ 223 := by omega
        have hn239 : ¬ ((c.toNat >>> 18) ||| 0xF0) ≤ 239 := by omega
        simp only [beq_self_eq_true, ↓reduceIte, hb0, hn127,
          show (decide (194 ≤ (c.toNat >>> 18) ||| 0xF0) && decide ((c.toNat >>> 18) ||| 0xF0 ≤ 223)) = false by
            simp [hn223],
          show (decide (224 ≤ (c.toNat >>> 18) ||| 0xF0) && decide ((c.toNat >>> 18) ||| 0xF0 ≤ 239)) = false by
            simp [hn239],
          show (decide (240 ≤ (c.toNat >>> 18) ||| 0xF0) && decide ((c.toNat >>> 18) ||| 0xF0 ≤ 244)) = true by
            simp [hb0_l, hb0_u]]
        rw [utf8DecodeAux.eq_2]
        have hlb1 : (if ((c.toNat >>> 18) ||| 0xF0) == 240 then 144 else 128) ≤ (((c.toNat >>> 12) &&& 0x3F) ||| 0x80) := by
          split
          · next h_eq =>
            have hx0 : c.toNat >>> 18 = 0 := beq_iff_eq.mp (h240.mp h_eq)
            rw [Nat.shiftRight_eq_div_pow] at hx0
            have h12_val : c.toNat >>> 12 = c.toNat / 4096 := Nat.shiftRight_eq_div_pow _ _
            have h12_lt : c.toNat / 4096 < 64 := by omega
            have h12_ge : 16 ≤ c.toNat / 4096 := by omega
            have hmod : (c.toNat >>> 12 &&& 63) = c.toNat / 4096 := by
              rw [h12_val, Nat.and_two_pow_sub_one_eq_mod _ 6, Nat.mod_eq_of_lt h12_lt]
            have hge144 : ∀ y < 64, 16 ≤ y → 144 ≤ (y ||| 0x80) := by
              have hd : (List.range 64).all (fun y => decide (y < 16) || decide (144 ≤ (y ||| 0x80))) = true := by decide
              intro y hy hy16
              have hm := List.all_eq_true.mp hd y (List.mem_range.mpr hy)
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
              rcases hm with hlt | hok
              · omega
              · exact hok
            rw [hmod]
            exact hge144 _ h12_lt h12_ge
          · exact hb1_l
        have hub1 : (((c.toNat >>> 12) &&& 0x3F) ||| 0x80) ≤ (if ((c.toNat >>> 18) ||| 0xF0) == 244 then 143 else 191) := by
          split
          · next h_eq =>
            have hx4 : c.toNat >>> 18 = 4 := beq_iff_eq.mp (h244.mp h_eq)
            rw [Nat.shiftRight_eq_div_pow] at hx4
            have h12_val : c.toNat >>> 12 = c.toNat / 4096 := Nat.shiftRight_eq_div_pow _ _
            have hmod : (c.toNat >>> 12 &&& 63) = (c.toNat / 4096) % 64 := by
              rw [h12_val]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
            have hmod_lt : (c.toNat / 4096) % 64 < 16 := by omega
            have hle143 : ∀ y < 16, (y ||| 0x80) ≤ 143 := by
              have hd : (List.range 16).all (fun y => decide ((y ||| 0x80) ≤ 143)) = true := by decide
              intro y hy
              exact decide_eq_true_eq.mp (List.all_eq_true.mp hd y (List.mem_range.mpr hy))
            rw [hmod]
            exact hle143 _ hmod_lt
          · exact hb1_u
        cases h240b : (c.toNat >>> 18 ||| 0xF0 == 240) <;>
          cases h244b : (c.toNat >>> 18 ||| 0xF0 == 244) <;>
          simp only [h240b, h244b, Bool.false_eq_true, ↓reduceIte] at hlb1 hub1 ⊢ <;>
          (try (exfalso; omega)) <;>
          rw [utf8DecodeAux.eq_2] <;>
          rw [hb1] <;>
          simp only [beq_false_of_ne (by decide : (3 : Nat) ≠ 0), Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq.mpr hlb1, decide_eq_true_eq.mpr hub1, Bool.and_self, Bool.not_true,
            show (1 : Nat) ≠ 3 by omega, ne_eq, not_false_eq_true] <;>
          rw [utf8DecodeAux.eq_2] <;>
          simp only [beq_false_of_ne (by decide : (3 : Nat) ≠ 0), Bool.false_eq_true, ↓reduceIte,
            hb2, decide_eq_true_eq.mpr hb2_l, decide_eq_true_eq.mpr hb2_u, Bool.and_self, Bool.not_true,
            show (2 : Nat) ≠ 3 by omega, ne_eq, not_false_eq_true] <;>
          rw [utf8DecodeAux.eq_2] <;>
          (have hcp : ((((((c.toNat >>> 18) ||| 0xF0) &&& 7) <<< 6 ||| (((c.toNat >>> 12) &&& 0x3F) ||| 0x80) &&& 63) <<< 6 |||
              (((c.toNat >>> 6) &&& 0x3F) ||| 0x80) &&& 63) <<< 6 ||| ((c.toNat &&& 0x3F) ||| 0x80) &&& 63) = c.toNat := by
            rw [hb0_m, hb1_m, hb2_m, hb3_m, utf8_recombine4]) <;>
          simp only [beq_false_of_ne (by decide : (3 : Nat) ≠ 0), Bool.false_eq_true, ↓reduceIte,
            hb3, decide_eq_true_eq.mpr hb3_l, decide_eq_true_eq.mpr hb3_u, Bool.and_self, Bool.not_true,
            hcp, ne_eq, not_true_eq_false, Char.ofNat_toNat]

theorem utf8DecodeList_utf8EncodeList (cs : List Char) :
    utf8DecodeList (utf8EncodeList cs) = cs := by
  induction cs with
  | nil => simp [utf8DecodeList, utf8EncodeList, utf8DecodeAux]
  | cons c cs ih =>
      simp only [utf8DecodeList, utf8EncodeList, List.flatMap_cons]
      rw [utf8DecodeAux_empty_encodeChar]
      exact congrArg (c :: ·) ih

private theorem utf8DecodeWithoutBOMList_utf8EncodeList (cs : List Char) :
    utf8DecodeWithoutBOMList (utf8EncodeList cs) =
      match cs with | '\uFEFF' :: rest => rest | _ => cs := by
  unfold utf8DecodeWithoutBOMList
  cases cs with
  | nil => simp [utf8EncodeList, utf8DecodeList, utf8DecodeAux]
  | cons c rest =>
      by_cases hbom : c = '\uFEFF'
      · subst hbom
        have hbom_bytes : utf8EncodeCharList '\uFEFF' = [239, 187, 191] := by decide
        have h1 : utf8EncodeList ('\uFEFF' :: rest) = 239 :: 187 :: 191 :: utf8EncodeList rest := by
          simp [utf8EncodeList, hbom_bytes]
        simp [h1, utf8DecodeList_utf8EncodeList]
      · split
        · next bs hEq =>
          exfalso
          have hdec := congrArg utf8DecodeList hEq
          have hdec_bom : utf8DecodeList (239 :: 187 :: 191 :: bs) = '\uFEFF' :: utf8DecodeList bs := by
            change utf8DecodeAux {} ([239, 187, 191] ++ bs) = _
            rw [← show utf8EncodeCharList '\uFEFF' = [239, 187, 191] from by decide,
              utf8DecodeAux_empty_encodeChar]
            rfl
          rw [utf8DecodeList_utf8EncodeList, hdec_bom] at hdec
          cases hdec
          exact hbom rfl
        · rw [utf8DecodeList_utf8EncodeList]
          simp [hbom]

theorem utf8DecodeWithoutBOM_percentDecode_of_no_pct {s : String}
    (h : hasPercentEncodedByte s = false) :
    utf8DecodeWithoutBOM (percentDecodeString s) =
      match s.toList with
      | '\uFEFF' :: rest => String.ofList rest
      | _ => s := by
  unfold utf8DecodeWithoutBOM percentDecodeString utf8EncodeString
  rw [percentDecodeBytes_of_no_pct_aux s.toList h, utf8DecodeWithoutBOMList_utf8EncodeList]
  cases hcs : s.toList with
  | nil => exact String.ext (by simp [hcs])
  | cons c rest =>
      by_cases hbom : c = '\uFEFF'
      · subst hbom; rfl
      · split
        · next heq => cases heq; exact False.elim (hbom rfl)
        · exact String.ext (by simp [hcs])

/-! ## URL Units Roundtrip & Injectivity Lemmas -/

theorem urlUnit_pct_not_urlCodePoint : isURLCodePoint '%' = false := by decide

theorem isASCIIHexDigit_isURLCodePoint {c : Char} (h : isASCIIHexDigit c = true) :
    isURLCodePoint c = true := by
  simp only [isASCIIHexDigit, isASCIIDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;>
    simp [isURLCodePoint, isASCIIAlnum, isASCIIAlpha, isASCIIUpperAlpha, isASCIILowerAlpha, isASCIIDigit,
      isNoncharacter] <;> omega

theorem parseURLUnitsList_cp (excluded : Char → Bool) {c : Char} (hc : c ≠ '%') (rest : List Char) :
    parseURLUnitsList excluded (c :: rest) =
      if isURLCodePoint c && !excluded c then (parseURLUnitsList excluded rest).map (.cp c :: ·)
      else none := by
  conv => lhs; unfold parseURLUnitsList
  simp [beq_false_of_ne hc]

theorem parseURLUnitsList_pct (excluded : Char → Bool) (h1 h2 : Char) (tail : List Char) :
    parseURLUnitsList excluded ('%' :: h1 :: h2 :: tail) =
      if isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2 then
        (parseURLUnitsList excluded tail).map (.pct h1 h2 :: ·)
      else none := by
  simp [parseURLUnitsList]

theorem parseURLUnitsList_render (excluded : Char → Bool) (us : List URLUnit)
    (hv : ∀ u ∈ us, u.valid excluded = true) :
    parseURLUnitsList excluded (renderURLUnitsList us) = some us := by
  induction us with
  | nil => simp [renderURLUnitsList, parseURLUnitsList]
  | cons u rest ih =>
      have hu := hv u (by simp)
      have hih := ih (fun x hx => hv x (by simp [hx]))
      cases u with
      | cp c =>
          simp only [URLUnit.valid] at hu
          have hne : c ≠ '%' := by
            intro he; subst he; simp [urlUnit_pct_not_urlCodePoint] at hu
          simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList, List.cons_append,
            List.nil_append]
          rw [parseURLUnitsList_cp excluded hne]
          change (if isURLCodePoint c && !excluded c then
            Option.map (.cp c :: ·) (parseURLUnitsList excluded (renderURLUnitsList rest)) else none) = _
          simp [hu, hih]
      | pct h1 h2 =>
          simp only [URLUnit.valid] at hu
          simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList, List.cons_append,
            List.nil_append]
          rw [parseURLUnitsList_pct]
          change (if isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2 then
            Option.map (.pct h1 h2 :: ·) (parseURLUnitsList excluded (renderURLUnitsList rest)) else none) = _
          simp [hu, hih]

theorem urlUnits_render_injective {excluded : Char → Bool} {us₁ us₂ : List URLUnit}
    (hv₁ : ∀ u ∈ us₁, u.valid excluded = true)
    (hv₂ : ∀ u ∈ us₂, u.valid excluded = true)
    (h : renderURLUnitsList us₁ = renderURLUnitsList us₂) : us₁ = us₂ := by
  have h1 := parseURLUnitsList_render excluded us₁ hv₁
  have h2 := parseURLUnitsList_render excluded us₂ hv₂
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

theorem parseURLUnitsList_of_valid (excluded : Char → Bool) (cs : List Char) (us : List URLUnit)
    (hp : parseURLUnitsList excluded cs = some us) :
    (∀ u ∈ us, u.valid excluded = true) ∧ renderURLUnitsList us = cs := by
  match cs with
  | [] =>
      simp only [parseURLUnitsList, Option.some.injEq] at hp
      subst hp
      exact ⟨(fun _ h => nomatch h), rfl⟩
  | c :: rest =>
      by_cases hc : c = '%'
      · subst hc
        cases rest with
        | nil => simp [parseURLUnitsList] at hp
        | cons h1 rest1 =>
            cases rest1 with
            | nil => simp [parseURLUnitsList] at hp
            | cons h2 tail =>
                rw [parseURLUnitsList_pct] at hp
                split at hp
                · next hcond =>
                  cases htail : parseURLUnitsList excluded tail with
                  | none => simp [htail] at hp
                  | some ts =>
                      simp only [htail, Option.map_some, Option.some.injEq] at hp
                      subst hp
                      have ih := parseURLUnitsList_of_valid excluded tail ts htail
                      refine ⟨?_, ?_⟩
                      · intro u hu
                        simp only [List.mem_cons] at hu
                        rcases hu with rfl | hut
                        · exact hcond
                        · exact ih.1 u hut
                      · change URLUnit.renderList (.pct h1 h2) ++ renderURLUnitsList ts = _
                        simp [URLUnit.renderList, ih.2]
                · cases hp
      · rw [parseURLUnitsList_cp excluded hc] at hp
        split at hp
        · next hcond =>
          cases hrest : parseURLUnitsList excluded rest with
          | none => simp [hrest] at hp
          | some ts =>
              simp only [hrest, Option.map_some, Option.some.injEq] at hp
              subst hp
              have ih := parseURLUnitsList_of_valid excluded rest ts hrest
              refine ⟨?_, ?_⟩
              · intro u hu
                simp only [List.mem_cons] at hu
                rcases hu with rfl | hut
                · exact hcond
                · exact ih.1 u hut
              · change URLUnit.renderList (.cp c) ++ renderURLUnitsList ts = _
                simp [URLUnit.renderList, ih.2]
        · cases hp
termination_by cs.length

theorem parseURLUnitsList_eq_some_iff (excluded : Char → Bool) (cs : List Char) :
    (∃ us, parseURLUnitsList excluded cs = some us) ↔
      ∃ us, (∀ u ∈ us, u.valid excluded = true) ∧ renderURLUnitsList us = cs := by
  constructor
  · rintro ⟨us, h⟩
    exact ⟨us, (parseURLUnitsList_of_valid excluded cs us h).1, (parseURLUnitsList_of_valid excluded cs us h).2⟩
  · rintro ⟨us, hv, rfl⟩
    exact ⟨us, parseURLUnitsList_render excluded us hv⟩

theorem validURLUnits_chars {excluded : Char → Bool} (u : ValidURLUnits excluded) :
    ∀ c ∈ u.renderList, c ≠ '%' → isURLCodePoint c = true ∧ excluded c = false := by
  intro c hc hne
  simp only [ValidURLUnits.renderList, renderURLUnitsList, List.mem_flatMap] at hc
  rcases hc with ⟨unit, hu, hcu⟩
  have hv := u.valid unit hu
  cases unit with
  | cp x =>
      simp only [URLUnit.renderList, List.mem_singleton] at hcu
      subst hcu
      simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hv
      exact hv
  | pct h1 h2 =>
      simp only [URLUnit.renderList, List.mem_cons, List.not_mem_nil, or_false] at hcu
      simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hv
      rcases hcu with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · exact ⟨isASCIIHexDigit_isURLCodePoint hv.1.1.1.1, hv.1.2⟩
      · exact ⟨isASCIIHexDigit_isURLCodePoint hv.1.1.1.2, hv.2⟩

end URL
