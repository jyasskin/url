import URL.Spec.Infra

/-!
# Infrastructure Proofs (`URL/Proofs/Infra.lean`)
-/

namespace URL

theorem char_ofNat_toNat_eq {n : Nat} (hn : n.isValidChar) :
    (Char.ofNat n).toNat = n := by
  have hlt : n < 0x110000 := by
    unfold Nat.isValidChar at hn
    rcases hn with h | ⟨_, h⟩ <;> omega
  simp [Char.ofNat, hn, Char.ofNatAux, Char.toNat, UInt32.toNat]

private theorem char_le_iff_toNat_le {a b : Char} : a ≤ b ↔ a.toNat ≤ b.toNat := by
  rfl

theorem isAsciiChar_of_isAsciiAlpha {c : Char} (h : isAsciiAlpha c = true) :
    isAsciiChar c = true := by
  simp only [isAsciiAlpha, isAsciiUpperAlpha, isAsciiLowerAlpha, isAsciiChar,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, char_le_iff_toNat_le] at *
  rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
  · have : 'Z'.toNat = 90 := rfl; omega
  · have : 'z'.toNat = 122 := rfl; omega

theorem isAsciiChar_of_isAsciiDigit {c : Char} (h : isAsciiDigit c = true) :
    isAsciiChar c = true := by
  simp only [isAsciiDigit, isAsciiChar, Bool.and_eq_true, decide_eq_true_eq,
    char_le_iff_toNat_le] at *
  have : '9'.toNat = 57 := rfl; omega

theorem isAsciiChar_of_isAsciiAlnum {c : Char} (h : isAsciiAlnum c = true) :
    isAsciiChar c = true := by
  simp only [isAsciiAlnum, Bool.or_eq_true] at h
  rcases h with h | h
  · exact isAsciiChar_of_isAsciiAlpha h
  · exact isAsciiChar_of_isAsciiDigit h

theorem isAsciiChar_of_isAsciiHexDigit {c : Char} (h : isAsciiHexDigit c = true) :
    isAsciiChar c = true := by
  simp only [isAsciiHexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    char_le_iff_toNat_le] at h
  rcases h with (h | ⟨_, h2⟩) | ⟨_, h2⟩
  · exact isAsciiChar_of_isAsciiDigit h
  · have : 'F'.toNat = 70 := rfl; simp [isAsciiChar]; omega
  · have : 'f'.toNat = 102 := rfl; simp [isAsciiChar]; omega

theorem isURLHostDelimiter_of_isC0OrSpace {c : Char} (h : isC0OrSpace c = true) :
    isURLHostDelimiter c = true := by
  simp only [isC0OrSpace, isURLHostDelimiter, isC0Control, Bool.or_eq_true, decide_eq_true_eq] at *
  by_cases hle : c.toNat ≤ 0x1F
  · simp [hle]
  · have h32 : c.toNat = 0x20 := by omega
    have hsp : c = ' ' := Char.toNat_inj.mp h32
    simp [hsp]

theorem isURLHostDelimiter_of_tabNewline {c : Char} (h : isAsciiTabOrNewline c = true) :
    isURLHostDelimiter c = true := by
  apply isURLHostDelimiter_of_isC0OrSpace
  simp only [isAsciiTabOrNewline, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

theorem isForbiddenDomain_of_forbiddenHost {c : Char} (h : isForbiddenHostCodePoint c = true) :
    isForbiddenDomainCodePoint c = true := by
  simp [isForbiddenDomainCodePoint, h]

theorem isForbiddenDomain_of_delimiter {c : Char} (h : isURLHostDelimiter c = true) :
    isForbiddenDomainCodePoint c = true := by
  simp only [isURLHostDelimiter, isForbiddenDomainCodePoint, isForbiddenHostCodePoint,
    Bool.or_eq_true, beq_iff_eq] at *
  rcases h with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    simp_all

theorem isURLCodePoint_not_c0OrSpace {c : Char} (h : isURLCodePoint c = true) :
    isC0OrSpace c = false := by
  simp only [isC0OrSpace, decide_eq_false_iff_not]
  intro hle
  unfold isURLCodePoint at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  have hlt : ∀ x ∈ ['!', '$', '&', '\'', '(', ')', '*', '+', ',', '-', '.', '/', ':', ';',
      '=', '?', '@', '_', '~'], x.toNat > 0x20 := by decide
  have check_char : ∀ x : Char, x.toNat > 0x20 → c = x → False := by
    intro x hx heq; subst heq; omega
  have h_alnum : isAsciiAlnum c = true → False := by
    intro ha
    simp only [isAsciiAlnum, isAsciiAlpha, isAsciiUpperAlpha, isAsciiLowerAlpha, isAsciiDigit,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, char_le_iff_toNat_le] at ha
    have hA : 'A'.toNat = 65 := rfl
    have ha' : 'a'.toNat = 97 := rfl
    have h0 : '0'.toNat = 48 := rfl
    rcases ha with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> omega
  have h_gt : (0x00A0 ≤ c.toNat ∧ c.toNat ≤ 0x10FFFD) ∧ (!isNoncharacter c) = true → False := by
    intro ⟨⟨ha, _⟩, _⟩; omega
  cases h with
  | inr hr => exact h_gt hr
  | inl hl =>
    repeat (cases hl with
      | inr hx => exact check_char _ (by decide) hx
      | inl hl => ?_)
    exact h_alnum hl

theorem isURLCodePoint_not_asciiTabOrNewline {c : Char} (h : isURLCodePoint c = true) :
    isAsciiTabOrNewline c = false := by
  have hc := isURLCodePoint_not_c0OrSpace h
  simp only [isC0OrSpace, decide_eq_false_iff_not] at hc
  simp only [isAsciiTabOrNewline, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro heq <;> subst heq <;> exact hc (by decide)

theorem isURLCodePoint_ne_hash_backslash {c : Char} (h : isURLCodePoint c = true) :
    c ≠ '#' ∧ c ≠ '\\' := by
  constructor <;> intro heq <;> subst heq <;> revert h <;> decide

/-! ## ASCII lowercase lemmas -/

private theorem asciiLowerChar_upper_spec {c : Char} (h : isAsciiUpperAlpha c = true) :
    (asciiLowerChar c).toNat = c.toNat + 32 ∧ isAsciiLowerAlpha (asciiLowerChar c) = true := by
  unfold asciiLowerChar
  simp only [h, ↓reduceIte]
  simp only [isAsciiUpperAlpha, Bool.and_eq_true, decide_eq_true_eq, char_le_iff_toNat_le] at h
  have hA : 'A'.toNat = 65 := rfl
  have hZ : 'Z'.toNat = 90 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hz : 'z'.toNat = 122 := rfl
  have hvalid : Nat.isValidChar (c.toNat + 32) := by
    unfold Nat.isValidChar; left; omega
  have hval : (Char.ofNat (c.toNat + 32)).toNat = c.toNat + 32 := char_ofNat_toNat_eq hvalid
  refine ⟨hval, ?_⟩
  simp only [isAsciiLowerAlpha, Bool.and_eq_true, decide_eq_true_eq, char_le_iff_toNat_le, hval]
  omega

@[simp]
theorem isAsciiChar_asciiLowerChar (c : Char) :
    isAsciiChar (asciiLowerChar c) = isAsciiChar c := by
  by_cases h : isAsciiUpperAlpha c = true
  · have hs := (asciiLowerChar_upper_spec h).1
    have hu := h
    simp only [isAsciiUpperAlpha, Bool.and_eq_true, decide_eq_true_eq, char_le_iff_toNat_le] at hu
    have hZ : 'Z'.toNat = 90 := rfl
    simp only [isAsciiChar, hs]
    have hc : c.toNat ≤ 0x7F := by omega
    have hl : c.toNat + 32 ≤ 0x7F := by omega
    simp [hc, hl]
  · have hf : isAsciiUpperAlpha c = false := Bool.eq_false_iff.mpr h
    simp [asciiLowerChar, hf]

theorem isAsciiString_asciiLowercase {s : String} (h : isAsciiString s = true) :
    isAsciiString (asciiLowercase s) = true := by
  simp only [isAsciiString, asciiLowercase, String.toList_ofList, List.all_map, List.all_eq_true] at *
  intro c hc
  simp [isAsciiChar_asciiLowerChar, h c hc]

theorem asciiLowerChar_digit {c : Char} (h : isAsciiDigit c = true) : asciiLowerChar c = c := by
  unfold asciiLowerChar isAsciiUpperAlpha
  simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq, char_le_iff_toNat_le] at h
  have h9 : '9'.toNat = 57 := rfl
  have hA : 'A'.toNat = 65 := rfl
  have hnot : ¬('A' ≤ c && c ≤ 'Z') := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, char_le_iff_toNat_le]
    omega
  simp [hnot]

theorem asciiLowerChar_dot : asciiLowerChar '.' = '.' := by decide

theorem asciiLowerChar_idempotent (c : Char) :
    asciiLowerChar (asciiLowerChar c) = asciiLowerChar c := by
  by_cases h : isAsciiUpperAlpha c = true
  · have hlow := (asciiLowerChar_upper_spec h).2
    simp only [isAsciiLowerAlpha, Bool.and_eq_true, decide_eq_true_eq, char_le_iff_toNat_le] at hlow
    have ha : 'a'.toNat = 97 := rfl
    have hZ : 'Z'.toNat = 90 := rfl
    have hnot : isAsciiUpperAlpha (asciiLowerChar c) = false := by
      simp only [isAsciiUpperAlpha, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        char_le_iff_toNat_le]
      right; omega
    conv => lhs; rw [asciiLowerChar]
    simp [hnot]
  · have hf : isAsciiUpperAlpha c = false := Bool.eq_false_iff.mpr h
    have heq : asciiLowerChar c = c := by simp [asciiLowerChar, hf]
    rw [heq, heq]

theorem asciiLowercase_idempotent (s : String) :
    asciiLowercase (asciiLowercase s) = asciiLowercase s := by
  simp only [asciiLowercase, String.toList_ofList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact asciiLowerChar_idempotent c

theorem isAsciiChar_of_isSchemeContChar {c : Char} (h : isSchemeContChar c = true) :
    isAsciiChar c = true := by
  simp only [isSchemeContChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | rfl) | rfl) | rfl
  · exact isAsciiChar_of_isAsciiAlnum h
  · decide
  · decide
  · decide

theorem isAsciiString_of_isURLSchemeString {s : String} (h : isURLSchemeString s = true) :
    isAsciiString s = true := by
  unfold isURLSchemeString at h
  unfold isAsciiString
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons c cs =>
    rw [hs] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true]
    exact ⟨isAsciiChar_of_isAsciiAlpha h.1, fun x hx => isAsciiChar_of_isSchemeContChar (h.2 x hx)⟩

theorem isSchemeContChar_asciiLowerChar {c : Char} (h : isSchemeContChar c = true) :
    isSchemeContChar (asciiLowerChar c) = true := by
  by_cases hu : isAsciiUpperAlpha c = true
  · have hlow := (asciiLowerChar_upper_spec hu).2
    simp [isSchemeContChar, isAsciiAlnum, isAsciiAlpha, hlow]
  · have hf : isAsciiUpperAlpha c = false := Bool.eq_false_iff.mpr hu
    simpa [asciiLowerChar, hf] using h

theorem isURLSchemeString_asciiLowercase {s : String} (h : isURLSchemeString s = true) :
    isURLSchemeString (asciiLowercase s) = true := by
  unfold isURLSchemeString at h ⊢
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons c cs =>
    rw [hs] at h
    simp only [asciiLowercase, String.toList_ofList, hs, List.map_cons,
      Bool.and_eq_true, List.all_map, List.all_eq_true] at h ⊢
    refine ⟨?_, fun x hx => isSchemeContChar_asciiLowerChar (h.2 x hx)⟩
    by_cases hu : isAsciiUpperAlpha c = true
    · simp [isAsciiAlpha, (asciiLowerChar_upper_spec hu).2]
    · have hf : isAsciiUpperAlpha c = false := Bool.eq_false_iff.mpr hu
      simpa [asciiLowerChar, hf] using h.1

theorem isValidLowerScheme_asciiLowercase {s : String} (h : isURLSchemeString s = true) :
    isValidLowerScheme (asciiLowercase s) = true := by
  simp [isValidLowerScheme, isURLSchemeString_asciiLowercase h, asciiLowercase_idempotent]

theorem isWindowsDriveLetter_ascii {s : String} (h : isWindowsDriveLetter s = true) :
    isAsciiString s = true ∧ '/' ∉ s.toList := by
  unfold isWindowsDriveLetter at h
  cases hm : s.toList with
  | nil => simp [hm] at h
  | cons a rest =>
    cases rest with
    | nil => simp [hm] at h
    | cons b rest2 =>
      cases rest2 with
      | cons _ _ => simp [hm] at h
      | nil =>
        rw [hm] at h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        have ha := isAsciiChar_of_isAsciiAlpha h.1
        have hb : isAsciiChar b = true := by
          rcases h.2 with rfl | rfl <;> decide
        have hne1 : a ≠ '/' := by
          intro heq; subst heq; exact absurd h.1 (by decide)
        have hne2 : b ≠ '/' := by
          rcases h.2 with rfl | rfl <;> decide
        refine ⟨?_, ?_⟩
        · simp [isAsciiString, hm, ha, hb]
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hne1.symm, hne2.symm⟩

theorem isNormalizedWindowsDriveLetter_isWindows {s : String}
    (h : isNormalizedWindowsDriveLetter s = true) : isWindowsDriveLetter s = true := by
  unfold isNormalizedWindowsDriveLetter at h
  unfold isWindowsDriveLetter
  cases hm : s.toList with
  | nil => simp [hm] at h
  | cons a rest =>
    cases rest with
    | nil => simp [hm] at h
    | cons b rest2 =>
      cases rest2 with
      | cons _ _ => simp [hm] at h
      | nil =>
        rw [hm] at h
        by_cases hb : b = ':'
        · subst hb; simp_all
        · simp [hb] at h


theorem splitOnChar_nonempty (sep : Char) (cs : List Char) :
    splitOnChar sep cs ≠ [] := by
  induction cs with
  | nil => simp [splitOnChar]
  | cons c cs ih =>
    unfold splitOnChar
    split
    · simp
    · cases splitOnChar sep cs <;> simp

theorem splitOnChar_no_sep (sep : Char) (cs : List Char) :
    ∀ seg ∈ splitOnChar sep cs, sep ∉ seg := by
  induction cs with
  | nil => simp [splitOnChar]
  | cons c cs ih =>
    unfold splitOnChar
    split
    · intro seg hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · simp
      · exact ih seg hmem
    · rename_i hne
      have hne' : c ≠ sep := by simpa [beq_iff_eq] using hne
      cases hs : splitOnChar sep cs with
      | nil => exact absurd hs (splitOnChar_nonempty sep cs)
      | cons h t =>
        intro seg hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · intro hmem'
          simp only [List.mem_cons] at hmem'
          rcases hmem' with rfl | hmem'
          · exact hne' rfl
          · exact ih h (by simp [hs]) hmem'
        · exact ih seg (by simp [hs, hmem])

theorem strSplitOnChar_nonempty (sep : Char) (s : String) :
    strSplitOnChar sep s ≠ [] := by
  unfold strSplitOnChar
  simp [splitOnChar_nonempty]

theorem splitOnChar_all_char {sep : Char} {P : Char → Bool} (hsep : P sep = true) :
    ∀ {cs : List Char}, (∀ seg ∈ splitOnChar sep cs, seg.all P = true) → cs.all P = true
  | [], _ => rfl
  | c :: cs, hall => by
    unfold splitOnChar at hall
    by_cases heq : c = sep
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons] at hall
      have hcs := splitOnChar_all_char hsep (fun seg hmem => hall seg (Or.inr hmem))
      simp [hsep, hcs]
    · have hne : (c == sep) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hall
      cases hs : splitOnChar sep cs with
      | nil => exact absurd hs (splitOnChar_nonempty sep cs)
      | cons h t =>
        rw [hs] at hall
        have hhd := hall (c :: h) (by simp)
        simp only [List.all_cons, Bool.and_eq_true] at hhd
        have hcs : cs.all P = true := by
          apply splitOnChar_all_char hsep
          intro seg hmem
          rw [hs] at hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact hhd.2
          · exact hall seg (by simp [hmem])
        simp [hhd.1, hcs]


theorem stripC0OrSpace_eq_self {cs : List Char}
    (h : hasLeadingOrTrailingC0OrSpace cs = false) : stripC0OrSpace cs = cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    simp only [hasLeadingOrTrailingC0OrSpace, Bool.or_eq_false_iff] at h
    have hc := h.1
    have hd := h.2
    have hlead : stripLeadingC0OrSpace (c :: rest) = c :: rest := by
      simp [stripLeadingC0OrSpace, hc]
    unfold stripC0OrSpace stripTrailingC0OrSpace
    rw [hlead]
    cases hrev : (c :: rest).reverse with
    | nil =>
      have : (c :: rest).reverse ≠ [] := by simp
      contradiction
    | cons d restRev =>
      rw [hrev] at hd
      have htrail : stripLeadingC0OrSpace (d :: restRev) = d :: restRev := by
        simp [stripLeadingC0OrSpace, hd]
      rw [htrail, ← hrev, List.reverse_reverse]

theorem removeAsciiTabOrNewline_eq_self {cs : List Char}
    (h : cs.any isAsciiTabOrNewline = false) : removeAsciiTabOrNewline cs = cs := by
  unfold removeAsciiTabOrNewline
  rw [List.filter_eq_self]
  intro c hc
  simp only [List.any_eq_false] at h
  simp [h c hc]

theorem utf8EncodeChars_append (a b : List Char) :
    utf8EncodeChars (a ++ b) = utf8EncodeChars a ++ utf8EncodeChars b := by
  simp [utf8EncodeChars, List.flatMap_append]


private theorem utf8_reassemble_2 {v : Nat} (hv : v ≤ 2047) :
    (((v / 64 + 192) &&& 0x1F) <<< 6) ||| ((v % 64 + 128) &&& 0x3F) = v := by
  have h0 : 0x1F = 2 ^ 5 - 1 := rfl
  have h1 : 0x3F = 2 ^ 6 - 1 := rfl
  rw [h0, h1, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have hm1 : (v / 64 + 192) % 32 = v / 64 := by omega
  have hm2 : (v % 64 + 128) % 64 = v % 64 := by omega
  rw [hm1, hm2, show (64 : Nat) = 2 ^ 6 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 6
  · have hge : ¬(i ≥ 6) := by omega
    simp [hi, hge]
  · have hge : i ≥ 6 := by omega
    have hadd : i - 6 + 6 = i := by omega
    simp [hi, hge, hadd]

private theorem utf8_reassemble_3 {v : Nat} (hv : v ≤ 65535) :
    (((v / 4096 + 224) &&& 0x0F) <<< 12) |||
    (((v / 64 % 64 + 128) &&& 0x3F) <<< 6) |||
    ((v % 64 + 128) &&& 0x3F) = v := by
  have h0 : 0x0F = 2 ^ 4 - 1 := rfl
  have h1 : 0x3F = 2 ^ 6 - 1 := rfl
  rw [h0, h1, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  have hm1 : (v / 4096 + 224) % 16 = v / 4096 := by omega
  have hm2 : (v / 64 % 64 + 128) % 64 = v / 64 % 64 := by omega
  have hm3 : (v % 64 + 128) % 64 = v % 64 := by omega
  rw [hm1, hm2, hm3]
  have hdiv : v / 4096 = (v / 2 ^ 6) / 2 ^ 6 := by omega
  rw [hdiv, show (64 : Nat) = 2 ^ 6 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi6 : i < 6
  · have hn6 : ¬(i ≥ 6) := by omega
    have hn12 : ¬(i ≥ 12) := by omega
    simp [hi6, hn6, hn12]
  · by_cases hi12 : i < 12
    · have hg6 : i ≥ 6 := by omega
      have hn12 : ¬(i ≥ 12) := by omega
      have hsub : i - 6 < 6 := by omega
      have hadd : i - 6 + 6 = i := by omega
      simp [hi6, hg6, hn12, hsub, hadd]
    · have hg6 : i ≥ 6 := by omega
      have hg12 : i ≥ 12 := by omega
      have hn6 : ¬(i - 6 < 6) := by omega
      have hadd : i - 12 + 6 + 6 = i := by omega
      simp [hi6, hg6, hg12, hn6, hadd]

private theorem utf8_reassemble_4 {v : Nat} (hv : v < 0x110000) :
    (((v / 262144 + 240) &&& 0x07) <<< 18) |||
    (((v / 4096 % 64 + 128) &&& 0x3F) <<< 12) |||
    (((v / 64 % 64 + 128) &&& 0x3F) <<< 6) |||
    ((v % 64 + 128) &&& 0x3F) = v := by
  have h0 : 0x07 = 2 ^ 3 - 1 := rfl
  have h1 : 0x3F = 2 ^ 6 - 1 := rfl
  rw [h0, h1, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have hm1 : (v / 262144 + 240) % 8 = v / 262144 := by omega
  have hm2 : (v / 4096 % 64 + 128) % 64 = v / 4096 % 64 := by omega
  have hm3 : (v / 64 % 64 + 128) % 64 = v / 64 % 64 := by omega
  have hm4 : (v % 64 + 128) % 64 = v % 64 := by omega
  rw [hm1, hm2, hm3, hm4]
  have hd1 : v / 262144 = ((v / 2 ^ 6) / 2 ^ 6) / 2 ^ 6 := by omega
  have hd2 : v / 4096 = (v / 2 ^ 6) / 2 ^ 6 := by omega
  rw [hd1, hd2, show (64 : Nat) = 2 ^ 6 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi6 : i < 6
  · have hn6 : ¬(i ≥ 6) := by omega
    have hn12 : ¬(i ≥ 12) := by omega
    have hn18 : ¬(i ≥ 18) := by omega
    simp [hi6, hn6, hn12, hn18]
  · by_cases hi12 : i < 12
    · have hg6 : i ≥ 6 := by omega
      have hn12 : ¬(i ≥ 12) := by omega
      have hn18 : ¬(i ≥ 18) := by omega
      have hs6 : i - 6 < 6 := by omega
      have ha6 : i - 6 + 6 = i := by omega
      simp [hi6, hg6, hn12, hn18, hs6, ha6]
    · by_cases hi18 : i < 18
      · have hg6 : i ≥ 6 := by omega
        have hg12 : i ≥ 12 := by omega
        have hn18 : ¬(i ≥ 18) := by omega
        have hn6 : ¬(i - 6 < 6) := by omega
        have hs12 : i - 12 < 6 := by omega
        have ha12 : i - 12 + 6 + 6 = i := by omega
        simp [hi6, hg6, hg12, hn18, hn6, hs12, ha12]
      · have hg6 : i ≥ 6 := by omega
        have hg12 : i ≥ 12 := by omega
        have hg18 : i ≥ 18 := by omega
        have hn6 : ¬(i - 6 < 6) := by omega
        have hn12 : ¬(i - 12 < 6) := by omega
        have ha18 : i - 18 + 6 + 6 + 6 = i := by omega
        simp [hi6, hg6, hg12, hg18, hn6, hn12, ha18]

private theorem utf8DecodeLossy_utf8EncodeChar_cons (c : Char) (rest : List UInt8) :
    utf8DecodeLossy (String.utf8EncodeChar c ++ rest) = c :: utf8DecodeLossy rest := by
  have hc_valid := c.valid
  unfold Nat.isValidChar UInt32.isValidChar at hc_valid
  let v := c.val.toNat
  have hvalid : v < 0xD800 ∨ (0xE000 ≤ v ∧ v < 0x110000) := by
    rcases hc_valid with h1 | ⟨h1, h2⟩
    · left; exact h1
    · right; exact ⟨h1, h2⟩
  have hc_eq : Char.ofNat v = c := by
    apply Char.toNat_inj.mp
    have hv_valid : Nat.isValidChar v := by unfold Nat.isValidChar; omega
    exact char_ofNat_toNat_eq hv_valid
  unfold String.utf8EncodeChar
  dsimp only
  change utf8DecodeLossy ((if v ≤ 127 then [UInt8.ofNat v]
    else if v ≤ 2047 then [UInt8.ofNat (v / 64 % 32 + 192), UInt8.ofNat (v % 64 + 128)]
    else if v ≤ 65535 then [UInt8.ofNat (v / 4096 % 16 + 224), UInt8.ofNat (v / 64 % 64 + 128), UInt8.ofNat (v % 64 + 128)]
    else [UInt8.ofNat (v / 262144 % 8 + 240), UInt8.ofNat (v / 4096 % 64 + 128), UInt8.ofNat (v / 64 % 64 + 128), UInt8.ofNat (v % 64 + 128)]) ++ rest) = c :: utf8DecodeLossy rest
  by_cases h1 : v ≤ 127
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append]
    conv => lhs; unfold utf8DecodeLossy
    have hb0 : UInt8.ofNat v ≤ 0x7F := by
      change (UInt8.ofNat v).toNat ≤ 0x7F
      simp; omega
    have hto : (UInt8.ofNat v).toNat = v := by simp; omega
    simp only [hb0, ↓reduceIte, hto, hc_eq]
  · by_cases h2 : v ≤ 2047
    · simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append]
      conv => lhs; unfold utf8DecodeLossy
      have hb0_val : (UInt8.ofNat (v / 64 % 32 + 192)).toNat = v / 64 + 192 := by
        simp; omega
      have hb1_val : (UInt8.ofNat (v % 64 + 128)).toNat = v % 64 + 128 := by
        simp; omega
      have hn1 : ¬(UInt8.ofNat (v / 64 % 32 + 192) ≤ 0x7F) := by
        change ¬((UInt8.ofNat (v / 64 % 32 + 192)).toNat ≤ 0x7F); omega
      have hc2 : (0xC2 ≤ UInt8.ofNat (v / 64 % 32 + 192) &&
          UInt8.ofNat (v / 64 % 32 + 192) ≤ 0xDF) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · change 0xC2 ≤ (UInt8.ofNat (v / 64 % 32 + 192)).toNat
          rw [hb0_val]; omega
        · change (UInt8.ofNat (v / 64 % 32 + 192)).toNat ≤ 0xDF
          rw [hb0_val]; omega
      have hc8 : (0x80 ≤ UInt8.ofNat (v % 64 + 128) &&
          UInt8.ofNat (v % 64 + 128) ≤ 0xBF) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · change 0x80 ≤ (UInt8.ofNat (v % 64 + 128)).toNat
          rw [hb1_val]; omega
        · change (UInt8.ofNat (v % 64 + 128)).toNat ≤ 0xBF
          rw [hb1_val]; omega
      simp only [hn1, ↓reduceIte, hc2, hc8, hb0_val, hb1_val, utf8_reassemble_2 h2, hc_eq]
    · by_cases h3 : v ≤ 65535
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append]
        conv => lhs; unfold utf8DecodeLossy
        have hb0_val : (UInt8.ofNat (v / 4096 % 16 + 224)).toNat = v / 4096 + 224 := by
          simp; omega
        have hb1_val : (UInt8.ofNat (v / 64 % 64 + 128)).toNat = v / 64 % 64 + 128 := by
          simp; omega
        have hb2_val : (UInt8.ofNat (v % 64 + 128)).toNat = v % 64 + 128 := by
          simp; omega
        have hn1 : ¬(UInt8.ofNat (v / 4096 % 16 + 224) ≤ 0x7F) := by
          change ¬((UInt8.ofNat (v / 4096 % 16 + 224)).toNat ≤ 0x7F); omega
        have hn2 : (0xC2 ≤ UInt8.ofNat (v / 4096 % 16 + 224) &&
            UInt8.ofNat (v / 4096 % 16 + 224) ≤ 0xDF) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          right; change ¬((UInt8.ofNat (v / 4096 % 16 + 224)).toNat ≤ 0xDF); omega
        have he0 : (0xE0 ≤ UInt8.ofNat (v / 4096 % 16 + 224) &&
            UInt8.ofNat (v / 4096 % 16 + 224) ≤ 0xEF) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · change 0xE0 ≤ (UInt8.ofNat (v / 4096 % 16 + 224)).toNat
            rw [hb0_val]; omega
          · change (UInt8.ofNat (v / 4096 % 16 + 224)).toNat ≤ 0xEF
            rw [hb0_val]; omega
        have hb1_range :
            ((if UInt8.ofNat (v / 4096 % 16 + 224) == 0xE0 then (0xA0 : UInt8) else 0x80) ≤
              UInt8.ofNat (v / 64 % 64 + 128) &&
            UInt8.ofNat (v / 64 % 64 + 128) ≤
              (if UInt8.ofNat (v / 4096 % 16 + 224) == 0xED then (0x9F : UInt8) else 0xBF)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor <;> split <;> rename_i heq
          · rw [beq_iff_eq] at heq
            have h0 : (UInt8.ofNat (v / 4096 % 16 + 224)).toNat = 0xE0 := by
              simpa using congrArg UInt8.toNat heq
            change 0xA0 ≤ (UInt8.ofNat (v / 64 % 64 + 128)).toNat
            rw [hb1_val]; rw [hb0_val] at h0; omega
          · change 0x80 ≤ (UInt8.ofNat (v / 64 % 64 + 128)).toNat
            rw [hb1_val]; omega
          · rw [beq_iff_eq] at heq
            have h0 : (UInt8.ofNat (v / 4096 % 16 + 224)).toNat = 0xED := by
              simpa using congrArg UInt8.toNat heq
            change (UInt8.ofNat (v / 64 % 64 + 128)).toNat ≤ 0x9F
            rw [hb1_val]; rw [hb0_val] at h0; omega
          · change (UInt8.ofNat (v / 64 % 64 + 128)).toNat ≤ 0xBF
            rw [hb1_val]; omega
        have hb2_range : (0x80 ≤ UInt8.ofNat (v % 64 + 128) &&
            UInt8.ofNat (v % 64 + 128) ≤ 0xBF) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · change 0x80 ≤ (UInt8.ofNat (v % 64 + 128)).toNat
            rw [hb2_val]; omega
          · change (UInt8.ofNat (v % 64 + 128)).toNat ≤ 0xBF
            rw [hb2_val]; omega
        simp only [hn1, hn2, Bool.false_eq_true, ↓reduceIte, he0, hb1_range, hb2_range,
          hb0_val, hb1_val, hb2_val, utf8_reassemble_3 h3, hc_eq]
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append]
        conv => lhs; unfold utf8DecodeLossy
        have hv_lt : v < 0x110000 := by omega
        have hb0_val : (UInt8.ofNat (v / 262144 % 8 + 240)).toNat = v / 262144 + 240 := by
          simp; omega
        have hb1_val : (UInt8.ofNat (v / 4096 % 64 + 128)).toNat = v / 4096 % 64 + 128 := by
          simp; omega
        have hb2_val : (UInt8.ofNat (v / 64 % 64 + 128)).toNat = v / 64 % 64 + 128 := by
          simp; omega
        have hb3_val : (UInt8.ofNat (v % 64 + 128)).toNat = v % 64 + 128 := by
          simp; omega
        have hn1 : ¬(UInt8.ofNat (v / 262144 % 8 + 240) ≤ 0x7F) := by
          change ¬((UInt8.ofNat (v / 262144 % 8 + 240)).toNat ≤ 0x7F); omega
        have hn2 : (0xC2 ≤ UInt8.ofNat (v / 262144 % 8 + 240) &&
            UInt8.ofNat (v / 262144 % 8 + 240) ≤ 0xDF) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          right; change ¬((UInt8.ofNat (v / 262144 % 8 + 240)).toNat ≤ 0xDF); omega
        have hn3 : (0xE0 ≤ UInt8.ofNat (v / 262144 % 8 + 240) &&
            UInt8.ofNat (v / 262144 % 8 + 240) ≤ 0xEF) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          right; change ¬((UInt8.ofNat (v / 262144 % 8 + 240)).toNat ≤ 0xEF); omega
        have hf0 : (0xF0 ≤ UInt8.ofNat (v / 262144 % 8 + 240) &&
            UInt8.ofNat (v / 262144 % 8 + 240) ≤ 0xF4) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · change 0xF0 ≤ (UInt8.ofNat (v / 262144 % 8 + 240)).toNat
            rw [hb0_val]; omega
          · change (UInt8.ofNat (v / 262144 % 8 + 240)).toNat ≤ 0xF4
            rw [hb0_val]; omega
        have hb1_range :
            ((if UInt8.ofNat (v / 262144 % 8 + 240) == 0xF0 then (0x90 : UInt8) else 0x80) ≤
              UInt8.ofNat (v / 4096 % 64 + 128) &&
            UInt8.ofNat (v / 4096 % 64 + 128) ≤
              (if UInt8.ofNat (v / 262144 % 8 + 240) == 0xF4 then (0x8F : UInt8) else 0xBF)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor <;> split <;> rename_i heq
          · rw [beq_iff_eq] at heq
            have h0 : (UInt8.ofNat (v / 262144 % 8 + 240)).toNat = 0xF0 := by
              simpa using congrArg UInt8.toNat heq
            change 0x90 ≤ (UInt8.ofNat (v / 4096 % 64 + 128)).toNat
            rw [hb1_val]; rw [hb0_val] at h0; omega
          · change 0x80 ≤ (UInt8.ofNat (v / 4096 % 64 + 128)).toNat
            rw [hb1_val]; omega
          · rw [beq_iff_eq] at heq
            have h0 : (UInt8.ofNat (v / 262144 % 8 + 240)).toNat = 0xF4 := by
              simpa using congrArg UInt8.toNat heq
            change (UInt8.ofNat (v / 4096 % 64 + 128)).toNat ≤ 0x8F
            rw [hb1_val]; rw [hb0_val] at h0; omega
          · change (UInt8.ofNat (v / 4096 % 64 + 128)).toNat ≤ 0xBF
            rw [hb1_val]; omega
        have hb2_range : (0x80 ≤ UInt8.ofNat (v / 64 % 64 + 128) &&
            UInt8.ofNat (v / 64 % 64 + 128) ≤ 0xBF) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · change 0x80 ≤ (UInt8.ofNat (v / 64 % 64 + 128)).toNat
            rw [hb2_val]; omega
          · change (UInt8.ofNat (v / 64 % 64 + 128)).toNat ≤ 0xBF
            rw [hb2_val]; omega
        have hb3_range : (0x80 ≤ UInt8.ofNat (v % 64 + 128) &&
            UInt8.ofNat (v % 64 + 128) ≤ 0xBF) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · change 0x80 ≤ (UInt8.ofNat (v % 64 + 128)).toNat
            rw [hb3_val]; omega
          · change (UInt8.ofNat (v % 64 + 128)).toNat ≤ 0xBF
            rw [hb3_val]; omega
        simp only [hn1, hn2, hn3, Bool.false_eq_true, ↓reduceIte, hf0, hb1_range, hb2_range, hb3_range,
          hb0_val, hb1_val, hb2_val, hb3_val, utf8_reassemble_4 hv_lt, hc_eq]

theorem utf8DecodeLossy_utf8EncodeChars (cs : List Char) :
    utf8DecodeLossy (utf8EncodeChars cs) = cs := by
  induction cs with
  | nil => simp [utf8EncodeChars, utf8DecodeLossy]
  | cons c rest ih =>
    simp only [utf8EncodeChars, List.flatMap_cons]
    rw [utf8DecodeLossy_utf8EncodeChar_cons, ← utf8EncodeChars, ih]

private theorem utf8EncodeChar_bom :
    String.utf8EncodeChar '\uFEFF' = [0xEF, 0xBB, 0xBF] := by
  decide

private theorem utf8EncodeChar_not_bom_prefix {c : Char} (hc : c ≠ '\uFEFF') (rest : List UInt8) :
    ¬∃ tl, String.utf8EncodeChar c ++ rest = 0xEF :: 0xBB :: 0xBF :: tl := by
  intro ⟨tl, h⟩
  have hc_valid := c.valid
  unfold Nat.isValidChar UInt32.isValidChar at hc_valid
  let v := c.val.toNat
  have hv_ne : v ≠ 0xFEFF := by
    intro heq
    apply hc
    exact Char.toNat_inj.mp heq
  unfold String.utf8EncodeChar at h
  dsimp only at h
  change (if v ≤ 127 then [UInt8.ofNat v]
    else if v ≤ 2047 then [UInt8.ofNat (v / 64 % 32 + 192), UInt8.ofNat (v % 64 + 128)]
    else if v ≤ 65535 then [UInt8.ofNat (v / 4096 % 16 + 224), UInt8.ofNat (v / 64 % 64 + 128), UInt8.ofNat (v % 64 + 128)]
    else [UInt8.ofNat (v / 262144 % 8 + 240), UInt8.ofNat (v / 4096 % 64 + 128), UInt8.ofNat (v / 64 % 64 + 128), UInt8.ofNat (v % 64 + 128)]) ++ rest =
    0xEF :: 0xBB :: 0xBF :: tl at h
  by_cases h1 : v ≤ 127
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h
    have h0 := congrArg UInt8.toNat h.1
    simp [UInt8.toNat_ofNat] at h0; omega
  · by_cases h2 : v ≤ 2047
    · simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h
      have h0 := congrArg UInt8.toNat h.1
      simp [UInt8.toNat_ofNat] at h0; omega
    · by_cases h3 : v ≤ 65535
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h
        have h0 := congrArg UInt8.toNat h.1
        have h1' := congrArg UInt8.toNat h.2.1
        have h2' := congrArg UInt8.toNat h.2.2.1
        simp [UInt8.toNat_ofNat] at h0 h1' h2'
        omega
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h
        have h0 := congrArg UInt8.toNat h.1
        have hlt : v < 0x110000 := by
          rcases hc_valid with ha | ⟨_, hb⟩ <;> omega
        simp [UInt8.toNat_ofNat] at h0; omega

theorem utf8DecodeWithoutBOM_utf8Encode_bom (cs : List Char) :
    utf8DecodeWithoutBOM (utf8EncodeChars ('\uFEFF' :: cs)) = String.ofList cs := by
  unfold utf8DecodeWithoutBOM utf8EncodeChars
  simp only [List.flatMap_cons, utf8EncodeChar_bom, List.cons_append, List.nil_append]
  rw [← utf8EncodeChars, utf8DecodeLossy_utf8EncodeChars]

theorem utf8DecodeWithoutBOM_utf8Encode_no_bom {cs : List Char}
    (hno : ∀ rest, cs ≠ '\uFEFF' :: rest) :
    utf8DecodeWithoutBOM (utf8EncodeChars cs) = String.ofList cs := by
  cases cs with
  | nil => simp [utf8DecodeWithoutBOM, utf8EncodeChars, utf8DecodeLossy]
  | cons c rest =>
    have hne : c ≠ '\uFEFF' := fun heq => hno rest (by simp [heq])
    unfold utf8DecodeWithoutBOM
    have hnot : ¬∃ tl, utf8EncodeChars (c :: rest) = 0xEF :: 0xBB :: 0xBF :: tl := by
      simpa [utf8EncodeChars, List.flatMap_cons] using
        utf8EncodeChar_not_bom_prefix hne (utf8EncodeChars rest)
    dsimp only
    split
    · next tl heq => exact absurd ⟨tl, heq⟩ hnot
    · rw [utf8DecodeLossy_utf8EncodeChars]

theorem utf8DecodeWithoutBOM_utf8EncodeString_no_bom {s : String}
    (hno : s.toList.head? ≠ some '\uFEFF') :
    utf8DecodeWithoutBOM (utf8EncodeString s) = s := by
  unfold utf8EncodeString
  rw [utf8DecodeWithoutBOM_utf8Encode_no_bom]
  · exact String.ofList_toList
  · intro rest heq
    rw [heq] at hno
    simp at hno

theorem utf8DecodeWithoutBOM_ascii {s : String} (h : isAsciiString s = true) :
    utf8DecodeWithoutBOM (utf8EncodeString s) = s := by
  apply utf8DecodeWithoutBOM_utf8EncodeString_no_bom
  cases hlist : s.toList with
  | nil => simp
  | cons c cs =>
    simp only [isAsciiString, hlist, List.all_cons, Bool.and_eq_true] at h
    intro heq
    simp only [List.head?_cons, Option.some.injEq] at heq
    have hc := h.1
    rw [heq] at hc
    exact absurd hc (by decide)

namespace URLUnit

theorem wellFormed_of_valid {excl : Char → Bool} {u : URLUnit} (h : u.Valid excl = true) :
    u.WellFormed = true := by
  cases u with
  | char c => simp [Valid, WellFormed] at *; exact h.1.2
  | pct _ _ => rfl

/-- **URL units unique tokenization lemma**:
    If two lists of well-formed `URLUnit`s flatten to the same character sequence,
    they are identical unit-for-unit. -/
theorem flatten_injective :
    ∀ {us₁ us₂ : List URLUnit},
      us₁.all WellFormed = true →
      us₂.all WellFormed = true →
      flatten us₁ = flatten us₂ →
      us₁ = us₂
  | [], [], _, _, _ => rfl
  | [], u :: _, _, _, h => by cases u <;> simp [flatten, toChars] at h
  | u :: _, [], _, _, h => by cases u <;> simp [flatten, toChars] at h
  | u₁ :: us₁, u₂ :: us₂, hw₁, hw₂, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hw₁ hw₂
    simp only [flatten, List.flatMap_cons] at h
    cases u₁ with
    | char c₁ =>
      cases u₂ with
      | char c₂ =>
        simp only [toChars, List.cons_append, List.nil_append, List.cons.injEq] at h
        rcases h with ⟨rfl, htail⟩
        congr 1
        exact flatten_injective hw₁.2 hw₂.2 htail
      | pct a b =>
        simp only [WellFormed, bne_iff_ne, ne_eq] at hw₁
        simp only [toChars, List.cons_append, List.nil_append, List.cons.injEq] at h
        exact absurd h.1 hw₁.1
    | pct a₁ b₁ =>
      cases u₂ with
      | char c₂ =>
        simp only [WellFormed, bne_iff_ne, ne_eq] at hw₂
        simp only [toChars, List.cons_append, List.nil_append, List.cons.injEq] at h
        exact absurd h.1.symm hw₂.1
      | pct a₂ b₂ =>
        simp only [toChars, List.cons_append, List.nil_append, List.cons.injEq] at h
        rcases h with ⟨_, rfl, rfl, htail⟩
        congr 1
        exact flatten_injective hw₁.2 hw₂.2 htail

end URLUnit

theorem validURLUnits_wellFormed {excl : Char → Bool} {us : List URLUnit}
    (h : ValidURLUnits excl us = true) : us.all URLUnit.WellFormed = true := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨URLUnit.wellFormed_of_valid h.1, ih h.2⟩

theorem validURLUnits_flatten_inj {excl₁ excl₂ : Char → Bool} {us₁ us₂ : List URLUnit}
    (h₁ : ValidURLUnits excl₁ us₁ = true) (h₂ : ValidURLUnits excl₂ us₂ = true)
    (heq : URLUnit.flatten us₁ = URLUnit.flatten us₂) : us₁ = us₂ :=
  URLUnit.flatten_injective (validURLUnits_wellFormed h₁) (validURLUnits_wellFormed h₂) heq


theorem tokenizeURLUnits?_sound {excl : Char → Bool} {cs : List Char} {us : List URLUnit}
    (h : tokenizeURLUnits? excl cs = some us) :
    ValidURLUnits excl us = true ∧ URLUnit.flatten us = cs := by
  match cs with
  | [] =>
    simp [tokenizeURLUnits?] at h
    subst h
    simp [ValidURLUnits, URLUnit.flatten]
  | c :: rest =>
    unfold tokenizeURLUnits? at h
    split at h
    · contradiction
    · rename_i hne_excl
      split at h
      · rename_i h_pct
        have rfl_pct : c = '%' := by simpa [beq_iff_eq] using h_pct
        subst rfl_pct
        cases rest with
        | nil => simp at h
        | cons h1 r1 =>
          cases r1 with
          | nil => simp at h
          | cons h2 r2 =>
            dsimp at h
            split at h
            · rename_i hhex
              simp only [Option.map_eq_some_iff] at h
              rcases h with ⟨us', hrec, rfl⟩
              have ih := tokenizeURLUnits?_sound hrec
              simp only [ValidURLUnits, List.all_cons, URLUnit.Valid, Bool.and_eq_true,
                URLUnit.flatten, List.flatMap_cons, URLUnit.toChars] at *
              have hexcl_pct : (!excl '%') = true := by simpa using hne_excl
              have hhex1 : isAsciiHexDigit h1 = true := hhex.1
              have hhex2 : isAsciiHexDigit h2 = true := hhex.2
              refine ⟨⟨⟨⟨hexcl_pct, hhex1⟩, hhex2⟩, ih.1⟩, ?_⟩
              simp [ih.2]
            · contradiction
      · rename_i hne_pct
        split at h
        · rename_i hcp
          simp only [Option.map_eq_some_iff] at h
          rcases h with ⟨us', hrec, rfl⟩
          have ih := tokenizeURLUnits?_sound hrec
          simp only [ValidURLUnits, List.all_cons, URLUnit.Valid, Bool.and_eq_true,
            URLUnit.flatten, List.flatMap_cons, URLUnit.toChars] at *
          have hne_pct' : (c != '%') = true := by simpa [bne_iff_ne, beq_iff_eq] using hne_pct
          have hexcl_c : (!excl c) = true := by simpa using hne_excl
          refine ⟨⟨⟨⟨hcp, hne_pct'⟩, hexcl_c⟩, ih.1⟩, ?_⟩
          simp [ih.2]
        · contradiction
termination_by cs.length

theorem tokenizeURLUnits?_complete {excl : Char → Bool} {us : List URLUnit}
    (hv : ValidURLUnits excl us = true) :
    tokenizeURLUnits? excl (URLUnit.flatten us) = some us := by
  induction us with
  | nil => simp [URLUnit.flatten, tokenizeURLUnits?]
  | cons u us ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at hv
    have ih' := ih hv.2
    cases u with
    | char c =>
      have hv1 := hv.1
      simp only [URLUnit.Valid, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hv1
      change tokenizeURLUnits? excl (c :: URLUnit.flatten us) = some (URLUnit.char c :: us)
      unfold tokenizeURLUnits?
      have hne_pct : (c == '%') = false := by simpa [beq_iff_eq] using hv1.1.2
      simp [hv1.2, hne_pct, hv1.1.1, ih']
    | pct h1 h2 =>
      have hv1 := hv.1
      simp only [URLUnit.Valid, Bool.and_eq_true, Bool.not_eq_true'] at hv1
      change tokenizeURLUnits? excl ('%' :: h1 :: h2 :: URLUnit.flatten us) =
        some (URLUnit.pct h1 h2 :: us)
      unfold tokenizeURLUnits?
      simp [hv1.1.1, hv1.1.2, hv1.2, ih']

theorem isURLUnits_eq_isSome_tokenize {excl : Char → Bool} (cs : List Char) :
    isURLUnits excl cs = (tokenizeURLUnits? excl cs).isSome := by
  match cs with
  | [] => simp [isURLUnits, tokenizeURLUnits?]
  | c :: rest =>
    unfold isURLUnits tokenizeURLUnits?
    split
    · simp
    · split
      · cases rest with
        | nil => simp
        | cons h1 r1 =>
          cases r1 with
          | nil => simp
          | cons h2 r2 =>
            dsimp
            by_cases hhex : (isAsciiHexDigit h1 && isAsciiHexDigit h2) = true
            · have ih := isURLUnits_eq_isSome_tokenize (excl := excl) r2
              simp [hhex, ih]
            · have hnot : (isAsciiHexDigit h1 && isAsciiHexDigit h2) = false :=
                Bool.eq_false_iff.mpr hhex
              simp [hnot]
      · split
        · have ih := isURLUnits_eq_isSome_tokenize (excl := excl) rest
          simp [ih]
        · simp
termination_by cs.length

theorem isURLUnits_iff_exists {excl : Char → Bool} {cs : List Char} :
    isURLUnits excl cs = true ↔ ∃ us, ValidURLUnits excl us = true ∧ URLUnit.flatten us = cs := by
  rw [isURLUnits_eq_isSome_tokenize]
  constructor
  · intro h
    cases ht : tokenizeURLUnits? excl cs with
    | none => simp [ht] at h
    | some us => exact ⟨us, tokenizeURLUnits?_sound ht⟩
  · rintro ⟨us, hv, rfl⟩
    rw [tokenizeURLUnits?_complete hv]
    rfl

theorem isURLUnits_mono {excl₁ excl₂ : Char → Bool}
    (hmono : ∀ c, excl₂ c = true → excl₁ c = true)
    {us : List URLUnit} (h : ValidURLUnits excl₁ us = true) :
    ValidURLUnits excl₂ us = true := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih h.2⟩
    cases u with
    | char c =>
      have hu := h.1
      simp only [URLUnit.Valid, Bool.and_eq_true, Bool.not_eq_true'] at hu ⊢
      refine ⟨hu.1, ?_⟩
      cases hx : excl₂ c with
      | false => rfl
      | true => rw [hmono c hx] at hu; cases hu.2
    | pct h1 h2 =>
      have hu := h.1
      simp only [URLUnit.Valid, Bool.and_eq_true, Bool.not_eq_true'] at hu ⊢
      refine ⟨⟨?_, hu.1.2⟩, hu.2⟩
      cases hx : excl₂ '%' with
      | false => rfl
      | true => rw [hmono '%' hx] at hu; cases hu.1.1

private theorem hexDigit_safe_props {d : Char} (hd : isAsciiHexDigit d = true) :
    isC0OrSpace d = false ∧ isAsciiTabOrNewline d = false ∧ d ≠ '#' ∧ d ≠ '\\' := by
  have hd_le : '0'.toNat ≤ d.toNat ∧ d.toNat ≤ 'f'.toNat := by
    simp only [isAsciiHexDigit, isAsciiDigit, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, char_le_iff_toNat_le] at hd
    rcases hd with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · have : '9'.toNat = 57 := rfl; have : 'f'.toNat = 102 := rfl; omega
    · have : '0'.toNat = 48 := rfl; have : 'A'.toNat = 65 := rfl; have : 'F'.toNat = 70 := rfl
      have : 'f'.toNat = 102 := rfl; omega
    · have : '0'.toNat = 48 := rfl; have : 'a'.toNat = 97 := rfl; omega
  have h0 : '0'.toNat = 48 := rfl
  have hc0 : isC0OrSpace d = false := by
    simp only [isC0OrSpace, decide_eq_false_iff_not]; omega
  have htn : isAsciiTabOrNewline d = false := by
    simp only [isAsciiTabOrNewline, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro heq <;> subst heq <;> revert hd <;> decide
  have hne1 : d ≠ '#' := by intro heq; subst heq; revert hd; decide
  have hne2 : d ≠ '\\' := by intro heq; subst heq; revert hd; decide
  exact ⟨hc0, htn, hne1, hne2⟩

theorem validURLUnits_isAscii_no_c0_tab_hash_backslash {excl : Char → Bool}
    {us : List URLUnit} (hv : ValidURLUnits excl us = true) :
    ∀ c ∈ URLUnit.flatten us,
      isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false ∧ c ≠ '#' ∧ c ≠ '\\' := by
  induction us with
  | nil => simp [URLUnit.flatten]
  | cons u us ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at hv
    have ih' := ih hv.2
    intro x hx
    simp only [URLUnit.flatten, List.flatMap_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · cases u with
      | char c =>
        simp only [URLUnit.toChars, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        have hcp : isURLCodePoint x = true := by
          have := hv.1; simp [URLUnit.Valid] at this; exact this.1.1
        have hnb := isURLCodePoint_ne_hash_backslash hcp
        exact ⟨isURLCodePoint_not_c0OrSpace hcp, isURLCodePoint_not_asciiTabOrNewline hcp, hnb.1, hnb.2⟩
      | pct h1 h2 =>
        have hv1 := hv.1
        simp only [URLUnit.Valid, Bool.and_eq_true] at hv1
        simp only [URLUnit.toChars, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · decide
        · exact hexDigit_safe_props hv1.1.2
        · exact hexDigit_safe_props hv1.2
    · exact ih' x hx

theorem validURLUnits_not_mem_excluded {excl : Char → Bool} {us : List URLUnit}
    (hnohex : ∀ d, isAsciiHexDigit d = true → excl d = false)
    (hv : ValidURLUnits excl us = true) {c : Char} (hc : excl c = true) :
    c ∉ URLUnit.flatten us := by
  induction us with
  | nil => simp [URLUnit.flatten]
  | cons u us ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at hv
    simp only [URLUnit.flatten, List.flatMap_cons, List.mem_append, not_or]
    refine ⟨?_, ih hv.2⟩
    cases u with
    | char x =>
      have hx := hv.1
      simp only [URLUnit.Valid, Bool.and_eq_true, Bool.not_eq_true'] at hx
      simp only [URLUnit.toChars, List.mem_cons, List.not_mem_nil, or_false]
      intro heq; subst heq; rw [hc] at hx; cases hx.2
    | pct h1 h2 =>
      have hx := hv.1
      simp only [URLUnit.Valid, Bool.and_eq_true, Bool.not_eq_true'] at hx
      simp only [URLUnit.toChars, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · rw [hc] at hx; cases hx.1.1
      · rw [hnohex c hx.1.2] at hc; contradiction
      · rw [hnohex c hx.2] at hc; contradiction

end URL
