import URL.Spec.HostGrammar
import URL.Proofs.HostParser

/-!
# Host Grammar Proofs (`URL/Proofs/HostGrammar.lean`)
-/

namespace URL

theorem isValidIPv6Piece_props {s : String} (h : isValidIPv6Piece s = true) :
    s ≠ "" ∧ 1 ≤ s.toList.length ∧ s.toList.length ≤ 4 ∧
    (∀ c ∈ s.toList, isAsciiHexDigit c = true) ∧
    ':' ∉ s.toList ∧ '.' ∉ s.toList := by
  unfold isValidIPv6Piece at h
  cases hcs : s.toList with
  | nil => simp [hcs] at h
  | cons c rest =>
    rw [hcs] at h
    have hex_no_colon : ∀ x, isAsciiHexDigit x = true → x ≠ ':' := by
      intro x hx heq; subst heq
      have hf : isAsciiHexDigit ':' = false := by decide
      rw [hf] at hx; contradiction
    have hex_no_dot : ∀ x, isAsciiHexDigit x = true → x ≠ '.' := by
      intro x hx heq; subst heq
      have hf : isAsciiHexDigit '.' = false := by decide
      rw [hf] at hx; contradiction
    have hne : s ≠ "" := by
      intro heq; rw [heq] at hcs; contradiction
    cases rest with
    | nil =>
      dsimp only at h
      refine ⟨hne, by simp, by simp, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact h
      · intro hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact hex_no_colon c h hmem.symm
      · intro hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact hex_no_dot c h hmem.symm
    | cons d tl =>
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_cons,
        List.all_eq_true] at h
      rcases h with ⟨⟨hc0, hlen⟩, hc, hd, htl⟩
      have hall : ∀ x ∈ c :: d :: tl, isAsciiHexDigit x = true := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact hc
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact hd
          · exact htl x hx2
      refine ⟨hne, by simp, ?_, hall, ?_, ?_⟩
      · simp only [List.length_cons] at hlen ⊢
        omega
      · intro hmem
        exact hex_no_colon ':' (hall ':' hmem) rfl
      · intro hmem
        exact hex_no_dot '.' (hall '.' hmem) rfl

private theorem parseHexDigits_lt_pow_aux (acc : Nat) (cs : List Char) :
    cs.foldl (fun a ch => a * 16 + hexDigitVal ch) acc =
      acc * 16 ^ cs.length + cs.foldl (fun a ch => a * 16 + hexDigitVal ch) 0 := by
  induction cs generalizing acc with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add, List.length_cons]
    rw [ih (acc * 16 + hexDigitVal c), ih (hexDigitVal c)]
    rw [Nat.pow_succ', Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem isAsciiHexDigit_le_127 {c : Char} (hc : isAsciiHexDigit c = true) :
    c.toNat ≤ 127 := by
  by_cases ha : c.toNat ≤ 127
  · exact ha
  · exfalso
    have hf : isAsciiHexDigit c = false := by
      unfold isAsciiHexDigit isAsciiDigit
      have h9 : ('9' : Char).toNat = 57 := rfl
      have hF : ('F' : Char).toNat = 70 := rfl
      have hf' : ('f' : Char).toNat = 102 := rfl
      have hf1 : ('0' ≤ c && c ≤ '9') = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right; change ¬(c.toNat ≤ '9'.toNat); omega
      have hf2 : ('A' ≤ c && c ≤ 'F') = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right; change ¬(c.toNat ≤ 'F'.toNat); omega
      have hf3 : ('a' ≤ c && c ≤ 'f') = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right; change ¬(c.toNat ≤ 'f'.toNat); omega
      simp [hf1, hf2, hf3]
    rw [hf] at hc; contradiction

private theorem hexDigitVal_lt_16 {c : Char} (hc : isAsciiHexDigit c = true) :
    hexDigitVal c < 16 := by
  have ha := isAsciiHexDigit_le_127 hc
  have htbl : (List.range 128).all (fun n => decide (hexDigitVal (Char.ofNat n) < 16)) = true := by
    decide
  have hmem : c.toNat ∈ List.range 128 := List.mem_range.mpr (Nat.lt_succ_of_le ha)
  have h := List.all_eq_true.mp htbl c.toNat hmem
  have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
  simpa [hch] using h

theorem parseHexDigits_lt_pow {cs : List Char}
    (hhex : ∀ c ∈ cs, isAsciiHexDigit c = true) :
    parseHexDigits cs < 16 ^ cs.length := by
  induction cs with
  | nil => simp [parseHexDigits]
  | cons c rest ih =>
    have hc : isAsciiHexDigit c = true := hhex c (by simp)
    have hrest : ∀ x ∈ rest, isAsciiHexDigit x = true := fun x hx => hhex x (by simp [hx])
    have hd := hexDigitVal_lt_16 hc
    have ihr := ih hrest
    unfold parseHexDigits at ihr ⊢
    rw [List.foldl_cons, Nat.zero_mul, Nat.zero_add, parseHexDigits_lt_pow_aux]
    simp only [List.length_cons, Nat.pow_succ']
    have hpos : 0 < 16 ^ rest.length := Nat.pow_pos (by decide)
    have hmul : hexDigitVal c * 16 ^ rest.length + 16 ^ rest.length ≤ 16 * 16 ^ rest.length := by
      have : (hexDigitVal c + 1) * 16 ^ rest.length ≤ 16 * 16 ^ rest.length :=
        Nat.mul_le_mul_right _ (by omega)
      simpa [Nat.add_mul] using this
    omega

theorem parseHexDigits_validPiece_lt {s : String} (h : isValidIPv6Piece s = true) :
    parseHexDigits s.toList < 65536 := by
  obtain ⟨_, _, hlen, hhex, _, _⟩ := isValidIPv6Piece_props h
  have hpow := parseHexDigits_lt_pow hhex
  have h16 : 16 ^ s.toList.length ≤ 16 ^ 4 := Nat.pow_le_pow_right (by decide) hlen
  have h4 : (16 : Nat) ^ 4 = 65536 := by decide
  omega

theorem parseHexDigits_validPiece_no_leading_zero {s : String} (h : isValidIPv6Piece s = true) :
    ¬ (s.toList.length > 1 ∧ parseHexDigits s.toList < 16 ^ (s.toList.length - 1)) := by
  intro ⟨hlen, hlt⟩
  unfold isValidIPv6Piece at h
  cases hcs : s.toList with
  | nil => simp [hcs] at hlen
  | cons c rest =>
    rw [hcs] at h hlt hlen
    cases rest with
    | nil => simp at hlen
    | cons d tl =>
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_cons,
        List.all_eq_true] at h
      rcases h with ⟨⟨hc0, _⟩, hchex, _, _⟩
      have hdig_ge1 : hexDigitVal c ≥ 1 := by
        by_cases h0 : hexDigitVal c = 0
        · exfalso
          have ha := isAsciiHexDigit_le_127 hchex
          have htbl : (List.range 128).all (fun n =>
              decide (!(isAsciiHexDigit (Char.ofNat n) && decide (Char.ofNat n ≠ '0') &&
                decide (hexDigitVal (Char.ofNat n) == 0)))) = true := by decide
          have hmem : c.toNat ∈ List.range 128 := List.mem_range.mpr (Nat.lt_succ_of_le ha)
          have ht := List.all_eq_true.mp htbl c.toNat hmem
          have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
          rw [hch] at ht
          simp [hchex, hc0, h0] at ht
        · omega
      unfold parseHexDigits at hlt
      rw [List.foldl_cons, Nat.zero_mul, Nat.zero_add, parseHexDigits_lt_pow_aux] at hlt
      simp only [List.length_cons, Nat.add_sub_cancel] at hlt
      have hpow_ge : 16 ^ (tl.length + 1) ≤ hexDigitVal c * 16 ^ (tl.length + 1) := by
        simpa using Nat.mul_le_mul_right (16 ^ (tl.length + 1)) hdig_ge1
      have hge : 16 ^ (tl.length + 1) ≤
          hexDigitVal c * 16 ^ (tl.length + 1) +
            List.foldl (fun acc ch => acc * 16 + hexDigitVal ch) 0 (d :: tl) :=
        Nat.le_trans hpow_ge (Nat.le_add_right _ _)
      omega


theorem evalIPv6Pieces_bound {s : String} (d : ValidIPv6Pieces s) :
    ∀ x ∈ evalIPv6Pieces d, x < 65536 := by
  induction d with
  | single p hp =>
    intro x hx
    simp only [evalIPv6Pieces, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact parseHexDigits_validPiece_lt hp
  | cons p rest hs hp hrest ih =>
    intro x hx
    simp only [evalIPv6Pieces, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact parseHexDigits_validPiece_lt hp
    · exact ih x hx'

theorem evalIPv6Pieces_nonempty {s : String} (d : ValidIPv6Pieces s) :
    evalIPv6Pieces d ≠ [] := by
  cases d <;> simp [evalIPv6Pieces]


theorem hasDoubleColon_cons_ne {a b : Char} (h : ¬ (a = ':' ∧ b = ':')) (rest : List Char) :
    hasDoubleColon (a :: b :: rest) = hasDoubleColon (b :: rest) := by
  by_cases ha : a = ':'
  · by_cases hb : b = ':'
    · exact absurd ⟨ha, hb⟩ h
    · subst ha
      have hbf : (b == ':') = false := beq_false_of_ne hb
      cases rest with
      | nil => simp [hasDoubleColon, hb]
      | cons c cs => simp [hasDoubleColon, hb]
  · cases rest with
    | nil => simp [hasDoubleColon, ha]
    | cons c cs => simp [hasDoubleColon, ha]

theorem hasDoubleColon_false_of_no_colon :
    ∀ {xs : List Char}, ':' ∉ xs → hasDoubleColon xs = false
  | [], _ => rfl
  | [_], _ => by simp [hasDoubleColon]
  | a :: b :: rest, hnc => by
    rw [hasDoubleColon_cons_ne (fun ⟨ha, _⟩ => hnc (ha ▸ by simp))]
    exact hasDoubleColon_false_of_no_colon (fun hm => hnc (by simp [hm]))

theorem hasDoubleColon_append_single_colon {l r : List Char}
    (hl : hasDoubleColon l = false) (hr : hasDoubleColon r = false)
    (hl_last : l.getLast? ≠ some ':') (hr_head : r.head? ≠ some ':') :
    hasDoubleColon (l ++ [':'] ++ r) = false := by
  induction l with
  | nil =>
    cases r with
    | nil => simp [hasDoubleColon]
    | cons x xs =>
      have hx : x ≠ ':' := fun h => hr_head (by simp [h])
      simp only [List.nil_append, List.cons_append]
      rw [hasDoubleColon_cons_ne (fun ⟨_, h⟩ => hx h)]
      exact hr
  | cons c t ih =>
    cases t with
    | nil =>
      have hc : c ≠ ':' := fun h => hl_last (by simp [h])
      simp only [List.cons_append, List.nil_append]
      rw [hasDoubleColon_cons_ne (fun ⟨h, _⟩ => hc h)]
      cases r with
      | nil => simp [hasDoubleColon]
      | cons x xs =>
        have hx : x ≠ ':' := fun h => hr_head (by simp [h])
        rw [hasDoubleColon_cons_ne (fun ⟨_, h⟩ => hx h)]
        exact hr
    | cons d tl =>
      have hne : ¬ (c = ':' ∧ d = ':') := by
        intro ⟨hc, hd⟩
        rw [hc, hd] at hl
        simp [hasDoubleColon] at hl
      have hl' : hasDoubleColon (d :: tl) = false := by
        rw [hasDoubleColon_cons_ne hne] at hl
        exact hl
      have hl_last' : (d :: tl).getLast? ≠ some ':' := by
        simpa [List.getLast?_cons_cons] using hl_last
      simp only [List.cons_append]
      rw [hasDoubleColon_cons_ne hne]
      exact ih hl' hl_last'

private theorem getLast?_append_ne_nil {α : Type} (l r : List α) (hr : r ≠ []) :
    (l ++ r).getLast? = r.getLast? := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hxs : xs with
    | nil =>
      cases r with
      | nil => exact absurd rfl hr
      | cons y ys => simp [List.getLast?_cons_cons]
    | cons z zs =>
      have ih' := ih
      simp only [hxs] at ih'
      simp only [List.cons_append, List.getLast?_cons_cons]
      exact ih'

theorem validIPv6Pieces_props {s : String} (d : ValidIPv6Pieces s) :
    s ≠ "" ∧ s.toList.head? ≠ some ':' ∧ s.toList.getLast? ≠ some ':' ∧
    hasDoubleColon s.toList = false ∧ '.' ∉ s.toList := by
  induction d with
  | single p hp =>
    obtain ⟨hne, _, _, _, hnc, hnd⟩ := isValidIPv6Piece_props hp
    have hhead : p.toList.head? ≠ some ':' := fun hh => hnc (List.mem_of_head? hh)
    have hlast : p.toList.getLast? ≠ some ':' := fun hl => hnc (List.mem_of_getLast? hl)
    have hdc : hasDoubleColon p.toList = false := hasDoubleColon_false_of_no_colon hnc
    exact ⟨hne, hhead, hlast, hdc, hnd⟩
  | cons p rest hs hp hrest ih =>
    subst hs
    obtain ⟨hp_ne, _, _, _, hnc, hnd⟩ := isValidIPv6Piece_props hp
    obtain ⟨hr_ne, hr_head, hr_last, hr_dc, hr_nd⟩ := ih
    have hp_head : p.toList.head? ≠ some ':' := fun h => hnc (List.mem_of_head? h)
    have hp_last : p.toList.getLast? ≠ some ':' := fun h => hnc (List.mem_of_getLast? h)
    have hp_dc : hasDoubleColon p.toList = false := hasDoubleColon_false_of_no_colon hnc
    have hconcat : (p ++ ":" ++ rest).toList = p.toList ++ [':'] ++ rest.toList := by
      simp [String.toList_append]
    have hr_list_ne : rest.toList ≠ [] := fun h => hr_ne (String.toList_inj.mp h)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hlen : (p ++ ":" ++ rest).toList.length = 0 := by simp [h0]
      rw [hconcat] at hlen; simp at hlen
    · rw [hconcat]
      cases hpcs : p.toList with
      | nil => exact absurd (String.toList_inj.mp hpcs) hp_ne
      | cons c _ =>
        intro heq
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at heq
        exact hnc (hpcs ▸ heq ▸ by simp)
    · rw [hconcat, List.append_assoc, getLast?_append_ne_nil _ _ (by simp),
          getLast?_append_ne_nil [':'] _ hr_list_ne]
      exact hr_last
    · rw [hconcat]
      exact hasDoubleColon_append_single_colon hp_dc hr_dc hp_last hr_head
    · rw [hconcat]
      intro hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact hnd h1
      · contradiction
      · exact hr_nd h3

private theorem splitFirstColon_uniq {p1 r1 p2 r2 : List Char}
    (hp1 : ':' ∉ p1) (hp2 : ':' ∉ p2)
    (heq : p1 ++ [':'] ++ r1 = p2 ++ [':'] ++ r2) :
    p1 = p2 ∧ r1 = r2 := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => simpa using heq
    | cons c t2 =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ by simp) hp2
  | cons a t1 ih =>
    cases p2 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ by simp) hp1
    | cons b t2 =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have hrec := ih (fun h => hp1 (by simp [h])) (fun h => hp2 (by simp [h])) heq.2
      exact ⟨by rw [heq.1, hrec.1], hrec.2⟩

private theorem splitLastColon_uniq {p1 r1 p2 r2 : List Char}
    (hr1 : ':' ∉ r1) (hr2 : ':' ∉ r2)
    (heq : p1 ++ [':'] ++ r1 = p2 ++ [':'] ++ r2) :
    p1 = p2 ∧ r1 = r2 := by
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append] at hrev
  simp only [← List.append_assoc] at hrev
  have hr1' : ':' ∉ r1.reverse := fun h => hr1 (List.mem_reverse.mp h)
  have hr2' : ':' ∉ r2.reverse := fun h => hr2 (List.mem_reverse.mp h)
  have hpair := splitFirstColon_uniq hr1' hr2' hrev
  have h1 := congrArg List.reverse hpair.1
  have h2 := congrArg List.reverse hpair.2
  simp only [List.reverse_reverse] at h1 h2
  exact ⟨h2, h1⟩

theorem ValidIPv6Pieces.unambiguous {s : String} (d₁ d₂ : ValidIPv6Pieces s) : d₁ = d₂ := by
  induction d₁ with
  | single p hp =>
    cases d₂ with
    | single _ _ => rfl
    | cons p2 r2 hs2 hp2 hr2 =>
      exfalso
      have hnc := (isValidIPv6Piece_props hp).2.2.2.2.1
      have hmem : ':' ∈ (p2 ++ ":" ++ r2).toList := by simp [String.toList_append]
      rw [← hs2] at hmem
      exact hnc hmem
  | cons p1 r1 hs1 hp1 hr1 ih =>
    cases d₂ with
    | single p2 hp2 =>
      exfalso
      have hnc := (isValidIPv6Piece_props hp2).2.2.2.2.1
      have hmem : ':' ∈ (p1 ++ ":" ++ r1).toList := by simp [String.toList_append]
      rw [← hs1] at hmem
      exact hnc hmem
    | cons p2 r2 hs2 hp2 hr2 =>
      have hconcat : p1.toList ++ [':'] ++ r1.toList = p2.toList ++ [':'] ++ r2.toList := by
        have := congrArg String.toList (hs1.symm.trans hs2)
        simpa [String.toList_append] using this
      have hnc1 := (isValidIPv6Piece_props hp1).2.2.2.2.1
      have hnc2 := (isValidIPv6Piece_props hp2).2.2.2.2.1
      obtain ⟨hp_eq, hr_eq⟩ := splitFirstColon_uniq hnc1 hnc2 hconcat
      have hp_str : p1 = p2 := String.toList_inj.mp hp_eq
      have hr_str : r1 = r2 := String.toList_inj.mp hr_eq
      subst hp_str hr_str
      rw [ih hr2]


private theorem splitOnChar_eq_single_of_not_mem (sep : Char) :
    ∀ {cs : List Char}, sep ∉ cs → splitOnChar sep cs = [cs]
  | [], _ => rfl
  | c :: tl, hmem => by
    have hne : c ≠ sep := fun h => hmem (h ▸ by simp)
    have htl : sep ∉ tl := fun h => hmem (by simp [h])
    unfold splitOnChar
    have hbeq : (c == sep) = false := beq_false_of_ne hne
    simp [hbeq, splitOnChar_eq_single_of_not_mem sep htl]

theorem isValidIPv4String_all_digits_or_dot {s : String} (h : IsValidIPv4String s) :
    ∀ c ∈ s.toList, isAsciiDigit c = true ∨ c = '.' := by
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
            rcases h with ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩
            have hdig_to_or : ∀ cs : List Char, isShortestDecimalOctet (String.ofList cs) = true →
                cs.all (fun c => isAsciiDigit c || c == '.') = true := by
              intro cs hcs
              have hd' := (isShortestDecimalOctet_nonempty_digits hcs).2.1
              rw [List.all_eq_true] at hd' ⊢
              intro c hc'
              have hc'' : c ∈ (String.ofList cs).toList := by simpa [String.toList_ofList] using hc'
              simp [hd' c hc'']
            have hall := splitOnChar_all_char (sep := '.') (P := fun c => isAsciiDigit c || c == '.')
              (by decide) (by
                rw [hsp]
                intro seg hmem
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl | rfl | rfl
                · exact hdig_to_or _ hs1
                · exact hdig_to_or _ hs2
                · exact hdig_to_or _ hs3
                · exact hdig_to_or _ hs4)
            rw [List.all_eq_true] at hall
            intro c hc
            have hc' := hall c hc
            simp only [Bool.or_eq_true, beq_iff_eq] at hc'
            exact hc'

theorem isValidIPv4String_props {s : String} (h : IsValidIPv4String s) :
    s ≠ "" ∧ s.toList.head? ≠ some ':' ∧ s.toList.getLast? ≠ some ':' ∧
    hasDoubleColon s.toList = false ∧ ':' ∉ s.toList ∧ '.' ∈ s.toList := by
  have hall := isValidIPv4String_all_digits_or_dot h
  have hnc : ':' ∉ s.toList := by
    intro hmem
    rcases hall ':' hmem with hd | hc
    · have hf : isAsciiDigit ':' = false := by decide
      rw [hf] at hd; contradiction
    · contradiction
  have hdot : '.' ∈ s.toList := by
    by_cases hm : '.' ∈ s.toList
    · exact hm
    · exfalso
      unfold IsValidIPv4String isValidIPv4String strSplitOnChar at h
      have hs1' := splitOnChar_eq_single_of_not_mem '.' hm
      rw [hs1'] at h
      simp at h
  have hne : s ≠ "" := by
    intro heq; rw [heq] at hdot; simp at hdot
  have hhead : s.toList.head? ≠ some ':' := fun hh => hnc (List.mem_of_head? hh)
  have hlast : s.toList.getLast? ≠ some ':' := fun hl => hnc (List.mem_of_getLast? hl)
  have hdc : hasDoubleColon s.toList = false := hasDoubleColon_false_of_no_colon hnc
  exact ⟨hne, hhead, hlast, hdc, hnc, hdot⟩

theorem ValidIPv6PiecesAndIPv4.unambiguous {s : String} (d₁ d₂ : ValidIPv6PiecesAndIPv4 s) :
    d₁ = d₂ := by
  cases d₁ with
  | ipv4Only h1 =>
    cases d₂ with
    | ipv4Only _ => rfl
    | piecesAndIPv4 l2 r2 hs2 hl2 hr2 =>
      exfalso
      have hnc := (isValidIPv4String_props h1).2.2.2.2.1
      have hmem : ':' ∈ (l2 ++ ":" ++ r2).toList := by simp [String.toList_append]
      rw [← hs2] at hmem
      exact hnc hmem
  | piecesAndIPv4 l1 r1 hs1 hl1 hr1 =>
    cases d₂ with
    | ipv4Only h2 =>
      exfalso
      have hnc := (isValidIPv4String_props h2).2.2.2.2.1
      have hmem : ':' ∈ (l1 ++ ":" ++ r1).toList := by simp [String.toList_append]
      rw [← hs1] at hmem
      exact hnc hmem
    | piecesAndIPv4 l2 r2 hs2 hl2 hr2 =>
      have hconcat : l1.toList ++ [':'] ++ r1.toList = l2.toList ++ [':'] ++ r2.toList := by
        have := congrArg String.toList (hs1.symm.trans hs2)
        simpa [String.toList_append] using this
      have hnc1 := (isValidIPv4String_props hr1).2.2.2.2.1
      have hnc2 := (isValidIPv4String_props hr2).2.2.2.2.1
      obtain ⟨hl_eq, hr_eq⟩ := splitLastColon_uniq hnc1 hnc2 hconcat
      have hl_str : l1 = l2 := String.toList_inj.mp hl_eq
      have hr_str : r1 = r2 := String.toList_inj.mp hr_eq
      subst hl_str hr_str
      rw [ValidIPv6Pieces.unambiguous hl1 hl2]

theorem validIPv6PiecesAndIPv4_props {s : String} (d : ValidIPv6PiecesAndIPv4 s) :
    s ≠ "" ∧ s.toList.head? ≠ some ':' ∧ s.toList.getLast? ≠ some ':' ∧
    hasDoubleColon s.toList = false ∧ '.' ∈ s.toList := by
  cases d with
  | ipv4Only h =>
    obtain ⟨hne, hh, hl, hdc, _, hdot⟩ := isValidIPv4String_props h
    exact ⟨hne, hh, hl, hdc, hdot⟩
  | piecesAndIPv4 l r hs hl hr =>
    subst hs
    obtain ⟨hl_ne, hl_head, hl_last, hl_dc, _⟩ := validIPv6Pieces_props hl
    obtain ⟨hr_ne, hr_head, hr_last, hr_dc, _, hr_dot⟩ := isValidIPv4String_props hr
    have hconcat : (l ++ ":" ++ r).toList = l.toList ++ [':'] ++ r.toList := by
      simp [String.toList_append]
    have hr_list_ne : r.toList ≠ [] := fun h => hr_ne (String.toList_inj.mp h)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hlen : (l ++ ":" ++ r).toList.length = 0 := by simp [h0]
      rw [hconcat] at hlen; simp at hlen
    · rw [hconcat]
      cases hlcs : l.toList with
      | nil => exact absurd (String.toList_inj.mp hlcs) hl_ne
      | cons c _ =>
        intro heq
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at heq
        exact hl_head (by rw [hlcs]; simp [heq])
    · rw [hconcat, List.append_assoc, getLast?_append_ne_nil _ _ (by simp),
          getLast?_append_ne_nil [':'] _ hr_list_ne]
      exact hr_last
    · rw [hconcat]
      exact hasDoubleColon_append_single_colon hl_dc hr_dc hl_last hr_head
    · rw [hconcat]
      simp [hr_dot]

theorem evalIPv6PiecesAndIPv4_bound {s : String} (d : ValidIPv6PiecesAndIPv4 s) :
    ∀ x ∈ evalIPv6PiecesAndIPv4 d, x < 65536 := by
  have hlt : ∀ v : Nat, v < 2 ^ 32 → ∀ x ∈ [v / 65536, v % 65536], x < 65536 := by
    intro v hv x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  cases d with
  | ipv4Only h =>
    have hb : evalIPv4String s < 2 ^ 32 := by
      have hp := ipv4Parser_zero_errors_iff.mpr ⟨h, rfl⟩
      exact ipv4Parser_ok_bound hp
    exact hlt _ hb
  | piecesAndIPv4 l r hs hl hr =>
    have hb : evalIPv4String r < 2 ^ 32 := by
      have hp := ipv4Parser_zero_errors_iff.mpr ⟨hr, rfl⟩
      exact ipv4Parser_ok_bound hp
    intro x hx
    simp only [evalIPv6PiecesAndIPv4, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact evalIPv6Pieces_bound hl x hx1
    · exact hlt _ hb x hx2


theorem evalIPv6Head_bound {s : String} (d : ValidIPv6Head s) :
    ∀ x ∈ evalIPv6Head d, x < 65536 := by
  cases d with
  | empty => intro _ hx; simp [evalIPv6Head] at hx
  | pieces dp => exact evalIPv6Pieces_bound dp

theorem validIPv6Head_props {s : String} (d : ValidIPv6Head s) :
    s.toList.head? ≠ some ':' ∧ s.toList.getLast? ≠ some ':' ∧
    hasDoubleColon s.toList = false := by
  cases d with
  | empty =>
    have h0 : ("" : String).toList = [] := rfl
    rw [h0]
    simp [hasDoubleColon]
  | pieces dp =>
    obtain ⟨_, hh, hl, hdc, _⟩ := validIPv6Pieces_props dp
    exact ⟨hh, hl, hdc⟩

theorem ValidIPv6Head.unambiguous {s : String} (d₁ d₂ : ValidIPv6Head s) : d₁ = d₂ := by
  cases d₁ with
  | empty =>
    cases d₂ with
    | empty => rfl
    | pieces dp2 => exact absurd rfl (validIPv6Pieces_props dp2).1
  | pieces dp1 =>
    cases d₂ with
    | empty => exact absurd rfl (validIPv6Pieces_props dp1).1
    | pieces dp2 => rw [ValidIPv6Pieces.unambiguous dp1 dp2]


theorem evalIPv6Tail_bound {s : String} (d : ValidIPv6Tail s) :
    ∀ x ∈ evalIPv6Tail d, x < 65536 := by
  cases d with
  | empty => intro _ hx; simp [evalIPv6Tail] at hx
  | pieces dp => exact evalIPv6Pieces_bound dp
  | piecesAndIPv4 d4 => exact evalIPv6PiecesAndIPv4_bound d4

theorem validIPv6Tail_props {s : String} (d : ValidIPv6Tail s) :
    s.toList.head? ≠ some ':' ∧ s.toList.getLast? ≠ some ':' ∧
    hasDoubleColon s.toList = false := by
  cases d with
  | empty =>
    have h0 : ("" : String).toList = [] := rfl
    rw [h0]
    simp [hasDoubleColon]
  | pieces dp =>
    obtain ⟨_, hh, hl, hdc, _⟩ := validIPv6Pieces_props dp
    exact ⟨hh, hl, hdc⟩
  | piecesAndIPv4 d4 =>
    obtain ⟨_, hh, hl, hdc, _⟩ := validIPv6PiecesAndIPv4_props d4
    exact ⟨hh, hl, hdc⟩

theorem ValidIPv6Tail.unambiguous {s : String} (d₁ d₂ : ValidIPv6Tail s) : d₁ = d₂ := by
  cases d₁ with
  | empty =>
    cases d₂ with
    | empty => rfl
    | pieces dp2 => exact absurd rfl (validIPv6Pieces_props dp2).1
    | piecesAndIPv4 d2 => exact absurd rfl (validIPv6PiecesAndIPv4_props d2).1
  | pieces dp1 =>
    cases d₂ with
    | empty => exact absurd rfl (validIPv6Pieces_props dp1).1
    | pieces dp2 => rw [ValidIPv6Pieces.unambiguous dp1 dp2]
    | piecesAndIPv4 d2 =>
      exact absurd (validIPv6PiecesAndIPv4_props d2).2.2.2.2 (validIPv6Pieces_props dp1).2.2.2.2
  | piecesAndIPv4 d1 =>
    cases d₂ with
    | empty => exact absurd rfl (validIPv6PiecesAndIPv4_props d1).1
    | pieces dp2 =>
      exact absurd (validIPv6PiecesAndIPv4_props d1).2.2.2.2 (validIPv6Pieces_props dp2).2.2.2.2
    | piecesAndIPv4 d2 => rw [ValidIPv6PiecesAndIPv4.unambiguous d1 d2]

private theorem tail_getLast?_ne_colon {a : Char} {t : List Char}
    (h : (a :: t).getLast? ≠ some ':') : t.getLast? ≠ some ':' := by
  cases t with
  | nil => simp
  | cons x xs => simpa [List.getLast?_cons_cons] using h

private theorem tail_hasDoubleColon_false {a : Char} {t : List Char}
    (h : hasDoubleColon (a :: t) = false) : hasDoubleColon t = false := by
  cases t with
  | nil => rfl
  | cons b tl =>
    cases hc : decide (a = ':' ∧ b = ':') with
    | true =>
      simp only [decide_eq_true_eq] at hc
      rw [hc.1, hc.2] at h
      simp [hasDoubleColon] at h
    | false =>
      simp only [decide_eq_false_iff_not] at hc
      rw [hasDoubleColon_cons_ne hc] at h
      exact h

private theorem splitDoubleColon_nil_left {l r rhs : List Char}
    (hl_dc : hasDoubleColon l = false) (hl_last : l.getLast? ≠ some ':')
    (heq : l ++ [':', ':'] ++ r = [':', ':'] ++ rhs) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ rfl) hl_last
    | cons b tl =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rw [heq.1, heq.2.1] at hl_dc
      simp [hasDoubleColon] at hl_dc

private theorem splitDoubleColon_uniq {l1 r1 l2 r2 : List Char}
    (hl1_dc : hasDoubleColon l1 = false) (hl1_last : l1.getLast? ≠ some ':')
    (hl2_dc : hasDoubleColon l2 = false) (hl2_last : l2.getLast? ≠ some ':')
    (heq : l1 ++ [':', ':'] ++ r1 = l2 ++ [':', ':'] ++ r2) :
    l1 = l2 ∧ r1 = r2 := by
  induction l1 generalizing l2 with
  | nil =>
    have heq' : l2 ++ [':', ':'] ++ r2 = [':', ':'] ++ r1 := by simpa using heq.symm
    have hl2_nil := splitDoubleColon_nil_left hl2_dc hl2_last heq'
    subst hl2_nil
    simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at heq
    exact ⟨rfl, heq⟩
  | cons a t1 ih =>
    cases l2 with
    | nil =>
      have hl1_nil := splitDoubleColon_nil_left hl1_dc hl1_last heq
      contradiction
    | cons b t2 =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have hrec := ih (tail_hasDoubleColon_false hl1_dc) (tail_getLast?_ne_colon hl1_last)
        (tail_hasDoubleColon_false hl2_dc) (tail_getLast?_ne_colon hl2_last) heq.2
      exact ⟨by rw [heq.1, hrec.1], hrec.2⟩

theorem hasDoubleColon_of_compressed (l r : List Char) :
    hasDoubleColon (l ++ [':', ':'] ++ r) = true := by
  induction l with
  | nil => simp [hasDoubleColon]
  | cons c t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      by_cases hc : c = ':'
      · subst hc; simp [hasDoubleColon]
      · rw [hasDoubleColon_cons_ne (fun ⟨h, _⟩ => hc h)]
        simp [hasDoubleColon]
    | cons d tl =>
      by_cases hcc : c = ':' ∧ d = ':'
      · rw [hcc.1, hcc.2]; simp [hasDoubleColon]
      · simp only [List.cons_append]
        rw [hasDoubleColon_cons_ne hcc]
        exact ih


theorem evalIPv6_props {s : String} (d : ValidIPv6 s) :
    (evalIPv6 d).length = 8 ∧ ∀ x ∈ evalIPv6 d, x < 65536 := by
  cases d with
  | pieces8 dp hl => exact ⟨hl, evalIPv6Pieces_bound dp⟩
  | piecesAndIPv4_8 d4 hl => exact ⟨hl, evalIPv6PiecesAndIPv4_bound d4⟩
  | compressed l r _ hl hr hsum =>
    refine ⟨?_, ?_⟩
    · simp only [evalIPv6, List.length_append, List.length_replicate]
      omega
    · intro x hx
      simp only [evalIPv6, List.mem_append, List.mem_replicate] at hx
      rcases hx with (h1 | ⟨_, rfl⟩) | h3
      · exact evalIPv6Head_bound hl x h1
      · omega
      · exact evalIPv6Tail_bound hr x h3

theorem ValidIPv6.unambiguous {s : String} (d₁ d₂ : ValidIPv6 s) : d₁ = d₂ := by
  cases d₁ with
  | pieces8 dp1 _ =>
    cases d₂ with
    | pieces8 dp2 _ =>
      have hdp : dp1 = dp2 := ValidIPv6Pieces.unambiguous dp1 dp2
      subst hdp; rfl
    | piecesAndIPv4_8 d2 _ =>
      exact absurd (validIPv6PiecesAndIPv4_props d2).2.2.2.2 (validIPv6Pieces_props dp1).2.2.2.2
    | compressed l2 r2 hs2 _ _ _ =>
      exfalso
      have h1 := (validIPv6Pieces_props dp1).2.2.2.1
      have h2 := hasDoubleColon_of_compressed l2.toList r2.toList
      have heq : s.toList = l2.toList ++ [':', ':'] ++ r2.toList := by
        simpa [String.toList_append] using congrArg String.toList hs2
      rw [heq, h2] at h1
      contradiction
  | piecesAndIPv4_8 d1 _ =>
    cases d₂ with
    | pieces8 dp2 _ =>
      exact absurd (validIPv6PiecesAndIPv4_props d1).2.2.2.2 (validIPv6Pieces_props dp2).2.2.2.2
    | piecesAndIPv4_8 d2 _ =>
      have hd : d1 = d2 := ValidIPv6PiecesAndIPv4.unambiguous d1 d2
      subst hd; rfl
    | compressed l2 r2 hs2 _ _ _ =>
      exfalso
      have h1 := (validIPv6PiecesAndIPv4_props d1).2.2.2.1
      have h2 := hasDoubleColon_of_compressed l2.toList r2.toList
      have heq : s.toList = l2.toList ++ [':', ':'] ++ r2.toList := by
        simpa [String.toList_append] using congrArg String.toList hs2
      rw [heq, h2] at h1
      contradiction
  | compressed l1 r1 hs1 hl1 hr1 _ =>
    cases d₂ with
    | pieces8 dp2 _ =>
      exfalso
      have h1 := (validIPv6Pieces_props dp2).2.2.2.1
      have h2 := hasDoubleColon_of_compressed l1.toList r1.toList
      have heq : s.toList = l1.toList ++ [':', ':'] ++ r1.toList := by
        simpa [String.toList_append] using congrArg String.toList hs1
      rw [heq, h2] at h1
      contradiction
    | piecesAndIPv4_8 d2 _ =>
      exfalso
      have h1 := (validIPv6PiecesAndIPv4_props d2).2.2.2.1
      have h2 := hasDoubleColon_of_compressed l1.toList r1.toList
      have heq : s.toList = l1.toList ++ [':', ':'] ++ r1.toList := by
        simpa [String.toList_append] using congrArg String.toList hs1
      rw [heq, h2] at h1
      contradiction
    | compressed l2 r2 hs2 hl2 hr2 _ =>
      have hconcat : l1.toList ++ [':', ':'] ++ r1.toList = l2.toList ++ [':', ':'] ++ r2.toList := by
        have := congrArg String.toList (hs1.symm.trans hs2)
        simpa [String.toList_append] using this
      obtain ⟨_, hl1_last, hl1_dc⟩ := validIPv6Head_props hl1
      obtain ⟨_, hl2_last, hl2_dc⟩ := validIPv6Head_props hl2
      obtain ⟨hl_eq, hr_eq⟩ := splitDoubleColon_uniq hl1_dc hl1_last hl2_dc hl2_last hconcat
      have hl_str : l1 = l2 := String.toList_inj.mp hl_eq
      have hr_str : r1 = r2 := String.toList_inj.mp hr_eq
      subst hl_str hr_str
      have hhl : hl1 = hl2 := ValidIPv6Head.unambiguous hl1 hl2
      have hhr : hr1 = hr2 := ValidIPv6Tail.unambiguous hr1 hr2
      subst hhl hhr; rfl

/-! ## Host grammar (`url.bs` lines 1026-1049, 1086-1098) -/

theorem ValidHostDerivation.unambiguous {u : UTS46} {s : String}
    (d₁ d₂ : ValidHostDerivation u s) : d₁ = d₂ := by
  cases d₁ with
  | domain r1 hto1 hend1 =>
    cases d₂ with
    | domain r2 hto2 hend2 =>
      have hr : r1 = r2 := Option.some.inj (hto1.symm.trans hto2)
      subst hr; rfl
    | ipv4 hv4 =>
      exfalso
      have hto_v4 := u.strict_ipv4 hv4
      have hr : r1 = s := Option.some.inj (hto1.symm.trans hto_v4)
      subst hr
      have hend_true := endsInNumber_of_isValidIPv4String hv4
      rw [hend_true] at hend1
      contradiction
    | ipv6 inner2 hs2 _ =>
      exfalso
      have hno := u.strict_no_delimiters hto1 '['
      have hmem : '[' ∈ ("[" ++ inner2 ++ "]").toList := by simp [String.toList_append]
      rw [← hs2] at hmem
      have hdel : isURLHostDelimiter '[' = true := by decide
      have hf := hno hmem
      rw [hdel] at hf; contradiction
  | ipv4 hv4_1 =>
    cases d₂ with
    | domain r2 hto2 hend2 =>
      exfalso
      have hto_v4 := u.strict_ipv4 hv4_1
      have hr : r2 = s := Option.some.inj (hto2.symm.trans hto_v4)
      subst hr
      have hend_true := endsInNumber_of_isValidIPv4String hv4_1
      rw [hend_true] at hend2
      contradiction
    | ipv4 hv4_2 => rfl
    | ipv6 inner2 hs2 _ =>
      exfalso
      have hmem : '[' ∈ ("[" ++ inner2 ++ "]").toList := by simp [String.toList_append]
      rw [← hs2] at hmem
      rcases isValidIPv4String_all_digits_or_dot hv4_1 '[' hmem with hd | hc
      · have hf : isAsciiDigit '[' = false := by decide
        rw [hf] at hd; contradiction
      · contradiction
  | ipv6 inner1 hs1 hv6_1 =>
    cases d₂ with
    | domain r2 hto2 _ =>
      exfalso
      have hno := u.strict_no_delimiters hto2 '['
      have hmem : '[' ∈ ("[" ++ inner1 ++ "]").toList := by simp [String.toList_append]
      rw [← hs1] at hmem
      have hdel : isURLHostDelimiter '[' = true := by decide
      have hf := hno hmem
      rw [hdel] at hf; contradiction
    | ipv4 hv4_2 =>
      exfalso
      have hmem : '[' ∈ ("[" ++ inner1 ++ "]").toList := by simp [String.toList_append]
      rw [← hs1] at hmem
      rcases isValidIPv4String_all_digits_or_dot hv4_2 '[' hmem with hd | hc
      · have hf : isAsciiDigit '[' = false := by decide
        rw [hf] at hd; contradiction
      · contradiction
    | ipv6 inner2 hs2 hv6_2 =>
      have hin : ("[" ++ inner1 ++ "]").toList = ("[" ++ inner2 ++ "]").toList :=
        congrArg String.toList (hs1.symm.trans hs2)
      have hbrL : ("[" : String).toList = ['['] := rfl
      have hbrR : ("]" : String).toList = [']'] := rfl
      simp only [String.toList_append] at hin
      rw [hbrL, hbrR] at hin
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hin
      have hi : inner1.toList = inner2.toList := by
        simpa using (List.append_cancel_right hin)
      have hi_str : inner1 = inner2 := String.toList_inj.mp hi
      subst hi_str
      rw [ValidIPv6.unambiguous hv6_1 hv6_2]


theorem ValidOpaqueHostDerivation.unambiguous {s : String}
    (d₁ d₂ : ValidOpaqueHostDerivation s) : d₁ = d₂ := by
  cases d₁ with
  | mk u1 hs1 hne1 hv1 =>
    cases d₂ with
    | mk u2 hs2 hne2 hv2 =>
      have hflat : URLUnit.flatten u1 = URLUnit.flatten u2 := by
        have := congrArg String.toList (hs1.symm.trans hs2)
        simpa [URLUnit.toString] using this
      have hu : u1 = u2 := validURLUnits_flatten_inj hv1 hv2 hflat
      subst hu
      rfl

end URL
