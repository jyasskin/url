module

public import URL.Proofs.Eval

/-!
Host Grammar ↔ Host Parser Equivalence, Component Alignment, and Unambiguity.

Covers:
1. `ValidIPv4AddressParseTree` ↔ `ipv4Parser` (soundness, completeness, unambiguity).
2. `ValidIPv6AddressParseTree` ↔ `ipv6Parser` (soundness, completeness, unambiguity).
3. `ValidHostParseTree` ↔ `hostParser_patched inp false`.
4. `ValidOpaqueHostParseTree` ↔ `hostParser_patched inp true`
   (explicitly accounting for `"" ↦ Host.empty` vs `inp ≠ ""`).
-/

namespace URL.Proofs

open URL

@[expose] public section

/-! ## Section 1: IPv4 Grammar ↔ Parser Equivalence -/

private theorem list_getElem_of_append {cs pre post : List α} {x : α}
    (hcs : cs = pre ++ x :: post) (h : pre.length < cs.length) :
    cs[pre.length] = x := by
  subst hcs; simp

private theorem list_getElem_of_append_at {cs pre post : List α} {x : α} {i : Nat}
    (hcs : cs = pre ++ x :: post) (hi : i = pre.length) (hlt : i < cs.length) :
    cs[i] = x := by
  subst hcs; subst hi; simp

private theorem asciiDigit_bounds {c : Char} (h : isASCIIDigit c = true) :
    0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 := by
  simp only [isASCIIDigit, Infra.isASCIIDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private theorem asciiDigit_not_dot {c : Char} (h : isASCIIDigit c = true) : c ≠ '.' := by
  intro heq
  subst heq
  cases h

private theorem asciiDigit_isASCII {c : Char} (h : isASCIIDigit c = true) : isASCII c = true := by
  have ⟨_, _⟩ := asciiDigit_bounds h
  simp only [isASCII, Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem hasPercentEncodedByteList_false_of_no_pct (cs : List Char) (hno : '%' ∉ cs) :
    hasPercentEncodedByteList cs = false := by
  unfold hasPercentEncodedByteList
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      have hne : (c == '%') = false := by
        cases h : c == '%'
        · rfl
        · exact False.elim (hno (by simp [eq_of_beq h]))
      unfold Bikeshed2Lean.hasPairMatching
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun hm => hno (by simp [hm]))

theorem hasPercentEncodedByte_false_of_no_pct {s : String} (hno : '%' ∉ s.toList) :
    hasPercentEncodedByte s = false :=
  hasPercentEncodedByteList_false_of_no_pct s.toList hno

theorem isValidIPv4PartList_all_digits {cs : List Char} (h : isValidIPv4PartList cs = true) :
    cs ≠ [] ∧ cs.all isASCIIDigit = true ∧ (cs.length == 1 || cs.head? != some '0') = true ∧
      parseDecNatList cs ≤ 255 := by
  simp only [isValidIPv4PartList, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨hne, hdig⟩, hlead⟩, hle⟩
  refine ⟨?_, hdig, hlead, decide_eq_true_eq.mp hle⟩
  intro hempty
  subst hempty
  simp at hne

theorem isValidIPv4PartList_no_dot {cs : List Char} (h : isValidIPv4PartList cs = true) : '.' ∉ cs := by
  intro hmem
  have hdig := (isValidIPv4PartList_all_digits h).2.1
  exact asciiDigit_not_dot (List.all_eq_true.mp hdig '.' hmem) rfl

theorem isValidIPv4PartList_isASCII {cs : List Char} (h : isValidIPv4PartList cs = true) :
    ∀ c ∈ cs, isASCII c = true := by
  have hdig := (isValidIPv4PartList_all_digits h).2.1
  intro c hc
  exact asciiDigit_isASCII (List.all_eq_true.mp hdig c hc)

private theorem parseDecNatList_foldl_ge (cs : List Char) (acc : Nat) :
    acc * (10 ^ cs.length) ≤ cs.foldl (fun a c => a * 10 + decDigitVal c) acc := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 : acc * 10 ≤ acc * 10 + decDigitVal c := by omega
      have h2 := Nat.le_trans (Nat.mul_le_mul_right (10 ^ cs.length) h1) (ih (acc * 10 + decDigitVal c))
      simpa [Nat.pow_succ', Nat.mul_assoc] using h2

private theorem decDigitVal_ge_1 {c : Char} (hc : isASCIIDigit c = true) (hne : c ≠ '0') :
    1 ≤ decDigitVal c := by
  have h := asciiDigit_bounds hc
  have hneNat : c.toNat ≠ 0x30 := fun heq => hne (Char.toNat_inj.mp (by rw [heq]; rfl))
  unfold decDigitVal Bikeshed2Lean.decDigitVal
  simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte]
  omega

private theorem hexDigitVal_eq_decDigitVal {c : Char} (hc : isASCIIDigit c = true) :
    hexDigitVal c = decDigitVal c := by
  have ⟨h1, h2⟩ := asciiDigit_bounds hc
  simp only [hexDigitVal, Bikeshed2Lean.hexDigitVal, decDigitVal, Bikeshed2Lean.decDigitVal,
    h1, h2, decide_true, Bool.and_self, ↓reduceIte]

private theorem parseDecNatList_eq_foldl_dec {cs : List Char} (h : cs.all isASCIIDigit = true) :
    parseDecNatList cs = cs.foldl (fun a c => a * 10 + decDigitVal c) 0 := by
  unfold parseDecNatList parseRadixNatList Bikeshed2Lean.parseRadixNat
  suffices ∀ acc, cs.foldl (fun a c => a * 10 + hexDigitVal c) acc =
      cs.foldl (fun a c => a * 10 + decDigitVal c) acc from this 0
  induction cs with
  | nil => intro acc; rfl
  | cons c rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      intro acc
      simp only [List.foldl_cons, hexDigitVal_eq_decDigitVal h.1]
      exact ih h.2 _

private theorem pow10_ge_1000 : ∀ n, 3 ≤ n → 1000 ≤ 10 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | k + 4, _ => by
      have ih := pow10_ge_1000 (k + 3) (by omega)
      have : 10 ^ (k + 4) = 10 ^ (k + 3) * 10 := Nat.pow_succ _ _
      omega

theorem isValidIPv4PartList_len_le_3 {cs : List Char} (h : isValidIPv4PartList cs = true) :
    cs.length ≤ 3 := by
  rcases isValidIPv4PartList_all_digits h with ⟨hne, hdig, hlead, hle⟩
  cases cs with
  | nil => exact False.elim (hne rfl)
  | cons c rest =>
      by_cases hlen : rest.length = 0
      · simp [hlen]
      · have hnz : c ≠ '0' := by
          simp only [List.length_cons, List.head?_cons, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
            ne_eq, Option.some.injEq] at hlead
          rcases hlead with h1 | h0
          · omega
          · exact h0
        have hc : isASCIIDigit c = true := List.all_eq_true.mp hdig c (by simp)
        have hd1 : 1 ≤ decDigitVal c := decDigitVal_ge_1 hc hnz
        have hge : 10 ^ rest.length ≤ parseDecNatList (c :: rest) := by
          rw [parseDecNatList_eq_foldl_dec hdig]
          simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
          have h1 := parseDecNatList_foldl_ge rest (decDigitVal c)
          have h2 : 10 ^ rest.length ≤ decDigitVal c * 10 ^ rest.length :=
            Nat.le_trans (by simp) (Nat.mul_le_mul_right _ hd1)
          omega
        by_cases hgt : (c :: rest).length ≤ 3
        · exact hgt
        · exfalso
          have h3 : 3 ≤ rest.length := by simp at hgt; omega
          have hpow := pow10_ge_1000 rest.length h3
          omega

private theorem isRadixDigit_10_eq_isASCIIDigit :
    Bikeshed2Lean.isRadixDigit 10 = isASCIIDigit := by
  funext c
  unfold Bikeshed2Lean.isRadixDigit isASCIIDigit Infra.isASCIIDigit
  dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have : c.toNat - 0x30 < 10 := by omega
    simp [h, this]
  · next h1 =>
    split
    · next h2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have : ¬ (c.toNat - 0x41 + 10 < 10) := by omega
      simp [h1, this]
    · next h2 =>
      split
      · next h3 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        have : ¬ (c.toNat - 0x61 + 10 < 10) := by omega
        simp [h1, this]
      · simp [h1]

private theorem list_any_not_eq (p : Char → Bool) (cs : List Char) :
    cs.any (fun c => !p c) = !(cs.all p) := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [List.any_cons, List.all_cons, ih, Bool.not_and]

private theorem parseIPv4Number_cons_ne_zero {c c2 : Char} (rest2 : List Char) (hnz : c ≠ '0') :
    parseIPv4NumberStr (String.ofList (c :: c2 :: rest2)) =
      if (c :: c2 :: rest2).all isASCIIDigit then some (parseDecNatList (c :: c2 :: rest2), false) else none := by
  unfold parseIPv4NumberStr
  by_cases hasc : isASCIIString (String.ofList (c :: c2 :: rest2)) = true
  · simp only [hasc, ↓reduceDIte]
    unfold parseIPv4Number
    have hne_str : (String.ofList (c :: c2 :: rest2) == "") = false := by
      apply Bool.eq_false_iff.mpr; intro h
      have := congrArg String.toList (eq_of_beq h)
      simp at this
    have h1 : (String.ofList [c, c2] == "0X") = false := by
      apply Bool.eq_false_iff.mpr; intro h
      have := congrArg String.toList (eq_of_beq h)
      simp only [String.toList_ofList] at this
      exact hnz (List.cons.inj this).1
    have h2 : (String.ofList [c, c2] == "0x") = false := by
      apply Bool.eq_false_iff.mpr; intro h
      have := congrArg String.toList (eq_of_beq h)
      simp only [String.toList_ofList] at this
      exact hnz (List.cons.inj this).1
    have h3 : (some c == some '0') = false := by
      apply Bool.eq_false_iff.mpr; intro h; exact hnz (Option.some.inj (eq_of_beq h))
    simp only [Infra.ASCIIString.toList, Bikeshed2Lean.isIdentical, hne_str, Bool.false_eq_true,
      ↓reduceIte, Id.run,
      String.toList_ofList, List.take_succ_cons, List.take_zero, List.getElem?_cons_zero,
      h1, h2, h3, Bool.or_self, Bool.and_false, isRadixDigit_10_eq_isASCIIDigit,
      list_any_not_eq]
    cases (c :: c2 :: rest2).all isASCIIDigit <;> simp [parseDecNatList, parseRadixNatList]
  · simp only [hasc]
    have hnotdig : (c :: c2 :: rest2).all isASCIIDigit = false := by
      cases hd : (c :: c2 :: rest2).all isASCIIDigit
      · rfl
      · exfalso; apply hasc
        simp only [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
          String.toList_ofList, List.all_eq_true] at hd ⊢
        intro x hx; exact asciiDigit_isASCII (hd x hx)
    simp [hnotdig]

private theorem parseIPv4Number_singleton (c : Char) :
    parseIPv4NumberStr (String.singleton c) = if isASCIIDigit c then some (decDigitVal c, false) else none := by
  unfold parseIPv4NumberStr
  by_cases hasc : isASCIIString (String.singleton c) = true
  · simp only [hasc, ↓reduceDIte]
    unfold parseIPv4Number
    have hne_str : (String.singleton c == "") = false := by
      apply Bool.eq_false_iff.mpr; intro h
      have := congrArg String.toList (eq_of_beq h)
      simp at this
    simp only [Infra.ASCIIString.toList, Bikeshed2Lean.isIdentical, hne_str, Bool.false_eq_true,
      ↓reduceIte, Id.run,
      String.toList_singleton, List.length_singleton, show ¬(1 ≥ 2) by omega, decide_false,
      Bool.false_and, isRadixDigit_10_eq_isASCIIDigit, List.any_cons, List.any_nil, Bool.or_false]
    by_cases hc : isASCIIDigit c = true
    · simp [hc, Bikeshed2Lean.parseRadixNat, hexDigitVal_eq_decDigitVal hc]
    · simp [hc]
  · simp only [hasc]
    have hnotdig : isASCIIDigit c = false := by
      cases hd : isASCIIDigit c
      · rfl
      · exfalso; apply hasc
        simp [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
          asciiDigit_isASCII hd]
    simp [hnotdig]

theorem parseIPv4Number_of_validPart {cs : List Char} (h : isValidIPv4PartList cs = true) :
    parseIPv4NumberStr (String.ofList cs) = some (parseDecNatList cs, false) := by
  rcases isValidIPv4PartList_all_digits h with ⟨hne, hdig, hlead, _⟩
  cases cs with
  | nil => exact False.elim (hne rfl)
  | cons c rest =>
      cases rest with
      | nil =>
          simp only [List.all_cons, List.all_nil, Bool.and_true] at hdig
          change parseIPv4NumberStr (String.singleton c) = _
          simp [parseIPv4Number_singleton, hdig, parseDecNatList, parseRadixNatList,
            Bikeshed2Lean.parseRadixNat, hexDigitVal_eq_decDigitVal hdig]
      | cons c2 rest2 =>
          have hnz : c ≠ '0' := by
            simp only [List.length_cons, List.head?_cons, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
              ne_eq, Option.some.injEq] at hlead
            rcases hlead with h1 | h0
            · omega
            · exact h0
          rw [parseIPv4Number_cons_ne_zero rest2 hnz, hdig]
          rfl

theorem validPart_of_parseIPv4Number_no_err {cs : List Char} {n : Nat}
    (hparse : parseIPv4NumberStr (String.ofList cs) = some (n, false))
    (hle : n ≤ 255) :
    isValidIPv4PartList cs = true ∧ n = parseDecNatList cs := by
  cases hcs : cs with
  | nil =>
      rw [hcs] at hparse
      simp [parseIPv4NumberStr, parseIPv4Number, Id.run] at hparse
  | cons c rest =>
      rw [hcs] at hparse
      cases hrest : rest with
      | nil =>
          rw [hrest] at hparse
          change parseIPv4NumberStr (String.singleton c) = some (n, false) at hparse
          rw [parseIPv4Number_singleton] at hparse
          split at hparse
          · next hc =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hparse
            rcases hparse with ⟨rfl, _⟩
            have hdec : parseDecNatList [c] = decDigitVal c := by
              simp [parseDecNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat,
                hexDigitVal_eq_decDigitVal hc]
            simp only [isValidIPv4PartList, List.isEmpty_cons, Bool.not_false,
              List.all_cons, hc, List.all_nil, Bool.and_self, Bool.and_eq_true, List.length_cons,
              List.length_nil, Nat.zero_add, beq_self_eq_true, Bool.true_or, decide_eq_true_eq]
            refine ⟨⟨trivial, ?_⟩, hdec.symm⟩
            change parseDecNatList [c] ≤ 255
            rw [hdec]; exact hle
          · simp at hparse
      | cons c2 rest2 =>
          rw [hrest] at hparse
          by_cases hc0 : c = '0'
          · subst hc0
            exfalso
            unfold parseIPv4NumberStr at hparse
            split at hparse
            · unfold parseIPv4Number at hparse
              have hne_str : (String.ofList ('0' :: c2 :: rest2) == "") = false := by
                apply Bool.eq_false_iff.mpr; intro h
                have := congrArg String.toList (eq_of_beq h)
                simp at this
              simp only [Infra.ASCIIString.toList, Bikeshed2Lean.isIdentical, hne_str,
                Bool.false_eq_true, ↓reduceIte, Id.run, String.toList_ofList, List.length_cons,
                show rest2.length + 1 + 1 ≥ 2 by omega, decide_true, Bool.true_and,
                List.getElem?_cons_zero, beq_self_eq_true] at hparse
              by_cases hx : (String.ofList (('0' :: c2 :: rest2).take 2) == "0X" ||
                  String.ofList (('0' :: c2 :: rest2).take 2) == "0x") = true
              · simp only [hx, ↓reduceIte] at hparse
                split at hparse
                · simp at hparse
                · split at hparse <;> simp at hparse
              · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hparse
                split at hparse
                · simp at hparse
                · split at hparse <;> simp at hparse
            · cases hparse
          · rw [parseIPv4Number_cons_ne_zero rest2 hc0] at hparse
            split at hparse
            · next hdig =>
              cases hparse
              refine ⟨?_, rfl⟩
              simp only [isValidIPv4PartList, List.isEmpty_cons, Bool.not_false, hdig,
                List.head?_cons, bne_iff_ne, Option.some.injEq, Bool.true_and, Bool.and_eq_true,
                Bool.or_eq_true, ne_eq, decide_eq_true_eq]
              exact ⟨Or.inr hc0, hle⟩
            · simp at hparse

theorem _root_.URL.ValidIPv4AddressParseTree.split_render (d : ValidIPv4AddressParseTree) :
    splitOnChar '.' d.renderList = [d.firstPart.chars, d.secondPart.chars, d.thirdPart.chars, d.fourthPart.chars] := by
  unfold ValidIPv4AddressParseTree.renderList
  apply splitOnChar_of_intercalate
  · simp
  · intro seg hseg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
    rcases hseg with rfl | rfl | rfl | rfl
    · exact isValidIPv4PartList_no_dot d.firstPart.valid
    · exact isValidIPv4PartList_no_dot d.secondPart.valid
    · exact isValidIPv4PartList_no_dot d.thirdPart.valid
    · exact isValidIPv4PartList_no_dot d.fourthPart.valid

theorem _root_.URL.ValidIPv4AddressParseTree.isValidIPv4String (d : ValidIPv4AddressParseTree) :
    URL.isValidIPv4String d.render = true := by
  simp only [URL.isValidIPv4String, ValidIPv4AddressParseTree.render, String.toList_ofList]
  change (let parts := splitOnChar '.' d.renderList; parts.length == 4 && parts.all isValidIPv4PartList) = true
  rw [d.split_render]
  simp [d.firstPart.valid, d.secondPart.valid, d.thirdPart.valid, d.fourthPart.valid]

theorem _root_.URL.ValidIPv4AddressParseTree.isASCIIString (d : ValidIPv4AddressParseTree) :
    Infra.isASCIIString d.render = true := by
  simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
    ValidIPv4AddressParseTree.render, String.toList_ofList, List.all_eq_true]
  intro c hc
  have hrl : d.renderList = d.firstPart.chars ++ '.' :: d.secondPart.chars ++ '.' :: d.thirdPart.chars ++ '.' :: d.fourthPart.chars := by
    simp [ValidIPv4AddressParseTree.renderList, List.append_assoc]
  rw [hrl] at hc
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with ((h1 | rfl | h2) | rfl | h3) | rfl | h4
  · exact isValidIPv4PartList_isASCII d.firstPart.valid c h1
  · decide
  · exact isValidIPv4PartList_isASCII d.secondPart.valid c h2
  · decide
  · exact isValidIPv4PartList_isASCII d.thirdPart.valid c h3
  · decide
  · exact isValidIPv4PartList_isASCII d.fourthPart.valid c h4

theorem _root_.URL.ValidIPv4AddressParseTree.no_pct_char (d : ValidIPv4AddressParseTree) :
    '%' ∉ d.render.toList := by
  intro hmem
  have hrl : d.renderList = d.firstPart.chars ++ '.' :: d.secondPart.chars ++ '.' :: d.thirdPart.chars ++ '.' :: d.fourthPart.chars := by
    simp [ValidIPv4AddressParseTree.renderList, List.append_assoc]
  simp only [ValidIPv4AddressParseTree.render, String.toList_ofList] at hmem
  rw [hrl] at hmem
  have not_pct : ∀ {cs : List Char}, isValidIPv4PartList cs = true → '%' ∉ cs := by
    intro cs hvalid hp
    have hd := List.all_eq_true.mp (isValidIPv4PartList_all_digits hvalid).2.1 '%' hp
    cases hd
  simp only [List.mem_append, List.mem_cons] at hmem
  rcases hmem with ((h1 | hdot | h2) | hdot | h3) | hdot | h4
  · exact not_pct d.firstPart.valid h1
  · cases hdot
  · exact not_pct d.secondPart.valid h2
  · cases hdot
  · exact not_pct d.thirdPart.valid h3
  · cases hdot
  · exact not_pct d.fourthPart.valid h4

theorem _root_.URL.ValidIPv4AddressParseTree.head_ne_lbracket (d : ValidIPv4AddressParseTree) :
    d.render.toList.head? ≠ some '[' := by
  have hne := (isValidIPv4PartList_all_digits d.firstPart.valid).1
  have hdig := (isValidIPv4PartList_all_digits d.firstPart.valid).2.1
  have hrl : d.renderList = d.firstPart.chars ++ '.' :: d.secondPart.chars ++ '.' :: d.thirdPart.chars ++ '.' :: d.fourthPart.chars := by
    simp [ValidIPv4AddressParseTree.renderList, List.append_assoc]
  cases hp : d.firstPart.chars with
  | nil => exact False.elim (hne hp)
  | cons c rest =>
      have hc : isASCIIDigit c = true := List.all_eq_true.mp hdig c (by rw [hp]; simp)
      have hne_lb : c ≠ '[' := by intro h; subst h; cases hc
      simp only [ValidIPv4AddressParseTree.render, String.toList_ofList, hrl, hp, List.cons_append,
        List.head?_cons, ne_eq, Option.some.injEq]
      exact hne_lb

theorem _root_.URL.ValidIPv4AddressParseTree.render_ne_empty (d : ValidIPv4AddressParseTree) : d.render ≠ "" := by
  intro he
  have h1 : d.renderList = [] := by simpa [ValidIPv4AddressParseTree.render] using congrArg String.toList he
  have hsp := d.split_render
  rw [h1] at hsp
  simp [splitOnChar] at hsp

theorem _root_.URL.ValidIPv4AddressParseTree.endsInNumber_true (d : ValidIPv4AddressParseTree) :
    endsInNumber ⟨d.render, d.isASCIIString⟩ (by simpa [Bikeshed2Lean.isIdentical] using d.render_ne_empty) = true := by
  unfold endsInNumber
  have hdot : (Bikeshed2Lean.CharLike.ofChar '.' : Infra.ASCIICodePoint).val = '.' := by decide
  have hmap : (Infra.strictlySplit (⟨d.render, d.isASCIIString⟩ : Infra.ASCIIString)
        (Bikeshed2Lean.CharLike.ofChar '.')).map (·.val) =
      [String.ofList d.firstPart.chars, String.ofList d.secondPart.chars, String.ofList d.thirdPart.chars,
       String.ofList d.fourthPart.chars] := by
    rw [Infra.strictlySplit_asciiString_map_val, hdot, strictlySplit_eq_splitOnChar]
    simp only [ValidIPv4AddressParseTree.render, String.toList_ofList, d.split_render,
      List.map_cons, List.map_nil]
  have hlen : (Infra.strictlySplit (⟨d.render, d.isASCIIString⟩ : Infra.ASCIIString)
        (Bikeshed2Lean.CharLike.ofChar '.')).length = 4 := by
    have h := congrArg List.length hmap
    simpa only [List.length_map, List.length_cons, List.length_nil] using h
  match hparts : Infra.strictlySplit (⟨d.render, d.isASCIIString⟩ : Infra.ASCIIString)
      (Bikeshed2Lean.CharLike.ofChar '.'), hlen with
  | [a1, a2, a3, a4], _ =>
      rw [hparts] at hmap
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hmap
      have ha4 : a4.val = String.ofList d.fourthPart.chars := hmap.2.2.2.1
      have hne4 := (isValidIPv4PartList_all_digits d.fourthPart.valid).1
      have hdig4 := (isValidIPv4PartList_all_digits d.fourthPart.valid).2.1
      have hne4s : a4.val ≠ "" := by
        rw [ha4]; intro h; exact hne4 (by simpa using congrArg String.toList h)
      have hne4b : (a4.val == "") = false := beq_false_of_ne hne4s
      have hdig4' : a4.toList.all Infra.isASCIIDigit = true := by
        simpa [Infra.ASCIIString.toList, ha4] using hdig4
      have hlast : [a1, a2, a3, a4].getLast! = a4 := rfl
      simp only [hlast, Bikeshed2Lean.isIdentical, hne4b, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, hdig4', Bool.and_self, Id.run_pure]

theorem _root_.URL.ValidIPv4AddressParseTree.render_injective {d₁ d₂ : ValidIPv4AddressParseTree}
    (h : d₁.render = d₂.render) : d₁ = d₂ := by
  have hlist : d₁.renderList = d₂.renderList := by
    have := congrArg String.toList h
    simpa [ValidIPv4AddressParseTree.render] using this
  have hsp : splitOnChar '.' d₁.renderList = splitOnChar '.' d₂.renderList := congrArg (splitOnChar '.') hlist
  rw [d₁.split_render, d₂.split_render] at hsp
  simp only [List.cons.injEq] at hsp
  rcases hsp with ⟨h1, h2, h3, h4, _⟩
  cases d₁ with | mk a1 a2 a3 a4 =>
  cases d₂ with | mk b1 b2 b3 b4 =>
  cases a1; cases a2; cases a3; cases a4
  cases b1; cases b2; cases b3; cases b4
  simp only at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4
  rfl

theorem ipv4Grammar_sound (d : ValidIPv4AddressParseTree) :
    ipv4Parser ⟨d.render, d.isASCIIString⟩ = ⟨some d.eval, []⟩ := by
  rw [ipv4Parser_eq_clean]
  unfold ipv4ParserClean
  simp only [ValidIPv4AddressParseTree.render, String.toList_ofList, d.split_render]
  have hne4 := (isValidIPv4PartList_all_digits d.fourthPart.valid).1
  have hp1 := parseIPv4Number_of_validPart d.firstPart.valid
  have hp2 := parseIPv4Number_of_validPart d.secondPart.valid
  have hp3 := parseIPv4Number_of_validPart d.thirdPart.valid
  have hp4 := parseIPv4Number_of_validPart d.fourthPart.valid
  have hv1 := (isValidIPv4PartList_all_digits d.firstPart.valid).2.2.2
  have hv2 := (isValidIPv4PartList_all_digits d.secondPart.valid).2.2.2
  have hv3 := (isValidIPv4PartList_all_digits d.thirdPart.valid).2.2.2
  have hv4 := (isValidIPv4PartList_all_digits d.fourthPart.valid).2.2.2
  have h4len : (1 + 1 + 1 + 1 : Nat) = 4 := rfl
  have hgt4 : ¬ (4 > 4) := by omega
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, beq_iff_eq, Option.some.injEq,
    hne4, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add,
    h4len, hgt4, parseIPv4Parts, hp1, hp2, hp3, hp4,
    List.nil_append, List.cons_append,
    List.dropLast_cons_cons, List.dropLast_singleton,
    List.any_cons, List.any_nil, Bool.or_false]
  have hba1 : (decide (parseDecNatList d.firstPart.chars > 255) ||
      (decide (parseDecNatList d.secondPart.chars > 255) ||
        (decide (parseDecNatList d.thirdPart.chars > 255) || decide (parseDecNatList d.fourthPart.chars > 255)))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hba2 : (decide (parseDecNatList d.firstPart.chars > 255) ||
      (decide (parseDecNatList d.secondPart.chars > 255) || decide (parseDecNatList d.thirdPart.chars > 255))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hba1, hba2, Bool.false_eq_true, ↓reduceIte]
  have hlast : ¬ (parseDecNatList d.fourthPart.chars ≥ pow256 (5 - 4)) := by
    change ¬ (parseDecNatList d.fourthPart.chars ≥ 256); omega
  simp only [hlast, ↓reduceIte, List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add,
    List.foldl_cons, List.foldl_nil]
  have hp3_val : pow256 (3 - 0) = 16777216 := rfl
  have hp2_val : pow256 (3 - 1) = 65536 := rfl
  have hp1_val : pow256 (3 - 2) = 256 := rfl
  rw [hp3_val, hp2_val, hp1_val]
  congr 1; congr 1; apply congrArg UInt32.ofNat
  simp only [ValidIPv4Part.val]; omega

private theorem parseIPv4Parts_err_monotone (ps : List (List Char)) (nums : List Nat) (errs : List ValidationError) :
    ∃ extra, (parseIPv4Parts ps nums errs).2 = errs ++ extra := by
  induction ps generalizing nums errs with
  | nil => exact ⟨[], by simp [parseIPv4Parts]⟩
  | cons p ps ih =>
      unfold parseIPv4Parts
      cases parseIPv4NumberStr (String.ofList p) with
      | none => exact ⟨[.ipv4NonNumericPart], rfl⟩
      | some res =>
          rcases res with ⟨n, isNonDec⟩
          by_cases h : isNonDec = true
          · subst h
            rcases ih (nums ++ [n]) (errs ++ [.ipv4NonDecimalPart]) with ⟨extra, hEq⟩
            exact ⟨.ipv4NonDecimalPart :: extra, by simpa [List.append_assoc] using hEq⟩
          · have hf : isNonDec = false := Bool.eq_false_iff.mpr h
            subst hf
            exact ih (nums ++ [n]) errs

private theorem ipv4Tail_errors_monotone (parts : List (List Char)) (errs2 : List ValidationError)
    (addr : UInt32) :
    ((if parts.length > 4 then ⟨none, errs2 ++ [.ipv4TooManyParts]⟩
     else
      let (nums?, errs3) := parseIPv4Parts parts [] errs2
      match nums? with
      | none => ⟨none, errs3⟩
      | some numbers =>
          let errs4 := if numbers.any (· > 255) then errs3 ++ [.ipv4OutOfRangePart] else errs3
          if numbers.dropLast.any (· > 255) then ⟨none, errs4⟩
          else
            match numbers.getLast? with
            | none => ⟨none, errs4⟩
            | some lastNum =>
                if lastNum ≥ pow256 (5 - numbers.length) then ⟨none, errs4⟩
                else ⟨some (UInt32.ofNat ((numbers.dropLast.zipIdx).foldl
                  (fun acc (n, c) => acc + n * pow256 (3 - c)) lastNum)), errs4⟩) : ParseOutcome UInt32)
      = ⟨some addr, []⟩ →
    errs2 = [] ∧ ¬ (parts.length > 4) := by
  intro h
  split at h
  · exact False.elim (by have hv := congrArg Bikeshed2Lean.ParseOutcome.value h; cases hv)
  · next hle4 =>
    dsimp only at h
    rcases parseIPv4Parts_err_monotone parts [] errs2 with ⟨extra, hex⟩
    cases hnums : (parseIPv4Parts parts [] errs2).1 with
    | none => simp [hnums] at h
    | some numbers =>
        simp only [hnums] at h
        have herr4 : (if numbers.any (· > 255) then (parseIPv4Parts parts [] errs2).2 ++ [.ipv4OutOfRangePart]
            else (parseIPv4Parts parts [] errs2).2) = [] := by
          split at h
          · exact False.elim (by have hv := congrArg Bikeshed2Lean.ParseOutcome.value h; cases hv)
          · split at h
            · exact False.elim (by have hv := congrArg Bikeshed2Lean.ParseOutcome.value h; cases hv)
            · split at h
              · exact False.elim (by have hv := congrArg Bikeshed2Lean.ParseOutcome.value h; cases hv)
              · exact (Bikeshed2Lean.ParseOutcome.mk.inj h).2
        split at herr4
        · exact False.elim (List.append_ne_nil_of_right_ne_nil _ (by simp) herr4)
        · rw [hex] at herr4
          exact ⟨(List.append_eq_nil_iff.mp herr4).1, hle4⟩

theorem ipv4Grammar_complete {s : Infra.ASCIIString} {addr : UInt32}
    (h : ipv4Parser s = ⟨some addr, []⟩) :
    ∃ d : ValidIPv4AddressParseTree, d.render = s.val ∧ d.eval = addr := by
  have h_orig := h
  rw [ipv4Parser_eq_clean] at h
  unfold ipv4ParserClean at h
  dsimp only at h
  generalize hparts0_def : splitOnChar '.' s.val.toList = parts0 at h
  let pair1 := if parts0.getLast? == some [] then
    (if parts0.length > 1 then parts0.dropLast else parts0, [ValidationError.ipv4EmptyPart])
    else (parts0, [])
  let parts1 := pair1.1
  let errs1 := pair1.2
  let errs2 := if parts1.length < 4 then errs1 ++ [.ipv4TooFewParts] else errs1
  have herrs2_res := ipv4Tail_errors_monotone parts1 errs2 addr h
  have herrs2_nil := herrs2_res.1
  have hnot_gt4 := herrs2_res.2
  have herrs1_nil : errs1 = [] ∧ ¬ (parts1.length < 4) := by
    dsimp only [errs2] at herrs2_nil
    split at herrs2_nil
    · exact False.elim (List.append_ne_nil_of_right_ne_nil _ (by simp) herrs2_nil)
    · exact ⟨herrs2_nil, by assumption⟩
  have hparts_len : parts1.length = 4 := by omega
  have hlast_ne : parts0.getLast? ≠ some [] := by
    intro hEq
    have hc : (parts0.getLast? == some []) = true := beq_iff_eq.mpr hEq
    have : errs1 = [.ipv4EmptyPart] := by simp [errs1, pair1, hc]
    rw [herrs1_nil.1] at this
    cases this
  have hc_false : (parts0.getLast? == some []) = false := by
    cases hh : parts0.getLast? == some []
    · rfl
    · exact False.elim (hlast_ne (eq_of_beq hh))
  have hparts1_eq : parts1 = parts0 := by simp [parts1, pair1, hc_false]
  have hparts0_len : parts0.length = 4 := by rw [← hparts1_eq]; exact hparts_len
  simp only [hc_false, Bool.false_eq_true, ↓reduceIte, hparts0_len,
    Nat.not_lt_of_ge (Nat.le_refl 4)] at h
  have hdecomp : ∃ c1 c2 c3 c4, parts0 = [c1, c2, c3, c4] := by
    match parts0, hparts0_len with
    | [c1, c2, c3, c4], _ => exact ⟨c1, c2, c3, c4, rfl⟩
  rcases hdecomp with ⟨c1, c2, c3, c4, hparts0_eq⟩
  rw [hparts0_eq] at h
  have unpack4 : ∀ {x1 x2 x3 x4 : List Char} {nums : List Nat},
      parseIPv4Parts [x1, x2, x3, x4] [] [] = (some nums, []) →
      ∃ n1 n2 n3 n4,
        parseIPv4NumberStr (String.ofList x1) = some (n1, false) ∧
        parseIPv4NumberStr (String.ofList x2) = some (n2, false) ∧
        parseIPv4NumberStr (String.ofList x3) = some (n3, false) ∧
        parseIPv4NumberStr (String.ofList x4) = some (n4, false) ∧
        nums = [n1, n2, n3, n4] := by
    intro x1 x2 x3 x4 nums hp
    rw [parseIPv4Parts.eq_def] at hp
    cases h1 : parseIPv4NumberStr (String.ofList x1) with
    | none => simp [h1] at hp
    | some r1 =>
      rcases r1 with ⟨n1, b1⟩
      have hb1 : b1 = false := by
        cases b1 with
        | false => rfl
        | true =>
          simp only [h1, ↓reduceIte, List.nil_append] at hp
          rcases parseIPv4Parts_err_monotone [x2, x3, x4] [n1] [.ipv4NonDecimalPart] with ⟨_, hex⟩
          have hnil := congrArg Prod.snd hp
          rw [hex] at hnil
          cases hnil
      subst hb1
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hp
      rw [parseIPv4Parts.eq_def] at hp
      cases h2 : parseIPv4NumberStr (String.ofList x2) with
      | none => simp [h2] at hp
      | some r2 =>
        rcases r2 with ⟨n2, b2⟩
        have hb2 : b2 = false := by
          cases b2 with
          | false => rfl
          | true =>
            simp only [h2, ↓reduceIte, List.cons_append, List.nil_append] at hp
            rcases parseIPv4Parts_err_monotone [x3, x4] [n1, n2] [.ipv4NonDecimalPart] with ⟨_, hex⟩
            have hnil := congrArg Prod.snd hp
            rw [hex] at hnil
            cases hnil
        subst hb2
        simp only [h2, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at hp
        rw [parseIPv4Parts.eq_def] at hp
        cases h3 : parseIPv4NumberStr (String.ofList x3) with
        | none => simp [h3] at hp
        | some r3 =>
          rcases r3 with ⟨n3, b3⟩
          have hb3 : b3 = false := by
            cases b3 with
            | false => rfl
            | true =>
              simp only [h3, ↓reduceIte, List.cons_append, List.nil_append] at hp
              rcases parseIPv4Parts_err_monotone [x4] [n1, n2, n3] [.ipv4NonDecimalPart] with ⟨_, hex⟩
              have hnil := congrArg Prod.snd hp
              rw [hex] at hnil
              cases hnil
          subst hb3
          simp only [h3, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at hp
          rw [parseIPv4Parts.eq_def] at hp
          cases h4 : parseIPv4NumberStr (String.ofList x4) with
          | none => simp [h4] at hp
          | some r4 =>
            rcases r4 with ⟨n4, b4⟩
            have hb4 : b4 = false := by
              cases b4 with
              | false => rfl
              | true =>
                simp only [h4, ↓reduceIte, parseIPv4Parts] at hp
                cases hp
            subst hb4
            simp only [h4, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
              parseIPv4Parts, Prod.mk.injEq, Option.some.injEq] at hp
            exact ⟨n1, n2, n3, n4, by simp, by simp, by simp, by simp, hp.1.symm⟩
  cases hres : (parseIPv4Parts [c1, c2, c3, c4] [] []).1 with
  | none => simp [hres] at h
  | some numbers =>
      have herr3 : (parseIPv4Parts [c1, c2, c3, c4] [] []).2 = [] := by
        simp only [hres] at h
        split at h
        · exact False.elim (by have hv := congrArg Bikeshed2Lean.ParseOutcome.value h; cases hv)
        · split at h
          · exact False.elim (by have hv := congrArg Bikeshed2Lean.ParseOutcome.value h; cases hv)
          · split at h
            · exact False.elim (by have hv := congrArg Bikeshed2Lean.ParseOutcome.value h; cases hv)
            · have h4 := (Bikeshed2Lean.ParseOutcome.mk.inj h).2
              split at h4
              · exact False.elim (List.append_ne_nil_of_right_ne_nil _ (by simp) h4)
              · exact h4
      have hpair : parseIPv4Parts [c1, c2, c3, c4] [] [] = (some numbers, []) :=
        Prod.ext hres herr3
      rcases unpack4 hpair with ⟨n1, n2, n3, n4, hn1, hn2, hn3, hn4, hnums_eq⟩
      simp only [hres, herr3] at h
      subst hnums_eq
      have hle255 : n1 ≤ 255 ∧ n2 ≤ 255 ∧ n3 ≤ 255 ∧ n4 ≤ 255 := by
        by_cases hok : n1 ≤ 255 ∧ n2 ≤ 255 ∧ n3 ≤ 255 ∧ n4 ≤ 255
        · exact hok
        · exfalso
          have hany : ([n1, n2, n3, n4].any (· > 255)) = true := by
            simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
            omega
          simp only [hany, ↓reduceIte] at h
          split at h
          · exact False.elim (by have hv := congrArg Bikeshed2Lean.ParseOutcome.value h; cases hv)
          · split at h
            · exact False.elim (by have hv := congrArg Bikeshed2Lean.ParseOutcome.value h; cases hv)
            · split at h
              · exact False.elim (by have hv := congrArg Bikeshed2Lean.ParseOutcome.value h; cases hv)
              · cases (Bikeshed2Lean.ParseOutcome.mk.inj h).2
      have hv1 := validPart_of_parseIPv4Number_no_err hn1 hle255.1
      have hv2 := validPart_of_parseIPv4Number_no_err hn2 hle255.2.1
      have hv3 := validPart_of_parseIPv4Number_no_err hn3 hle255.2.2.1
      have hv4 := validPart_of_parseIPv4Number_no_err hn4 hle255.2.2.2
      let d : ValidIPv4AddressParseTree :=
        ⟨⟨c1, hv1.1⟩, ⟨c2, hv2.1⟩, ⟨c3, hv3.1⟩, ⟨c4, hv4.1⟩⟩
      have hrenderList : d.renderList = s.val.toList := by
        have hback := splitOnChar_intercalate '.' s.val.toList
        rw [hparts0_def, hparts0_eq] at hback
        exact hback
      have hrender : d.render = s.val := String.ext (by simpa [ValidIPv4AddressParseTree.render] using hrenderList)
      have hasc_eq : (⟨d.render, d.isASCIIString⟩ : Infra.ASCIIString) = s := Infra.ASCIIString.ext hrender
      have heval_eq := ipv4Grammar_sound d
      rw [hasc_eq, h_orig] at heval_eq
      exact ⟨d, hrender, (Option.some.inj (Bikeshed2Lean.ParseOutcome.mk.inj heval_eq).1).symm⟩

/-! ## Section 2: Hex Piece, Scan, IPv4-in-IPv6, and Swap Helpers -/

theorem isASCIIHexDigit_bounds {c : Char} (h : isASCIIHexDigit c = true) :
    isASCII c = true ∧ c ≠ ':' ∧ c ≠ '.' ∧ c ≠ '[' ∧ c ≠ ']' ∧ c ≠ '%' := by
  simp only [isASCIIHexDigit, Infra.isASCIIHexDigit, Infra.isASCIIUpperHexDigit,
    Infra.isASCIILowerHexDigit, Infra.isASCIIDigit, Bikeshed2Lean.CharLike.toNat_char,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hnat : c.toNat ≤ 0x7F ∧ c.toNat ≠ 0x3A ∧ c.toNat ≠ 0x2E ∧
      c.toNat ≠ 0x5B ∧ c.toNat ≠ 0x5D ∧ c.toNat ≠ 0x25 := by omega
  refine ⟨by simp [isASCII, Infra.isASCIICodePoint]; exact hnat.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; have hn := congrArg Char.toNat heq; have h58 : (':').toNat = 0x3A := rfl; omega
  · intro heq; have hn := congrArg Char.toNat heq; have h46 : ('.').toNat = 0x2E := rfl; omega
  · intro heq; have hn := congrArg Char.toNat heq; have h91 : ('[').toNat = 0x5B := rfl; omega
  · intro heq; have hn := congrArg Char.toNat heq; have h93 : (']').toNat = 0x5D := rfl; omega
  · intro heq; have hn := congrArg Char.toNat heq; have h37 : ('%').toNat = 0x25 := rfl; omega

theorem hexDigitVal_lt_16 {c : Char} (h : isASCIIHexDigit c = true) : hexDigitVal c < 16 := by
  simp only [isASCIIHexDigit, Infra.isASCIIHexDigit, Infra.isASCIIUpperHexDigit,
    Infra.isASCIILowerHexDigit, Infra.isASCIIDigit, Bikeshed2Lean.CharLike.toNat_char,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold hexDigitVal Bikeshed2Lean.hexDigitVal
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · simp only [h1, h2, and_self, ↓reduceIte]; omega
  · have : ¬ (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) := by omega
    simp only [this, ↓reduceIte, h1, h2, and_self]; omega
  · simp only [h1, h2, and_self, ↓reduceIte]; omega
  · have : ¬ (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) := by omega
    have : ¬ (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46) := by omega
    simp only [‹¬ (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39)›, ‹¬ (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46)›,
      ↓reduceIte, h1, h2, and_self]; omega

private theorem hexDigitVal_ge_1 {c : Char} (hc : isASCIIHexDigit c = true) (hne : c ≠ '0') :
    1 ≤ hexDigitVal c := by
  simp only [isASCIIHexDigit, Infra.isASCIIHexDigit, Infra.isASCIIUpperHexDigit,
    Infra.isASCIILowerHexDigit, Infra.isASCIIDigit, Bikeshed2Lean.CharLike.toNat_char,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hneNat : c.toNat ≠ 0x30 := fun heq => hne (Char.toNat_inj.mp (by rw [heq]; rfl))
  unfold hexDigitVal Bikeshed2Lean.hexDigitVal
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rcases hc with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · simp only [h1, h2, and_self, ↓reduceIte]; omega
  · have : ¬ (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) := by omega
    simp only [this, ↓reduceIte, h1, h2, and_self]; omega
  · simp only [h1, h2, and_self, ↓reduceIte]; omega
  · have : ¬ (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) := by omega
    have : ¬ (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46) := by omega
    simp only [‹¬ (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39)›, ‹¬ (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46)›,
      ↓reduceIte, h1, h2, and_self]; omega

private theorem pow16_eq (n : Nat) : pow16 n = 16 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [pow16, ih, Nat.pow_succ']

private theorem parseHexNatList_foldl_lt (cs : List Char) (h : cs.all isASCIIHexDigit = true) (acc : Nat) :
    cs.foldl (fun a c => a * 16 + hexDigitVal c) acc < (acc + 1) * pow16 cs.length := by
  induction cs generalizing acc with
  | nil => simp [pow16]
  | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      have hc := hexDigitVal_lt_16 h.1
      simp only [List.foldl_cons, List.length_cons]
      have h1 : acc * 16 + hexDigitVal c + 1 ≤ (acc + 1) * 16 := by omega
      have hlt := ih h.2 (acc * 16 + hexDigitVal c)
      have hmul : (acc * 16 + hexDigitVal c + 1) * pow16 cs.length ≤ (acc + 1) * 16 * pow16 cs.length :=
        Nat.mul_le_mul_right _ h1
      have hp : pow16 (cs.length + 1) = 16 * pow16 cs.length := rfl
      rw [hp, ← Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le hlt hmul

private theorem parseHexNatList_foldl_ge (cs : List Char) (acc : Nat) :
    acc * pow16 cs.length ≤ cs.foldl (fun a c => a * 16 + hexDigitVal c) acc := by
  induction cs generalizing acc with
  | nil => simp [pow16]
  | cons c cs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 : acc * 16 ≤ acc * 16 + hexDigitVal c := by omega
      have h2 := Nat.le_trans (Nat.mul_le_mul_right (pow16 cs.length) h1) (ih (acc * 16 + hexDigitVal c))
      have hp : pow16 (cs.length + 1) = 16 * pow16 cs.length := rfl
      rw [hp, ← Nat.mul_assoc]
      exact h2

private theorem pow16_pos : ∀ k, 1 ≤ pow16 k
  | 0 => by decide
  | k + 1 => by simp only [pow16]; have := pow16_pos k; omega

private theorem pow16_le_of_le : ∀ {m n : Nat}, m ≤ n → pow16 m ≤ pow16 n
  | 0, n, _ => pow16_pos n
  | m + 1, 0, h => by omega
  | m + 1, n + 1, h => by
      have ih := pow16_le_of_le (by omega : m ≤ n)
      simp only [pow16]
      omega

theorem isValidIPv6PieceList_props {cs : List Char} (h : isValidIPv6PieceList cs = true) :
    cs ≠ [] ∧ cs.length ≤ 4 ∧ cs.all isASCIIHexDigit = true ∧
      (cs.length == 1 || cs.head? != some '0') = true ∧
      parseHexNatList cs < 65536 ∧
      !(cs.length > 1 && parseHexNatList cs < pow16 (cs.length - 1)) = true := by
  simp only [isValidIPv6PieceList, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨hne, hlen⟩, hhex⟩, hlead⟩
  have hne' : cs ≠ [] := fun he => by subst he; simp at hne
  have hlen' : cs.length ≤ 4 := decide_eq_true_eq.mp hlen
  have hlt_pow : parseHexNatList cs < pow16 cs.length := by
    have := parseHexNatList_foldl_lt cs hhex 0
    simpa [parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat] using this
  have hpow_le : pow16 cs.length ≤ 65536 := by
    have h4 : pow16 4 = 65536 := rfl
    rw [← h4]
    exact pow16_le_of_le hlen'
  have hnolead : !(cs.length > 1 && parseHexNatList cs < pow16 (cs.length - 1)) = true := by
    cases cs with
    | nil => exact False.elim (hne' rfl)
    | cons c rest =>
        cases rest with
        | nil => simp
        | cons c2 rest2 =>
            have hnz : c ≠ '0' := by
              simp only [List.length_cons, List.head?_cons, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
                ne_eq, Option.some.injEq] at hlead
              rcases hlead with h1 | h0
              · omega
              · exact h0
            have hc : isASCIIHexDigit c = true := List.all_eq_true.mp hhex c (by simp)
            have hge1 := hexDigitVal_ge_1 hc hnz
            have hge := parseHexNatList_foldl_ge (c2 :: rest2) (hexDigitVal c)
            have hmul : pow16 (c2 :: rest2).length ≤ hexDigitVal c * pow16 (c2 :: rest2).length :=
              Nat.le_trans (by simp) (Nat.mul_le_mul_right _ hge1)
            have hle_p : pow16 ((c :: c2 :: rest2).length - 1) ≤ parseHexNatList (c :: c2 :: rest2) := by
              simpa [parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat] using Nat.le_trans hmul hge
            simp
            simpa using hle_p
  exact ⟨hne', hlen', hhex, hlead, Nat.lt_of_lt_of_le hlt_pow hpow_le, hnolead⟩

theorem validIPv6Piece_of_hexScan {cs : List Char} (hne : cs ≠ []) (hlen : cs.length ≤ 4)
    (hhex : cs.all isASCIIHexDigit = true)
    (hnolead : ¬ (cs.length > 1 ∧ parseHexNatList cs < pow16 (cs.length - 1))) :
    isValidIPv6PieceList cs = true := by
  simp only [isValidIPv6PieceList, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by cases cs <;> simp_all, hlen⟩, hhex⟩, ?_⟩
  cases cs with
  | nil => exact False.elim (hne rfl)
  | cons c rest =>
      cases rest with
      | nil => simp
      | cons c2 rest2 =>
          simp only [List.length_cons, List.head?_cons, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
            ne_eq, Option.some.injEq]
          right
          intro hc0
          subst hc0
          apply hnolead
          refine ⟨by simp, ?_⟩
          have hhex_rest : (c2 :: rest2).all isASCIIHexDigit = true := by
            simp only [List.all_cons, Bool.and_eq_true] at hhex ⊢
            exact hhex.2
          have h0 : hexDigitVal '0' = 0 := rfl
          have hlt := parseHexNatList_foldl_lt (c2 :: rest2) hhex_rest 0
          simpa [parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat, h0] using hlt

theorem isValidIPv6PieceList_chars {cs : List Char} (h : isValidIPv6PieceList cs = true) :
    ∀ c ∈ cs, c ≠ ':' ∧ c ≠ '.' := by
  have hhex := (isValidIPv6PieceList_props h).2.2.1
  intro c hc
  have hb := isASCIIHexDigit_bounds (List.all_eq_true.mp hhex c hc)
  exact ⟨hb.2.1, hb.2.2.1⟩

private theorem decDigitVal_le_9 (c : Char) : decDigitVal c ≤ 9 := by
  unfold decDigitVal Bikeshed2Lean.decDigitVal
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · omega

theorem scanHex4Aux_bounds (cs : List Char) (ptr val len : Nat) (hptr : ptr ≤ cs.length) :
    let res := scanHex4Aux cs ptr val len
    ptr ≤ res.2.2 ∧ res.2.2 ≤ cs.length ∧ (len ≤ 4 → res.2.1 ≤ 4) ∧
      len ≤ res.2.1 ∧ (res.2.2 = ptr ↔ res.2.1 = len) := by
  unfold scanHex4Aux
  split
  · next hlen =>
    split
    · next hlt =>
      dsimp only
      split
      · have ih := scanHex4Aux_bounds cs (ptr + 1) (val * 16 + hexDigitVal cs[ptr]) (len + 1) hlt
        refine ⟨by omega, ih.2.1, fun _ => ih.2.2.1 (by omega), by omega, ?_⟩
        constructor <;> intro h <;> omega
      · exact ⟨Nat.le_refl _, hptr, id, Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · exact ⟨Nat.le_refl _, hptr, id, Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · exact ⟨Nat.le_refl _, hptr, id, Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩
termination_by 4 - len

theorem scanIPv4InIPv6Octet_bounds (cs : List Char) (ptr : Nat) (acc : Option Nat)
    (hptr : ptr ≤ cs.length) (hacc : ∀ v, acc = some v → v ≤ 255) :
    ∀ v nextPtr, (scanIPv4InIPv6Octet cs ptr acc).1 = some (v, nextPtr) →
        (acc.isNone → ptr < nextPtr) ∧ ptr ≤ nextPtr ∧ nextPtr ≤ cs.length ∧ v ≤ 255 := by
  intro v nextPtr hres
  unfold scanIPv4InIPv6Octet at hres
  split at hres
  · next hlt =>
    dsimp only at hres
    split at hres
    · cases acc with
      | none =>
          dsimp only at hres
          have hd : decDigitVal cs[ptr] ≤ 255 := Nat.le_trans (decDigitVal_le_9 _) (by omega)
          have ih := scanIPv4InIPv6Octet_bounds cs (ptr + 1) (some (decDigitVal cs[ptr])) hlt (fun _ h => by cases h; exact hd) v nextPtr hres
          simp only [Option.isNone_none]
          exact ⟨fun _ => by omega, by omega, by omega, by omega⟩
      | some a =>
          dsimp only at hres
          split at hres
          · simp at hres
          · split at hres
            · simp at hres
            · have ih := scanIPv4InIPv6Octet_bounds cs (ptr + 1) (some (a * 10 + decDigitVal cs[ptr])) hlt (fun _ h => by cases h; omega) v nextPtr hres
              simp only [Option.isNone_some, Bool.false_eq_true, false_implies, true_and]
              omega
    · cases acc with
      | none => simp at hres
      | some _ =>
          cases hres
          simp only [Option.isNone_some, Bool.false_eq_true, false_implies, true_and]
          exact ⟨Nat.le_refl _, hptr, hacc v rfl⟩
  · cases acc with
    | none => simp at hres
    | some _ =>
        cases hres
        simp only [Option.isNone_some, Bool.false_eq_true, false_implies, true_and]
        exact ⟨Nat.le_refl _, hptr, hacc v rfl⟩
termination_by cs.length - ptr

theorem scanHex4Aux_of_digits {cs pre ds post : List Char} {val len : Nat}
    (hcs : cs = pre ++ ds ++ post)
    (hlen : len + ds.length ≤ 4)
    (hhex : ds.all isASCIIHexDigit = true)
    (hstop : len + ds.length = 4 ∨ post = [] ∨ ∃ c rest, post = c :: rest ∧ isASCIIHexDigit c = false) :
    scanHex4Aux cs pre.length val len =
      (ds.foldl (fun a c => a * 16 + hexDigitVal c) val, len + ds.length, pre.length + ds.length) := by
  induction ds generalizing pre val len with
  | nil =>
      simp only [List.append_nil, List.length_nil, Nat.add_zero, List.foldl_nil] at hcs hlen hstop ⊢
      unfold scanHex4Aux
      rcases hstop with h4 | hemp | ⟨c, rest, rfl, hnot⟩
      · have hnotlt : ¬ (len < 4) := by omega
        simp [hnotlt]
      · subst hemp
        simp [hcs]
      · have hptr : pre.length < cs.length := by rw [hcs]; simp
        have hch : cs[pre.length] = c := list_getElem_of_append hcs hptr
        split
        · simp only [hch, hnot, Bool.false_eq_true, ↓reduceIte]
        · rfl
  | cons d ds ih =>
      simp only [List.all_cons, Bool.and_eq_true, List.length_cons] at hhex hlen hstop ⊢
      have hlt4 : len < 4 := by omega
      have hptr : pre.length < cs.length := by rw [hcs]; simp
      have hch : cs[pre.length] = d := list_getElem_of_append (by simpa [List.append_assoc] using hcs) hptr
      conv => lhs; unfold scanHex4Aux
      simp only [hlt4, ↓reduceDIte, hptr, hch, hhex.1, ↓reduceIte]
      have hcs' : cs = (pre ++ [d]) ++ ds ++ post := by
        rw [hcs]; simp [List.append_assoc]
      have hstop' : (len + 1) + ds.length = 4 ∨ post = [] ∨
          ∃ c rest, post = c :: rest ∧ isASCIIHexDigit c = false := by
        rcases hstop with h4 | h | h
        · left; omega
        · right; left; exact h
        · right; right; exact h
      have ih' := ih (pre := pre ++ [d]) (val := val * 16 + hexDigitVal d) (len := len + 1)
        hcs' (by omega) hhex.2 hstop'
      have hlen_pre : (pre ++ [d]).length = pre.length + 1 := by simp
      rw [hlen_pre, show pre.length + 1 + ds.length = pre.length + (ds.length + 1) by omega,
        show len + 1 + ds.length = len + (ds.length + 1) by omega] at ih'
      simpa [List.foldl_cons] using ih'

theorem scanHex4Aux_complete (cs : List Char) (ptr val len : Nat) (hptr : ptr ≤ cs.length) (hlen : len ≤ 4) :
    let res := scanHex4Aux cs ptr val len
    let dlen := res.2.1 - len
    let seg := (cs.drop ptr).take dlen
    res.2.2 = ptr + dlen ∧ len ≤ res.2.1 ∧ res.2.1 ≤ 4 ∧ res.2.2 ≤ cs.length ∧
      seg.length = dlen ∧ seg.all isASCIIHexDigit = true ∧
      res.1 = seg.foldl (fun a c => a * 16 + hexDigitVal c) val ∧
      (∀ _ : res.2.2 < cs.length, res.2.1 = 4 ∨ isASCIIHexDigit cs[res.2.2] = false) := by
  unfold scanHex4Aux
  split
  · next hlt4 =>
    split
    · next hltp =>
      dsimp only
      split
      · next hhex =>
        have ih := scanHex4Aux_complete cs (ptr + 1) (val * 16 + hexDigitVal cs[ptr]) (len + 1) hltp (by omega)
        rcases ih with ⟨hnp, hl1, hl2, hle_len, hseglen, hseghex, hval, hstop⟩
        generalize scanHex4Aux cs (ptr + 1) (val * 16 + hexDigitVal cs[ptr]) (len + 1) = res at *
        have hdrop : cs.drop ptr = cs[ptr] :: cs.drop (ptr + 1) := List.drop_eq_getElem_cons hltp
        have hdlen : res.2.1 - len = (res.2.1 - (len + 1)) + 1 := by omega
        have hseg_eq : (cs.drop ptr).take (res.2.1 - len) = cs[ptr] :: ((cs.drop (ptr + 1)).take (res.2.1 - (len + 1))) := by
          rw [hdrop, hdlen]; rfl
        refine ⟨by omega, by omega, hl2, hle_len, ?_, ?_, ?_, hstop⟩
        · rw [hseg_eq, List.length_cons, hseglen]; omega
        · rw [hseg_eq, List.all_cons, hhex, hseghex]; rfl
        · rw [hseg_eq, List.foldl_cons]; exact hval
      · next hnot =>
        have hf : isASCIIHexDigit cs[ptr] = false := Bool.eq_false_iff.mpr hnot
        simp [hptr, hlen, hf]
    · next hnotp =>
      simp [hptr, hlen]
      exact fun hp => False.elim (hnotp hp)
  · next hge4 =>
    have h4 : len = 4 := by omega
    subst h4
    simp [hptr]
termination_by 4 - len

private theorem scanIPv4InIPv6Octet_of_digits {cs pre ds post : List Char} {a : Nat}
    (hcs : cs = pre ++ ds ++ post)
    (hdig : ds.all isASCIIDigit = true)
    (hanz : a ≠ 0)
    (hle : ds.foldl (fun x c => x * 10 + decDigitVal c) a ≤ 255)
    (hstop : post = [] ∨ ∃ c r, post = c :: r ∧ isASCIIDigit c = false) :
    scanIPv4InIPv6Octet cs pre.length (some a) =
      (some (ds.foldl (fun x c => x * 10 + decDigitVal c) a, pre.length + ds.length), none) := by
  induction ds generalizing pre a with
  | nil =>
      simp only [List.append_nil, List.length_nil, Nat.add_zero, List.foldl_nil] at hcs hle hstop ⊢
      unfold scanIPv4InIPv6Octet
      rcases hstop with hemp | ⟨c, r, rfl, hnot⟩
      · subst hemp
        simp [hcs]
      · have hptr : pre.length < cs.length := by rw [hcs]; simp
        have hch : cs[pre.length] = c := list_getElem_of_append hcs hptr
        simp only [hptr, ↓reduceDIte, hch, hnot, Bool.false_eq_true, ↓reduceIte]
  | cons d ds ih =>
      simp only [List.all_cons, Bool.and_eq_true, List.foldl_cons, List.length_cons] at hdig hle ⊢
      have hptr : pre.length < cs.length := by rw [hcs]; simp
      have hch : cs[pre.length] = d := list_getElem_of_append (by simpa [List.append_assoc] using hcs) hptr
      have hanz_b : (a == 0) = false := by
        cases h : a == 0
        · rfl
        · exact False.elim (hanz (eq_of_beq h))
      have hnv_le : a * 10 + decDigitVal d ≤ 255 := by
        have h1 := parseDecNatList_foldl_ge ds (a * 10 + decDigitVal d)
        have hpow : 1 ≤ 10 ^ ds.length := Nat.one_le_pow _ _ (by omega)
        have h2 : a * 10 + decDigitVal d ≤ (a * 10 + decDigitVal d) * 10 ^ ds.length := by
          simpa using Nat.mul_le_mul_left (a * 10 + decDigitVal d) hpow
        omega
      have hnv_nz : a * 10 + decDigitVal d ≠ 0 := by omega
      have hnv_ngt : ¬ (a * 10 + decDigitVal d > 255) := by omega
      conv => lhs; unfold scanIPv4InIPv6Octet
      simp only [hptr, ↓reduceDIte, hch, hdig.1, ↓reduceIte, hanz_b, Bool.false_eq_true, hnv_ngt]
      have hcs' : cs = (pre ++ [d]) ++ ds ++ post := by rw [hcs]; simp [List.append_assoc]
      have ih' := ih hcs' hdig.2 hnv_nz hle
      have hlen_pre : (pre ++ [d]).length = pre.length + 1 := by simp
      rw [hlen_pre, show pre.length + 1 + ds.length = pre.length + (ds.length + 1) by omega] at ih'
      exact ih'

theorem scanIPv4InIPv6Octet_of_validPart {cs pre post : List Char} (p : ValidIPv4Part)
    (hcs : cs = pre ++ p.chars ++ post)
    (hstop : post = [] ∨ ∃ c r, post = c :: r ∧ isASCIIDigit c = false) :
    scanIPv4InIPv6Octet cs pre.length none = (some (p.val, pre.length + p.chars.length), none) := by
  rcases isValidIPv4PartList_all_digits p.valid with ⟨hne, hdig, hlead, hle⟩
  have hval_dec : p.val = p.chars.foldl (fun a c => a * 10 + decDigitVal c) 0 := by
    rw [ValidIPv4Part.val, parseDecNatList_eq_foldl_dec hdig]
  cases hpc : p.chars with
  | nil => exact False.elim (hne hpc)
  | cons c ds =>
      rw [hpc] at hcs hdig hlead hle hval_dec
      simp only [List.all_cons, Bool.and_eq_true] at hdig
      have hptr : pre.length < cs.length := by rw [hcs]; simp
      have hch : cs[pre.length] = c := list_getElem_of_append (by simpa [List.append_assoc] using hcs) hptr
      conv => lhs; unfold scanIPv4InIPv6Octet
      simp only [hptr, ↓reduceDIte, hch, hdig.1, ↓reduceIte]
      cases hds : ds with
      | nil =>
          subst hds
          rcases hstop with hemp | ⟨sc, sr, rfl, hnot⟩
          · subst hemp
            have hcs1 : cs = pre ++ [c] := by simpa using hcs
            have hnp_eof : ¬ (pre.length + 1 < cs.length) := by rw [hcs1]; simp
            conv => lhs; unfold scanIPv4InIPv6Octet
            simp [hnp_eof, hval_dec]
          · have hnp : pre.length + 1 < cs.length := by rw [hcs]; simp
            have hch2 : cs[pre.length + 1] = sc :=
              list_getElem_of_append_at (pre := pre ++ [c]) (by simpa [List.append_assoc] using hcs) (by simp) hnp
            conv => lhs; unfold scanIPv4InIPv6Octet
            simp [hnp, hch2, hnot, hval_dec]
      | cons d2 ds2 =>
          rw [hds] at hcs hdig hlead hle hval_dec
          have hnz : c ≠ '0' := by
            simp only [List.length_cons, List.head?_cons, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
              ne_eq, Option.some.injEq] at hlead
            rcases hlead with h1 | h0
            · omega
            · exact h0
          have hd1 := decDigitVal_ge_1 hdig.1 hnz
          have hcs' : cs = (pre ++ [c]) ++ (d2 :: ds2) ++ post := by rw [hcs]; simp [List.append_assoc]
          have hle' : (d2 :: ds2).foldl (fun x c => x * 10 + decDigitVal c) (decDigitVal c) ≤ 255 := by
            rw [parseDecNatList_eq_foldl_dec (by simp [hdig.1, hdig.2])] at hle
            simpa using hle
          have hres := scanIPv4InIPv6Octet_of_digits hcs' hdig.2 (by omega : decDigitVal c ≠ 0) hle' hstop
          simp only [List.length_append, List.length_cons, List.length_nil] at hres
          rw [show pre.length + (0 + 1) + (ds2.length + 1) = pre.length + (ds2.length + 2) by omega] at hres
          simpa [hval_dec] using hres

private theorem scanIPv4InIPv6Octet_complete_aux (cs : List Char) (ptr : Nat) (acc : Option Nat)
    (hptr : ptr ≤ cs.length)
    (hacc : ∀ a, acc = some a → a ≤ 255) :
    ∀ v nextPtr err?, scanIPv4InIPv6Octet cs ptr acc = (some (v, nextPtr), err?) →
      err? = none ∧
      (acc.isNone → ptr < nextPtr) ∧ ptr ≤ nextPtr ∧ nextPtr ≤ cs.length ∧
      let seg := (cs.drop ptr).take (nextPtr - ptr)
      seg.length = nextPtr - ptr ∧ seg.all isASCIIDigit = true ∧ v ≤ 255 ∧
      (match acc with
       | none => isValidIPv4PartList seg = true ∧ v = parseDecNatList seg
       | some a =>
           (seg ≠ [] → a ≠ 0) ∧ v = seg.foldl (fun x c => x * 10 + decDigitVal c) a) ∧
      (nextPtr = cs.length ∨ ∃ hlt : nextPtr < cs.length, isASCIIDigit cs[nextPtr] = false) := by
  intro v nextPtr err? hres
  unfold scanIPv4InIPv6Octet at hres
  split at hres
  · next hlt =>
    dsimp only at hres
    split at hres
    · next hdig =>
      cases acc with
      | none =>
          dsimp only at hres
          have hd9 : decDigitVal cs[ptr] ≤ 9 := decDigitVal_le_9 cs[ptr]
          have ih := scanIPv4InIPv6Octet_complete_aux cs (ptr + 1) (some (decDigitVal cs[ptr])) hlt
            (fun _ ha => by cases ha; omega) v nextPtr err? hres
          rcases ih with ⟨herr, _, hple, hlen, hseglen, hsegdig, hvle, hmatch, hstop⟩
          rcases hmatch with ⟨hnz, hval⟩
          have hdrop : cs.drop ptr = cs[ptr] :: cs.drop (ptr + 1) := List.drop_eq_getElem_cons hlt
          have hseg_eq : (cs.drop ptr).take (nextPtr - ptr) =
              cs[ptr] :: ((cs.drop (ptr + 1)).take (nextPtr - (ptr + 1))) := by
            rw [hdrop, show nextPtr - ptr = (nextPtr - (ptr + 1)) + 1 by omega]; rfl
          refine ⟨herr, fun _ => by omega, by omega, hlen, ?_, ?_, hvle, ?_, hstop⟩
          · rw [hseg_eq, List.length_cons, hseglen]; omega
          · rw [hseg_eq, List.all_cons, hdig, hsegdig]; rfl
          · rw [hseg_eq]
            have hvalid : isValidIPv4PartList (cs[ptr] :: (cs.drop (ptr + 1)).take (nextPtr - (ptr + 1))) = true := by
              simp only [isValidIPv4PartList, List.isEmpty_cons, Bool.not_false, List.all_cons,
                hdig, hsegdig, Bool.and_self, List.length_cons, List.head?_cons, Bool.or_eq_true,
                Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨?_, ?_⟩
              · cases htail : (cs.drop (ptr + 1)).take (nextPtr - (ptr + 1)) with
                | nil => left; rfl
                | cons y ys =>
                    right
                    simp only [bne_iff_ne, ne_eq, Option.some.injEq]
                    intro hc0
                    have ha0 : decDigitVal cs[ptr] = 0 := by rw [hc0]; decide
                    have hne : (cs.drop (ptr + 1)).take (nextPtr - (ptr + 1)) ≠ [] := by rw [htail]; simp
                    exact hnz hne ha0
              · have hseg_dig : (cs[ptr] :: (cs.drop (ptr + 1)).take (nextPtr - (ptr + 1))).all isASCIIDigit = true := by
                  simp [hdig, hsegdig]
                have hdec_eq : parseDecNatList (cs[ptr] :: (cs.drop (ptr + 1)).take (nextPtr - (ptr + 1))) = v := by
                  rw [parseDecNatList_eq_foldl_dec hseg_dig]
                  simpa using hval.symm
                change parseDecNatList _ ≤ 255
                omega
            have hseg_dig : (cs[ptr] :: (cs.drop (ptr + 1)).take (nextPtr - (ptr + 1))).all isASCIIDigit = true := by
              simp [hdig, hsegdig]
            exact ⟨hvalid, by rw [parseDecNatList_eq_foldl_dec hseg_dig]; simpa using hval⟩
      | some a =>
          dsimp only at hres
          split at hres
          · simp at hres
          · next hnz_a =>
            have hanz : a ≠ 0 := fun h0 => hnz_a (beq_iff_eq.mpr h0)
            split at hres
            · simp at hres
            · next hle255 =>
              have hnv : a * 10 + decDigitVal cs[ptr] ≤ 255 := by omega
              have ih := scanIPv4InIPv6Octet_complete_aux cs (ptr + 1) (some (a * 10 + decDigitVal cs[ptr]))
                hlt (fun _ ha => by cases ha; exact hnv) v nextPtr err? hres
              rcases ih with ⟨herr, _, hple, hlen, hseglen, hsegdig, hvle, hmatch, hstop⟩
              have hdrop : cs.drop ptr = cs[ptr] :: cs.drop (ptr + 1) := List.drop_eq_getElem_cons hlt
              have hseg_eq : (cs.drop ptr).take (nextPtr - ptr) =
                  cs[ptr] :: ((cs.drop (ptr + 1)).take (nextPtr - (ptr + 1))) := by
                rw [hdrop, show nextPtr - ptr = (nextPtr - (ptr + 1)) + 1 by omega]; rfl
              refine ⟨herr, by simp, by omega, hlen, ?_, ?_, hvle, ?_, hstop⟩
              · rw [hseg_eq, List.length_cons, hseglen]; omega
              · rw [hseg_eq, List.all_cons, hdig, hsegdig]; rfl
              · rw [hseg_eq]
                dsimp only at hmatch ⊢
                rw [List.foldl_cons]
                exact ⟨fun _ => hanz, hmatch.2⟩
    · next hnot =>
      have hf : isASCIIDigit cs[ptr] = false := Bool.eq_false_iff.mpr hnot
      cases acc with
      | none => simp at hres
      | some a =>
          cases hres
          simp only [Nat.sub_self, List.take_zero, List.length_nil, List.all_nil, List.foldl_nil,
            Option.isNone_some, Bool.false_eq_true, false_implies, Nat.le_refl, ne_eq, not_true_eq_false,
            true_and]
          exact ⟨hptr, hacc v rfl, Or.inr ⟨hlt, hf⟩⟩
  · next hnotlt =>
    have hpeq : ptr = cs.length := by omega
    cases acc with
    | none => simp at hres
    | some a =>
        cases hres
        simp only [Nat.sub_self, List.take_zero, List.length_nil, List.all_nil, List.foldl_nil,
          Option.isNone_some, Bool.false_eq_true, false_implies, Nat.le_refl, ne_eq, not_true_eq_false,
          true_and]
        exact ⟨hptr, hacc v rfl, Or.inl hpeq⟩
termination_by cs.length - ptr

theorem scanIPv4InIPv6Octet_complete {cs : List Char} {ptr v nextPtr : Nat} {err? : Option ValidationError}
    (hptr : ptr ≤ cs.length)
    (h : scanIPv4InIPv6Octet cs ptr none = (some (v, nextPtr), err?)) :
    err? = none ∧ ptr < nextPtr ∧ nextPtr ≤ cs.length ∧
      isValidIPv4PartList ((cs.drop ptr).take (nextPtr - ptr)) = true ∧
      v = parseDecNatList ((cs.drop ptr).take (nextPtr - ptr)) ∧
      (nextPtr = cs.length ∨ ∃ hlt : nextPtr < cs.length, isASCIIDigit cs[nextPtr] = false) := by
  have hr := scanIPv4InIPv6Octet_complete_aux cs ptr none hptr (fun _ ha => by cases ha) v nextPtr err? h
  rcases hr with ⟨herr, hlt, _, hlen, _, _, _, ⟨hv, hval⟩, hstop⟩
  exact ⟨herr, hlt rfl, hlen, hv, hval, hstop⟩

private theorem ipv4InIPv6Loop_step (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex numbersSeen : Nat) (errs : List ValidationError)
    (hptr : ptr < cs.length)
    (hok : (numbersSeen == 0 || (cs[ptr] == '.' && numbersSeen < 4)) = true)
    {v nextPtr : Nat}
    (hscan : (scanIPv4InIPv6Octet cs (if numbersSeen > 0 then ptr + 1 else ptr) none).1 = some (v, nextPtr)) :
    ipv4InIPv6Loop cs ptr address pieceIndex numbersSeen errs =
      let curVal := (address[pieceIndex]?.getD 0).toNat
      let address' := address.set pieceIndex (UInt16.ofNat (curVal * 0x100 + v))
      let numbersSeen' := numbersSeen + 1
      let pieceIndex' := if numbersSeen' == 2 || numbersSeen' == 4 then pieceIndex + 1 else pieceIndex
      ipv4InIPv6Loop cs nextPtr address' pieceIndex' numbersSeen' errs := by
  conv => lhs; rw [ipv4InIPv6Loop.eq_def]
  simp only [hptr, ↓reduceDIte, hok]
  by_cases hgt : numbersSeen > 0 <;>
    (simp only [hgt, ↓reduceIte] at hscan ⊢
     have hoct : (if numbersSeen > 0 then ptr + 1 else ptr) ≤ cs.length := by split <;> omega
     simp only [hgt, ↓reduceIte] at hoct
     split
     · next ho => rw [ho] at hscan; cases hscan
     · next vp np ho =>
       have hb := scanIPv4InIPv6Octet_bounds cs _ none hoct
         (fun _ h => by cases h) vp np ho
       have hnp : ptr < np ∧ np ≤ cs.length := by
         refine ⟨?_, hb.2.2.1⟩
         have h1 := hb.1 rfl
         omega
       rw [ho] at hscan
       simp only [Option.some.injEq, Prod.mk.injEq] at hscan
       rcases hscan with ⟨rfl, rfl⟩
       simp only [hnp]
       rfl)

theorem ipv4InIPv6Loop_of_valid {cs pre : List Char} (v4 : ValidIPv4AddressParseTree)
    {address : List UInt16} {pieceIndex : Nat}
    (hcs : cs = pre ++ v4.renderList)
    (hlen : pieceIndex + 1 < address.length)
    (hz1 : address[pieceIndex]? = some 0)
    (hz2 : address[pieceIndex + 1]? = some 0) :
    ipv4InIPv6Loop cs pre.length address pieceIndex 0 [] =
      (some ((address.set pieceIndex v4.highPiece).set (pieceIndex + 1) v4.lowPiece, pieceIndex + 2), []) := by
  have hr : v4.renderList = v4.firstPart.chars ++ '.' :: (v4.secondPart.chars ++ '.' :: (v4.thirdPart.chars ++ '.' :: v4.fourthPart.chars)) := by
    simp [ValidIPv4AddressParseTree.renderList, List.append_assoc]
  rw [hr] at hcs
  have hne1 := (isValidIPv4PartList_all_digits v4.firstPart.valid).1
  have hnotdot : isASCIIDigit '.' = false := rfl
  have hptr0 : pre.length < cs.length := by
    rw [hcs]; simp; cases h1 : v4.firstPart.chars <;> simp_all <;> omega
  have hscan1 := scanIPv4InIPv6Octet_of_validPart v4.firstPart (pre := pre)
    (post := '.' :: (v4.secondPart.chars ++ '.' :: (v4.thirdPart.chars ++ '.' :: v4.fourthPart.chars)))
    (by simpa [List.append_assoc] using hcs) (Or.inr ⟨'.', _, rfl, hnotdot⟩)
  have hp1_lt : pre.length + v4.firstPart.chars.length < cs.length := by rw [hcs]; simp
  have hc1 : cs[pre.length + v4.firstPart.chars.length] = '.' :=
    list_getElem_of_append_at (pre := pre ++ v4.firstPart.chars) (by simpa [List.append_assoc] using hcs)
      (by simp) hp1_lt
  have hscan2 := scanIPv4InIPv6Octet_of_validPart v4.secondPart (pre := pre ++ v4.firstPart.chars ++ ['.'])
    (post := '.' :: (v4.thirdPart.chars ++ '.' :: v4.fourthPart.chars))
    (by simpa [List.append_assoc] using hcs) (Or.inr ⟨'.', _, rfl, hnotdot⟩)
  have hp2_lt : pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length < cs.length := by
    rw [hcs]; simp; omega
  have hc2 : cs[pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length] = '.' :=
    list_getElem_of_append_at (pre := pre ++ v4.firstPart.chars ++ ['.'] ++ v4.secondPart.chars)
      (by simpa [List.append_assoc] using hcs) (by simp; omega) hp2_lt
  have hscan3 := scanIPv4InIPv6Octet_of_validPart v4.thirdPart
    (pre := pre ++ v4.firstPart.chars ++ ['.'] ++ v4.secondPart.chars ++ ['.'])
    (post := '.' :: v4.fourthPart.chars)
    (by simpa [List.append_assoc] using hcs) (Or.inr ⟨'.', _, rfl, hnotdot⟩)
  have hp3_lt : pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1 + v4.thirdPart.chars.length < cs.length := by
    rw [hcs]; simp; omega
  have hc3 : cs[pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1 + v4.thirdPart.chars.length] = '.' :=
    list_getElem_of_append_at (pre := pre ++ v4.firstPart.chars ++ ['.'] ++ v4.secondPart.chars ++ ['.'] ++ v4.thirdPart.chars)
      (by simpa [List.append_assoc] using hcs) (by simp; omega) hp3_lt
  have hscan4 := scanIPv4InIPv6Octet_of_validPart v4.fourthPart
    (pre := pre ++ v4.firstPart.chars ++ ['.'] ++ v4.secondPart.chars ++ ['.'] ++ v4.thirdPart.chars ++ ['.'])
    (post := [])
    (by simpa [List.append_assoc] using hcs) (Or.inl rfl)
  have hp4_eof : ¬ (pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1 +
      v4.thirdPart.chars.length + 1 + v4.fourthPart.chars.length < cs.length) := by
    rw [hcs]; simp; omega
  have hscan1' : (scanIPv4InIPv6Octet cs (if (0 : Nat) > 0 then pre.length + 1 else pre.length) none).1 =
      some (v4.firstPart.val, pre.length + v4.firstPart.chars.length) := by
    simpa using congrArg Prod.fst hscan1
  have hscan2' : (scanIPv4InIPv6Octet cs (if (1 : Nat) > 0 then pre.length + v4.firstPart.chars.length + 1 else pre.length + v4.firstPart.chars.length) none).1 =
      some (v4.secondPart.val, pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length) := by
    have hfst := congrArg Prod.fst hscan2
    simp only [List.length_append, List.length_singleton] at hfst
    simpa [Nat.add_assoc] using hfst
  have hscan3' : (scanIPv4InIPv6Octet cs (if (2 : Nat) > 0 then pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1 else pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length) none).1 =
      some (v4.thirdPart.val, pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1 + v4.thirdPart.chars.length) := by
    have hfst := congrArg Prod.fst hscan3
    simp only [List.length_append, List.length_singleton] at hfst
    have he1 : (pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1) =
        pre.length + v4.firstPart.chars.length + (v4.secondPart.chars.length + 2) := by omega
    have he2 : (pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1 + v4.thirdPart.chars.length) =
        pre.length + v4.firstPart.chars.length + (v4.secondPart.chars.length + (2 + v4.thirdPart.chars.length)) := by omega
    simpa [Nat.add_assoc, he1, he2] using hfst
  have hscan4' : (scanIPv4InIPv6Octet cs
      (if (3 : Nat) > 0 then pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1 + v4.thirdPart.chars.length + 1
       else pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1 + v4.thirdPart.chars.length) none).1 =
      some (v4.fourthPart.val, pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1 +
        v4.thirdPart.chars.length + 1 + v4.fourthPart.chars.length) := by
    have hfst := congrArg Prod.fst hscan4
    simp only [List.length_append, List.length_singleton] at hfst
    have he1 : (pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1 + v4.thirdPart.chars.length + 1) =
        pre.length + v4.firstPart.chars.length + (v4.secondPart.chars.length + (v4.thirdPart.chars.length + 3)) := by omega
    have he2 : (pre.length + v4.firstPart.chars.length + 1 + v4.secondPart.chars.length + 1 + v4.thirdPart.chars.length + 1 + v4.fourthPart.chars.length) =
        pre.length + v4.firstPart.chars.length + (v4.secondPart.chars.length + (v4.thirdPart.chars.length + (3 + v4.fourthPart.chars.length))) := by omega
    simpa [Nat.add_assoc, he1, he2] using hfst
  rw [ipv4InIPv6Loop_step cs pre.length address pieceIndex 0 [] hptr0 rfl hscan1']
  dsimp only
  rw [ipv4InIPv6Loop_step cs _ _ _ 1 [] hp1_lt (by simp [hc1]) hscan2']
  dsimp only
  rw [ipv4InIPv6Loop_step cs _ _ _ 2 [] hp2_lt (by simp [hc2]) hscan3']
  dsimp only
  rw [ipv4InIPv6Loop_step cs _ _ _ 3 [] hp3_lt (by simp [hc3]) hscan4']
  dsimp only
  conv => lhs; rw [ipv4InIPv6Loop.eq_def]
  simp only [hp4_eof, ↓reduceDIte, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Prod.mk.injEq, Option.some.injEq, and_true]
  simp only [show ((0 + 1 == 2) || (0 + 1 == 4)) = false from rfl,
    show ((1 + 1 == 2) || (1 + 1 == 4)) = true from rfl,
    show ((2 + 1 == 2) || (2 + 1 == 4)) = false from rfl,
    show ((3 + 1 == 2) || (3 + 1 == 4)) = true from rfl, ↓reduceIte,
    Bool.false_eq_true]
  have hv1_lt : v4.firstPart.val < 65536 := by
    have := (isValidIPv4PartList_all_digits v4.firstPart.valid).2.2.2; unfold ValidIPv4Part.val; omega
  have hv3_lt : v4.thirdPart.val < 65536 := by
    have := (isValidIPv4PartList_all_digits v4.thirdPart.valid).2.2.2; unfold ValidIPv4Part.val; omega
  have ha1_get : ((address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + v4.firstPart.val)))[pieceIndex]?.getD 0).toNat = v4.firstPart.val := by
    rw [hz1]; simp [List.getElem?_set_self (by omega : pieceIndex < address.length), UInt16.toNat_ofNat', Nat.mod_eq_of_lt hv1_lt]
  have ha2_eq : (address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + v4.firstPart.val))).set pieceIndex
      (UInt16.ofNat (((address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + v4.firstPart.val)))[pieceIndex]?.getD 0).toNat * 0x100 + v4.secondPart.val))
      = address.set pieceIndex v4.highPiece := by
    rw [ha1_get, List.set_set]
    rfl
  rw [ha2_eq]
  have ha2_get_next : (address.set pieceIndex v4.highPiece)[pieceIndex + 1]? = some 0 := by
    rw [List.getElem?_set_ne (by omega)]; exact hz2
  have ha3_get : (((address.set pieceIndex v4.highPiece).set (pieceIndex + 1)
      (UInt16.ofNat (((address.set pieceIndex v4.highPiece)[pieceIndex + 1]?.getD 0).toNat * 0x100 + v4.thirdPart.val)))[pieceIndex + 1]?.getD 0).toNat = v4.thirdPart.val := by
    rw [ha2_get_next]
    have hlen2 : pieceIndex + 1 < (address.set pieceIndex v4.highPiece).length := by simp [hlen]
    simp [List.getElem?_set_self hlen2, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hv3_lt]
  have ha4_eq : ((address.set pieceIndex v4.highPiece).set (pieceIndex + 1)
      (UInt16.ofNat (((address.set pieceIndex v4.highPiece)[pieceIndex + 1]?.getD 0).toNat * 0x100 + v4.thirdPart.val))).set (pieceIndex + 1)
      (UInt16.ofNat ((((address.set pieceIndex v4.highPiece).set (pieceIndex + 1)
        (UInt16.ofNat (((address.set pieceIndex v4.highPiece)[pieceIndex + 1]?.getD 0).toNat * 0x100 + v4.thirdPart.val)))[pieceIndex + 1]?.getD 0).toNat * 0x100 + v4.fourthPart.val))
      = (address.set pieceIndex v4.highPiece).set (pieceIndex + 1) v4.lowPiece := by
    rw [ha3_get, List.set_set]
    rfl
  rw [ha4_eq]
  exact ⟨rfl, trivial⟩

private theorem ipv4InIPv6Loop_err_monotone (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex numbersSeen : Nat) (errs : List ValidationError) :
    ∃ extra, (ipv4InIPv6Loop cs ptr address pieceIndex numbersSeen errs).2 = errs ++ extra := by
  unfold ipv4InIPv6Loop
  split
  · next hptr =>
    split
    · dsimp only
      split
      · exact ⟨_, rfl⟩
      · next _ nextPtr ho =>
        have hoct : (if numbersSeen > 0 then ptr + 1 else ptr) ≤ cs.length := by
          split <;> omega
        have hb := (scanIPv4InIPv6Octet_bounds cs _ none hoct (fun _ h => by cases h) _ nextPtr ho).1 rfl
        have _hterm : cs.length - nextPtr < cs.length - ptr := by
          split at hb <;> omega
        split
        · exact ipv4InIPv6Loop_err_monotone cs nextPtr _ _ _ errs
        · exact ⟨[], by simp⟩
    · exact ⟨[.ipv4InIPv6InvalidCodePoint], rfl⟩
  · split
    · exact ⟨[.ipv4InIPv6TooFewParts], rfl⟩
    · exact ⟨[], by simp⟩
termination_by cs.length - ptr

theorem ipv4InIPv6Loop_complete {cs : List Char} {ptr : Nat} {address addr' : List UInt16}
    {pieceIndex pIdx' : Nat}
    (hptr : ptr ≤ cs.length)
    (hlen : pieceIndex + 1 < address.length)
    (hz1 : address[pieceIndex]? = some 0)
    (hz2 : address[pieceIndex + 1]? = some 0)
    (h : ipv4InIPv6Loop cs ptr address pieceIndex 0 [] = (some (addr', pIdx'), [])) :
    ∃ v4 : ValidIPv4AddressParseTree,
      cs.drop ptr = v4.renderList ∧
      pIdx' = pieceIndex + 2 ∧
      addr' = (address.set pieceIndex v4.highPiece).set (pieceIndex + 1) v4.lowPiece := by
  have h_orig := h
  -- Step 0 (numbersSeen = 0)
  rw [ipv4InIPv6Loop.eq_def] at h
  split at h
  · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, Nat.not_lt_zero] at h
    split at h
    · cases h
    · next n1 p1 ho1 =>
      have hsc1 : scanIPv4InIPv6Octet cs ptr none = (some (n1, p1), (scanIPv4InIPv6Octet cs ptr none).2) :=
        Prod.ext ho1 rfl
      rcases scanIPv4InIPv6Octet_complete hptr hsc1 with ⟨_, hp1_gt, hp1_le, hv1, _, _⟩
      have hnp1 : ptr < p1 ∧ p1 ≤ cs.length := ⟨hp1_gt, hp1_le⟩
      simp only [eq_true hnp1, ↓reduceDIte] at h
      -- Step 1 (numbersSeen = 1)
      rw [ipv4InIPv6Loop.eq_def] at h
      split at h
      · next hp1_lt =>
        have hdot1 : (cs[p1] == '.') = true := by
          cases hd : cs[p1] == '.'
          · simp [hd] at h
          · rfl
        simp only [hdot1, Bool.true_and, show (0 + 1 == 0) = false from rfl,
          show decide (0 + 1 < 4) = true from rfl,
          show ((0 + 1 == 2) || (0 + 1 == 4)) = false from rfl,
          Bool.false_or, ↓reduceIte] at h
        split at h
        · cases h
        · next n2 p2 ho2 =>
          have hsc2 : scanIPv4InIPv6Octet cs (p1 + 1) none = (some (n2, p2), (scanIPv4InIPv6Octet cs (p1 + 1) none).2) :=
            Prod.ext ho2 rfl
          rcases scanIPv4InIPv6Octet_complete hp1_lt hsc2 with ⟨_, hp2_gt, hp2_le, hv2, _, _⟩
          have hnp2 : p1 < p2 ∧ p2 ≤ cs.length := ⟨by omega, hp2_le⟩
          simp only [eq_true hnp2, ↓reduceDIte] at h
          -- Step 2 (numbersSeen = 2)
          rw [ipv4InIPv6Loop.eq_def] at h
          split at h
          · next hp2_lt =>
            have hdot2 : (cs[p2] == '.') = true := by
              cases hd : cs[p2] == '.'
              · simp [hd] at h
              · rfl
            simp only [hdot2, Bool.true_and, show (0 + 1 + 1 == 0) = false from rfl,
              show decide (0 + 1 + 1 < 4) = true from rfl,
              show ((0 + 1 + 1 == 2) || (0 + 1 + 1 == 4)) = true from rfl,
              Bool.false_or, ↓reduceIte] at h
            split at h
            · cases h
            · next n3 p3 ho3 =>
              have hsc3 : scanIPv4InIPv6Octet cs (p2 + 1) none = (some (n3, p3), (scanIPv4InIPv6Octet cs (p2 + 1) none).2) :=
                Prod.ext ho3 rfl
              rcases scanIPv4InIPv6Octet_complete hp2_lt hsc3 with ⟨_, hp3_gt, hp3_le, hv3, _, _⟩
              have hnp3 : p2 < p3 ∧ p3 ≤ cs.length := ⟨by omega, hp3_le⟩
              simp only [eq_true hnp3, ↓reduceDIte] at h
              -- Step 3 (numbersSeen = 3)
              rw [ipv4InIPv6Loop.eq_def] at h
              split at h
              · next hp3_lt =>
                have hdot3 : (cs[p3] == '.') = true := by
                  cases hd : cs[p3] == '.'
                  · simp [hd] at h
                  · rfl
                simp only [hdot3, Bool.true_and, show (0 + 1 + 1 + 1 == 0) = false from rfl,
                  show decide (0 + 1 + 1 + 1 < 4) = true from rfl,
                  show ((0 + 1 + 1 + 1 == 2) || (0 + 1 + 1 + 1 == 4)) = false from rfl,
                  Bool.false_or, ↓reduceIte] at h
                split at h
                · cases h
                · next n4 p4 ho4 =>
                  have hsc4 : scanIPv4InIPv6Octet cs (p3 + 1) none = (some (n4, p4), (scanIPv4InIPv6Octet cs (p3 + 1) none).2) :=
                    Prod.ext ho4 rfl
                  rcases scanIPv4InIPv6Octet_complete hp3_lt hsc4 with ⟨_, hp4_gt, hp4_le, hv4, _, _⟩
                  have hnp4 : p3 < p4 ∧ p4 ≤ cs.length := ⟨by omega, hp4_le⟩
                  simp only [eq_true hnp4, ↓reduceDIte] at h
                  -- Step 4 (numbersSeen = 4): must be EOF
                  rw [ipv4InIPv6Loop.eq_def] at h
                  have hp4_eof : ¬ (p4 < cs.length) := by
                    intro hp4lt
                    simp [hp4lt] at h
                  have hp4_eq : p4 = cs.length := by omega
                  let v4 : ValidIPv4AddressParseTree :=
                    ⟨⟨(cs.drop ptr).take (p1 - ptr), hv1⟩,
                     ⟨(cs.drop (p1 + 1)).take (p2 - (p1 + 1)), hv2⟩,
                     ⟨(cs.drop (p2 + 1)).take (p3 - (p2 + 1)), hv3⟩,
                     ⟨(cs.drop (p3 + 1)).take (p4 - (p3 + 1)), hv4⟩⟩
                  have hdrop_eq : cs.drop ptr = v4.renderList := by
                    have slice_split : ∀ (a b : Nat) (_ : a ≤ b) (hblt : b < cs.length),
                        cs.drop a = (cs.drop a).take (b - a) ++ cs[b] :: cs.drop (b + 1) := by
                      intro a b hab hblt
                      have hdrop_a : cs.drop a = (cs.drop a).take (b - a) ++ (cs.drop a).drop (b - a) :=
                        (List.take_append_drop (b - a) (cs.drop a)).symm
                      have hdrop_b : cs.drop b = cs[b] :: cs.drop (b + 1) := List.drop_eq_getElem_cons hblt
                      conv => lhs; rw [hdrop_a, List.drop_drop, show a + (b - a) = b by omega, hdrop_b]
                    have s1 := slice_split ptr p1 (by omega) hp1_lt
                    have s2 := slice_split (p1 + 1) p2 (by omega) hp2_lt
                    have s3 := slice_split (p2 + 1) p3 (by omega) hp3_lt
                    have s4 : cs.drop (p3 + 1) = (cs.drop (p3 + 1)).take (p4 - (p3 + 1)) := by
                      rw [hp4_eq]; exact (List.take_of_length_le (by simp)).symm
                    have h1c : cs[p1] = '.' := eq_of_beq hdot1
                    have h2c : cs[p2] = '.' := eq_of_beq hdot2
                    have h3c : cs[p3] = '.' := eq_of_beq hdot3
                    rw [s1, h1c, s2, h2c, s3, h3c, s4]
                    simp [v4, ValidIPv4AddressParseTree.renderList, List.append_assoc]
                  have hcs_eq : cs = cs.take ptr ++ v4.renderList := by
                    rw [← hdrop_eq, List.take_append_drop]
                  have hlen_pre : (cs.take ptr).length = ptr := List.length_take_of_le hptr
                  have hvalid_run := ipv4InIPv6Loop_of_valid v4 hcs_eq hlen hz1 hz2
                  rw [hlen_pre, h_orig] at hvalid_run
                  cases hvalid_run
                  exact ⟨v4, hdrop_eq, rfl, rfl⟩
              · simp at h
          · simp at h
      · simp at h
  · simp at h

/-! ## Section 3: IPv6 Grammar ↔ Parser Equivalence and Unambiguity -/

private theorem ipv6CompressSwapLoop_step_eq (address : List UInt16)
    (compress pieceIndex swaps : Nat)
    (hstop : (pieceIndex == 0 || swaps == 0) = false) :
    let j := compress + swaps - 1
    let addr1 := address.set pieceIndex (address[j]?.getD 0)
    let addr2 := addr1.set j (address[pieceIndex]?.getD 0)
    ipv6CompressSwapLoop address compress pieceIndex swaps =
      ipv6CompressSwapLoop addr2 compress (pieceIndex - 1) (swaps - 1) := by
  dsimp only
  conv => lhs; rw [ipv6CompressSwapLoop.eq_def]
  simp only [hstop, Bool.false_eq_true, ↓reduceDIte]

private theorem ipv6CompressSwapLoop_spec :
    ∀ (swaps : Nat) (address : List UInt16) (compress pieceIndex : Nat),
      address.length = 8 →
      1 ≤ compress →
      pieceIndex < 8 →
      compress + swaps ≤ pieceIndex + 1 →
      (∀ k, compress + swaps ≤ k → k ≤ pieceIndex → address[k]? = some 0) →
      (ipv6CompressSwapLoop address compress pieceIndex swaps).length = 8 ∧
      ∀ k, k < 8 →
        (ipv6CompressSwapLoop address compress pieceIndex swaps)[k]? =
          if k < compress then address[k]?
          else if k < pieceIndex + 1 - swaps then some 0
          else if k ≤ pieceIndex then address[compress + (k - (pieceIndex + 1 - swaps))]?
          else address[k]?
  | 0, address, compress, pieceIndex, h8, hc_pos, hpi, hle, hzeros => by
      have hloop : ipv6CompressSwapLoop address compress pieceIndex 0 = address := by
        rw [ipv6CompressSwapLoop.eq_def]
        simp
      rw [hloop]
      refine ⟨h8, fun k hk => ?_⟩
      by_cases h1 : k < compress
      · simp [h1]
      · by_cases h2 : k < pieceIndex + 1
        · simp only [h1, ↓reduceIte, Nat.sub_zero, h2]
          exact hzeros k (by omega) (by omega)
        · have h3 : ¬ (k ≤ pieceIndex) := by omega
          simp [h1, h2, h3]
  | swaps + 1, address, compress, pieceIndex, h8, hc_pos, hpi, hle, hzeros => by
      have hpi_pos : pieceIndex ≠ 0 := by omega
      have hpi_b : (pieceIndex == 0) = false := beq_false_of_ne hpi_pos
      have hstop : (pieceIndex == 0 || (swaps + 1 == 0)) = false := by simp [hpi_b]
      rw [ipv6CompressSwapLoop_step_eq address compress pieceIndex (swaps + 1) hstop]
      let j := compress + (swaps + 1) - 1
      let addr1 := address.set pieceIndex (address[j]?.getD 0)
      let addr2 := addr1.set j (address[pieceIndex]?.getD 0)
      have hj_lt : j < 8 := by omega
      have hj_le : j ≤ pieceIndex := by omega
      have hlen2 : addr2.length = 8 := by simp [addr2, addr1, h8]
      by_cases hj_eq : j = pieceIndex
      · have haddr2_eq : addr2 = address := by
          apply List.ext_getElem (by omega)
          intro k hk2 hk
          simp only [addr2, addr1, hj_eq]
          by_cases hkp : k = pieceIndex
          · subst hkp
            rw [List.getElem_set_self (by simp [h8]; omega)]
            have hget : address[k]? = some (address[k]'(by omega)) := List.getElem?_eq_getElem (by simp [h8]; omega)
            simp [hget]
          · rw [List.getElem_set_ne (Ne.symm hkp), List.getElem_set_ne (Ne.symm hkp)]
        have hih := ipv6CompressSwapLoop_spec swaps addr2 compress (pieceIndex - 1) hlen2 hc_pos
          (by omega) (by omega) (fun k hk1 hk2 => by omega)
        refine ⟨hih.1, fun k hk => ?_⟩
        have hk_ih := hih.2 k hk
        rw [haddr2_eq] at hk_ih
        change (ipv6CompressSwapLoop addr2 compress (pieceIndex - 1) swaps)[k]? = _
        rw [haddr2_eq, hk_ih]
        have hpeq : pieceIndex + 1 - (swaps + 1) = compress := by omega
        have hpeq2 : pieceIndex - 1 + 1 - swaps = compress := by omega
        rw [hpeq, hpeq2]
        by_cases h1 : k < compress
        · simp [h1]
        · by_cases h2 : k ≤ pieceIndex - 1
          · have hle' : k ≤ pieceIndex := by omega
            simp [h1, h2, hle']
          · by_cases hkp : k = pieceIndex
            · rw [hkp]
              have hn1 : ¬ (pieceIndex < compress) := by omega
              have hn2 : ¬ (pieceIndex ≤ pieceIndex - 1) := by omega
              have hcomp : compress + (pieceIndex - compress) = pieceIndex := by omega
              simp [hn1, hn2, hcomp]
            · have hn2 : ¬ (k ≤ pieceIndex) := by omega
              simp [h1, h2, hn2]
      · have hj_lt_pi : j < pieceIndex := by omega
        have hpi_zero : address[pieceIndex]? = some 0 := hzeros pieceIndex (by omega) (by omega)
        have hpi_get : (address[pieceIndex]?.getD 0) = 0 := by rw [hpi_zero]; rfl
        have haddr2_j : addr2[j]? = some 0 := by
          simp only [addr2, addr1, hpi_get]
          rw [List.getElem?_set_self (by simp [h8, hj_lt])]
        have haddr2_pi : addr2[pieceIndex]? = address[j]? := by
          simp only [addr2, addr1]
          rw [List.getElem?_set_ne (Nat.ne_of_lt hj_lt_pi)]
          rw [List.getElem?_set_self (by omega)]
          cases hjg : address[j]? with
          | none => exfalso; rw [List.getElem?_eq_getElem (by omega)] at hjg; cases hjg
          | some v => rfl
        have haddr2_other : ∀ m, m ≠ j → m ≠ pieceIndex → addr2[m]? = address[m]? := by
          intro m hmj hmp
          simp only [addr2, addr1]
          rw [List.getElem?_set_ne hmj.symm, List.getElem?_set_ne hmp.symm]
        have hzeros' : ∀ k, compress + swaps ≤ k → k ≤ pieceIndex - 1 → addr2[k]? = some 0 := by
          intro k hk1 hk2
          by_cases hkj : k = j
          · subst hkj; exact haddr2_j
          · rw [haddr2_other k hkj (by omega)]
            exact hzeros k (by omega) (by omega)
        have hih := ipv6CompressSwapLoop_spec swaps addr2 compress (pieceIndex - 1) hlen2 hc_pos
          (by omega) (by omega) hzeros'
        refine ⟨hih.1, fun k hk => ?_⟩
        change (ipv6CompressSwapLoop addr2 compress (pieceIndex - 1) swaps)[k]? = _
        rw [hih.2 k hk]
        have hpeq : (pieceIndex - 1) + 1 - swaps = pieceIndex + 1 - (swaps + 1) := by omega
        rw [hpeq]
        by_cases h1 : k < compress
        · have hk_ne_j : k ≠ j := by omega
          have hk_ne_pi : k ≠ pieceIndex := by omega
          simp [h1, haddr2_other k hk_ne_j hk_ne_pi]
        · by_cases h2 : k < pieceIndex + 1 - (swaps + 1)
          · have h2' : k < pieceIndex - swaps := by omega
            simp [h1, h2']
          · by_cases h3 : k ≤ pieceIndex - 1
            · have hidx_lt : compress + (k - (pieceIndex + 1 - (swaps + 1))) < j := by omega
              have hidx_ne_j : compress + (k - (pieceIndex + 1 - (swaps + 1))) ≠ j := by omega
              have hidx_ne_pi : compress + (k - (pieceIndex + 1 - (swaps + 1))) ≠ pieceIndex := by omega
              simp only [h1, ↓reduceIte, h2, h3, show k ≤ pieceIndex by omega]
              exact haddr2_other _ hidx_ne_j hidx_ne_pi
            · by_cases hkp : k = pieceIndex
              · subst hkp
                have hk_nle : ¬ (k ≤ k - 1) := by omega
                have hidx_eq : compress + (k - (k + 1 - (swaps + 1))) = j := by omega
                simp only [h1, ↓reduceIte, h2, hk_nle, Nat.le_refl, hidx_eq]
                exact haddr2_pi
              · have hgt : ¬ (k ≤ pieceIndex) := by omega
                have hk_ne_j : k ≠ j := by omega
                simp only [h1, ↓reduceIte, h2, h3, hgt]
                exact haddr2_other k hk_ne_j hkp

private def writePieces (addr : List UInt16) (pIdx : Nat) : List ValidIPv6Piece → List UInt16
  | [] => addr
  | p :: rest => writePieces (addr.set pIdx p.val) (pIdx + 1) rest

private theorem writePieces_props (addr : List UInt16) (pIdx : Nat) (ps : List ValidIPv6Piece)
    (hlen : pIdx + ps.length ≤ addr.length) :
    (writePieces addr pIdx ps).length = addr.length ∧
    (∀ k, k < pIdx → (writePieces addr pIdx ps)[k]? = addr[k]?) ∧
    (∀ k (hk : k < ps.length), (writePieces addr pIdx ps)[pIdx + k]? = some (ps[k].val)) ∧
    (∀ k, pIdx + ps.length ≤ k → (writePieces addr pIdx ps)[k]? = addr[k]?) := by
  induction ps generalizing addr pIdx with
  | nil =>
      rw [List.length_nil, Nat.add_zero] at hlen
      exact ⟨rfl, fun _ _ => rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
  | cons p rest ih =>
      simp only [writePieces, List.length_cons] at hlen ⊢
      have hlen1 : (addr.set pIdx p.val).length = addr.length := List.length_set
      have hih := ih (addr.set pIdx p.val) (pIdx + 1) (by omega)
      rcases hih with ⟨hl, hpre, hmid, hpost⟩
      refine ⟨by rw [hl, hlen1], ?_, ?_, ?_⟩
      · intro k hk
        rw [hpre k (by omega), List.getElem?_set_ne (by omega)]
      · intro k hk
        cases k with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            rw [hpre pIdx (by omega), List.getElem?_set_self (by omega)]
        | succ m =>
            simp only [List.getElem_cons_succ]
            rw [show pIdx + (m + 1) = (pIdx + 1) + m by omega]
            exact hmid m (by omega)
      · intro k hk
        rw [hpost k (by omega), List.getElem?_set_ne (by omega)]

private theorem ipv6Loop_of_pieces_prefix :
    ∀ (ps : List ValidIPv6Piece), ps ≠ [] →
    ∀ (cs pre post : List Char) (addr : List UInt16) (pIdx : Nat) (compress : Option Nat),
      cs = pre ++ List.intercalate [':'] (ps.map (·.chars)) ++ post →
      (post = [] →
        pIdx + ps.length ≤ 8 →
        ipv6Loop cs pre.length addr pIdx compress [] =
          (some (writePieces addr pIdx ps, pIdx + ps.length, compress), [])) ∧
      (∀ tail, post = ':' :: tail → tail ≠ [] →
        pIdx + ps.length ≤ 7 →
        ipv6Loop cs pre.length addr pIdx compress [] =
          ipv6Loop cs (pre.length + (List.intercalate [':'] (ps.map (·.chars))).length + 1)
            (writePieces addr pIdx ps) (pIdx + ps.length) compress [])
  | [], hne, _, _, _, _, _, _, _ => False.elim (hne rfl)
  | [p], _, cs, pre, post, addr, pIdx, compress, hcs => by
      simp only [List.map_cons, List.map_nil, List.intercalate_singleton, List.length_cons,
        List.length_nil, Nat.zero_add, writePieces] at hcs ⊢
      rcases isValidIPv6PieceList_props p.valid with ⟨hp_ne, hp_len, hp_hex, _, _, hp_lead⟩
      have hp_chars := isValidIPv6PieceList_chars p.valid
      have hpc_head : ∃ c0 cs0, p.chars = c0 :: cs0 ∧ c0 ≠ ':' := by
        cases hpc : p.chars with
        | nil => exact False.elim (hp_ne hpc)
        | cons c0 cs0 => exact ⟨c0, cs0, rfl, (hp_chars c0 (by rw [hpc]; simp)).1⟩
      rcases hpc_head with ⟨c0, cs0, hpc, hc0_nc⟩
      have hc0_b : (c0 == ':') = false := beq_false_of_ne hc0_nc
      have hptr : pre.length < cs.length := by rw [hcs, hpc]; simp
      have hch0 : cs[pre.length] = c0 := by
        apply list_getElem_of_append (pre := pre) (post := cs0 ++ post)
        rw [hcs, hpc]; simp [List.append_assoc]
      have hnot8 : ∀ (hle : pIdx + 1 ≤ 8), (pIdx == 8) = false := fun h => beq_false_of_ne (by omega)
      have hfold : p.chars.foldl (fun a c => a * 16 + hexDigitVal c) 0 = parseHexNatList p.chars := rfl
      have hlead_f : (decide (p.chars.length > 1) && decide (parseHexNatList p.chars < pow16 (p.chars.length - 1))) = false := by
        by_cases hb : (decide (p.chars.length > 1) && decide (parseHexNatList p.chars < pow16 (p.chars.length - 1))) = true
        · simp [hb] at hp_lead
        · exact Bool.eq_false_iff.mpr hb
      constructor
      · intro hemp hle8
        subst hemp
        simp only [List.append_nil] at hcs
        have hscan := scanHex4Aux_of_digits (cs := cs) (pre := pre) (ds := p.chars) (post := [])
          (val := 0) (len := 0) (by simpa using hcs) (by simpa using hp_len) hp_hex (Or.inr (Or.inl rfl))
        have hnp_eof : ¬ (pre.length + p.chars.length < cs.length) := by
          rw [hcs]; simp
        have hp_len_pos : 0 < p.chars.length := by
          cases hc : p.chars with
          | nil => exact False.elim (hp_ne hc)
          | cons _ _ => simp
        have hstep_eof : pre.length < pre.length + p.chars.length ∧ pre.length + p.chars.length ≤ cs.length :=
          ⟨by omega, by rw [hcs]; simp⟩
        rw [ipv6Loop.eq_def]
        simp only [hptr, ↓reduceDIte, hnot8 hle8, Bool.false_eq_true, ↓reduceIte, hch0, hc0_b]
        rw [hscan]
        simp only [Nat.zero_add, hnp_eof, ↓reduceDIte, hstep_eof, hfold, hlead_f, Bool.false_eq_true, ↓reduceIte]
        rw [ipv6Loop.eq_def]
        simp [hnp_eof, ValidIPv6Piece.val]
      · intro tail rfl htail_ne hle7
        have hscan := scanHex4Aux_of_digits (cs := cs) (pre := pre) (ds := p.chars) (post := ':' :: tail)
          (val := 0) (len := 0) hcs (by simpa using hp_len) hp_hex
          (Or.inr (Or.inr ⟨':', tail, rfl, by decide⟩))
        have hnp_lt : pre.length + p.chars.length < cs.length := by
          rw [hcs]; simp
        have hch_np : cs[pre.length + p.chars.length] = ':' := by
          apply list_getElem_of_append_at (pre := pre ++ p.chars) (post := tail)
          · simp only [hcs, List.append_assoc]
          · simp
        have hnext_lt : ¬ (pre.length + (p.chars.length + 1) ≥ cs.length) := by
          cases htl : tail with
          | nil => exact False.elim (htail_ne htl)
          | cons tc tr => rw [hcs, htl]; simp
        have hstep_colon : pre.length < pre.length + (p.chars.length + 1) := by omega
        rw [ipv6Loop.eq_def]
        simp only [hptr, ↓reduceDIte, hnot8 (by omega), Bool.false_eq_true, ↓reduceIte, hch0, hc0_b]
        rw [hscan]
        simp only [Nat.zero_add, hnp_lt, ↓reduceDIte, hch_np, hfold, hlead_f, Bool.false_eq_true, ↓reduceIte,
          hnext_lt, hstep_colon, ValidIPv6Piece.val, Nat.add_assoc, show (':' == '.') = false from rfl,
          show (':' == ':') = true from rfl]
  | p1 :: p2 :: rest, _, cs, pre, post, addr, pIdx, compress, hcs => by
      have hp1_chars := isValidIPv6PieceList_chars p1.valid
      rcases isValidIPv6PieceList_props p1.valid with ⟨hp1_ne, hp1_len, hp1_hex, _, _, hp1_lead⟩
      rcases isValidIPv6PieceList_props p2.valid with ⟨hp2_ne, _, _, _, _, _⟩
      let tailInter := List.intercalate [':'] ((p2 :: rest).map (·.chars)) ++ post
      have htail_ne : tailInter ≠ [] := by
        simp only [tailInter, List.map_cons]
        cases rest with
        | nil =>
            simp only [List.map_nil, List.intercalate_singleton]
            intro hEq
            exact hp2_ne (List.append_eq_nil_iff.mp hEq).1
        | cons p3 r3 =>
            rw [List.intercalate_cons_of_ne_nil (by simp)]
            intro hEq
            simp [hp2_ne] at hEq
      have hinter_eq : List.intercalate [':'] ((p1 :: p2 :: rest).map (·.chars)) =
          p1.chars ++ ':' :: List.intercalate [':'] ((p2 :: rest).map (·.chars)) := by
        simp only [List.map_cons]
        rw [List.intercalate_cons_of_ne_nil (by simp)]
        simp [List.append_assoc]
      have hcs1 : cs = pre ++ p1.chars ++ ':' :: tailInter := by
        rw [hcs, hinter_eq]; simp [tailInter, List.append_assoc]
      have hscan1 := scanHex4Aux_of_digits (cs := cs) (pre := pre) (ds := p1.chars) (post := ':' :: tailInter)
        (val := 0) (len := 0) hcs1 (by simpa using hp1_len) hp1_hex
        (Or.inr (Or.inr ⟨':', tailInter, rfl, by decide⟩))
      have hfold1 : p1.chars.foldl (fun a c => a * 16 + hexDigitVal c) 0 = parseHexNatList p1.chars := rfl
      have hlead1_f : (decide (p1.chars.length > 1) && decide (parseHexNatList p1.chars < pow16 (p1.chars.length - 1))) = false := by
        by_cases hb : (decide (p1.chars.length > 1) && decide (parseHexNatList p1.chars < pow16 (p1.chars.length - 1))) = true
        · simp [hb] at hp1_lead
        · exact Bool.eq_false_iff.mpr hb
      have hstep : ∀ (hle : pIdx + 1 ≤ 8),
          ipv6Loop cs pre.length addr pIdx compress [] =
            ipv6Loop cs (pre.length + p1.chars.length + 1) (addr.set pIdx p1.val) (pIdx + 1) compress [] := by
        intro hle
        have hpc_head : ∃ c0 cs0, p1.chars = c0 :: cs0 ∧ c0 ≠ ':' := by
          cases hpc : p1.chars with
          | nil => exact False.elim (hp1_ne hpc)
          | cons c0 cs0 => exact ⟨c0, cs0, rfl, (hp1_chars c0 (by rw [hpc]; simp)).1⟩
        rcases hpc_head with ⟨c0, cs0, hpc, hc0_nc⟩
        have hc0_b : (c0 == ':') = false := beq_false_of_ne hc0_nc
        have hptr : pre.length < cs.length := by rw [hcs1, hpc]; simp
        have hch0 : cs[pre.length] = c0 := by
          apply list_getElem_of_append (pre := pre) (post := cs0 ++ ':' :: tailInter)
          rw [hcs1, hpc]; simp [List.append_assoc]
        have hnot8 : (pIdx == 8) = false := beq_false_of_ne (by omega)
        have hnp_lt : pre.length + p1.chars.length < cs.length := by
          rw [hcs1]; simp
        have hch_np : cs[pre.length + p1.chars.length] = ':' := by
          apply list_getElem_of_append_at (pre := pre ++ p1.chars) (post := tailInter)
          · simp only [hcs1, List.append_assoc]
          · simp
        have hnext_lt : ¬ (pre.length + (p1.chars.length + 1) ≥ cs.length) := by
          cases htl : tailInter with
          | nil => exact False.elim (htail_ne htl)
          | cons tc tr => rw [hcs1, htl]; simp
        have hstep_colon : pre.length < pre.length + (p1.chars.length + 1) := by omega
        rw [ipv6Loop.eq_def]
        simp only [hptr, ↓reduceDIte, hnot8, Bool.false_eq_true, ↓reduceIte, hch0, hc0_b]
        rw [hscan1]
        simp only [Nat.zero_add, hnp_lt, ↓reduceDIte, hch_np, hfold1, hlead1_f, Bool.false_eq_true, ↓reduceIte,
          hnext_lt, hstep_colon, ValidIPv6Piece.val, Nat.add_assoc, show (':' == '.') = false from rfl,
          show (':' == ':') = true from rfl]
      have hcs_rec : cs = (pre ++ p1.chars ++ [':']) ++
          List.intercalate [':'] ((p2 :: rest).map (·.chars)) ++ post := by
        rw [hcs1]; simp [tailInter, List.append_assoc]
      have ih := ipv6Loop_of_pieces_prefix (p2 :: rest) (by simp) cs (pre ++ p1.chars ++ [':']) post
        (addr.set pIdx p1.val) (pIdx + 1) compress hcs_rec
      have hlen_pre : (pre ++ p1.chars ++ [':']).length = pre.length + p1.chars.length + 1 := by
        simp; omega
      constructor
      · intro hemp hle8
        rw [hstep (by simp at hle8; omega)]
        rw [← hlen_pre]
        have hres := ih.1 hemp (by simp only [List.length_cons] at hle8 ⊢; omega)
        rw [show pIdx + 1 + (p2 :: rest).length = pIdx + (p1 :: p2 :: rest).length by simp; omega] at hres
        simpa [writePieces] using hres
      · intro tail hpost htail_ne2 hle7
        rw [hstep (by simp at hle7; omega)]
        rw [← hlen_pre]
        have hres := ih.2 tail hpost htail_ne2 (by simp only [List.length_cons] at hle7 ⊢; omega)
        rw [show pIdx + 1 + (p2 :: rest).length = pIdx + (p1 :: p2 :: rest).length by simp; omega] at hres
        have hlen_inter : (pre ++ p1.chars ++ [':']).length +
            (List.intercalate [':'] ((p2 :: rest).map (·.chars))).length + 1 =
            pre.length + (List.intercalate [':'] ((p1 :: p2 :: rest).map (·.chars))).length + 1 := by
          rw [hinter_eq, hlen_pre]; simp; omega
        rw [hlen_inter] at hres
        simpa [writePieces] using hres

private theorem ipv6Loop_of_piecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4ParseTree)
    (cs pre : List Char) (addr : List UInt16) (pIdx : Nat) (compress : Option Nat)
    (hcs : cs = pre ++ pv4.renderList)
    (hlen : pIdx + pv4.effectivePieceLength ≤ 8)
    (haddr : pIdx + pv4.effectivePieceLength ≤ addr.length)
    (hz1 : ∀ k, pIdx ≤ k → k < pIdx + pv4.effectivePieceLength → addr[k]? = some 0) :
    ipv6Loop cs pre.length addr pIdx compress [] =
      (some (writePieces addr pIdx (match pv4 with | .piecesFollowedByIPv4 prePs _ => prePs.pieces | .ipv4Only _ => [])
              |>.set (pIdx + pv4.effectivePieceLength - 2) (match pv4 with | .piecesFollowedByIPv4 _ v4 => v4.highPiece | .ipv4Only v4 => v4.highPiece)
              |>.set (pIdx + pv4.effectivePieceLength - 1) (match pv4 with | .piecesFollowedByIPv4 _ v4 => v4.lowPiece | .ipv4Only v4 => v4.lowPiece),
            pIdx + pv4.effectivePieceLength, compress), []) := by
  have ipv4Only_step : ∀ (v4 : ValidIPv4AddressParseTree) (cs' pre' : List Char) (addr' : List UInt16) (pIdx' : Nat) (comp' : Option Nat),
      cs' = pre' ++ v4.renderList →
      pIdx' + 2 ≤ 8 →
      pIdx' + 1 < addr'.length →
      addr'[pIdx']? = some 0 →
      addr'[pIdx' + 1]? = some 0 →
      ipv6Loop cs' pre'.length addr' pIdx' comp' [] =
        (some ((addr'.set pIdx' v4.highPiece).set (pIdx' + 1) v4.lowPiece, pIdx' + 2, comp'), []) := by
    intro v4 cs' pre' addr' pIdx' comp' hcs' hp8 hlen' ha0 ha1
    have hr : v4.renderList = v4.firstPart.chars ++ '.' :: (v4.secondPart.chars ++ '.' :: (v4.thirdPart.chars ++ '.' :: v4.fourthPart.chars)) := by
      simp [ValidIPv4AddressParseTree.renderList, List.append_assoc]
    rcases isValidIPv4PartList_all_digits v4.firstPart.valid with ⟨hp1_ne, hp1_dig, _, _⟩
    have hp1_hex : v4.firstPart.chars.all isASCIIHexDigit = true := by
      simp only [List.all_eq_true] at hp1_dig ⊢
      intro c hc; have hd := hp1_dig c hc
      simp [isASCIIHexDigit, Infra.isASCIIHexDigit, Infra.isASCIIUpperHexDigit,
        Infra.isASCIILowerHexDigit, hd]
    have hp1_len : 0 + v4.firstPart.chars.length ≤ 4 := by
      cases hc : v4.firstPart.chars with
      | nil => exact False.elim (hp1_ne hc)
      | cons c0 cs0 =>
          have := (isValidIPv4PartList_all_digits v4.firstPart.valid).2.2.2
          have hdig_c0 : (c0 :: cs0).all isASCIIDigit = true := by rw [← hc]; exact hp1_dig
          rw [hc, parseDecNatList_eq_foldl_dec hdig_c0] at this
          have hlen_le3 : (c0 :: cs0).length ≤ 3 := by
            by_cases hgt : (c0 :: cs0).length ≥ 4
            · have hc0_ne : c0 ≠ '0' := by
                have hl := (isValidIPv4PartList_all_digits v4.firstPart.valid).2.2.1
                rw [hc] at hl
                have hlen_ne1 : ((c0 :: cs0).length == 1) = false := beq_false_of_ne (by omega)
                simp only [hlen_ne1, Bool.false_or, List.head?_cons, bne_iff_ne, ne_eq, Option.some.injEq] at hl
                exact hl
              have hd := decDigitVal_ge_1 (List.all_eq_true.mp hp1_dig c0 (by rw [hc]; simp)) hc0_ne
              have hge := parseDecNatList_foldl_ge cs0 (decDigitVal c0)
              have hpow := pow10_ge_1000 cs0.length (by simp at hgt; omega)
              have hmul : 1000 ≤ decDigitVal c0 * 10 ^ cs0.length :=
                Nat.le_trans hpow (by simpa using Nat.mul_le_mul_right (10 ^ cs0.length) hd)
              simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add] at this
              omega
            · omega
          omega
    have hcs_scan : cs' = pre' ++ v4.firstPart.chars ++ '.' :: (v4.secondPart.chars ++ '.' :: (v4.thirdPart.chars ++ '.' :: v4.fourthPart.chars)) := by
      rw [hcs', hr]; simp [List.append_assoc]
    have hscan := scanHex4Aux_of_digits (cs := cs') (pre := pre') (ds := v4.firstPart.chars)
      (post := '.' :: (v4.secondPart.chars ++ '.' :: (v4.thirdPart.chars ++ '.' :: v4.fourthPart.chars))) (val := 0) (len := 0)
      hcs_scan hp1_len hp1_hex (Or.inr (Or.inr ⟨'.', _, rfl, by decide⟩))
    have hp1_head : ∃ c0 cs0, v4.firstPart.chars = c0 :: cs0 ∧ isASCIIDigit c0 = true := by
      cases hp1c : v4.firstPart.chars with
      | nil => exact False.elim (hp1_ne hp1c)
      | cons c0 cs0 => exact ⟨c0, cs0, rfl, List.all_eq_true.mp hp1_dig c0 (by rw [hp1c]; simp)⟩
    rcases hp1_head with ⟨c0, cs0, hp1c, hc0_dig⟩
    have hc0_nc : c0 ≠ ':' := by intro h; subst h; cases hc0_dig
    have hc0_b : (c0 == ':') = false := beq_false_of_ne hc0_nc
    have hptr : pre'.length < cs'.length := by rw [hcs_scan, hp1c]; simp
    have hch0 : cs'[pre'.length] = c0 := by
      apply list_getElem_of_append (pre := pre') (post := cs0 ++ '.' :: (v4.secondPart.chars ++ '.' :: (v4.thirdPart.chars ++ '.' :: v4.fourthPart.chars)))
      rw [hcs_scan, hp1c]; simp [List.append_assoc]
    have hnot8 : (pIdx' == 8) = false := beq_false_of_ne (by omega)
    have hnp_lt : pre'.length + v4.firstPart.chars.length < cs'.length := by
      rw [hcs_scan]; simp
    have hch_np : cs'[pre'.length + v4.firstPart.chars.length] = '.' := by
      apply list_getElem_of_append_at (pre := pre' ++ v4.firstPart.chars) (post := v4.secondPart.chars ++ '.' :: (v4.thirdPart.chars ++ '.' :: v4.fourthPart.chars))
      · simp only [hcs_scan, List.append_assoc]
      · simp
    have hlen_nz : (v4.firstPart.chars.length == 0) = false := by
      rw [hp1c]; rfl
    have hnot_gt6 : ¬ (pIdx' > 6) := by omega
    have hv4_res := ipv4InIPv6Loop_of_valid v4 hcs' hlen' ha0 ha1
    rw [ipv6Loop.eq_def]
    simp only [hptr, ↓reduceDIte, hnot8, Bool.false_eq_true, ↓reduceIte, hch0, hc0_b]
    rw [hscan]
    simp only [Nat.zero_add, hnp_lt, ↓reduceDIte, hch_np, beq_self_eq_true, ↓reduceIte,
      hlen_nz, Bool.false_eq_true, hnot_gt6, hv4_res]
  cases pv4 with
  | ipv4Only v4 =>
      simp only [ValidIPv6PiecesAndIPv4ParseTree.renderList, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength] at hcs hlen haddr hz1 ⊢
      simpa [writePieces] using ipv4Only_step v4 cs pre addr pIdx compress hcs hlen (by omega)
        (hz1 pIdx (by omega) (by omega)) (hz1 (pIdx + 1) (by omega) (by omega))
  | piecesFollowedByIPv4 prePs v4 =>
      simp only [ValidIPv6PiecesAndIPv4ParseTree.renderList, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength,
        ValidIPv6PiecesParseTree.renderList, ValidIPv6PiecesParseTree.effectivePieceLength] at hcs hlen haddr hz1 ⊢
      have hv4_ne : v4.renderList ≠ [] := by
        intro hEq
        have hsp := congrArg (splitOnChar '.') hEq
        rw [v4.split_render] at hsp
        simp [splitOnChar] at hsp
      have hcs1 : cs = pre ++ List.intercalate [':'] (prePs.pieces.map (·.chars)) ++ (':' :: v4.renderList) := by
        rw [hcs]; simp [List.append_assoc]
      have hprefix := (ipv6Loop_of_pieces_prefix prePs.pieces prePs.nonEmpty cs pre (':' :: v4.renderList)
        addr pIdx compress hcs1).2 v4.renderList rfl hv4_ne (by omega)
      rw [hprefix]
      let addr' := writePieces addr pIdx prePs.pieces
      have hwp := writePieces_props addr pIdx prePs.pieces (by omega)
      have hcs_v4 : cs = (pre ++ List.intercalate [':'] (prePs.pieces.map (·.chars)) ++ [':']) ++ v4.renderList := by
        rw [hcs]; simp [List.append_assoc]
      have hpre_len : (pre ++ List.intercalate [':'] (prePs.pieces.map (·.chars)) ++ [':']).length =
          pre.length + (List.intercalate [':'] (prePs.pieces.map (·.chars))).length + 1 := by
        simp; omega
      have hz_a : addr'[pIdx + prePs.pieces.length]? = some 0 := by
        rw [hwp.2.2.2 (pIdx + prePs.pieces.length) (by omega)]
        exact hz1 _ (by omega) (by omega)
      have hz_b : addr'[pIdx + prePs.pieces.length + 1]? = some 0 := by
        rw [hwp.2.2.2 (pIdx + prePs.pieces.length + 1) (by omega)]
        exact hz1 _ (by omega) (by omega)
      have hstep := ipv4Only_step v4 cs (pre ++ List.intercalate [':'] (prePs.pieces.map (·.chars)) ++ [':'])
        addr' (pIdx + prePs.pieces.length) compress hcs_v4 (by omega) (by rw [hwp.1]; omega) hz_a hz_b
      rw [hpre_len] at hstep
      have he1 : pIdx + (prePs.pieces.length + 2) - 2 = pIdx + prePs.pieces.length := by omega
      have he2 : pIdx + (prePs.pieces.length + 2) - 1 = pIdx + prePs.pieces.length + 1 := by omega
      rw [he1, he2]
      simpa [Nat.add_assoc] using hstep

private theorem ipv6Parser_of_two_colons {s : String} {rest : List Char}
    (hs : s.toList = ':' :: ':' :: rest) :
    ipv6Parser s =
      match (ipv6Loop (':' :: ':' :: rest) 2 (List.replicate 8 0) 1 (some 1) []).1 with
      | none => ⟨none, (ipv6Loop (':' :: ':' :: rest) 2 (List.replicate 8 0) 1 (some 1) []).2⟩
      | some (addr1, pieceIndex1, compress1) =>
          match compress1 with
          | some cIdx =>
              ⟨some (ipv6CompressSwapLoop addr1 cIdx 7 (pieceIndex1 - cIdx)),
               (ipv6Loop (':' :: ':' :: rest) 2 (List.replicate 8 0) 1 (some 1) []).2⟩
          | none =>
              if pieceIndex1 != 8 then
                ⟨none, (ipv6Loop (':' :: ':' :: rest) 2 (List.replicate 8 0) 1 (some 1) []).2 ++ [.ipv6TooFewPieces]⟩
              else
                ⟨some addr1, (ipv6Loop (':' :: ':' :: rest) 2 (List.replicate 8 0) 1 (some 1) []).2⟩ := by
  rw [ipv6Parser_eq_clean]
  unfold ipv6ParserClean
  dsimp only
  rw [hs]
  rfl

private theorem ipv6Parser_of_head_ne {s : String} (h : s.toList.head? ≠ some ':') :
    ipv6Parser s =
      match (ipv6Loop s.toList 0 (List.replicate 8 0) 0 none []).1 with
      | none => ⟨none, (ipv6Loop s.toList 0 (List.replicate 8 0) 0 none []).2⟩
      | some (addr1, pieceIndex1, compress1) =>
          match compress1 with
          | some cIdx =>
              ⟨some (ipv6CompressSwapLoop addr1 cIdx 7 (pieceIndex1 - cIdx)),
               (ipv6Loop s.toList 0 (List.replicate 8 0) 0 none []).2⟩
          | none =>
              if pieceIndex1 != 8 then
                ⟨none, (ipv6Loop s.toList 0 (List.replicate 8 0) 0 none []).2 ++ [.ipv6TooFewPieces]⟩
              else
                ⟨some addr1, (ipv6Loop s.toList 0 (List.replicate 8 0) 0 none []).2⟩ := by
  rw [ipv6Parser_eq_clean]
  unfold ipv6ParserClean
  dsimp only
  cases hcs : s.toList with
  | nil => rfl
  | cons c0 tl =>
      have hnc : c0 ≠ ':' := fun he => h (by simp [hcs, he])
      split
      · next hEq =>
          exfalso
          split at hEq <;> simp_all
      · next _ _ _ hEq =>
          split at hEq
          · simp_all
          · simp_all
          · cases hEq; rfl

private theorem zeros8_getElem? {k : Nat} (hk : k < 8) :
    ([0, 0, 0, 0, 0, 0, 0, 0] : List UInt16)[k]? = some 0 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ipv6Grammar_sound (d : ValidIPv6AddressParseTree) :
    ipv6Parser d.render = ⟨some d.eval, []⟩ := by
  have writePieces_eval : ∀ (addr : List UInt16) (pIdx : Nat) (ps : List ValidIPv6Piece),
      pIdx + ps.length ≤ addr.length →
      ∀ k, k < addr.length →
        (writePieces addr pIdx ps)[k]? =
          if k < pIdx then addr[k]?
          else if k < pIdx + ps.length then (ps.map (·.val))[k - pIdx]?
          else addr[k]? := by
    intro addr pIdx ps hlen k hk
    have hwp := writePieces_props addr pIdx ps hlen
    by_cases h1 : k < pIdx
    · simp only [h1, ↓reduceIte]; exact hwp.2.1 k h1
    · by_cases h2 : k < pIdx + ps.length
      · simp only [h1, ↓reduceIte, h2, List.getElem?_eq_getElem (by simp; omega : k - pIdx < (ps.map (·.val)).length),
          List.getElem_map]
        have hadd : pIdx + (k - pIdx) = k := by omega
        have hk_ps : k - pIdx < ps.length := by omega
        have hmid := hwp.2.2.1 (k - pIdx) hk_ps
        rw [hadd] at hmid
        exact hmid
      · simp only [h1, ↓reduceIte, h2]; exact hwp.2.2.2 k (by omega)
  cases d with
  | fullPieces ps h8 =>
      simp only [ValidIPv6AddressParseTree.render, ValidIPv6AddressParseTree.renderList, ValidIPv6AddressParseTree.eval,
        ValidIPv6PiecesParseTree.renderList, ValidIPv6PiecesParseTree.vals,
        ValidIPv6PiecesParseTree.effectivePieceLength] at h8 ⊢
      have hhead_ne : (List.intercalate [':'] (ps.pieces.map (·.chars))).head? ≠ some ':' := by
        rcases hps : ps.pieces with _ | ⟨p0, rest⟩
        · exact False.elim (ps.nonEmpty hps)
        · have hp0_ne := (isValidIPv6PieceList_props p0.valid).1
          have hp0_c := isValidIPv6PieceList_chars p0.valid
          cases hc0 : p0.chars with
          | nil => exact False.elim (hp0_ne hc0)
          | cons c0 cs0 =>
              have hc0_nc : c0 ≠ ':' := (hp0_c c0 (by rw [hc0]; simp)).1
              cases rest with
              | nil => simp [hc0, hc0_nc]
              | cons p1 r1 =>
                  simp only [List.map_cons, hc0]
                  rw [List.intercalate_cons_of_ne_nil (by simp)]
                  simp [hc0_nc]
      rw [ipv6Parser_of_head_ne (by simpa using hhead_ne)]
      simp only [String.toList_ofList]
      have hloop := (ipv6Loop_of_pieces_prefix ps.pieces ps.nonEmpty
          (List.intercalate [':'] (ps.pieces.map (·.chars))) [] []
          (List.replicate 8 0) 0 none (by simp)).1 rfl (by simp [h8])
      simp only [List.length_nil] at hloop
      rw [hloop]
      simp only [h8, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq, and_true]
      apply List.ext_getElem
      · have := (writePieces_props (List.replicate 8 0) 0 ps.pieces (by simp [h8])).1
        rw [this]; simp [h8]
      · intro k hk1 hk2
        have hk_ps : k < ps.pieces.length := by simp at hk2; exact hk2
        have hwe := writePieces_eval (List.replicate 8 0) 0 ps.pieces (by simp [h8]) k (by simpa [h8] using hk_ps)
        simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, hk_ps, Nat.sub_zero] at hwe
        rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2, Option.some.injEq] at hwe
        exact hwe
  | fullPiecesAndIPv4 pv4 h8 =>
      simp only [ValidIPv6AddressParseTree.render, ValidIPv6AddressParseTree.renderList, ValidIPv6AddressParseTree.eval] at h8 ⊢
      have hhead_ne : pv4.renderList.head? ≠ some ':' := by
        cases pv4 with
        | ipv4Only v4 =>
            simp only [ValidIPv6PiecesAndIPv4ParseTree.renderList]
            intro hEq
            have hne := (isValidIPv4PartList_all_digits v4.firstPart.valid).1
            have hdig := (isValidIPv4PartList_all_digits v4.firstPart.valid).2.1
            have hrl : v4.renderList = v4.firstPart.chars ++ '.' :: v4.secondPart.chars ++ '.' :: v4.thirdPart.chars ++ '.' :: v4.fourthPart.chars := by
              simp [ValidIPv4AddressParseTree.renderList, List.append_assoc]
            cases hp : v4.firstPart.chars with
            | nil => exact hne hp
            | cons c0 cs0 =>
                rw [hrl, hp] at hEq
                simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hEq
                subst hEq
                have hd := List.all_eq_true.mp hdig ':' (by rw [hp]; simp)
                cases hd
        | piecesFollowedByIPv4 ps v4 =>
            simp only [ValidIPv6PiecesAndIPv4ParseTree.renderList, ValidIPv6PiecesParseTree.renderList]
            rcases hps : ps.pieces with _ | ⟨p0, rest⟩
            · exact False.elim (ps.nonEmpty hps)
            · have hp0_ne := (isValidIPv6PieceList_props p0.valid).1
              have hp0_c := isValidIPv6PieceList_chars p0.valid
              cases hc0 : p0.chars with
              | nil => exact False.elim (hp0_ne hc0)
              | cons c0 cs0 =>
                  have hc0_nc : c0 ≠ ':' := (hp0_c c0 (by rw [hc0]; simp)).1
                  cases rest with
                  | nil => simp [hc0, hc0_nc]
                  | cons p1 r1 =>
                      simp only [List.map_cons, hc0]
                      rw [List.intercalate_cons_of_ne_nil (by simp)]
                      simp [hc0_nc]
      rw [ipv6Parser_of_head_ne (by simpa using hhead_ne)]
      simp only [String.toList_ofList]
      have hloop := ipv6Loop_of_piecesAndIPv4 pv4 pv4.renderList [] (List.replicate 8 0) 0 none
          (by simp) (by omega) (by simp; omega) (fun k _ hk => zeros8_getElem? (by omega))
      simp only [List.length_nil] at hloop
      rw [hloop]
      simp only [h8, Nat.zero_add, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq, and_true]
      cases pv4 with
      | ipv4Only v4 =>
          simp only [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength] at h8
          cases h8
      | piecesFollowedByIPv4 ps v4 =>
          simp only [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength,
            ValidIPv6PiecesAndIPv4ParseTree.vals, ValidIPv6PiecesParseTree.vals] at h8 ⊢
          have hlen_ps : ps.pieces.length = 6 := by omega
          have hwp := writePieces_props (List.replicate 8 0) 0 ps.pieces (by simp [hlen_ps])
          apply List.ext_getElem
          · rw [List.length_set, List.length_set, hwp.1]; simp [hlen_ps]
          · intro k hk1 hk2
            have hk8 : k < 8 := by simp [hlen_ps] at hk2; exact hk2
            have hwe := writePieces_eval (List.replicate 8 0) 0 ps.pieces (by simp [hlen_ps]) k (by simp [hk8])
            simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, hlen_ps] at hwe
            have hleft : (((writePieces (List.replicate 8 0) 0 ps.pieces).set 6 v4.highPiece).set 7 v4.lowPiece)[k]? =
                some ((((writePieces (List.replicate 8 0) 0 ps.pieces).set 6 v4.highPiece).set 7 v4.lowPiece)[k]) :=
              List.getElem?_eq_getElem hk1
            have hright : (List.map ValidIPv6Piece.val ps.pieces ++ [v4.highPiece, v4.lowPiece])[k]? =
                some ((List.map ValidIPv6Piece.val ps.pieces ++ [v4.highPiece, v4.lowPiece])[k]) :=
              List.getElem?_eq_getElem hk2
            rw [← Option.some.injEq, ← hleft, ← hright]
            by_cases hk6 : k < 6
            · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hwe]
              simp only [hk6, ↓reduceIte, Nat.sub_zero]
              rw [List.getElem?_append_left (by simp [hlen_ps]; omega)]
            · by_cases hke6 : k = 6
              · subst hke6
                rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [hwp.1]; simp)]
                rw [List.getElem?_append_right (by simp [hlen_ps])]
                simp [hlen_ps]
              · have hke7 : k = 7 := by omega
                subst hke7
                rw [List.getElem?_set_self (by rw [List.length_set, hwp.1]; simp)]
                rw [List.getElem?_append_right (by simp [hlen_ps])]
                simp [hlen_ps]
  | compressed pre post hle7 =>
      simp only [ValidIPv6AddressParseTree.render, ValidIPv6AddressParseTree.renderList, ValidIPv6AddressParseTree.eval] at hle7 ⊢
      have handle_tail : ∀ (tail : IPv6CompressedSuffix) (cs' preStr : List Char) (addr' : List UInt16) (cIdx : Nat),
          cs' = preStr ++ tail.renderList →
          1 ≤ cIdx →
          cIdx + tail.effectivePieceLength ≤ 8 →
          addr'.length = 8 →
          (∀ k, cIdx ≤ k → k < 8 → addr'[k]? = some 0) →
          ipv6Loop cs' preStr.length addr' cIdx (some cIdx) [] =
            (some (match tail with
              | .empty => addr'
              | .pieces ps => writePieces addr' cIdx ps.pieces
              | .piecesAndIPv4 pv4 =>
                  writePieces addr' cIdx (match pv4 with | .piecesFollowedByIPv4 pps _ => pps.pieces | .ipv4Only _ => [])
                    |>.set (cIdx + pv4.effectivePieceLength - 2) (match pv4 with | .piecesFollowedByIPv4 _ v4 => v4.highPiece | .ipv4Only v4 => v4.highPiece)
                    |>.set (cIdx + pv4.effectivePieceLength - 1) (match pv4 with | .piecesFollowedByIPv4 _ v4 => v4.lowPiece | .ipv4Only v4 => v4.lowPiece),
              cIdx + tail.effectivePieceLength, some cIdx), []) := by
        intro tail cs' preStr addr' cIdx hcs' hc1 hc8 had8 hz_tail
        cases tail with
        | empty =>
            simp only [IPv6CompressedSuffix.renderList, List.append_nil] at hcs'
            simp only [IPv6CompressedSuffix.effectivePieceLength, Nat.add_zero]
            rw [ipv6Loop.eq_def]
            have hnot : ¬ (preStr.length < cs'.length) := by rw [hcs']; omega
            simp [hnot]
        | pieces ps =>
            simp only [IPv6CompressedSuffix.renderList, ValidIPv6PiecesParseTree.renderList] at hcs'
            simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength]
            have hcs_p : cs' = preStr ++ List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [] := by
              rw [hcs']; simp
            exact (ipv6Loop_of_pieces_prefix ps.pieces ps.nonEmpty cs' preStr [] addr' cIdx (some cIdx) hcs_p).1 rfl hc8
        | piecesAndIPv4 pv4 =>
            simp only [IPv6CompressedSuffix.renderList] at hcs'
            simp only [IPv6CompressedSuffix.effectivePieceLength] at hc8 hz_tail ⊢
            cases pv4 with
            | ipv4Only v4 =>
                exact ipv6Loop_of_piecesAndIPv4 (.ipv4Only v4) cs' preStr addr' cIdx (some cIdx) hcs' hc8 (by omega)
                  (fun k hk1 hk2 => hz_tail k hk1 (by omega))
            | piecesFollowedByIPv4 pps v4 =>
                exact ipv6Loop_of_piecesAndIPv4 (.piecesFollowedByIPv4 pps v4) cs' preStr addr' cIdx (some cIdx) hcs' hc8 (by omega)
                  (fun k hk1 hk2 => hz_tail k hk1 (by omega))
      have swap_check : ∀ (addr' : List UInt16) (cIdx : Nat) (preVals : List UInt16),
          addr'.length = 8 →
          1 ≤ cIdx →
          (pre.map (·.effectivePieceLength) |>.getD 0) ≤ cIdx →
          cIdx + post.effectivePieceLength ≤ 8 →
          preVals.length = (pre.map (·.effectivePieceLength) |>.getD 0) →
          (∀ k, k < (pre.map (·.effectivePieceLength) |>.getD 0) → addr'[k]? = preVals[k]?) →
          (∀ k, (pre.map (·.effectivePieceLength) |>.getD 0) ≤ k → k < cIdx → addr'[k]? = some 0) →
          (∀ k, k < post.effectivePieceLength → addr'[cIdx + k]? = post.vals[k]?) →
          (∀ k, cIdx + post.effectivePieceLength ≤ k → k < 8 → addr'[k]? = some 0) →
          ipv6CompressSwapLoop addr' cIdx 7 ((cIdx + post.effectivePieceLength) - cIdx) =
            preVals ++ List.replicate (8 - (pre.map (·.effectivePieceLength) |>.getD 0) - post.effectivePieceLength) 0 ++ post.vals := by
        intro addr' cIdx preVals had8 hc1 hpreLen_le hc8 hpreL hpreV hmidZ hpostV htailZ
        have hsw_eq : (cIdx + post.effectivePieceLength) - cIdx = post.effectivePieceLength := by omega
        rw [hsw_eq]
        have hspec := ipv6CompressSwapLoop_spec post.effectivePieceLength addr' cIdx 7 had8 hc1 (by omega)
          (by omega) (fun k hk1 hk2 => htailZ k hk1 (by omega))
        have hrhsL : (preVals ++ List.replicate (8 - (pre.map (fun x : ValidIPv6PiecesParseTree => x.effectivePieceLength) |>.getD 0) - post.effectivePieceLength) 0 ++ post.vals).length = 8 := by
          have hpostL : post.vals.length = post.effectivePieceLength := by
            cases post with
            | empty => rfl
            | pieces ps => simp [IPv6CompressedSuffix.vals, ValidIPv6PiecesParseTree.vals, IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength]
            | piecesAndIPv4 pv4 =>
                cases pv4 <;> simp [IPv6CompressedSuffix.vals, ValidIPv6PiecesAndIPv4ParseTree.vals,
                  ValidIPv6PiecesParseTree.vals, IPv6CompressedSuffix.effectivePieceLength,
                  ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength]
          simp [hpreL, hpostL]
          omega
        apply List.ext_getElem (by omega)
        intro k hk1 hk2
        have hleft := List.getElem?_eq_getElem hk1
        have hright := List.getElem?_eq_getElem hk2
        rw [← Option.some.injEq, ← hleft, ← hright, hspec.2 k (by omega)]
        have hk8 : k < 8 := by omega
        have hpostL : post.vals.length = post.effectivePieceLength := by
          cases post with
          | empty => rfl
          | pieces ps => simp [IPv6CompressedSuffix.vals, ValidIPv6PiecesParseTree.vals, IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength]
          | piecesAndIPv4 pv4 =>
              cases pv4 <;> simp [IPv6CompressedSuffix.vals, ValidIPv6PiecesAndIPv4ParseTree.vals,
                ValidIPv6PiecesParseTree.vals, IPv6CompressedSuffix.effectivePieceLength,
                ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength]
        by_cases h1 : k < cIdx
        · simp only [h1, ↓reduceIte]
          by_cases hp : k < (pre.map (·.effectivePieceLength) |>.getD 0)
          · rw [hpreV k hp]
            simp only [List.append_assoc]
            rw [List.getElem?_append_left (by rw [hpreL]; omega)]
          · rw [hmidZ k (by omega) h1]
            simp only [List.append_assoc]
            rw [List.getElem?_append_right (by rw [hpreL]; omega), List.getElem?_append_left (by simp [hpreL]; omega)]
            simp only [hpreL, List.getElem?_replicate, show k - (pre.map (·.effectivePieceLength) |>.getD 0) < 8 - (pre.map (·.effectivePieceLength) |>.getD 0) - post.effectivePieceLength by omega, ↓reduceIte]
        · by_cases h2 : k < 7 + 1 - post.effectivePieceLength
          · simp only [h1, ↓reduceIte, h2]
            simp only [List.append_assoc]
            rw [List.getElem?_append_right (by rw [hpreL]; omega), List.getElem?_append_left (by simp [hpreL]; omega)]
            simp only [hpreL, List.getElem?_replicate, show k - (pre.map (·.effectivePieceLength) |>.getD 0) < 8 - (pre.map (·.effectivePieceLength) |>.getD 0) - post.effectivePieceLength by omega, ↓reduceIte]
          · have hle7k : k ≤ 7 := by omega
            simp only [h1, ↓reduceIte, h2, hle7k]
            rw [hpostV (k - (7 + 1 - post.effectivePieceLength)) (by omega)]
            simp only [List.append_assoc]
            rw [List.getElem?_append_right (by rw [hpreL]; omega), List.getElem?_append_right (by simp [hpreL]; omega)]
            simp [hpreL, show k - (pre.map (·.effectivePieceLength) |>.getD 0) - (8 - (pre.map (·.effectivePieceLength) |>.getD 0) - post.effectivePieceLength) = k - (7 + 1 - post.effectivePieceLength) by omega]
      cases pre with
      | none =>
          simp only [Option.map_none, Option.getD_none, List.nil_append, Nat.zero_add] at hle7 ⊢
          rw [ipv6Parser_of_two_colons (rest := post.renderList) (by simp)]
          have htail := handle_tail post (':' :: ':' :: post.renderList) [':', ':'] (List.replicate 8 0) 1
            rfl (by omega) (by omega) (by simp) (fun k _ hk => zeros8_getElem? (by omega))
          simp only [List.length_cons, List.length_nil] at htail
          rw [htail]
          dsimp only
          congr 1; congr 1
          apply swap_check _ 1 []
          · cases post with
            | empty => simp
            | pieces ps => exact (writePieces_props (List.replicate 8 0) 1 ps.pieces (by simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hle7 ⊢; omega)).1
            | piecesAndIPv4 pv4 =>
                cases pv4 with
                | ipv4Only v4 => rfl
                | piecesFollowedByIPv4 pps v4 =>
                    simp only [List.length_set]
                    exact (writePieces_props (List.replicate 8 0) 1 pps.pieces (by simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hle7 ⊢; omega)).1
          · omega
          · simp
          · omega
          · rfl
          · intro k hk; simp at hk
          · intro k _ hk1
            have hk0 : k = 0 := by omega
            subst hk0
            cases post with
            | empty => simp
            | pieces ps =>
                have hwp := writePieces_props (List.replicate 8 0) 1 ps.pieces (by simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hle7 ⊢; omega)
                rw [hwp.2.1 0 (by omega)]; simp
            | piecesAndIPv4 pv4 =>
                cases pv4 with
                | ipv4Only v4 =>
                    rw [List.getElem?_set_ne (by simp [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength]),
                      List.getElem?_set_ne (by simp [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength])]; rfl
                | piecesFollowedByIPv4 pps v4 =>
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hle7 ⊢
                    have hwp := writePieces_props (List.replicate 8 0) 1 pps.pieces (by simp; omega)
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hwp.2.1 0 (by omega)]
                    simp
          · intro k hk
            cases post with
            | empty => simp [IPv6CompressedSuffix.effectivePieceLength] at hk
            | pieces ps =>
                simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength, IPv6CompressedSuffix.vals, ValidIPv6PiecesParseTree.vals] at hk hle7 ⊢
                have hwp := writePieces_props (List.replicate 8 0) 1 ps.pieces (by simp; omega)
                rw [hwp.2.2.1 k hk, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
            | piecesAndIPv4 pv4 =>
                cases pv4 with
                | ipv4Only v4 =>
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, IPv6CompressedSuffix.vals, ValidIPv6PiecesAndIPv4ParseTree.vals] at hk hle7 ⊢
                    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
                    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [writePieces])]; rfl
                    · rw [List.getElem?_set_self (by simp [writePieces])]; rfl
                | piecesFollowedByIPv4 pps v4 =>
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength,
                      IPv6CompressedSuffix.vals, ValidIPv6PiecesAndIPv4ParseTree.vals, ValidIPv6PiecesParseTree.vals] at hk hle7 ⊢
                    have hwp := writePieces_props (List.replicate 8 0) 1 pps.pieces (by simp; omega)
                    by_cases hkp : k < pps.pieces.length
                    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hwp.2.2.1 k hkp]
                      rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_eq_getElem hkp]; rfl
                    · rcases (by omega : k = pps.pieces.length ∨ k = pps.pieces.length + 1) with rfl | rfl
                      · rw [List.getElem?_set_ne (by omega),
                          show 1 + (pps.pieces.length + 2) - 2 = 1 + pps.pieces.length by omega,
                          List.getElem?_set_self (by rw [hwp.1]; simp; omega)]
                        rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
                      · rw [show 1 + (pps.pieces.length + 2) - 1 = 1 + (pps.pieces.length + 1) by omega,
                          List.getElem?_set_self (by rw [List.length_set, hwp.1]; simp; omega)]
                        rw [List.getElem?_append_right (by simp), List.length_map, show pps.pieces.length + 1 - pps.pieces.length = 1 by omega]; rfl
          · intro k hk1 hk2
            cases post with
            | empty => exact zeros8_getElem? hk2
            | pieces ps =>
                simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hk1 hle7 ⊢
                have hwp := writePieces_props (List.replicate 8 0) 1 ps.pieces (by simp; omega)
                rw [hwp.2.2.2 k hk1]
                exact zeros8_getElem? hk2
            | piecesAndIPv4 pv4 =>
                cases pv4 with
                | ipv4Only v4 =>
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, writePieces] at hk1 hle7 ⊢
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    exact zeros8_getElem? hk2
                | piecesFollowedByIPv4 pps v4 =>
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hk1 hle7 ⊢
                    have hwp := writePieces_props (List.replicate 8 0) 1 pps.pieces (by simp; omega)
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hwp.2.2.2 k (by omega)]
                    exact zeros8_getElem? hk2
      | some ps =>
          simp only [Option.map_some, Option.getD_some, ValidIPv6PiecesParseTree.renderList,
            ValidIPv6PiecesParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.vals] at hle7 ⊢
          have hhead_ne : (List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [':', ':'] ++ post.renderList).head? ≠ some ':' := by
            rcases hps : ps.pieces with _ | ⟨p0, rest⟩
            · exact False.elim (ps.nonEmpty hps)
            · have hp0_ne := (isValidIPv6PieceList_props p0.valid).1
              have hp0_c := isValidIPv6PieceList_chars p0.valid
              cases hc0 : p0.chars with
              | nil => exact False.elim (hp0_ne hc0)
              | cons c0 cs0 =>
                  have hc0_nc : c0 ≠ ':' := (hp0_c c0 (by rw [hc0]; simp)).1
                  cases rest with
                  | nil => simp [hc0, hc0_nc]
                  | cons p1 r1 =>
                      simp only [List.map_cons, hc0]
                      rw [List.intercalate_cons_of_ne_nil (by simp)]
                      simp [hc0_nc]
          rw [ipv6Parser_of_head_ne (by simpa using hhead_ne)]
          simp only [String.toList_ofList]
          have hcs_pre : List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [':', ':'] ++ post.renderList =
              [] ++ List.intercalate [':'] (ps.pieces.map (·.chars)) ++ (':' :: (':' :: post.renderList)) := by
            simp [List.append_assoc]
          have hpref := (ipv6Loop_of_pieces_prefix ps.pieces ps.nonEmpty
            (List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [':', ':'] ++ post.renderList)
            [] (':' :: (':' :: post.renderList)) (List.replicate 8 0) 0 none hcs_pre).2
            (':' :: post.renderList) rfl (by simp) (by omega)
          simp only [List.length_nil, Nat.zero_add] at hpref
          rw [hpref]
          let addr_mid := writePieces (List.replicate 8 0) 0 ps.pieces
          let preLen := ps.pieces.length
          have hwp_pre := writePieces_props (List.replicate 8 0) 0 ps.pieces (by simp; omega)
          have hptr_colon : (List.intercalate [':'] (ps.pieces.map (·.chars))).length + 1 <
              (List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [':', ':'] ++ post.renderList).length := by
            simp
          have hch_colon : (List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [':', ':'] ++ post.renderList)[(List.intercalate [':'] (ps.pieces.map (·.chars))).length + 1] = ':' := by
            apply list_getElem_of_append_at (pre := List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [':']) (post := post.renderList)
            · simp [List.append_assoc]
            · simp
          have hnot8_mid : (ps.pieces.length == 8) = false := beq_false_of_ne (by omega)
          have hnone_some : (none : Option Nat).isSome = false := rfl
          conv => lhs; rw [ipv6Loop.eq_def]
          simp only [hptr_colon, ↓reduceDIte, hnot8_mid, Bool.false_eq_true, ↓reduceIte, hch_colon,
            beq_self_eq_true, hnone_some]
          have hcs_post : List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [':', ':'] ++ post.renderList =
              (List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [':', ':']) ++ post.renderList := by
            simp [List.append_assoc]
          have hlen_post : (List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [':', ':']).length =
              (List.intercalate [':'] (ps.pieces.map (·.chars))).length + 1 + 1 := by
            simp
          have hmid_val : ∀ (k : Nat) (hk : k < ps.pieces.length), addr_mid[k]? = some ps.pieces[k].val :=
            fun k hk => by have h := hwp_pre.2.2.1 k hk; simp only [Nat.zero_add] at h; exact h
          have hmid_zero : ∀ k, ps.pieces.length ≤ k → addr_mid[k]? = (List.replicate 8 0)[k]? :=
            fun k hk => hwp_pre.2.2.2 k (by omega)
          have htail := handle_tail post
            (List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [':', ':'] ++ post.renderList)
            (List.intercalate [':'] (ps.pieces.map (·.chars)) ++ [':', ':'])
            addr_mid (ps.pieces.length + 1) hcs_post (by omega)
            (by omega) hwp_pre.1
            (fun k hk1 hk2 => by rw [hmid_zero k (by omega)]; exact zeros8_getElem? hk2)
          rw [hlen_post] at htail
          rw [htail]
          change Bikeshed2Lean.ParseOutcome.mk (some (ipv6CompressSwapLoop _ (ps.pieces.length + 1) 7
            (ps.pieces.length + 1 + post.effectivePieceLength - (ps.pieces.length + 1)))) [] = _
          congr 1; congr 1
          apply swap_check _ (ps.pieces.length + 1) (ps.pieces.map (·.val))
          · cases post with
            | empty => dsimp only; rw [hwp_pre.1]; simp
            | pieces qs =>
                dsimp only
                rw [(writePieces_props addr_mid (ps.pieces.length + 1) qs.pieces
                  (by rw [hwp_pre.1]; simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hle7 ⊢; omega)).1, hwp_pre.1]
                simp
            | piecesAndIPv4 pv4 =>
                dsimp only
                cases pv4 with
                | ipv4Only v4 =>
                    dsimp only
                    rw [List.length_set, List.length_set,
                      show writePieces addr_mid (ps.pieces.length + 1) [] = addr_mid from rfl, hwp_pre.1]
                    simp
                | piecesFollowedByIPv4 pps v4 =>
                    dsimp only
                    simp only [List.length_set]
                    rw [(writePieces_props addr_mid (ps.pieces.length + 1) pps.pieces
                      (by rw [hwp_pre.1]; simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hle7 ⊢; omega)).1, hwp_pre.1]
                    simp
          · omega
          · simp [ValidIPv6PiecesParseTree.effectivePieceLength]
          · omega
          · simp [ValidIPv6PiecesParseTree.effectivePieceLength]
          · intro k hk
            simp only [Option.map_some, Option.getD_some, ValidIPv6PiecesParseTree.effectivePieceLength] at hk
            cases post with
            | empty =>
                dsimp only
                rw [hmid_val k hk, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
            | pieces qs =>
                dsimp only
                have hwp_q := writePieces_props addr_mid (ps.pieces.length + 1) qs.pieces
                  (by rw [hwp_pre.1]; simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hle7 ⊢; omega)
                rw [hwp_q.2.1 k (by omega), hmid_val k hk, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
            | piecesAndIPv4 pv4 =>
                dsimp only
                cases pv4 with
                | ipv4Only v4 =>
                    dsimp only
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, writePieces] at hle7 ⊢
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                      hmid_val k hk, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
                | piecesFollowedByIPv4 pps v4 =>
                    dsimp only
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hle7 ⊢
                    have hwp_q := writePieces_props addr_mid (ps.pieces.length + 1) pps.pieces (by rw [hwp_pre.1]; simp; omega)
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                      hwp_q.2.1 k (by omega), hmid_val k hk, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
          · intro k hk1 hk2
            simp only [Option.map_some, Option.getD_some, ValidIPv6PiecesParseTree.effectivePieceLength] at hk1
            have hke : k = ps.pieces.length := by omega
            subst hke
            cases post with
            | empty =>
                dsimp only
                rw [hmid_zero ps.pieces.length (by omega)]; exact zeros8_getElem? (by omega)
            | pieces qs =>
                dsimp only
                have hwp_q := writePieces_props addr_mid (ps.pieces.length + 1) qs.pieces
                  (by rw [hwp_pre.1]; simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hle7 ⊢; omega)
                rw [hwp_q.2.1 ps.pieces.length (by omega), hmid_zero ps.pieces.length (by omega)]
                exact zeros8_getElem? (by omega)
            | piecesAndIPv4 pv4 =>
                dsimp only
                cases pv4 with
                | ipv4Only v4 =>
                    dsimp only
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, writePieces] at hle7 ⊢
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                      hmid_zero ps.pieces.length (by omega)]
                    exact zeros8_getElem? (by omega)
                | piecesFollowedByIPv4 pps v4 =>
                    dsimp only
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hle7 ⊢
                    have hwp_q := writePieces_props addr_mid (ps.pieces.length + 1) pps.pieces (by rw [hwp_pre.1]; simp; omega)
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                      hwp_q.2.1 ps.pieces.length (by omega), hmid_zero ps.pieces.length (by omega)]
                    exact zeros8_getElem? (by omega)
          · intro k hk
            cases post with
            | empty => simp [IPv6CompressedSuffix.effectivePieceLength] at hk
            | pieces qs =>
                dsimp only
                simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength, IPv6CompressedSuffix.vals, ValidIPv6PiecesParseTree.vals] at hk hle7 ⊢
                have hwp_q := writePieces_props addr_mid (ps.pieces.length + 1) qs.pieces (by rw [hwp_pre.1]; simp; omega)
                rw [hwp_q.2.2.1 k hk, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
            | piecesAndIPv4 pv4 =>
                dsimp only
                cases pv4 with
                | ipv4Only v4 =>
                    dsimp only
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, IPv6CompressedSuffix.vals, ValidIPv6PiecesAndIPv4ParseTree.vals, writePieces] at hk hle7 ⊢
                    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
                    · rw [List.getElem?_set_ne (by omega),
                        show ps.pieces.length + 1 + 2 - 2 = ps.pieces.length + 1 by omega,
                        List.getElem?_set_self (by rw [hwp_pre.1]; simp; omega)]; rfl
                    · rw [show ps.pieces.length + 1 + 2 - 1 = ps.pieces.length + 2 by omega,
                        List.getElem?_set_self (by rw [List.length_set, hwp_pre.1]; simp; omega)]; rfl
                | piecesFollowedByIPv4 pps v4 =>
                    dsimp only
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength,
                      IPv6CompressedSuffix.vals, ValidIPv6PiecesAndIPv4ParseTree.vals, ValidIPv6PiecesParseTree.vals] at hk hle7 ⊢
                    have hwp_q := writePieces_props addr_mid (ps.pieces.length + 1) pps.pieces (by rw [hwp_pre.1]; simp; omega)
                    by_cases hkp : k < pps.pieces.length
                    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hwp_q.2.2.1 k hkp]
                      rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_eq_getElem hkp]; rfl
                    · rcases (by omega : k = pps.pieces.length ∨ k = pps.pieces.length + 1) with rfl | rfl
                      · rw [List.getElem?_set_ne (by omega),
                          show ps.pieces.length + 1 + (pps.pieces.length + 2) - 2 = ps.pieces.length + 1 + pps.pieces.length by omega,
                          List.getElem?_set_self (by rw [hwp_q.1, hwp_pre.1]; simp; omega)]
                        rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
                      · rw [show ps.pieces.length + 1 + (pps.pieces.length + 2) - 1 = ps.pieces.length + 1 + (pps.pieces.length + 1) by omega,
                          List.getElem?_set_self (by rw [List.length_set, hwp_q.1, hwp_pre.1]; simp; omega)]
                        rw [List.getElem?_append_right (by simp), List.length_map, show pps.pieces.length + 1 - pps.pieces.length = 1 by omega]; rfl
          · intro k hk1 hk2
            cases post with
            | empty =>
                dsimp only
                rw [hmid_zero k (by omega)]
                exact zeros8_getElem? hk2
            | pieces qs =>
                dsimp only
                simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hk1 hle7 ⊢
                have hwp_q := writePieces_props addr_mid (ps.pieces.length + 1) qs.pieces (by rw [hwp_pre.1]; simp; omega)
                rw [hwp_q.2.2.2 k hk1, hmid_zero k (by omega)]
                exact zeros8_getElem? hk2
            | piecesAndIPv4 pv4 =>
                dsimp only
                cases pv4 with
                | ipv4Only v4 =>
                    dsimp only
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, writePieces] at hk1 hle7 ⊢
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hmid_zero k (by omega)]
                    exact zeros8_getElem? hk2
                | piecesFollowedByIPv4 pps v4 =>
                    dsimp only
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength] at hk1 hle7 ⊢
                    have hwp_q := writePieces_props addr_mid (ps.pieces.length + 1) pps.pieces (by rw [hwp_pre.1]; simp; omega)
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                      hwp_q.2.2.2 k (by omega), hmid_zero k (by omega)]
                    exact zeros8_getElem? hk2

private theorem ipv6Loop_err_monotone (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex : Nat) (compress : Option Nat) (errs : List ValidationError) :
    ∃ extra, (ipv6Loop cs ptr address pieceIndex compress errs).2 = errs ++ extra := by
  rw [ipv6Loop.eq_def]
  split
  · next hptr =>
    split
    · exact ⟨_, rfl⟩
    · split
      · split
        · exact ⟨_, rfl⟩
        · exact ipv6Loop_err_monotone cs (ptr + 1) address (pieceIndex + 1) (some (pieceIndex + 1)) errs
      · dsimp only
        have hb := scanHex4Aux_bounds cs ptr 0 0 (Nat.le_of_lt hptr)
        generalize hscan : scanHex4Aux cs ptr 0 0 = sc at hb ⊢
        rcases sc with ⟨val, length, nextPtr⟩
        dsimp only at hb ⊢
        split
        · next hnp =>
          split
          · split
            · exact ⟨_, rfl⟩
            · split
              · exact ⟨_, rfl⟩
              · rcases ipv4InIPv6Loop_err_monotone cs ptr address pieceIndex 0 errs with ⟨ex, hex⟩
                split
                · exact ⟨ex, by simpa using hex⟩
                · exact ⟨ex, by simpa using hex⟩
          · split
            · split
              · exact ⟨_, rfl⟩
              · next hnge =>
                split
                · next hstep =>
                  have _hterm : cs.length - (nextPtr + 1) < cs.length - ptr := by omega
                  let errs' := if length > 1 && val < pow16 (length - 1) then errs ++ [.ipv6PieceLeadingZero] else errs
                  rcases ipv6Loop_err_monotone cs (nextPtr + 1) (address.set pieceIndex (UInt16.ofNat val))
                    (pieceIndex + 1) compress errs' with ⟨ex, hex⟩
                  by_cases hlead : (length > 1 && val < pow16 (length - 1)) = true
                  · dsimp only [errs'] at hex
                    have h1 : (if (length > 1 && val < pow16 (length - 1)) = true
                        then errs ++ [.ipv6PieceLeadingZero] else errs) = errs ++ [.ipv6PieceLeadingZero] := by simp [hlead]
                    rw [h1] at hex ⊢
                    rw [hex]; exact ⟨.ipv6PieceLeadingZero :: ex, by simp [List.append_assoc]⟩
                  · dsimp only [errs'] at hex
                    have h0 : (if (length > 1 && val < pow16 (length - 1)) = true
                        then errs ++ [.ipv6PieceLeadingZero] else errs) = errs := by simp [hlead]
                    rw [h0] at hex ⊢
                    exact ⟨ex, hex⟩
                · exact ⟨[.ipv6InvalidCodePoint], rfl⟩
            · exact ⟨_, rfl⟩
        · next hnp_eof =>
          have hnp_eq : nextPtr = cs.length := by omega
          split
          · next hstep =>
            have _hterm : cs.length - nextPtr < cs.length - ptr := by omega
            let errs' := if length > 1 && val < pow16 (length - 1) then errs ++ [.ipv6PieceLeadingZero] else errs
            rcases ipv6Loop_err_monotone cs nextPtr (address.set pieceIndex (UInt16.ofNat val))
              (pieceIndex + 1) compress errs' with ⟨ex, hex⟩
            by_cases hlead : (length > 1 && val < pow16 (length - 1)) = true
            · dsimp only [errs'] at hex
              have h1 : (if (length > 1 && val < pow16 (length - 1)) = true
                  then errs ++ [.ipv6PieceLeadingZero] else errs) = errs ++ [.ipv6PieceLeadingZero] := by simp [hlead]
              rw [h1] at hex ⊢
              rw [hex]; exact ⟨.ipv6PieceLeadingZero :: ex, by simp [List.append_assoc]⟩
            · dsimp only [errs'] at hex
              have h0 : (if (length > 1 && val < pow16 (length - 1)) = true
                  then errs ++ [.ipv6PieceLeadingZero] else errs) = errs := by simp [hlead]
              rw [h0] at hex ⊢
              exact ⟨ex, hex⟩
          · exact ⟨[], by simp⟩
  · exact ⟨[], by simp⟩
termination_by cs.length - ptr

private theorem ipv6Loop_compress_preserves (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex cIdx : Nat) (errs : List ValidationError)
    {addr' : List UInt16} {pIdx' : Nat} {comp' : Option Nat} {errs' : List ValidationError}
    (_hptr : ptr ≤ cs.length)
    (h : ipv6Loop cs ptr address pieceIndex (some cIdx) errs = (some (addr', pIdx', comp'), errs')) :
    comp' = some cIdx := by
  rw [ipv6Loop.eq_def] at h
  split at h
  · next hptrl =>
    split at h
    · cases h
    · split at h
      · simp at h
      · dsimp only at h
        have hb := scanHex4Aux_bounds cs ptr 0 0 (Nat.le_of_lt hptrl)
        generalize hscan : scanHex4Aux cs ptr 0 0 = sc at hb h
        rcases sc with ⟨val, length, nextPtr⟩
        dsimp only at hb h
        split at h
        · next hnp =>
          split at h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · simp only [Prod.mk.injEq, Option.some.injEq] at h
                  rcases h with ⟨⟨rfl, rfl, hcomp⟩, _⟩
                  exact hcomp.symm
          · split at h
            · split at h
              · cases h
              · next hnge =>
                split at h
                · next hstep =>
                  have _hterm : cs.length - (nextPtr + 1) < cs.length - ptr := by omega
                  exact ipv6Loop_compress_preserves cs (nextPtr + 1) _ (pieceIndex + 1) cIdx _ (by omega) h
                · cases h
            · cases h
        · next hnp_eof =>
          have hnp_eq : nextPtr = cs.length := by omega
          split at h
          · next hstep =>
            have _hterm : cs.length - nextPtr < cs.length - ptr := by omega
            exact ipv6Loop_compress_preserves cs nextPtr _ (pieceIndex + 1) cIdx _ (by omega) h
          · cases h
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨⟨rfl, rfl, hcomp⟩, _⟩
    exact hcomp.symm
termination_by cs.length - ptr

private theorem ipv6Loop_afterCompress_complete (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex cIdx : Nat) :
    ptr ≤ cs.length →
    pieceIndex ≤ 8 →
    address.length = 8 →
    (∀ k, pieceIndex ≤ k → k < 8 → address[k]? = some 0) →
    ∀ addr' pIdx',
      ipv6Loop cs ptr address pieceIndex (some cIdx) [] = (some (addr', pIdx', some cIdx), []) →
      ∃ tail : IPv6CompressedSuffix,
        cs.drop ptr = tail.renderList ∧
        pIdx' = pieceIndex + tail.effectivePieceLength ∧
        pIdx' ≤ 8 ∧
        addr'.length = 8 ∧
        (∀ k, k < pieceIndex → addr'[k]? = address[k]?) ∧
        (∀ k, k < tail.effectivePieceLength → addr'[pieceIndex + k]? = tail.vals[k]?) ∧
        (∀ k, pIdx' ≤ k → k < 8 → addr'[k]? = some 0) := by
  intro hptr hpi h8 hz addr' pIdx' h
  have h_orig := h
  rw [ipv6Loop.eq_def] at h
  split at h
  · next hptrl =>
    split at h
    · cases h
    · split at h
      · simp at h
      · next hc_nc =>
        dsimp only at h
        have hsc := scanHex4Aux_complete cs ptr 0 0 hptr (by omega)
        generalize hscan : scanHex4Aux cs ptr 0 0 = sc at hsc h
        rcases sc with ⟨val, len, nextPtr⟩
        dsimp only at hsc h
        rcases hsc with ⟨hnp_eq, _, hlen_le4, hnp_le, hseglen, hseghex, hval_eq, hstop⟩
        simp only [Nat.sub_zero] at hnp_eq hseglen hseghex hval_eq
        split at h
        · next hnp_lt =>
          split at h
          · split at h
            · cases h
            · split at h
              · cases h
              · next hle6 =>
                rcases herr : (ipv4InIPv6Loop cs ptr address pieceIndex 0 []).1 with _ | ⟨addr2, pIdx2⟩
                · simp [herr] at h
                · have hpi6 : pieceIndex ≤ 6 := by omega
                  have herr_nil : (ipv4InIPv6Loop cs ptr address pieceIndex 0 []).2 = [] := by
                    simp only [herr] at h
                    exact (Prod.mk.inj h).2
                  have hp_eq : ipv4InIPv6Loop cs ptr address pieceIndex 0 [] = (some (addr2, pIdx2), []) :=
                    Prod.ext herr herr_nil
                  rw [herr] at h
                  simp only [Prod.mk.injEq, Option.some.injEq] at h
                  rcases h with ⟨⟨rfl, rfl, _⟩, _⟩
                  rcases ipv4InIPv6Loop_complete hptr (by omega) (hz pieceIndex (by omega) (by omega))
                    (hz (pieceIndex + 1) (by omega) (by omega)) hp_eq with ⟨v4, hv4_drop, rfl, rfl⟩
                  refine ⟨.piecesAndIPv4 (.ipv4Only v4), hv4_drop,
                    (by simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength]),
                    by omega, by simp [h8], ?_, ?_, ?_⟩
                  · intro k hk; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  · intro k hk
                    simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength,
                      IPv6CompressedSuffix.vals, ValidIPv6PiecesAndIPv4ParseTree.vals] at hk ⊢
                    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
                    · rw [List.getElem?_set_ne (by omega)]
                      simp only [Nat.add_zero]
                      rw [List.getElem?_set_self (by rw [h8]; omega)]; rfl
                    · rw [List.getElem?_set_self (by rw [List.length_set, h8]; omega)]; rfl
                  · intro k hk1 hk2
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    exact hz k (by omega) hk2
          · split at h
            · split at h
              · cases h
              · next hnext_lt =>
                let seg := (cs.drop ptr).take len
                have hlen_nz : len ≠ 0 := by
                  intro hl0
                  rw [hl0] at hnp_eq
                  have heq : nextPtr = ptr := by omega
                  subst heq
                  exact hc_nc (by assumption)
                have hstep_c : ptr < nextPtr + 1 := by omega
                simp only [hstep_c, ↓reduceDIte] at h
                have herr_nil : ¬ (len > 1 && val < pow16 (len - 1)) := by
                  intro hbad
                  have hm := ipv6Loop_err_monotone cs (nextPtr + 1) (address.set pieceIndex (UInt16.ofNat val))
                    (pieceIndex + 1) (some cIdx) [.ipv6PieceLeadingZero]
                  simp only [hbad, ↓reduceIte] at h
                  rcases hm with ⟨ex, hex⟩
                  have hnil := (Prod.mk.inj h).2
                  simp only [List.nil_append] at hnil
                  rw [hex] at hnil
                  cases hnil
                have hlen_seg : seg.length = len := hseglen
                have hval_fold : List.foldl (fun a c => a * 16 + hexDigitVal c) 0 seg = val := hval_eq.symm
                have hseg_valid : isValidIPv6PieceList seg = true := by
                  apply validIPv6Piece_of_hexScan
                  · intro hemp; rw [hemp] at hlen_seg; exact hlen_nz hlen_seg.symm
                  · rw [hlen_seg]; exact hlen_le4
                  · exact hseghex
                  · intro ⟨_, hlt⟩
                    apply herr_nil
                    simp only [Bool.and_eq_true, decide_eq_true_eq]
                    refine ⟨by rw [← hlen_seg]; omega, ?_⟩
                    simpa [parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat, hval_fold, hlen_seg] using hlt
                let p : ValidIPv6Piece := ⟨seg, hseg_valid⟩
                have hlead_f : (len > 1 && val < pow16 (len - 1)) = false := by
                  cases hb : (len > 1 && val < pow16 (len - 1))
                  · rfl
                  · exact False.elim (herr_nil (by simpa using hb))
                simp only [hlead_f, Bool.false_eq_true, ↓reduceIte] at h
                have hz' : ∀ k, pieceIndex + 1 ≤ k → k < 8 → (address.set pieceIndex (UInt16.ofNat val))[k]? = some 0 := by
                  intro k hk1 hk2
                  rw [List.getElem?_set_ne (by omega)]
                  exact hz k (by omega) hk2
                have hpi_lt8 : pieceIndex < 8 := by
                  have hne8 : pieceIndex ≠ 8 := fun h8' => by
                    subst h8'; rw [ipv6Loop.eq_def] at h_orig; simp [hptrl] at h_orig
                  omega
                have _hterm : cs.length - (nextPtr + 1) < cs.length - ptr := by omega
                rcases ipv6Loop_afterCompress_complete cs (nextPtr + 1) (address.set pieceIndex (UInt16.ofNat val))
                    (pieceIndex + 1) cIdx (by omega) (by omega) (by simp [h8]) hz' addr' pIdx' h with
                  ⟨tail, hdrop_tail, rfl, hp_le8, had8', hpre, hpost_vals, hzeros'⟩
                have hch_colon : cs[nextPtr] = ':' := eq_of_beq (by assumption)
                have hdrop_split : cs.drop ptr = seg ++ ':' :: cs.drop (nextPtr + 1) := by
                  have h1 : cs.drop ptr = seg ++ (cs.drop ptr).drop len := (List.take_append_drop len (cs.drop ptr)).symm
                  have h2 : (cs.drop ptr).drop len = cs.drop nextPtr := by
                    rw [List.drop_drop, hnp_eq]
                  have h3 : cs.drop nextPtr = cs[nextPtr] :: cs.drop (nextPtr + 1) := List.drop_eq_getElem_cons hnp_lt
                  rw [h1, h2, h3, hch_colon]
                have hv : List.foldl (fun a c => a * 16 + hexDigitVal c) 0 seg = val := hval_eq.symm
                have hp_val_eq : p.val = UInt16.ofNat val := by
                  simp [p, ValidIPv6Piece.val, parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat, hv]
                cases tail with
                | empty =>
                    exfalso
                    simp only [IPv6CompressedSuffix.renderList] at hdrop_tail
                    have hl0 : (cs.drop (nextPtr + 1)).length = 0 := by rw [hdrop_tail]; rfl
                    simp only [List.length_drop] at hl0
                    omega
                | pieces qs =>
                    refine ⟨.pieces ⟨p :: qs.pieces, by simp⟩, ?_, ?_, hp_le8, had8', ?_, ?_, hzeros'⟩
                    · rw [hdrop_split, hdrop_tail]
                      simp only [IPv6CompressedSuffix.renderList, ValidIPv6PiecesParseTree.renderList, List.map_cons]
                      rw [List.intercalate_cons_of_ne_nil (by simp [qs.nonEmpty])]
                      simp [p, List.append_assoc]
                    · simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength]; omega
                    · intro k hk
                      rw [hpre k (by omega), List.getElem?_set_ne (by omega)]
                    · intro k hk
                      simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength,
                        IPv6CompressedSuffix.vals, ValidIPv6PiecesParseTree.vals, List.length_cons] at hk ⊢
                      cases k with
                      | zero =>
                          rw [Nat.add_zero, hpre pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val_eq]; rfl
                      | succ m =>
                          rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                            hpost_vals m (by simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength]; omega)]
                          simp [IPv6CompressedSuffix.vals, ValidIPv6PiecesParseTree.vals]
                | piecesAndIPv4 pv4 =>
                    cases pv4 with
                    | ipv4Only v4 =>
                        refine ⟨.piecesAndIPv4 (.piecesFollowedByIPv4 ⟨[p], by simp⟩ v4), ?_, ?_, hp_le8, had8', ?_, ?_, hzeros'⟩
                        · rw [hdrop_split, hdrop_tail]
                          simp [p, IPv6CompressedSuffix.renderList, ValidIPv6PiecesAndIPv4ParseTree.renderList,
                            ValidIPv6PiecesParseTree.renderList]
                        · simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength,
                            ValidIPv6PiecesParseTree.effectivePieceLength]
                        · intro k hk
                          rw [hpre k (by omega), List.getElem?_set_ne (by omega)]
                        · intro k hk
                          simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength,
                            ValidIPv6PiecesParseTree.effectivePieceLength, IPv6CompressedSuffix.vals,
                            ValidIPv6PiecesAndIPv4ParseTree.vals, ValidIPv6PiecesParseTree.vals, List.length_singleton] at hk ⊢
                          cases k with
                          | zero =>
                              rw [Nat.add_zero, hpre pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val_eq]; rfl
                          | succ m =>
                              rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                                hpost_vals m (by simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength]; omega)]
                              simp [IPv6CompressedSuffix.vals, ValidIPv6PiecesAndIPv4ParseTree.vals]
                    | piecesFollowedByIPv4 pps v4 =>
                        refine ⟨.piecesAndIPv4 (.piecesFollowedByIPv4 ⟨p :: pps.pieces, by simp⟩ v4), ?_, ?_, hp_le8, had8', ?_, ?_, hzeros'⟩
                        · rw [hdrop_split, hdrop_tail]
                          simp only [IPv6CompressedSuffix.renderList, ValidIPv6PiecesAndIPv4ParseTree.renderList,
                            ValidIPv6PiecesParseTree.renderList, List.map_cons]
                          rw [List.intercalate_cons_of_ne_nil (by simp [pps.nonEmpty])]
                          simp [p, List.append_assoc]
                        · simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength,
                            ValidIPv6PiecesParseTree.effectivePieceLength]; omega
                        · intro k hk
                          rw [hpre k (by omega), List.getElem?_set_ne (by omega)]
                        · intro k hk
                          simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength,
                            ValidIPv6PiecesParseTree.effectivePieceLength, IPv6CompressedSuffix.vals,
                            ValidIPv6PiecesAndIPv4ParseTree.vals, ValidIPv6PiecesParseTree.vals, List.length_cons] at hk ⊢
                          cases k with
                          | zero =>
                              rw [Nat.add_zero, hpre pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val_eq]; rfl
                          | succ m =>
                              rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                                hpost_vals m (by simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength,
                                  ValidIPv6PiecesParseTree.effectivePieceLength]; omega)]
                              simp [IPv6CompressedSuffix.vals, ValidIPv6PiecesAndIPv4ParseTree.vals, ValidIPv6PiecesParseTree.vals]
            · cases h
        · next hnp_eof =>
          have hnp_cs : nextPtr = cs.length := by omega
          have hlen_nz : len ≠ 0 := by intro hl0; omega
          have hstep_eof : ptr < nextPtr ∧ nextPtr ≤ cs.length := by omega
          simp only [eq_true hstep_eof, ↓reduceDIte] at h
          have herr_nil : ¬ (len > 1 && val < pow16 (len - 1)) := by
            intro hbad
            have hm := ipv6Loop_err_monotone cs nextPtr (address.set pieceIndex (UInt16.ofNat val))
              (pieceIndex + 1) (some cIdx) [.ipv6PieceLeadingZero]
            simp only [hbad, ↓reduceIte] at h
            rcases hm with ⟨ex, hex⟩
            have hnil := (Prod.mk.inj h).2
            simp only [List.nil_append] at hnil
            rw [hex] at hnil
            cases hnil
          let seg := (cs.drop ptr).take len
          have hlen_seg : seg.length = len := hseglen
          have hval_fold : List.foldl (fun a c => a * 16 + hexDigitVal c) 0 seg = val := hval_eq.symm
          have hseg_valid : isValidIPv6PieceList seg = true := by
            apply validIPv6Piece_of_hexScan
            · intro hemp; rw [hemp] at hlen_seg; exact hlen_nz hlen_seg.symm
            · rw [hlen_seg]; exact hlen_le4
            · exact hseghex
            · intro ⟨_, hlt⟩
              apply herr_nil
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨by rw [← hlen_seg]; omega, ?_⟩
              simpa [parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat, hval_fold, hlen_seg] using hlt
          let p : ValidIPv6Piece := ⟨seg, hseg_valid⟩
          have hlead_f : (len > 1 && val < pow16 (len - 1)) = false := by
            cases hb : (len > 1 && val < pow16 (len - 1))
            · rfl
            · exact False.elim (herr_nil (by simpa using hb))
          simp only [hlead_f, Bool.false_eq_true, ↓reduceIte] at h
          rw [ipv6Loop.eq_def] at h
          have hnot_lt : ¬ (nextPtr < cs.length) := hnp_eof
          simp only [hnot_lt, ↓reduceDIte] at h
          simp only [Prod.mk.injEq, Option.some.injEq] at h
          rcases h with ⟨⟨rfl, rfl, _⟩, _⟩
          have hpi_lt8 : pieceIndex < 8 := by
            have hne8 : pieceIndex ≠ 8 := fun h8' => by
              subst h8'; rw [ipv6Loop.eq_def] at h_orig; simp [hptrl] at h_orig
            omega
          have hdrop_eq : cs.drop ptr = seg := by
            have hlen_drop : (cs.drop ptr).length ≤ len := by simp; omega
            exact (List.take_of_length_le hlen_drop).symm
          have hv : List.foldl (fun a c => a * 16 + hexDigitVal c) 0 seg = val := hval_eq.symm
          have hp_val_eq : p.val = UInt16.ofNat val := by
            simp [p, ValidIPv6Piece.val, parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat, hv]
          refine ⟨.pieces ⟨[p], by simp⟩, ?_, ?_, by omega, by simp [h8], ?_, ?_, ?_⟩
          · simpa [p, IPv6CompressedSuffix.renderList, ValidIPv6PiecesParseTree.renderList] using hdrop_eq
          · simp [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength]
          · intro k hk; rw [List.getElem?_set_ne (by omega)]
          · intro k hk
            simp only [IPv6CompressedSuffix.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength,
              IPv6CompressedSuffix.vals, ValidIPv6PiecesParseTree.vals, List.length_singleton] at hk ⊢
            have hk0 : k = 0 := by omega
            subst hk0
            rw [Nat.add_zero, List.getElem?_set_self (by omega), ← hp_val_eq]; rfl
          · intro k hk1 hk2
            rw [List.getElem?_set_ne (by omega)]
            exact hz k (by omega) hk2
  · next hptrl =>
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨⟨rfl, rfl, _⟩, _⟩
    refine ⟨.empty, ?_, by simp [IPv6CompressedSuffix.effectivePieceLength], hpi, h8, fun _ _ => rfl, ?_, hz⟩
    · have : ptr = cs.length := by omega
      subst this; simp [IPv6CompressedSuffix.renderList]
    · intro k hk; simp [IPv6CompressedSuffix.effectivePieceLength] at hk
termination_by cs.length - ptr

private inductive BeforeCompressRes where
  | pieces (ps : ValidIPv6PiecesParseTree)
  | piecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4ParseTree)
  | compressed (pre : ValidIPv6PiecesParseTree) (post : IPv6CompressedSuffix)

private def BeforeCompressRes.renderList : BeforeCompressRes → List Char
  | .pieces ps => ps.renderList
  | .piecesAndIPv4 pv4 => pv4.renderList
  | .compressed pre post => pre.renderList ++ [':', ':'] ++ post.renderList

private theorem ipv6Loop_beforeCompress_complete (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex : Nat) :
    (hptrl : ptr < cs.length) →
    cs[ptr] ≠ ':' →
    pieceIndex ≤ 8 →
    address.length = 8 →
    (∀ k, pieceIndex ≤ k → k < 8 → address[k]? = some 0) →
    ∀ addr' pIdx' comp',
      ipv6Loop cs ptr address pieceIndex none [] = (some (addr', pIdx', comp'), []) →
      ∃ res : BeforeCompressRes,
        cs.drop ptr = res.renderList ∧
        match res with
        | .pieces ps =>
            comp' = none ∧ pIdx' = pieceIndex + ps.effectivePieceLength ∧ pIdx' ≤ 8 ∧ addr'.length = 8 ∧
            (∀ k, k < pieceIndex → addr'[k]? = address[k]?) ∧
            (∀ k, k < ps.effectivePieceLength → addr'[pieceIndex + k]? = ps.vals[k]?) ∧
            (∀ k, pIdx' ≤ k → k < 8 → addr'[k]? = some 0)
        | .piecesAndIPv4 pv4 =>
            comp' = none ∧ pIdx' = pieceIndex + pv4.effectivePieceLength ∧ pIdx' ≤ 8 ∧ addr'.length = 8 ∧
            (∀ k, k < pieceIndex → addr'[k]? = address[k]?) ∧
            (∀ k, k < pv4.effectivePieceLength → addr'[pieceIndex + k]? = pv4.vals[k]?) ∧
            (∀ k, pIdx' ≤ k → k < 8 → addr'[k]? = some 0)
        | .compressed pre post =>
            comp' = some (pieceIndex + pre.effectivePieceLength + 1) ∧
            pIdx' = pieceIndex + pre.effectivePieceLength + 1 + post.effectivePieceLength ∧ pIdx' ≤ 8 ∧ addr'.length = 8 ∧
            (∀ k, k < pieceIndex → addr'[k]? = address[k]?) ∧
            (∀ k, k < pre.effectivePieceLength → addr'[pieceIndex + k]? = pre.vals[k]?) ∧
            addr'[pieceIndex + pre.effectivePieceLength]? = some 0 ∧
            (∀ k, k < post.effectivePieceLength → addr'[pieceIndex + pre.effectivePieceLength + 1 + k]? = post.vals[k]?) ∧
            (∀ k, pIdx' ≤ k → k < 8 → addr'[k]? = some 0) := by
  intro hptrl hc_nc hpi h8 hz addr' pIdx' comp' h
  have h_orig := h
  rw [ipv6Loop.eq_def] at h
  have hc_b : (cs[ptr] == ':') = false := beq_false_of_ne hc_nc
  simp only [hptrl, ↓reduceDIte] at h
  split at h
  · cases h
  · simp only [hc_b, Bool.false_eq_true, ↓reduceIte] at h
    have hsc := scanHex4Aux_complete cs ptr 0 0 (Nat.le_of_lt hptrl) (by omega)
    generalize hscan : scanHex4Aux cs ptr 0 0 = sc at hsc h
    rcases sc with ⟨val, len, nextPtr⟩
    dsimp only at hsc h
    rcases hsc with ⟨hnp_eq, _, hlen_le4, hnp_le, hseglen, hseghex, hval_eq, hstop⟩
    simp only [Nat.sub_zero] at hnp_eq hseglen hseghex hval_eq
    have hpi_lt8 : pieceIndex < 8 := by
      have hne8 : pieceIndex ≠ 8 := fun h8' => by
        subst h8'; rw [ipv6Loop.eq_def] at h_orig; simp [hptrl] at h_orig
      omega
    split at h
    · next hnp_lt =>
        split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · next hle6 =>
              rcases herr : (ipv4InIPv6Loop cs ptr address pieceIndex 0 []).1 with _ | ⟨addr2, pIdx2⟩
              · simp [herr] at h
              · have herr_nil : (ipv4InIPv6Loop cs ptr address pieceIndex 0 []).2 = [] := by
                  simp only [herr] at h; exact (Prod.mk.inj h).2
                have hp_eq : ipv4InIPv6Loop cs ptr address pieceIndex 0 [] = (some (addr2, pIdx2), []) :=
                  Prod.ext herr herr_nil
                rw [herr] at h
                simp only [Prod.mk.injEq, Option.some.injEq] at h
                rcases h with ⟨⟨rfl, rfl, hcomp⟩, _⟩
                subst hcomp
                rcases ipv4InIPv6Loop_complete (Nat.le_of_lt hptrl) (by omega) (hz pieceIndex (by omega) hpi_lt8)
                  (hz (pieceIndex + 1) (by omega) (by omega)) hp_eq with ⟨v4, hv4_drop, rfl, rfl⟩
                refine ⟨.piecesAndIPv4 (.ipv4Only v4), hv4_drop,
                  rfl, (by simp [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength]),
                  by omega, by simp [h8], ?_, ?_, ?_⟩
                · intro k hk; rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                · intro k hk
                  simp only [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesAndIPv4ParseTree.vals] at hk ⊢
                  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
                  · rw [List.getElem?_set_ne (by omega)]
                    simp only [Nat.add_zero]
                    rw [List.getElem?_set_self (by rw [h8]; omega)]; rfl
                  · rw [List.getElem?_set_self (by rw [List.length_set, h8]; omega)]; rfl
                · intro k hk1 hk2
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  exact hz k (by omega) hk2
        · split at h
          · split at h
            · cases h
            · next hnext_lt =>
              let seg := (cs.drop ptr).take len
              have hlen_nz : len ≠ 0 := by
                intro hl0
                rw [hl0] at hnp_eq
                have heq : nextPtr = ptr := by omega
                subst heq
                exact hc_nc (eq_of_beq (by assumption))
              have hstep_c : ptr < nextPtr + 1 := by omega
              simp only [hstep_c, ↓reduceDIte] at h
              have herr_nil : ¬ (len > 1 && val < pow16 (len - 1)) := by
                intro hbad
                have hm := ipv6Loop_err_monotone cs (nextPtr + 1) (address.set pieceIndex (UInt16.ofNat val))
                  (pieceIndex + 1) none [.ipv6PieceLeadingZero]
                simp only [hbad, ↓reduceIte] at h
                rcases hm with ⟨ex, hex⟩
                have hnil := (Prod.mk.inj h).2
                simp only [List.nil_append] at hnil
                rw [hex] at hnil
                cases hnil
              have hlen_seg : seg.length = len := hseglen
              have hval_fold : List.foldl (fun a c => a * 16 + hexDigitVal c) 0 seg = val := hval_eq.symm
              have hseg_valid : isValidIPv6PieceList seg = true := by
                apply validIPv6Piece_of_hexScan
                · intro hemp; rw [hemp] at hlen_seg; exact hlen_nz hlen_seg.symm
                · rw [hlen_seg]; exact hlen_le4
                · exact hseghex
                · intro ⟨_, hlt⟩
                  apply herr_nil
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  refine ⟨by rw [← hlen_seg]; omega, ?_⟩
                  simpa [parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat, hval_fold, hlen_seg] using hlt
              let p : ValidIPv6Piece := ⟨seg, hseg_valid⟩
              have hlead_f : (len > 1 && val < pow16 (len - 1)) = false := by
                cases hb : (len > 1 && val < pow16 (len - 1))
                · rfl
                · exact False.elim (herr_nil (by simpa using hb))
              simp only [hlead_f, Bool.false_eq_true, ↓reduceIte] at h
              have hch_colon : cs[nextPtr] = ':' := eq_of_beq (by assumption)
              have hdrop_split : cs.drop ptr = seg ++ ':' :: cs.drop (nextPtr + 1) := by
                have h1 : cs.drop ptr = seg ++ (cs.drop ptr).drop len := (List.take_append_drop len (cs.drop ptr)).symm
                have h2 : (cs.drop ptr).drop len = cs.drop nextPtr := by rw [List.drop_drop, hnp_eq]
                have h3 : cs.drop nextPtr = cs[nextPtr] :: cs.drop (nextPtr + 1) := List.drop_eq_getElem_cons hnp_lt
                rw [h1, h2, h3, hch_colon]
              have hv : List.foldl (fun a c => a * 16 + hexDigitVal c) 0 seg = val := hval_eq.symm
              have hp_val_eq : p.val = UInt16.ofNat val := by
                simp [p, ValidIPv6Piece.val, parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat, hv]
              have hz' : ∀ k, pieceIndex + 1 ≤ k → k < 8 → (address.set pieceIndex (UInt16.ofNat val))[k]? = some 0 := by
                intro k hk1 hk2
                rw [List.getElem?_set_ne (by omega)]
                exact hz k (by omega) hk2
              have hlt_np : nextPtr + 1 < cs.length := by omega
              by_cases hc2 : cs[nextPtr + 1] = ':'
              · -- Second `':'` starts `::` compression!
                rw [ipv6Loop.eq_def] at h
                have hne8' : (pieceIndex + 1 == 8) = false := by
                  cases hb : pieceIndex + 1 == 8
                  · rfl
                  · have heq := eq_of_beq hb
                    rw [heq] at h
                    simp [hlt_np] at h
                simp only [hlt_np, ↓reduceDIte, hne8', Bool.false_eq_true, ↓reduceIte, hc2, beq_self_eq_true] at h
                have hpi_lt7 : pieceIndex + 1 < 8 := by
                  have : pieceIndex + 1 ≠ 8 := fun hEq => by simp [hEq] at hne8'
                  omega
                have hcIdx_eq : comp' = some (pieceIndex + 2) :=
                  ipv6Loop_compress_preserves cs (nextPtr + 2) (address.set pieceIndex (UInt16.ofNat val))
                    (pieceIndex + 2) (pieceIndex + 2) [] (by omega) h
                subst hcIdx_eq
                rcases ipv6Loop_afterCompress_complete cs (nextPtr + 2) (address.set pieceIndex (UInt16.ofNat val))
                    (pieceIndex + 2) (pieceIndex + 2) (by omega) (by omega) (by simp [h8])
                    (fun k hk1 hk2 => by rw [List.getElem?_set_ne (by omega)]; exact hz k (by omega) hk2)
                    addr' pIdx' h with
                  ⟨post0, hdrop_post, rfl, hp_le8, had8', hpre, hpost_vals, hzs⟩
                have hdrop_c2 : cs.drop (nextPtr + 1) = ':' :: cs.drop (nextPtr + 2) := by
                  rw [List.drop_eq_getElem_cons hlt_np, hc2]
                refine ⟨.compressed ⟨[p], by simp⟩ post0, ?_, rfl, ?_, hp_le8, had8', ?_, ?_, ?_, hpost_vals, hzs⟩
                · rw [hdrop_split, hdrop_c2, hdrop_post]
                  simp [p, BeforeCompressRes.renderList, ValidIPv6PiecesParseTree.renderList]
                · simp only [ValidIPv6PiecesParseTree.effectivePieceLength, List.length_singleton]
                · intro k hk; rw [hpre k (by omega), List.getElem?_set_ne (by omega)]
                · intro k hk
                  simp only [ValidIPv6PiecesParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.vals, List.length_singleton] at hk ⊢
                  have hk0 : k = 0 := by omega
                  subst hk0
                  rw [Nat.add_zero, hpre pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val_eq]; rfl
                · simp only [ValidIPv6PiecesParseTree.effectivePieceLength, List.length_singleton]
                  rw [hpre (pieceIndex + 1) (by omega), List.getElem?_set_ne (by omega)]
                  exact hz (pieceIndex + 1) (by omega) (by omega)
              · have _hterm : cs.length - (nextPtr + 1) < cs.length - ptr := by omega
                rcases ipv6Loop_beforeCompress_complete cs (nextPtr + 1) (address.set pieceIndex (UInt16.ofNat val))
                    (pieceIndex + 1) hlt_np hc2 (by omega) (by simp [h8]) hz' addr' pIdx' comp' h with
                  ⟨res, hdrop_res, hspec⟩
                cases res with
                | pieces qs =>
                    rcases hspec with ⟨rfl, rfl, hp_le8, had8', hpre, hvals, hzs⟩
                    refine ⟨.pieces ⟨p :: qs.pieces, by simp⟩, ?_, rfl, ?_, hp_le8, had8', ?_, ?_, hzs⟩
                    · rw [hdrop_split, hdrop_res]
                      simp [p, BeforeCompressRes.renderList, ValidIPv6PiecesParseTree.renderList,
                        List.intercalate_cons_of_ne_nil, qs.nonEmpty]
                    · simp [ValidIPv6PiecesParseTree.effectivePieceLength]; omega
                    · intro k hk; rw [hpre k (by omega), List.getElem?_set_ne (by omega)]
                    · intro k hk
                      simp only [ValidIPv6PiecesParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.vals, List.length_cons] at hk ⊢
                      cases k with
                      | zero => rw [Nat.add_zero, hpre pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val_eq]; rfl
                      | succ m =>
                          rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                            hvals m (by simp [ValidIPv6PiecesParseTree.effectivePieceLength]; omega)]
                          simp [ValidIPv6PiecesParseTree.vals]
                | piecesAndIPv4 pv4 =>
                    rcases hspec with ⟨rfl, rfl, hp_le8, had8', hpre, hvals, hzs⟩
                    cases pv4 with
                    | ipv4Only v4 =>
                        refine ⟨.piecesAndIPv4 (.piecesFollowedByIPv4 ⟨[p], by simp⟩ v4), ?_, rfl, ?_, hp_le8, had8', ?_, ?_, hzs⟩
                        · rw [hdrop_split, hdrop_res]
                          simp [p, BeforeCompressRes.renderList, ValidIPv6PiecesAndIPv4ParseTree.renderList,
                            ValidIPv6PiecesParseTree.renderList]
                        · simp [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength]
                        · intro k hk; rw [hpre k (by omega), List.getElem?_set_ne (by omega)]
                        · intro k hk
                          simp only [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength,
                            ValidIPv6PiecesAndIPv4ParseTree.vals, ValidIPv6PiecesParseTree.vals, List.length_singleton] at hk ⊢
                          cases k with
                          | zero => rw [Nat.add_zero, hpre pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val_eq]; rfl
                          | succ m =>
                              rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                                hvals m (by simp [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength]; omega)]
                              simp [ValidIPv6PiecesAndIPv4ParseTree.vals]
                    | piecesFollowedByIPv4 pps v4 =>
                        refine ⟨.piecesAndIPv4 (.piecesFollowedByIPv4 ⟨p :: pps.pieces, by simp⟩ v4), ?_, rfl, ?_, hp_le8, had8', ?_, ?_, hzs⟩
                        · rw [hdrop_split, hdrop_res]
                          simp [p, BeforeCompressRes.renderList, ValidIPv6PiecesAndIPv4ParseTree.renderList,
                            ValidIPv6PiecesParseTree.renderList, List.intercalate_cons_of_ne_nil, pps.nonEmpty, List.append_assoc]
                        · simp [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength]; omega
                        · intro k hk; rw [hpre k (by omega), List.getElem?_set_ne (by omega)]
                        · intro k hk
                          simp only [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength,
                            ValidIPv6PiecesAndIPv4ParseTree.vals, ValidIPv6PiecesParseTree.vals, List.length_cons] at hk ⊢
                          cases k with
                          | zero => rw [Nat.add_zero, hpre pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val_eq]; rfl
                          | succ m =>
                              rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                                hvals m (by simp [ValidIPv6PiecesAndIPv4ParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.effectivePieceLength]; omega)]
                              simp [ValidIPv6PiecesAndIPv4ParseTree.vals, ValidIPv6PiecesParseTree.vals]
                | compressed pre0 post0 =>
                    rcases hspec with ⟨rfl, rfl, hp_le8, had8', hpre, hvals, hz_zero, hpost_vals, hzs⟩
                    refine ⟨.compressed ⟨p :: pre0.pieces, by simp⟩ post0, ?_, ?_, ?_, hp_le8, had8', ?_, ?_, ?_, ?_, hzs⟩
                    · rw [hdrop_split, hdrop_res]
                      simp [p, BeforeCompressRes.renderList, ValidIPv6PiecesParseTree.renderList,
                        List.intercalate_cons_of_ne_nil, pre0.nonEmpty, List.append_assoc]
                    · simp [ValidIPv6PiecesParseTree.effectivePieceLength]; omega
                    · simp [ValidIPv6PiecesParseTree.effectivePieceLength]; omega
                    · intro k hk; rw [hpre k (by omega), List.getElem?_set_ne (by omega)]
                    · intro k hk
                      simp only [ValidIPv6PiecesParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.vals, List.length_cons] at hk ⊢
                      cases k with
                      | zero => rw [Nat.add_zero, hpre pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val_eq]; rfl
                      | succ m =>
                          rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                            hvals m (by simp [ValidIPv6PiecesParseTree.effectivePieceLength]; omega)]
                          simp [ValidIPv6PiecesParseTree.vals]
                    · simp only [ValidIPv6PiecesParseTree.effectivePieceLength, List.length_cons]
                      simp only [ValidIPv6PiecesParseTree.effectivePieceLength] at hz_zero
                      rw [show pieceIndex + (pre0.pieces.length + 1) = pieceIndex + 1 + pre0.pieces.length by omega]
                      exact hz_zero
                    · intro k hk
                      simp only [ValidIPv6PiecesParseTree.effectivePieceLength, List.length_cons]
                      simp only [ValidIPv6PiecesParseTree.effectivePieceLength] at hpost_vals
                      rw [show pieceIndex + (pre0.pieces.length + 1) + 1 + k = pieceIndex + 1 + pre0.pieces.length + 1 + k by omega]
                      exact hpost_vals k hk
          · cases h
    · next hnp_eof =>
        have hnp_cs : nextPtr = cs.length := by omega
        have hlen_nz : len ≠ 0 := by intro hl0; omega
        have hstep_eof : ptr < nextPtr ∧ nextPtr ≤ cs.length := by omega
        simp only [eq_true hstep_eof, ↓reduceDIte] at h
        have herr_nil : ¬ (len > 1 && val < pow16 (len - 1)) := by
          intro hbad
          have hm := ipv6Loop_err_monotone cs nextPtr (address.set pieceIndex (UInt16.ofNat val))
            (pieceIndex + 1) none [.ipv6PieceLeadingZero]
          simp only [hbad, ↓reduceIte] at h
          rcases hm with ⟨ex, hex⟩
          have hnil := (Prod.mk.inj h).2
          simp only [List.nil_append] at hnil
          rw [hex] at hnil
          cases hnil
        let seg := (cs.drop ptr).take len
        have hlen_seg : seg.length = len := hseglen
        have hval_fold : List.foldl (fun a c => a * 16 + hexDigitVal c) 0 seg = val := hval_eq.symm
        have hseg_valid : isValidIPv6PieceList seg = true := by
          apply validIPv6Piece_of_hexScan
          · intro hemp; rw [hemp] at hlen_seg; exact hlen_nz hlen_seg.symm
          · rw [hlen_seg]; exact hlen_le4
          · exact hseghex
          · intro ⟨_, hlt⟩
            apply herr_nil
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨by rw [← hlen_seg]; omega, ?_⟩
            simpa [parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat, hval_fold, hlen_seg] using hlt
        let p : ValidIPv6Piece := ⟨seg, hseg_valid⟩
        have hlead_f : (len > 1 && val < pow16 (len - 1)) = false := by
          cases hb : (len > 1 && val < pow16 (len - 1))
          · rfl
          · exact False.elim (herr_nil (by simpa using hb))
        simp only [hlead_f, Bool.false_eq_true, ↓reduceIte] at h
        rw [ipv6Loop.eq_def] at h
        have hnot_lt : ¬ (nextPtr < cs.length) := hnp_eof
        simp only [hnot_lt, ↓reduceDIte] at h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
        have hdrop_eq : cs.drop ptr = seg := (List.take_of_length_le (by simp; omega)).symm
        have hv : List.foldl (fun a c => a * 16 + hexDigitVal c) 0 seg = val := hval_eq.symm
        have hp_val_eq : p.val = UInt16.ofNat val := by
          simp [p, ValidIPv6Piece.val, parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat, hv]
        refine ⟨.pieces ⟨[p], by simp⟩, ?_, rfl, ?_, by omega, by simp [h8], ?_, ?_, ?_⟩
        · simpa [p, BeforeCompressRes.renderList, ValidIPv6PiecesParseTree.renderList] using hdrop_eq
        · simp [ValidIPv6PiecesParseTree.effectivePieceLength]
        · intro k hk; rw [List.getElem?_set_ne (by omega)]
        · intro k hk
          simp only [ValidIPv6PiecesParseTree.effectivePieceLength, ValidIPv6PiecesParseTree.vals, List.length_singleton] at hk ⊢
          have hk0 : k = 0 := by omega
          subst hk0
          rw [Nat.add_zero, List.getElem?_set_self (by omega), ← hp_val_eq]; rfl
        · intro k hk1 hk2
          rw [List.getElem?_set_ne (by omega)]
          exact hz k (by omega) hk2
termination_by cs.length - ptr

theorem ipv6Grammar_complete {s : String} {addr : List UInt16}
    (h : ipv6Parser s = ⟨some addr, []⟩) :
    ∃ d : ValidIPv6AddressParseTree, d.render = s ∧ d.eval = addr := by
  have h_orig := h
  cases hcs : s.toList with
  | nil =>
      rw [ipv6Parser_eq_clean] at h
      unfold ipv6ParserClean at h
      dsimp only at h
      rw [hcs] at h
      simp [ipv6Loop.eq_def] at h
  | cons c0 rest0 =>
      by_cases hc0 : c0 = ':'
      · subst hc0
        cases rest0 with
        | nil =>
            rw [ipv6Parser_eq_clean] at h
            unfold ipv6ParserClean at h
            dsimp only at h
            rw [hcs] at h
            simp at h
        | cons c1 rest1 =>
            by_cases hc1 : c1 = ':'
            · subst hc1
              rw [ipv6Parser_of_two_colons hcs] at h
              rcases hloop : (ipv6Loop (':' :: ':' :: rest1) 2 (List.replicate 8 0) 1 (some 1) []).1 with _ | ⟨addr1, pIdx1, comp1⟩
              · rw [hloop] at h; cases h
              · have herr1 : (ipv6Loop (':' :: ':' :: rest1) 2 (List.replicate 8 0) 1 (some 1) []).2 = [] := by
                  rw [hloop] at h
                  dsimp only at h
                  cases comp1 with
                  | some cIdx => exact (Bikeshed2Lean.ParseOutcome.mk.inj h).2
                  | none =>
                      dsimp only at h
                      split at h
                      · exact False.elim (List.append_ne_nil_of_right_ne_nil _ (by simp) (Bikeshed2Lean.ParseOutcome.mk.inj h).2)
                      · exact (Bikeshed2Lean.ParseOutcome.mk.inj h).2
                have hl_eq : ipv6Loop (':' :: ':' :: rest1) 2 (List.replicate 8 0) 1 (some 1) [] =
                    (some (addr1, pIdx1, comp1), []) := Prod.ext hloop herr1
                have hcomp : comp1 = some 1 :=
                  ipv6Loop_compress_preserves (':' :: ':' :: rest1) 2 (List.replicate 8 0) 1 1 [] (by simp) hl_eq
                subst hcomp
                rcases ipv6Loop_afterCompress_complete (':' :: ':' :: rest1) 2 (List.replicate 8 0) 1 1
                    (by simp) (by omega) (by simp) (fun k _ hk => zeros8_getElem? hk)
                    addr1 pIdx1 hl_eq with
                  ⟨post, hdrop, _, hp_le8, _, _, _, _⟩
                simp only [List.drop_succ_cons, List.drop_zero] at hdrop
                let d : ValidIPv6AddressParseTree := .compressed none post (by simp; omega)
                have hrender : d.render = s := String.ext (by
                  simp [d, ValidIPv6AddressParseTree.render, ValidIPv6AddressParseTree.renderList, hcs, hdrop])
                have hs := ipv6Grammar_sound d
                rw [hrender, h_orig] at hs
                exact ⟨d, hrender, (Option.some.inj (Bikeshed2Lean.ParseOutcome.mk.inj hs).1).symm⟩
            · rw [ipv6Parser_eq_clean] at h
              unfold ipv6ParserClean at h
              dsimp only at h
              rw [hcs] at h
              simp [hc1] at h
      · rw [ipv6Parser_of_head_ne (by simp [hcs, hc0]), hcs] at h
        rcases hloop : (ipv6Loop (c0 :: rest0) 0 (List.replicate 8 0) 0 none []).1 with _ | ⟨addr1, pIdx1, comp1⟩
        · rw [hloop] at h; cases h
        · have herr1 : (ipv6Loop (c0 :: rest0) 0 (List.replicate 8 0) 0 none []).2 = [] := by
            rw [hloop] at h
            dsimp only at h
            cases comp1 with
            | some cIdx => exact (Bikeshed2Lean.ParseOutcome.mk.inj h).2
            | none =>
                dsimp only at h
                split at h
                · exact False.elim (List.append_ne_nil_of_right_ne_nil _ (by simp) (Bikeshed2Lean.ParseOutcome.mk.inj h).2)
                · exact (Bikeshed2Lean.ParseOutcome.mk.inj h).2
          have hl_eq : ipv6Loop (c0 :: rest0) 0 (List.replicate 8 0) 0 none [] =
              (some (addr1, pIdx1, comp1), []) := Prod.ext hloop herr1
          have hnc : (c0 :: rest0)[0] ≠ ':' := by simpa using hc0
          rcases ipv6Loop_beforeCompress_complete (c0 :: rest0) 0 (List.replicate 8 0) 0 (by simp) hnc
              (by omega) (by simp) (fun k _ hk => zeros8_getElem? hk)
              addr1 pIdx1 comp1 hl_eq with ⟨res, hdrop, hspec⟩
          simp only [List.drop_zero] at hdrop
          cases res with
          | pieces ps =>
              rcases hspec with ⟨rfl, rfl, _, _, _, _, _⟩
              rw [hloop] at h
              dsimp only at h
              have hp8 : ps.effectivePieceLength = 8 := by
                by_cases hne : ps.effectivePieceLength = 8
                · exact hne
                · exfalso
                  simp [hne] at h
              let d : ValidIPv6AddressParseTree := .fullPieces ps hp8
              have hrender : d.render = s := String.ext (by
                simpa [d, ValidIPv6AddressParseTree.render, ValidIPv6AddressParseTree.renderList, BeforeCompressRes.renderList, hcs] using hdrop.symm)
              have hs := ipv6Grammar_sound d
              rw [hrender, h_orig] at hs
              exact ⟨d, hrender, (Option.some.inj (Bikeshed2Lean.ParseOutcome.mk.inj hs).1).symm⟩
          | piecesAndIPv4 pv4 =>
              rcases hspec with ⟨rfl, rfl, _, _, _, _, _⟩
              rw [hloop] at h
              dsimp only at h
              have hp8 : pv4.effectivePieceLength = 8 := by
                by_cases hne : pv4.effectivePieceLength = 8
                · exact hne
                · exfalso
                  simp [hne] at h
              let d : ValidIPv6AddressParseTree := .fullPiecesAndIPv4 pv4 hp8
              have hrender : d.render = s := String.ext (by
                simpa [d, ValidIPv6AddressParseTree.render, ValidIPv6AddressParseTree.renderList, BeforeCompressRes.renderList, hcs] using hdrop.symm)
              have hs := ipv6Grammar_sound d
              rw [hrender, h_orig] at hs
              exact ⟨d, hrender, (Option.some.inj (Bikeshed2Lean.ParseOutcome.mk.inj hs).1).symm⟩
          | compressed pre post =>
              rcases hspec with ⟨rfl, rfl, hp_le8, _, _, _, _, _, _⟩
              have hle7 : (some pre |>.map (·.effectivePieceLength) |>.getD 0) + post.effectivePieceLength ≤ 7 := by
                simp; omega
              let d : ValidIPv6AddressParseTree := .compressed (some pre) post hle7
              have hrender : d.render = s := String.ext (by
                simpa [d, ValidIPv6AddressParseTree.render, ValidIPv6AddressParseTree.renderList, BeforeCompressRes.renderList, hcs] using hdrop.symm)
              have hs := ipv6Grammar_sound d
              rw [hrender, h_orig] at hs
              exact ⟨d, hrender, (Option.some.inj (Bikeshed2Lean.ParseOutcome.mk.inj hs).1).symm⟩

private theorem _root_.URL.ValidIPv6PiecesParseTree.split_render (d : ValidIPv6PiecesParseTree) :
    splitOnChar ':' d.renderList = d.pieces.map (·.chars) ∧
    (∀ s ∈ d.pieces.map (·.chars), s ≠ [] ∧ ':' ∉ s ∧ '.' ∉ s) := by
  have hmem : ∀ s ∈ d.pieces.map (·.chars), s ≠ [] ∧ ':' ∉ s ∧ '.' ∉ s := by
    intro s hs
    simp only [List.mem_map] at hs
    rcases hs with ⟨p, _, rfl⟩
    have hp := isValidIPv6PieceList_props p.valid
    have hc := isValidIPv6PieceList_chars p.valid
    exact ⟨hp.1, fun h => (hc ':' h).1 rfl, fun h => (hc '.' h).2 rfl⟩
  refine ⟨?_, hmem⟩
  unfold ValidIPv6PiecesParseTree.renderList
  apply splitOnChar_of_intercalate
  · simp [d.nonEmpty]
  · intro s hs; exact (hmem s hs).2.1

theorem _root_.URL.ValidIPv6PiecesParseTree.renderList_injective {d₁ d₂ : ValidIPv6PiecesParseTree}
    (h : d₁.renderList = d₂.renderList) : d₁ = d₂ := by
  have hsp : splitOnChar ':' d₁.renderList = splitOnChar ':' d₂.renderList := congrArg (splitOnChar ':') h
  rw [d₁.split_render.1, d₂.split_render.1] at hsp
  have hps : d₁.pieces = d₂.pieces := by
    have inj : ∀ (l₁ l₂ : List ValidIPv6Piece), l₁.map (·.chars) = l₂.map (·.chars) → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ hm; cases l₂ <;> simp_all
      | cons x xs ih =>
          intro l₂ hm
          cases l₂ with
          | nil => simp at hm
          | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at hm
              rcases hm with ⟨hm1, hm2⟩
              have hxy : x = y := by cases x; cases y; simp at hm1; subst hm1; rfl
              subst hxy
              exact congrArg (x :: ·) (ih ys hm2)
    exact inj d₁.pieces d₂.pieces hsp
  cases d₁; cases d₂; simp at hps; subst hps; rfl

private theorem _root_.URL.ValidIPv4AddressParseTree.renderList_colon_free (v4 : ValidIPv4AddressParseTree) :
    v4.renderList ≠ [] ∧ ':' ∉ v4.renderList ∧ '.' ∈ v4.renderList := by
  have hne := (isValidIPv4PartList_all_digits v4.firstPart.valid).1
  have hrl : v4.renderList = v4.firstPart.chars ++ '.' :: v4.secondPart.chars ++ '.' :: v4.thirdPart.chars ++ '.' :: v4.fourthPart.chars := by
    simp [ValidIPv4AddressParseTree.renderList, List.append_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro he; cases hp : v4.firstPart.chars with
    | nil => exact hne hp
    | cons _ _ => rw [hrl, hp] at he; simp at he
  · intro hm
    rw [hrl] at hm
    have not_c : ∀ {cs : List Char}, isValidIPv4PartList cs = true → ':' ∉ cs := by
      intro cs hv hmem
      have hd := List.all_eq_true.mp (isValidIPv4PartList_all_digits hv).2.1 ':' hmem
      cases hd
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with ((h1 | hdot | h2) | hdot | h3) | hdot | h4
    · exact not_c v4.firstPart.valid h1
    · cases hdot
    · exact not_c v4.secondPart.valid h2
    · cases hdot
    · exact not_c v4.thirdPart.valid h3
    · cases hdot
    · exact not_c v4.fourthPart.valid h4
  · rw [hrl]; simp

private theorem intercalate_append_singleton_char (sep : Char) (ps : List (List Char)) (hne : ps ≠ []) (v : List Char) :
    List.intercalate [sep] (ps ++ [v]) = List.intercalate [sep] ps ++ sep :: v := by
  induction ps with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
          have ih' := ih (by simp)
          have hne1 : y :: ys ++ [v] ≠ [] := by simp
          have hne2 : y :: ys ≠ [] := by simp
          rw [List.cons_append, List.intercalate_cons_of_ne_nil hne1, ih', List.intercalate_cons_of_ne_nil hne2]
          simp [List.append_assoc]

private def _root_.URL.ValidIPv6PiecesAndIPv4ParseTree.segs : ValidIPv6PiecesAndIPv4ParseTree → List (List Char)
  | .ipv4Only v4 => [v4.renderList]
  | .piecesFollowedByIPv4 ps v4 => ps.pieces.map (·.chars) ++ [v4.renderList]

private theorem _root_.URL.ValidIPv6PiecesAndIPv4ParseTree.segs_props (d : ValidIPv6PiecesAndIPv4ParseTree) :
    d.segs ≠ [] ∧
    d.renderList = List.intercalate [':'] d.segs ∧
    splitOnChar ':' d.renderList = d.segs ∧
    (∀ s ∈ d.segs, s ≠ [] ∧ ':' ∉ s) ∧
    (∀ s ∈ d.segs.dropLast, '.' ∉ s) ∧
    (∃ last, d.segs.getLast? = some last ∧ '.' ∈ last) := by
  cases d with
  | ipv4Only v4 =>
      rcases v4.renderList_colon_free with ⟨hne, hnc, hdot⟩
      refine ⟨by simp [ValidIPv6PiecesAndIPv4ParseTree.segs], ?_, ?_, ?_, ?_, ?_⟩
      · simp [ValidIPv6PiecesAndIPv4ParseTree.segs, ValidIPv6PiecesAndIPv4ParseTree.renderList]
      · simp only [ValidIPv6PiecesAndIPv4ParseTree.segs, ValidIPv6PiecesAndIPv4ParseTree.renderList]
        have := splitOnChar_of_intercalate ':' [v4.renderList] (by simp) (by simpa using hnc)
        simpa using this
      · simp [ValidIPv6PiecesAndIPv4ParseTree.segs, hne, hnc]
      · simp [ValidIPv6PiecesAndIPv4ParseTree.segs]
      · exact ⟨v4.renderList, by simp [ValidIPv6PiecesAndIPv4ParseTree.segs], hdot⟩
  | piecesFollowedByIPv4 ps v4 =>
      rcases ps.split_render with ⟨hsp, hmem⟩
      rcases v4.renderList_colon_free with ⟨hv4_ne, hv4_nc, hv4_dot⟩
      have hinter : List.intercalate [':'] (ps.pieces.map (·.chars) ++ [v4.renderList]) = ps.renderList ++ ':' :: v4.renderList := by
        simpa [ValidIPv6PiecesParseTree.renderList] using
          intercalate_append_singleton_char ':' (ps.pieces.map (·.chars)) (by simp [ps.nonEmpty]) v4.renderList
      refine ⟨by simp [ValidIPv6PiecesAndIPv4ParseTree.segs], hinter.symm, ?_, ?_, ?_, ?_⟩
      · simp only [ValidIPv6PiecesAndIPv4ParseTree.segs, ValidIPv6PiecesAndIPv4ParseTree.renderList]
        rw [← hinter]
        apply splitOnChar_of_intercalate ':'
        · simp
        · intro s hs; simp only [List.mem_append, List.mem_singleton] at hs
          rcases hs with hs | rfl
          · exact (hmem s hs).2.1
          · exact hv4_nc
      · simp only [ValidIPv6PiecesAndIPv4ParseTree.segs]
        intro s hs; simp only [List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · exact ⟨(hmem s hs).1, (hmem s hs).2.1⟩
        · exact ⟨hv4_ne, hv4_nc⟩
      · simp only [ValidIPv6PiecesAndIPv4ParseTree.segs, List.dropLast_concat]
        intro s hs; exact (hmem s hs).2.2
      · exact ⟨v4.renderList, by simp [ValidIPv6PiecesAndIPv4ParseTree.segs], hv4_dot⟩

theorem _root_.URL.ValidIPv6PiecesAndIPv4ParseTree.renderList_injective {d₁ d₂ : ValidIPv6PiecesAndIPv4ParseTree}
    (h : d₁.renderList = d₂.renderList) : d₁ = d₂ := by
  have hs_eq : d₁.segs = d₂.segs := by
    rw [← d₁.segs_props.2.2.1, ← d₂.segs_props.2.2.1, h]
  have hdl := congrArg List.dropLast hs_eq
  have hgl := congrArg List.getLast? hs_eq
  cases d₁ with
  | ipv4Only v1 =>
      cases d₂ with
      | ipv4Only v2 =>
          simp only [ValidIPv6PiecesAndIPv4ParseTree.segs, List.cons.injEq, and_true] at hs_eq
          have hv := ValidIPv4AddressParseTree.render_injective (String.ext (by simpa [ValidIPv4AddressParseTree.render] using hs_eq))
          subst hv; rfl
      | piecesFollowedByIPv4 ps2 v2 =>
          simp only [ValidIPv6PiecesAndIPv4ParseTree.segs, List.dropLast_singleton, List.dropLast_concat] at hdl
          exfalso
          have hlen0 : ps2.pieces.length = 0 := by
            have := congrArg List.length hdl
            simp at this; exact this.symm
          exact ps2.nonEmpty (List.length_eq_zero_iff.mp hlen0)
  | piecesFollowedByIPv4 ps1 v1 =>
      cases d₂ with
      | ipv4Only v2 =>
          simp only [ValidIPv6PiecesAndIPv4ParseTree.segs, List.dropLast_singleton, List.dropLast_concat] at hdl
          exfalso
          have hlen0 : ps1.pieces = [] := by
            have := congrArg List.length hdl
            simp at this; exact this
          exact ps1.nonEmpty hlen0
      | piecesFollowedByIPv4 ps2 v2 =>
          simp only [ValidIPv6PiecesAndIPv4ParseTree.segs, List.dropLast_concat] at hdl
          simp only [ValidIPv6PiecesAndIPv4ParseTree.segs, List.getLast?_concat, Option.some.injEq] at hgl
          have hv := ValidIPv4AddressParseTree.render_injective (String.ext (by simpa [ValidIPv4AddressParseTree.render] using hgl))
          have hps : ps1 = ps2 := ValidIPv6PiecesParseTree.renderList_injective (by
            have := congrArg (List.intercalate [':']) hdl
            simpa [ValidIPv6PiecesParseTree.renderList] using this)
          subst hps; subst hv; rfl

private theorem list_splitFirst_unique {α : Type} {p : α → Bool} {pre₁ pre₂ post₁ post₂ : List α} {x₁ x₂ : α}
    (hEq : pre₁ ++ x₁ :: post₁ = pre₂ ++ x₂ :: post₂)
    (hx₁ : p x₁ = true) (hx₂ : p x₂ = true)
    (hpre₁ : ∀ y ∈ pre₁, p y = false) (hpre₂ : ∀ y ∈ pre₂, p y = false) :
    pre₁ = pre₂ ∧ x₁ = x₂ ∧ post₁ = post₂ := by
  induction pre₁ generalizing pre₂ with
  | nil =>
      cases pre₂ with
      | nil => simp only [List.nil_append, List.cons.injEq] at hEq; exact ⟨rfl, hEq.1, hEq.2⟩
      | cons y ys => simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq; rw [← hEq.1] at hpre₂; simp [hx₁] at hpre₂
  | cons z zs ih =>
      cases pre₂ with
      | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq; rw [hEq.1] at hpre₁; simp [hx₂] at hpre₁
      | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          rcases hEq with ⟨rfl, htail⟩
          have hrec := ih htail (fun a ha => hpre₁ a (by simp [ha])) (fun a ha => hpre₂ a (by simp [ha]))
          exact ⟨congrArg (z :: ·) hrec.1, hrec.2.1, hrec.2.2⟩

private theorem intercalate_append_empty_cons (sep : List Char) (A B : List (List Char))
    (hA : A ≠ []) (hB : B ≠ []) :
    List.intercalate sep (A ++ [] :: B) = List.intercalate sep A ++ sep ++ sep ++ List.intercalate sep B := by
  induction A with
  | nil => exact False.elim (hA rfl)
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp only [List.singleton_append, List.intercalate_singleton]
          rw [List.intercalate_cons_of_ne_nil (by simp), List.intercalate_cons_of_ne_nil hB]
          simp [List.append_assoc]
      | cons a2 rest2 =>
          have ih' := ih (by simp)
          have hne1 : a2 :: rest2 ++ [] :: B ≠ [] := by simp
          have hne2 : a2 :: rest2 ≠ [] := by simp
          rw [List.cons_append, List.intercalate_cons_of_ne_nil hne1, ih', List.intercalate_cons_of_ne_nil hne2]
          simp [List.append_assoc]

private def _root_.URL.IPv6CompressedSuffix.segs : IPv6CompressedSuffix → List (List Char)
  | .empty => [[]]
  | .pieces qs => qs.pieces.map (·.chars)
  | .piecesAndIPv4 pv4 => pv4.segs

private theorem _root_.URL.IPv6CompressedSuffix.segs_props (t : IPv6CompressedSuffix) :
    t.segs ≠ [] ∧
    t.renderList = (match t with | .empty => [] | _ => List.intercalate [':'] t.segs) ∧
    (∀ s ∈ t.segs, ':' ∉ s) ∧
    match t with
    | .empty => t.segs = [[]]
    | .pieces _ => (∀ s ∈ t.segs, s ≠ [] ∧ '.' ∉ s)
    | .piecesAndIPv4 _ => (∀ s ∈ t.segs, s ≠ []) ∧ (∃ l, t.segs.getLast? = some l ∧ '.' ∈ l) := by
  cases t with
  | empty => simp [IPv6CompressedSuffix.segs, IPv6CompressedSuffix.renderList]
  | pieces qs =>
      rcases qs.split_render with ⟨_, hmem⟩
      refine ⟨by simp [IPv6CompressedSuffix.segs, qs.nonEmpty], ?_, ?_, ?_⟩
      · rfl
      · intro s hs; exact (hmem s hs).2.1
      · intro s hs; exact ⟨(hmem s hs).1, (hmem s hs).2.2⟩
  | piecesAndIPv4 pv4 =>
      rcases pv4.segs_props with ⟨hne, hr, _, hmem, _, hgl⟩
      refine ⟨hne, hr, fun s hs => (hmem s hs).2, ?_, hgl⟩
      intro s hs; exact (hmem s hs).1

private theorem _root_.URL.IPv6CompressedSuffix.segs_injective {t₁ t₂ : IPv6CompressedSuffix}
    (h : t₁.segs = t₂.segs) : t₁ = t₂ := by
  have hp1 := t₁.segs_props.2.2.2
  have hp2 := t₂.segs_props.2.2.2
  cases t₁ with
  | empty =>
      cases t₂ with
      | empty => rfl
      | pieces qs2 =>
          exfalso
          rw [show IPv6CompressedSuffix.empty.segs = [[]] from rfl] at h
          have : ([] : List Char) ≠ [] := (hp2 [] (by rw [← h]; simp)).1
          exact this rfl
      | piecesAndIPv4 pv42 =>
          exfalso
          rw [show IPv6CompressedSuffix.empty.segs = [[]] from rfl] at h
          have : ([] : List Char) ≠ [] := (hp2.1 [] (by rw [← h]; simp))
          exact this rfl
  | pieces qs1 =>
      cases t₂ with
      | empty =>
          exfalso
          rw [show IPv6CompressedSuffix.empty.segs = [[]] from rfl] at h
          have : ([] : List Char) ≠ [] := (hp1 [] (by rw [h]; simp)).1
          exact this rfl
      | pieces qs2 =>
          have hps : qs1.renderList = qs2.renderList := by
            have := congrArg (List.intercalate [':']) h
            simpa [IPv6CompressedSuffix.segs, ValidIPv6PiecesParseTree.renderList] using this
          exact congrArg IPv6CompressedSuffix.pieces (ValidIPv6PiecesParseTree.renderList_injective hps)
      | piecesAndIPv4 pv42 =>
          exfalso
          rcases hp2.2 with ⟨last, hgl, hdot⟩
          rw [← h] at hgl
          have hmem : last ∈ (IPv6CompressedSuffix.pieces qs1).segs := List.mem_of_getLast? hgl
          exact (hp1 last hmem).2 hdot
  | piecesAndIPv4 pv41 =>
      cases t₂ with
      | empty =>
          exfalso
          rw [show IPv6CompressedSuffix.empty.segs = [[]] from rfl] at h
          have : ([] : List Char) ≠ [] := (hp1.1 [] (by rw [h]; simp))
          exact this rfl
      | pieces qs2 =>
          exfalso
          rcases hp1.2 with ⟨last, hgl, hdot⟩
          rw [h] at hgl
          have hmem : last ∈ (IPv6CompressedSuffix.pieces qs2).segs := List.mem_of_getLast? hgl
          exact (hp2 last hmem).2 hdot
      | piecesAndIPv4 pv42 =>
          have hrl : pv41.renderList = pv42.renderList := by
            rw [pv41.segs_props.2.1, pv42.segs_props.2.1]
            exact congrArg (List.intercalate [':']) (by simpa [IPv6CompressedSuffix.segs] using h)
          exact congrArg IPv6CompressedSuffix.piecesAndIPv4 (ValidIPv6PiecesAndIPv4ParseTree.renderList_injective hrl)

private def _root_.URL.ValidIPv6AddressParseTree.segs : ValidIPv6AddressParseTree → List (List Char)
  | .fullPieces ps _ => ps.pieces.map (·.chars)
  | .fullPiecesAndIPv4 pv4 _ => pv4.segs
  | .compressed none post _ => [] :: [] :: post.segs
  | .compressed (some ps) post _ => ps.pieces.map (·.chars) ++ [] :: post.segs

private theorem _root_.URL.ValidIPv6AddressParseTree.segs_props (d : ValidIPv6AddressParseTree) :
    d.segs ≠ [] ∧ splitOnChar ':' d.renderList = d.segs := by
  have split_inter : ∀ (segs : List (List Char)), segs ≠ [] → (∀ s ∈ segs, ':' ∉ s) →
      d.renderList = List.intercalate [':'] segs → segs ≠ [] ∧ splitOnChar ':' d.renderList = segs := by
    intro segs hne hnc hr
    rw [hr]
    exact ⟨hne, splitOnChar_of_intercalate ':' segs hne hnc⟩
  cases d with
  | fullPieces ps _ =>
      exact ⟨by simp [ValidIPv6AddressParseTree.segs, ps.nonEmpty], by simpa [ValidIPv6AddressParseTree.renderList, ValidIPv6AddressParseTree.segs] using ps.split_render.1⟩
  | fullPiecesAndIPv4 pv4 _ =>
      exact ⟨pv4.segs_props.1, pv4.segs_props.2.2.1⟩
  | compressed pre post _ =>
      rcases post.segs_props with ⟨htne, htr, htnc, _⟩
      cases pre with
      | none =>
          apply split_inter ([] :: [] :: post.segs) (by simp)
          · intro s hs; simp only [List.mem_cons] at hs
            rcases hs with rfl | rfl | hs
            · simp
            · simp
            · exact htnc s hs
          · simp only [ValidIPv6AddressParseTree.renderList, Option.map_none, Option.getD_none, List.nil_append]
            rw [List.intercalate_cons_of_ne_nil (by simp), List.intercalate_cons_of_ne_nil htne]
            cases post with
            | empty => rfl
            | pieces ps => simp [IPv6CompressedSuffix.segs, IPv6CompressedSuffix.renderList, ValidIPv6PiecesParseTree.renderList]
            | piecesAndIPv4 pv4 => simp [IPv6CompressedSuffix.segs, IPv6CompressedSuffix.renderList, pv4.segs_props.2.1]
      | some ps =>
          rcases ps.split_render with ⟨_, hmem⟩
          apply split_inter (ps.pieces.map (·.chars) ++ [] :: post.segs) (by simp [ps.nonEmpty])
          · intro s hs; simp only [List.mem_append, List.mem_cons] at hs
            rcases hs with hs | rfl | hs
            · exact (hmem s hs).2.1
            · simp
            · exact htnc s hs
          · simp only [ValidIPv6AddressParseTree.renderList, Option.map_some, Option.getD_some]
            rw [intercalate_append_empty_cons [':'] (ps.pieces.map (·.chars)) post.segs (by simp [ps.nonEmpty]) htne]
            cases post with
            | empty => simp [IPv6CompressedSuffix.segs, IPv6CompressedSuffix.renderList, ValidIPv6PiecesParseTree.renderList, List.append_assoc]
            | pieces qs => simp [IPv6CompressedSuffix.segs, IPv6CompressedSuffix.renderList, ValidIPv6PiecesParseTree.renderList, List.append_assoc]
            | piecesAndIPv4 pv4 => simp [IPv6CompressedSuffix.segs, IPv6CompressedSuffix.renderList, ValidIPv6PiecesParseTree.renderList, pv4.segs_props.2.1, List.append_assoc]

theorem _root_.URL.ValidIPv6AddressParseTree.render_injective {d₁ d₂ : ValidIPv6AddressParseTree}
    (h : d₁.render = d₂.render) : d₁ = d₂ := by
  have hrl : d₁.renderList = d₂.renderList := by
    have := congrArg String.toList h
    simpa [ValidIPv6AddressParseTree.render] using this
  have hsegs : d₁.segs = d₂.segs := by
    rw [← d₁.segs_props.2, ← d₂.segs_props.2, hrl]
  have not_mem_empty_pieces : ∀ (ps : ValidIPv6PiecesParseTree), [] ∉ ps.pieces.map (·.chars) := by
    intro ps hm; exact (ps.split_render.2 [] hm).1 rfl
  have not_mem_empty_pv4 : ∀ (pv4 : ValidIPv6PiecesAndIPv4ParseTree), [] ∉ pv4.segs := by
    intro pv4 hm; exact (pv4.segs_props.2.2.2.1 [] hm).1 rfl
  have not_mem_empty_compressed : ∀ (pre : Option ValidIPv6PiecesParseTree) (post : IPv6CompressedSuffix) (hle : _),
      [] ∈ (ValidIPv6AddressParseTree.compressed pre post hle).segs := by
    intro pre post _; cases pre <;> simp [ValidIPv6AddressParseTree.segs]
  cases d₁ with
  | fullPieces ps1 hlen1 =>
      cases d₂ with
      | fullPieces ps2 hlen2 =>
          have hps := ValidIPv6PiecesParseTree.renderList_injective (by
            have := congrArg (List.intercalate [':']) (by simpa [ValidIPv6AddressParseTree.segs] using hsegs)
            simpa [ValidIPv6PiecesParseTree.renderList] using this)
          subst hps; rfl
      | fullPiecesAndIPv4 pv42 hlen2 =>
          exfalso
          rcases pv42.segs_props.2.2.2.2.2 with ⟨l, hgl, hdot⟩
          have hsegs' : ps1.pieces.map (·.chars) = pv42.segs := by
            simpa [ValidIPv6AddressParseTree.segs] using hsegs
          have hgl' : (ps1.pieces.map (·.chars)).getLast? = some l := by
            rw [hsegs']; exact hgl
          exact (ps1.split_render.2 l (List.mem_of_getLast? hgl')).2.2 hdot
      | compressed pre2 post2 hle2 =>
          exfalso
          have hm := not_mem_empty_compressed pre2 post2 hle2
          rw [← hsegs] at hm
          exact not_mem_empty_pieces ps1 hm
  | fullPiecesAndIPv4 pv41 hlen1 =>
      cases d₂ with
      | fullPieces ps2 hlen2 =>
          exfalso
          rcases pv41.segs_props.2.2.2.2.2 with ⟨l, hgl, hdot⟩
          have hsegs' : ps2.pieces.map (·.chars) = pv41.segs := by
            simpa [ValidIPv6AddressParseTree.segs] using hsegs.symm
          have hgl' : (ps2.pieces.map (·.chars)).getLast? = some l := by
            rw [hsegs']; exact hgl
          exact (ps2.split_render.2 l (List.mem_of_getLast? hgl')).2.2 hdot
      | fullPiecesAndIPv4 pv42 hlen2 =>
          have hrl_pv4 : pv41.renderList = pv42.renderList := by
            rw [pv41.segs_props.2.1, pv42.segs_props.2.1]
            exact congrArg (List.intercalate [':']) (by simpa [ValidIPv6AddressParseTree.segs] using hsegs)
          have hpv4 := ValidIPv6PiecesAndIPv4ParseTree.renderList_injective hrl_pv4
          subst hpv4; rfl
      | compressed pre2 post2 hle2 =>
          exfalso
          have hm := not_mem_empty_compressed pre2 post2 hle2
          rw [← hsegs] at hm
          exact not_mem_empty_pv4 pv41 hm
  | compressed pre1 post1 hle1 =>
      cases d₂ with
      | fullPieces ps2 hlen2 =>
          exfalso
          have hm := not_mem_empty_compressed pre1 post1 hle1
          rw [hsegs] at hm
          exact not_mem_empty_pieces ps2 hm
      | fullPiecesAndIPv4 pv42 hlen2 =>
          exfalso
          have hm := not_mem_empty_compressed pre1 post1 hle1
          rw [hsegs] at hm
          exact not_mem_empty_pv4 pv42 hm
      | compressed pre2 post2 hle2 =>
          cases pre1 with
          | none =>
              cases pre2 with
              | none =>
                  simp only [ValidIPv6AddressParseTree.segs, List.cons.injEq, true_and] at hsegs
                  have hpost := IPv6CompressedSuffix.segs_injective hsegs
                  subst hpost; rfl
              | some ps2 =>
                  exfalso
                  simp only [ValidIPv6AddressParseTree.segs] at hsegs
                  cases hps2 : ps2.pieces with
                  | nil => exact ps2.nonEmpty hps2
                  | cons p2 rest2 =>
                      rw [hps2] at hsegs
                      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hsegs
                      exact (isValidIPv6PieceList_props p2.valid).1 hsegs.1.symm
          | some ps1 =>
              cases pre2 with
              | none =>
                  exfalso
                  simp only [ValidIPv6AddressParseTree.segs] at hsegs
                  cases hps1 : ps1.pieces with
                  | nil => exact ps1.nonEmpty hps1
                  | cons p1 rest1 =>
                      rw [hps1] at hsegs
                      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hsegs
                      exact (isValidIPv6PieceList_props p1.valid).1 hsegs.1
              | some ps2 =>
                  simp only [ValidIPv6AddressParseTree.segs] at hsegs
                  have hs1 := list_splitFirst_unique (p := List.isEmpty) hsegs rfl rfl
                    (fun s hs => by simp [(ps1.split_render.2 s hs).1])
                    (fun s hs => by simp [(ps2.split_render.2 s hs).1])
                  have hps_eq : ps1 = ps2 := ValidIPv6PiecesParseTree.renderList_injective (by
                    have := congrArg (List.intercalate [':']) hs1.1
                    simpa [ValidIPv6PiecesParseTree.renderList] using this)
                  have hpost_eq : post1 = post2 := IPv6CompressedSuffix.segs_injective hs1.2.2
                  subst hps_eq; subst hpost_eq; rfl

/-! ## Section 4: Host & Opaque-Host Grammar ↔ Parser Equivalence and Unambiguity -/

private def domainParserFalseClean (domain : String) : ParseOutcome Domain :=
  let strictResult := domainParserToASCII domain true
  let errs : List ValidationError := if strictResult.isNone then [.domainToASCII] else []
  let result? : Option Infra.ASCIIString :=
    if h : isASCIIString domain = true then some (Infra.asciiLowercase (⟨domain, h⟩ : Infra.ASCIIString))
    else domainParserToASCII domain false
  match result? with
  | none => ⟨none, errs⟩
  | some result =>
      if h : result.val == "" then ⟨none, errs⟩
      else if result.toList.any isForbiddenDomainCodePoint then ⟨none, errs⟩
      else ⟨some ⟨result, by simpa [isDomain, bne_iff_ne] using h⟩, errs⟩

private theorem domainParser_false_eq_clean (domain : String) :
    domainParser domain false = domainParserFalseClean domain := by
  unfold domainParser Bikeshed2Lean.runParseM domainParserFalseClean
  dsimp only
  simp only [parseM_run_bind, parseM_run_ite, parseM_run_dite, parseM_run_recordError, parseM_run_pure,
    parseM_run_fail, isASCIIString, Bikeshed2Lean.isIdentical, show (false == true) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  cases (domainParserToASCII domain true).isNone <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] <;>
    (by_cases hasc : Infra.isASCIIString domain = true
     · simp only [hasc, ↓reduceDIte]
       by_cases hemp : ((Infra.asciiLowercase (⟨domain, hasc⟩ : Infra.ASCIIString)).val == "") = true
       · simp only [hemp, ↓reduceDIte]
       · have hempf : ((Infra.asciiLowercase (⟨domain, hasc⟩ : Infra.ASCIIString)).val == "") = false :=
           Bool.eq_false_iff.mpr hemp
         simp only [hempf, Bool.false_eq_true, ↓reduceDIte]
         by_cases hforb : (Infra.asciiLowercase (⟨domain, hasc⟩ : Infra.ASCIIString)).toList.any isForbiddenDomainCodePoint = true
         · simp only [hforb, ↓reduceIte]
         · have hforbf : (Infra.asciiLowercase (⟨domain, hasc⟩ : Infra.ASCIIString)).toList.any isForbiddenDomainCodePoint = false :=
             Bool.eq_false_iff.mpr hforb
           simp only [hforbf, Bool.false_eq_true, ↓reduceIte]
     · have hascf : Infra.isASCIIString domain = false := Bool.eq_false_iff.mpr hasc
       simp only [hascf, Bool.false_eq_true, ↓reduceDIte]
       cases hr : domainParserToASCII domain false with
       | none => simp [parseM_run_bind, parseM_run_fail]
       | some res =>
           simp only [parseM_run_bind, parseM_run_pure, parseM_run_dite, parseM_run_ite, parseM_run_fail]
           by_cases hemp : (res.val == "") = true
           · simp only [hemp, ↓reduceDIte]
           · have hempf : (res.val == "") = false := Bool.eq_false_iff.mpr hemp
             simp only [hempf, Bool.false_eq_true, ↓reduceDIte]
             by_cases hforb : res.toList.any isForbiddenDomainCodePoint = true
             · simp only [hforb, ↓reduceIte]
             · have hforbf : res.toList.any isForbiddenDomainCodePoint = false := Bool.eq_false_iff.mpr hforb
               simp only [hforbf, Bool.false_eq_true, ↓reduceIte])

private theorem domainParser_strict_iff (domain : String) :
    (∃ r : Domain, domainParser domain false = ⟨some r, []⟩) ↔
      (∃ r : Domain, domainParserToASCII domain true = some ⟨r.val, r.valid⟩) := by
  simp only [domainParser_false_eq_clean, domainParserFalseClean]
  constructor
  · rintro ⟨r, h⟩
    cases hst : domainParserToASCII domain true with
    | none =>
        exfalso
        simp only [hst, Option.isNone_none, ↓reduceIte] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h <;> cases h
    | some sr => exact ⟨⟨sr.val, sr.property⟩, rfl⟩
  · rintro ⟨r, hst⟩
    have hv := domainParserToASCII_strict_valid domain r hst
    have hne : (r.val.val == "") = false := beq_false_of_ne (bne_iff_ne.mp r.valid)
    have hforb : r.val.toList.any isForbiddenDomainCodePoint = false := by
      cases hb : r.val.toList.any isForbiddenDomainCodePoint
      · rfl
      · exfalso
        rcases List.any_eq_true.mp hb with ⟨c, hcm, hfc⟩
        have := hv c (by simpa [Infra.ASCIIString.toList] using hcm)
        simp [hfc] at this
    rw [hst]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    by_cases hasc : isASCIIString domain = true
    · have hlow : Infra.asciiLowercase (⟨domain, hasc⟩ : Infra.ASCIIString) = r.val :=
        Infra.ASCIIString.ext (by rw [Infra.asciiLowercase_asciiString_val]; exact (domainParserToASCII_strict_ascii_eq_lower domain r hasc hst).symm)
      simp only [hasc, ↓reduceDIte, hlow, hne, hforb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨r, rfl⟩
    · have hfalse : isASCIIString domain = false := Bool.eq_false_iff.mpr hasc
      have hrel := domainParserToASCII_strict_implies_relaxed domain r hst
      simp only [hfalse, Bool.false_eq_true, ↓reduceDIte, hrel, hne, hforb, ↓reduceIte]
      exact ⟨r, rfl⟩

private theorem domainParser_strict_sound (domain : String) (r : Domain)
    (hst : domainParserToASCII domain true = some ⟨r.val, r.valid⟩) :
    domainParser domain false = ⟨some r, []⟩ := by
  rw [domainParser_false_eq_clean]
  unfold domainParserFalseClean
  have hv := domainParserToASCII_strict_valid domain r hst
  have hne : (r.val.val == "") = false := beq_false_of_ne (bne_iff_ne.mp r.valid)
  have hforb : r.val.toList.any isForbiddenDomainCodePoint = false := by
    cases hb : r.val.toList.any isForbiddenDomainCodePoint
    · rfl
    · exfalso
      rcases List.any_eq_true.mp hb with ⟨c, hcm, hfc⟩
      have := hv c (by simpa [Infra.ASCIIString.toList] using hcm)
      simp [hfc] at this
  rw [hst]
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  by_cases hasc : isASCIIString domain = true
  · have hlow : Infra.asciiLowercase (⟨domain, hasc⟩ : Infra.ASCIIString) = r.val :=
      Infra.ASCIIString.ext (by rw [Infra.asciiLowercase_asciiString_val]; exact (domainParserToASCII_strict_ascii_eq_lower domain r hasc hst).symm)
    simp only [hasc, ↓reduceDIte, hlow, hne, hforb, Bool.false_eq_true, ↓reduceIte]
  · have hfalse : isASCIIString domain = false := Bool.eq_false_iff.mpr hasc
    have hrel := domainParserToASCII_strict_implies_relaxed domain r hst
    simp only [hfalse, Bool.false_eq_true, ↓reduceDIte, hrel, hne, hforb, ↓reduceIte]

private theorem asciiLowerChar_of_digit_or_dot {c x : Char}
    (hx : isASCIIDigit x = true ∨ x = '.') (h : asciiLowerChar c = x) : c = x := by
  unfold asciiLowerChar Infra.asciiLowerChar at h
  split at h
  · next hup =>
    exfalso
    simp only [Bikeshed2Lean.CharLike.toNat_char, Bikeshed2Lean.CharLike.ofNat_char,
      Bool.and_eq_true, decide_eq_true_eq] at hup h
    have hx_nat : x.toNat ≤ 0x39 := by
      rcases hx with hd | rfl
      · simp only [isASCIIDigit, Infra.isASCIIDigit, Bikeshed2Lean.CharLike.toNat_char,
          Bool.and_eq_true, decide_eq_true_eq] at hd; omega
      · decide
    have hc_lt : c.toNat + 32 < 0xD800 := by omega
    have hn := congrArg Char.toNat h
    rw [char_ofNat_toNat_lt (Or.inl hc_lt)] at hn
    omega
  · exact h

private theorem asciiLowercase_eq_ipv4_imp {s : String} {v4 : ValidIPv4AddressParseTree}
    (h : asciiLowercase s = v4.render) : s = v4.render := by
  have hlist : s.toList.map asciiLowerChar = v4.renderList := by
    have := congrArg String.toList h
    simpa [asciiLowercase, Infra.asciiLowercase, ValidIPv4AddressParseTree.render] using this
  have hall : ∀ x ∈ v4.renderList, isASCIIDigit x = true ∨ x = '.' := by
    intro x hx
    have hrl : v4.renderList = v4.firstPart.chars ++ '.' :: v4.secondPart.chars ++ '.' :: v4.thirdPart.chars ++ '.' :: v4.fourthPart.chars := by
      simp [ValidIPv4AddressParseTree.renderList, List.append_assoc]
    rw [hrl] at hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with ((h1 | rfl | h2) | rfl | h3) | rfl | h4
    · exact Or.inl (List.all_eq_true.mp (isValidIPv4PartList_all_digits v4.firstPart.valid).2.1 x h1)
    · exact Or.inr rfl
    · exact Or.inl (List.all_eq_true.mp (isValidIPv4PartList_all_digits v4.secondPart.valid).2.1 x h2)
    · exact Or.inr rfl
    · exact Or.inl (List.all_eq_true.mp (isValidIPv4PartList_all_digits v4.thirdPart.valid).2.1 x h3)
    · exact Or.inr rfl
    · exact Or.inl (List.all_eq_true.mp (isValidIPv4PartList_all_digits v4.fourthPart.valid).2.1 x h4)
  apply String.ext
  have : ∀ (l₁ l₂ : List Char), (∀ x ∈ l₂, isASCIIDigit x = true ∨ x = '.') →
      l₁.map asciiLowerChar = l₂ → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ _ hm; cases l₂ <;> simp_all
    | cons c cs ih =>
        intro l₂ hall2 hm
        cases l₂ with
        | nil => simp at hm
        | cons x xs =>
            simp only [List.map_cons, List.cons.injEq] at hm
            rcases hm with ⟨hm1, hm2⟩
            have hcx := asciiLowerChar_of_digit_or_dot (hall2 x (by simp)) hm1
            subst hcx
            exact congrArg (c :: ·) (ih xs (fun y hy => hall2 y (by simp [hy])) hm2)
  simpa [ValidIPv4AddressParseTree.render] using this s.toList v4.renderList hall hlist

private theorem dropLast_append_of_getLast?_eq {α : Type} :
    ∀ {xs : List α} {a : α}, xs.getLast? = some a → xs.dropLast ++ [a] = xs
  | [], _, h => by simp at h
  | [x], a, h => by simp at h; subst h; rfl
  | x :: y :: rest, a, h => by
      simp only [List.getLast?_cons_cons] at h
      simp [List.dropLast, dropLast_append_of_getLast?_eq h]

private theorem startsWith_lbracket_iff (s : String) :
    s.startsWith "[" = true ↔ ∃ rest, s.toList = '[' :: rest := by
  rw [String.startsWith_string_iff]
  constructor
  · rintro ⟨rest, h⟩; exact ⟨rest, by simpa using h.symm⟩
  · rintro ⟨rest, h⟩; exact ⟨rest, by simpa using h.symm⟩

private theorem endsWith_rbracket_iff (s : String) :
    s.endsWith "]" = true ↔ s.toList.getLast? = some ']' := by
  rw [← String.endsWith_toSlice, String.Slice.endsWith_string_iff, String.copy_toSlice]
  have hrb : ("]" : String).toList = [']'] := rfl
  rw [hrb]
  constructor
  · rintro ⟨pre, h⟩
    rw [← h]
    exact List.getLast?_concat
  · intro h
    cases hcs : s.toList with
    | nil => simp [hcs] at h
    | cons x xs =>
        rw [hcs] at h
        refine ⟨(x :: xs).dropLast, ?_⟩
        exact dropLast_append_of_getLast?_eq h

private def hostParserClean (input : String) (isOpaque : Bool) : ParseOutcome Host :=
  if input.startsWith "[" then
    if !input.endsWith "]" then
      ⟨none, [.ipv6Unclosed]⟩
    else
      let pRes := ipv6Parser (String.ofList ((input.toList.drop 1).dropLast))
      ⟨pRes.value.map Host.ipv6Address, pRes.errors⟩
  else if isOpaque then
    opaqueHostParser input
  else
    let errs0 : List ValidationError := if hasPercentEncodedByte input then [.domainPercentEncoded] else []
    let domain := utf8DecodeWithoutBOM (percentDecodeString input)
    let pRes3 := domainParser domain false
    let errs1 := errs0 ++ pRes3.errors
    match pRes3.value with
    | none => ⟨none, errs1⟩
    | some asciiDomain =>
        if endsInNumber asciiDomain.val asciiDomain.nonEmpty_isIdentical then
          let errs2 := if !isASCIIString input then errs1 ++ [.ipv4NonASCIIInput] else errs1
          let pRes4 := ipv4Parser asciiDomain.val
          ⟨pRes4.value.map Host.ipv4Address, errs2 ++ pRes4.errors⟩
        else
          ⟨some (.domain asciiDomain), errs1⟩

private theorem hostParser_eq_clean (input : String) (isOpaque : Bool) :
    hostParser input isOpaque = hostParserClean input isOpaque := by
  unfold hostParser Bikeshed2Lean.runParseM hostParserClean
  dsimp only
  simp only [parseM_run_bind, parseM_run_ite, parseM_run_recordError, parseM_run_recordErrors,
    parseM_run_fail, Bikeshed2Lean.isIdentical]
  by_cases hsw : input.startsWith "[" = true
  · simp only [hsw, ↓reduceIte]
    by_cases hew : input.endsWith "]" = true
    · simp only [hew, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        String.toList_ofList]
      cases (ipv6Parser (String.ofList ((input.toList.drop 1).dropLast))).value <;> rfl
    · have hewf : input.endsWith "]" = false := Bool.eq_false_iff.mpr hew
      simp [hewf]
  · have hswf : input.startsWith "[" = false := Bool.eq_false_iff.mpr hsw
    simp only [hswf, Bool.false_eq_true, ↓reduceIte]
    by_cases hopq : isOpaque = true
    · subst hopq
      simp only [beq_self_eq_true, ↓reduceIte, List.nil_append]
      cases hr : opaqueHostParser input with
      | mk val errs =>
          cases val <;> simp
    · have hopqf : isOpaque = false := Bool.eq_false_iff.mpr hopq
      subst hopqf
      simp only [show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hpct : hasPercentEncodedByte input = true <;>
        (simp only [hpct, Bool.false_eq_true, ↓reduceIte, List.nil_append]
         cases (domainParser (utf8DecodeWithoutBOM (percentDecodeString input)) false).value with
         | none => rfl
         | some asciiDomain =>
             dsimp only
             by_cases hend : endsInNumber asciiDomain.val asciiDomain.nonEmpty_isIdentical = true
             · simp only [hend, ↓reduceIte, parseM_run_bind, parseM_run_ite,
                 parseM_run_recordError, parseM_run_recordErrors]
               by_cases hasc : Infra.isASCIIString input = true
               · simp only [hasc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                 cases (ipv4Parser asciiDomain.val).value
                 · simp only [utf8DecodeWithoutBOM]; rfl
                 · simp [utf8DecodeWithoutBOM]
               · simp only [hasc, Bool.not_false, ↓reduceIte]
                 cases (ipv4Parser asciiDomain.val).value
                 · simp only [utf8DecodeWithoutBOM]; rfl
                 · simp [utf8DecodeWithoutBOM]
             · simp only [hend, Bool.false_eq_true, ↓reduceIte, parseM_run_pure])

theorem hostGrammar_sound (d : ValidHostParseTree) :
    hostParser_patched (ValidHostParseTree.render d) false = ⟨some (evalHostGrammar d), []⟩ := by
  unfold hostParser_patched
  rw [hostParser_eq_clean]
  unfold hostParserClean
  cases d with
  | ipv6 v6 =>
      simp only [ValidHostParseTree.render, evalHostGrammar]
      have hrl : ("[" ++ v6.render ++ "]").toList = ('[' :: v6.render.toList) ++ [']'] := by
        simp [String.toList_append]
      have hsw : ("[" ++ v6.render ++ "]").startsWith "[" = true :=
        (startsWith_lbracket_iff _).mpr ⟨v6.render.toList ++ [']'], by simp [String.toList_append]⟩
      have hew : ("[" ++ v6.render ++ "]").endsWith "]" = true := by
        rw [endsWith_rbracket_iff, hrl]
        exact List.getLast?_concat
      simp only [hsw, hew, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [hrl, List.cons_append, List.drop_succ_cons, List.drop_zero, List.dropLast_concat]
      have hstr : String.ofList v6.render.toList = v6.render := String.ofList_toList
      rw [hstr, ipv6Grammar_sound v6]
      rfl
  | ipv4 v4 =>
      simp only [ValidHostParseTree.render, evalHostGrammar]
      have hne_lb : ∀ rest, v4.render.toList ≠ '[' :: rest := by
        intro rest he
        have := v4.head_ne_lbracket
        rw [he] at this
        exact this rfl
      have hnsw : v4.render.startsWith "[" = false := by
        apply Bool.eq_false_iff.mpr
        intro hsw
        rcases (startsWith_lbracket_iff _).mp hsw with ⟨rest, he⟩
        exact hne_lb rest he
      simp only [hnsw, Bool.false_eq_true, ↓reduceIte]
      have hno_pct : hasPercentEncodedByte v4.render = false :=
        hasPercentEncodedByte_false_of_no_pct v4.no_pct_char
      have hdom_eq : utf8DecodeWithoutBOM (percentDecodeString v4.render) = v4.render :=
        utf8DecodeWithoutBOM_percentDecode_of_no_pct hno_pct
      rcases domainParserToASCII_strict_ipv4 v4.render v4.isValidIPv4String with ⟨r, hst, hrval⟩
      have hr_eq : r = ⟨⟨v4.render, v4.isASCIIString⟩, bne_iff_ne.mpr v4.render_ne_empty⟩ := by
        cases r with | mk rv hne =>
        have hv : rv = ⟨v4.render, v4.isASCIIString⟩ := Infra.ASCIIString.ext hrval
        subst hv; rfl
      subst hr_eq
      have hdp := domainParser_strict_sound v4.render ⟨⟨v4.render, v4.isASCIIString⟩, bne_iff_ne.mpr v4.render_ne_empty⟩ hst
      simp only [hno_pct, Bool.false_eq_true, ↓reduceIte, hdom_eq, hdp, List.nil_append,
        v4.endsInNumber_true, v4.isASCIIString, Bool.not_true, ipv4Grammar_sound v4]
      rfl
  | domain dom =>
      simp only [ValidHostParseTree.render, evalHostGrammar]
      have hdelim := domainParserToASCII_strict_no_delimiters dom.raw dom.asciiDomain dom.strictValid
      have hne_lb : ∀ rest, dom.raw.toList ≠ '[' :: rest := by
        intro rest he
        have hmem : '[' ∈ dom.raw.toList := by rw [he]; simp
        have hd := hdelim '[' hmem
        simp [isURLHostDelimiter] at hd
      have hno_pct : hasPercentEncodedByte dom.raw = false := by
        apply hasPercentEncodedByte_false_of_no_pct
        intro hmem
        have hd := hdelim '%' hmem
        simp [isURLHostDelimiter] at hd
      have hdom_st : domainParserToASCII (utf8DecodeWithoutBOM (percentDecodeString dom.raw)) true = some ⟨dom.asciiDomain.val, dom.asciiDomain.valid⟩ := by
        rw [utf8DecodeWithoutBOM_percentDecode_of_no_pct hno_pct]
        exact dom.strictValid
      have hdp := domainParser_strict_sound (utf8DecodeWithoutBOM (percentDecodeString dom.raw)) dom.asciiDomain hdom_st
      have hnsw : dom.raw.startsWith "[" = false := by
        apply Bool.eq_false_iff.mpr
        intro hsw
        rcases (startsWith_lbracket_iff _).mp hsw with ⟨rest, he⟩
        exact hne_lb rest he
      simp only [hnsw, Bool.false_eq_true, ↓reduceIte, hno_pct, hdp, List.nil_append,
        dom.doesNotEndInNumber]

theorem hostGrammar_complete {inp : String} {h : Host}
    (hp : hostParser_patched inp false = ⟨some h, []⟩) :
    ∃ d : ValidHostParseTree, ValidHostParseTree.render d = inp ∧ evalHostGrammar d = h := by
  unfold hostParser_patched at hp
  rw [hostParser_eq_clean] at hp
  unfold hostParserClean at hp
  dsimp only at hp
  by_cases hsw : inp.startsWith "[" = true
  · rcases (startsWith_lbracket_iff inp).mp hsw with ⟨rest, heq⟩
    simp only [hsw, ↓reduceIte] at hp
    by_cases hew : inp.endsWith "]" = true
    · have hlast : rest.getLast? = some ']' := by
        have hgl := (endsWith_rbracket_iff inp).mp hew
        rw [heq] at hgl
        cases hrest : rest with
        | nil => simp [hrest] at hgl
        | cons _ _ => simpa [hrest] using hgl
      simp only [hew, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heq,
        List.drop_succ_cons, List.drop_zero] at hp
      rcases hipv6 : (ipv6Parser (String.ofList rest.dropLast)).1 with _ | addr
      · simp [hipv6] at hp
      · have herr : (ipv6Parser (String.ofList rest.dropLast)).2 = [] := by
          rw [hipv6] at hp; exact (Bikeshed2Lean.ParseOutcome.mk.inj hp).2
        have hp6 : ipv6Parser (String.ofList rest.dropLast) = ⟨some addr, []⟩ := by
          cases hr : ipv6Parser (String.ofList rest.dropLast) with
          | mk v e =>
              simp only [hr] at hipv6 herr
              rw [hipv6, herr]
        rcases ipv6Grammar_complete hp6 with ⟨v6, hrender, rfl⟩
        rw [hipv6] at hp
        simp only [Option.map_some, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
        rcases hp with ⟨rfl, _⟩
        have hdrop : rest.dropLast ++ [']'] = rest := dropLast_append_of_getLast?_eq hlast
        refine ⟨.ipv6 v6, ?_, rfl⟩
        simp only [ValidHostParseTree.render]
        apply String.ext
        rw [String.toList_append, String.toList_append, hrender, heq]
        simpa [List.append_assoc] using congrArg ('[' :: ·) hdrop
    · have hewf : inp.endsWith "]" = false := Bool.eq_false_iff.mpr hew
      simp only [hewf, Bool.not_false, ↓reduceIte] at hp
      cases hp
  · have hnsw : inp.startsWith "[" = false := Bool.eq_false_iff.mpr hsw
    simp only [hnsw, Bool.false_eq_true, ↓reduceIte] at hp
    have herr1_nil : hasPercentEncodedByte inp = false := by
      by_cases hpct : hasPercentEncodedByte inp = true
      · exfalso
        simp only [hpct, ↓reduceIte] at hp
        split at hp
        · cases hp
        · split at hp
          · split at hp <;> simp at hp
          · simp at hp
      · exact Bool.eq_false_iff.mpr hpct
    simp only [herr1_nil, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hp
    let domain := utf8DecodeWithoutBOM (percentDecodeString inp)
    cases hdom : domainParser (utf8DecodeWithoutBOM (percentDecodeString inp)) false with
    | mk domVal domErrs =>
        rw [hdom] at hp
        change domainParser domain false = ⟨domVal, domErrs⟩ at hdom
        cases domVal with
        | none => simp at hp
        | some asciiDomain =>
            have hdom_err : domErrs = [] := by
              by_cases hend0 : endsInNumber asciiDomain.val asciiDomain.nonEmpty_isIdentical = true
              · simp only [hend0, ↓reduceIte, Bikeshed2Lean.ParseOutcome.mk.injEq] at hp
                have h1 := (List.append_eq_nil_iff.mp hp.2).1
                split at h1
                · exact False.elim (List.append_ne_nil_of_right_ne_nil _ (by simp) h1)
                · exact h1
              · have hend0_f : endsInNumber asciiDomain.val asciiDomain.nonEmpty_isIdentical = false := Bool.eq_false_iff.mpr hend0
                simp only [hend0_f, Bool.false_eq_true, ↓reduceIte, Bikeshed2Lean.ParseOutcome.mk.injEq] at hp
                exact hp.2
            have hdom_eq : domainParser domain false = ⟨some asciiDomain, []⟩ := by
              rw [hdom, hdom_err]
            rcases (domainParser_strict_iff domain).mp ⟨asciiDomain, hdom_eq⟩ with ⟨strictAscii, hstrict⟩
            have hascii_eq : asciiDomain = strictAscii := by
              have hs := domainParser_strict_sound domain strictAscii hstrict
              rw [hdom_eq] at hs
              exact Option.some.inj (Bikeshed2Lean.ParseOutcome.mk.inj hs).1
            subst hascii_eq
            have hdom_eq_inp : domain = inp :=
              utf8DecodeWithoutBOM_percentDecode_of_no_pct herr1_nil
            have hinp_st : domainParserToASCII inp true = some ⟨asciiDomain.val, asciiDomain.valid⟩ := by
              rw [← hdom_eq_inp]; exact hstrict
            dsimp only at hp
            by_cases hend : endsInNumber asciiDomain.val asciiDomain.nonEmpty_isIdentical = true
            · simp only [hend, ↓reduceIte] at hp
              have hasc_inp : isASCIIString inp = true := by
                by_cases ha : isASCIIString inp = true
                · exact ha
                · exfalso
                  have hb : (!isASCIIString inp) = true := by simp [ha]
                  simp only [hb, ↓reduceIte] at hp
                  exact List.append_ne_nil_of_left_ne_nil
                    (List.append_ne_nil_of_right_ne_nil _ (by simp)) _ (Bikeshed2Lean.ParseOutcome.mk.inj hp).2
              simp only [hasc_inp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
              rcases hv4 : (ipv4Parser asciiDomain.val).value with _ | ipVal
              · simp [hv4] at hp
              · have hv4_err : (ipv4Parser asciiDomain.val).errors = [] := by
                  rw [hv4] at hp
                  exact List.append_eq_nil_iff.mp (Bikeshed2Lean.ParseOutcome.mk.inj hp).2 |>.2
                have hv4_eq : ipv4Parser asciiDomain.val = ⟨some ipVal, []⟩ := by
                  cases hr : ipv4Parser asciiDomain.val with
                  | mk v e =>
                      rw [hr] at hv4 hv4_err
                      simp only at hv4 hv4_err
                      rw [hv4, hv4_err]
                rcases ipv4Grammar_complete hv4_eq with ⟨v4, hv4_render, hv4_eval⟩
                rw [hv4] at hp
                simp only [Option.map_some, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
                rcases hp with ⟨rfl, _⟩
                have hlower : asciiDomain.val.val = asciiLowercase inp := by
                  rw [← hdom_eq_inp]
                  exact domainParserToASCII_strict_ascii_eq_lower domain asciiDomain (by rwa [hdom_eq_inp]) hstrict
                have hinp_eq : inp = v4.render := asciiLowercase_eq_ipv4_imp (hlower.symm.trans hv4_render.symm)
                exact ⟨.ipv4 v4, hinp_eq.symm, by simp [evalHostGrammar, hv4_eval]⟩
            · have hend_f : endsInNumber asciiDomain.val asciiDomain.nonEmpty_isIdentical = false := Bool.eq_false_iff.mpr hend
              simp only [hend_f, Bool.false_eq_true, ↓reduceIte,
                Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
              rcases hp with ⟨rfl, _⟩
              exact ⟨.domain ⟨inp, asciiDomain, hinp_st, hend_f⟩, rfl, rfl⟩

theorem hostParser_valid_iff (inp : String) (h : Host) :
    hostParser_patched inp false = ⟨some h, []⟩ ↔
      ∃ d : ValidHostParseTree, ValidHostParseTree.render d = inp ∧ evalHostGrammar d = h := by
  constructor
  · exact hostGrammar_complete
  · rintro ⟨d, rfl, rfl⟩
    exact hostGrammar_sound d

theorem hostGrammar_unique {d₁ d₂ : ValidHostParseTree}
    (h : ValidHostParseTree.render d₁ = ValidHostParseTree.render d₂) : d₁ = d₂ := by
  have dom_no_lb : ∀ (dom : ValidDomainParseTree), '[' ∉ dom.raw.toList := by
    intro dom hm
    have := domainParserToASCII_strict_no_delimiters dom.raw dom.asciiDomain dom.strictValid '[' hm
    simp [isURLHostDelimiter] at this
  cases d₁ with
  | domain dom1 =>
      cases d₂ with
      | domain dom2 =>
          simp only [ValidHostParseTree.render] at h
          have ha : dom1.asciiDomain = dom2.asciiDomain := by
            have h1 := dom1.strictValid
            have h2 := dom2.strictValid
            rw [h, h2] at h1
            have hv : dom1.asciiDomain.val = dom2.asciiDomain.val :=
              (congrArg Subtype.val (Option.some.inj h1)).symm
            cases hd1 : dom1.asciiDomain with | mk v1 p1 =>
            cases hd2 : dom2.asciiDomain with | mk v2 p2 =>
            rw [hd1, hd2] at hv; dsimp at hv; subst hv; rfl
          cases dom1; cases dom2; simp at h ha; subst h; subst ha; rfl
      | ipv4 v4 =>
          exfalso
          simp only [ValidHostParseTree.render] at h
          have h1 := dom1.strictValid
          rcases domainParserToASCII_strict_ipv4 v4.render v4.isValidIPv4String with ⟨r, h2, hrval⟩
          rw [h, h2] at h1
          have ha : r = dom1.asciiDomain := by
            have hv : r.val = dom1.asciiDomain.val := congrArg Subtype.val (Option.some.inj h1)
            cases hr : r with | mk v1 p1 =>
            cases hd1 : dom1.asciiDomain with | mk v2 p2 =>
            rw [hr, hd1] at hv; dsimp at hv; subst hv; rfl
          subst ha
          have hr_eq : dom1.asciiDomain = ⟨⟨v4.render, v4.isASCIIString⟩, bne_iff_ne.mpr v4.render_ne_empty⟩ := by
            cases hdom : dom1.asciiDomain with | mk rv hne =>
            rw [hdom] at hrval
            have hv : rv = ⟨v4.render, v4.isASCIIString⟩ := Infra.ASCIIString.ext hrval
            subst hv; rfl
          have he := v4.endsInNumber_true
          have hno := dom1.doesNotEndInNumber
          rw [hr_eq] at hno
          rw [hno] at he
          cases he
      | ipv6 v6 =>
          exfalso
          simp only [ValidHostParseTree.render] at h
          have hm : '[' ∈ dom1.raw.toList := by rw [h]; simp [String.toList_append]
          exact dom_no_lb dom1 hm
  | ipv4 v1 =>
      cases d₂ with
      | domain dom2 =>
          exfalso
          simp only [ValidHostParseTree.render] at h
          have h1 := dom2.strictValid
          rcases domainParserToASCII_strict_ipv4 v1.render v1.isValidIPv4String with ⟨r, h2, hrval⟩
          rw [← h, h2] at h1
          have ha : r = dom2.asciiDomain := by
            have hv : r.val = dom2.asciiDomain.val := congrArg Subtype.val (Option.some.inj h1)
            cases hr : r with | mk v1 p1 =>
            cases hd2 : dom2.asciiDomain with | mk v2 p2 =>
            rw [hr, hd2] at hv; dsimp at hv; subst hv; rfl
          subst ha
          have hr_eq : dom2.asciiDomain = ⟨⟨v1.render, v1.isASCIIString⟩, bne_iff_ne.mpr v1.render_ne_empty⟩ := by
            cases hdom : dom2.asciiDomain with | mk rv hne =>
            rw [hdom] at hrval
            have hv : rv = ⟨v1.render, v1.isASCIIString⟩ := Infra.ASCIIString.ext hrval
            subst hv; rfl
          have he := v1.endsInNumber_true
          have hno := dom2.doesNotEndInNumber
          rw [hr_eq] at hno
          rw [hno] at he
          cases he
      | ipv4 v2 =>
          simp only [ValidHostParseTree.render] at h
          exact congrArg ValidHostParseTree.ipv4 (ValidIPv4AddressParseTree.render_injective h)
      | ipv6 v6 =>
          exfalso
          simp only [ValidHostParseTree.render] at h
          have := v1.head_ne_lbracket
          rw [h] at this
          simp [String.toList_append] at this
  | ipv6 v1 =>
      cases d₂ with
      | domain dom2 =>
          exfalso
          simp only [ValidHostParseTree.render] at h
          have hm : '[' ∈ dom2.raw.toList := by rw [← h]; simp [String.toList_append]
          exact dom_no_lb dom2 hm
      | ipv4 v2 =>
          exfalso
          simp only [ValidHostParseTree.render] at h
          have := v2.head_ne_lbracket
          rw [← h] at this
          simp [String.toList_append] at this
      | ipv6 v2 =>
          simp only [ValidHostParseTree.render] at h
          have hlist : v1.render.toList = v2.render.toList := by
            have := congrArg String.toList h
            simp only [String.toList_append] at this
            have h1 := List.append_cancel_left (by simpa [List.append_assoc] using this : ['['] ++ (v1.render.toList ++ [']']) = ['['] ++ (v2.render.toList ++ [']']))
            exact List.append_cancel_right h1
          exact congrArg ValidHostParseTree.ipv6 (ValidIPv6AddressParseTree.render_injective (String.ext hlist))

private def checkURLUnitsErrors : List Char → List ValidationError
  | [] => []
  | c :: rest =>
      let e1 := if !isURLCodePoint c && c != '%' then [.invalidURLUnit] else []
      let e2 :=
        if c == '%' then
          match rest with
          | h1 :: h2 :: _ => if isASCIIHexDigit h1 && isASCIIHexDigit h2 then [] else [.invalidURLUnit]
          | _ => [.invalidURLUnit]
        else []
      e1 ++ e2 ++ checkURLUnitsErrors rest

private theorem opaqueHostUnitsErrors_eq_nil_iff (cs : List Char) :
    opaqueHostUnitsErrors cs = [] ↔ checkURLUnitsErrors cs = [] := by
  induction cs with
  | nil => simp [opaqueHostUnitsErrors, hasNonURLUnitChar, hasInvalidPctUnit, checkURLUnitsErrors]
  | cons c rest ih =>
      simp only [opaqueHostUnitsErrors, hasNonURLUnitChar, hasInvalidPctUnit, checkURLUnitsErrors]
      by_cases h1 : (!isURLCodePoint c && c != '%') = true
      · simp [h1]
      · have h1f : (!isURLCodePoint c && c != '%') = false := Bool.eq_false_iff.mpr h1
        by_cases hc : c = '%'
        · subst hc
          cases rest with
          | nil => simp
          | cons a tl =>
            cases tl with
            | nil => simp
            | cons b bs =>
              by_cases hx : (isASCIIHexDigit a && isASCIIHexDigit b) = true
              · simp only [h1f, Bool.false_or, beq_self_eq_true, ↓reduceIte, hx, Bool.not_true]
                simpa [opaqueHostUnitsErrors, List.append_eq_nil_iff] using ih
              · have hxf : (isASCIIHexDigit a && isASCIIHexDigit b) = false := Bool.eq_false_iff.mpr hx
                simp [hxf]
        · have hcf : (c == '%') = false := beq_false_of_ne hc
          simp only [h1f, Bool.false_or, hcf, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          simpa [opaqueHostUnitsErrors, List.append_eq_nil_iff] using ih

private theorem checkURLUnitsErrors_tail {c : Char} {rest : List Char}
    (h : checkURLUnitsErrors (c :: rest) = []) : checkURLUnitsErrors rest = [] := by
  unfold checkURLUnitsErrors at h
  exact (List.append_eq_nil_iff.mp h).2

private theorem checkURLUnitsErrors_of_validUnits (us : List URLUnit)
    (hv : ∀ u ∈ us, u.isValid isForbiddenHostCodePoint = true) :
    (renderURLUnitsList us).any isForbiddenHostCodePoint = false ∧
    checkURLUnitsErrors (renderURLUnitsList us) = [] := by
  induction us with
  | nil => simp [renderURLUnitsList, checkURLUnitsErrors]
  | cons u rest ih =>
      have hu := hv u (by simp)
      have hih := ih (fun x hx => hv x (by simp [hx]))
      have hih1 : (rest.flatMap URLUnit.renderList).any isForbiddenHostCodePoint = false := hih.1
      have hih2 : checkURLUnitsErrors (rest.flatMap URLUnit.renderList) = [] := hih.2
      cases u with
      | codePoint c =>
          simp only [URLUnit.isValid, Bool.and_eq_true, Bool.not_eq_true'] at hu
          have hne_pct : c ≠ '%' := by intro he; subst he; simp [urlUnit_pct_not_urlCodePoint] at hu
          have hbeq : (c == '%') = false := beq_false_of_ne hne_pct
          simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList, List.cons_append,
            List.nil_append, List.any_cons, hu.2, hih1, Bool.false_or, true_and]
          unfold checkURLUnitsErrors
          simp only [hu.1, Bool.not_true, hbeq, Bool.false_eq_true, Bool.false_and, ↓reduceIte, List.nil_append]
          exact hih2
      | percentEncodedByte h1 h2 =>
          simp only [URLUnit.isValid, Bool.and_eq_true, Bool.not_eq_true'] at hu
          have hfb1 : isForbiddenHostCodePoint '%' = false := by decide
          have hfb2 : isForbiddenHostCodePoint h1 = false := hu.1.2
          have hfb3 : isForbiddenHostCodePoint h2 = false := hu.2
          have hx1 : isASCIIHexDigit h1 = true := hu.1.1.1.1
          have hx2 : isASCIIHexDigit h2 = true := hu.1.1.1.2
          simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList, List.cons_append,
            List.nil_append, List.any_cons, hfb1, hfb2, hfb3, hih1, Bool.false_or, true_and]
          unfold checkURLUnitsErrors
          simp only [urlUnit_pct_not_urlCodePoint, Bool.not_false, bne_self_eq_false, Bool.and_false,
            Bool.false_eq_true, beq_self_eq_true, Bool.true_and, ↓reduceIte, hx1, hx2]
          have hc1 : isURLCodePoint h1 = true := by
            simp only [isASCIIHexDigit, Infra.isASCIIHexDigit, Infra.isASCIIUpperHexDigit,
              Infra.isASCIILowerHexDigit, Infra.isASCIIDigit, Bikeshed2Lean.CharLike.toNat_char,
              Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx1
            rcases hx1 with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) <;>
              simp [isURLCodePoint, Infra.isASCIIAlphanumeric, Infra.isASCIIAlpha,
                Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha, Infra.isASCIIDigit] <;> omega
          have hc2 : isURLCodePoint h2 = true := by
            simp only [isASCIIHexDigit, Infra.isASCIIHexDigit, Infra.isASCIIUpperHexDigit,
              Infra.isASCIILowerHexDigit, Infra.isASCIIDigit, Bikeshed2Lean.CharLike.toNat_char,
              Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx2
            rcases hx2 with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩) <;>
              simp [isURLCodePoint, Infra.isASCIIAlphanumeric, Infra.isASCIIAlpha,
                Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha, Infra.isASCIIDigit] <;> omega
          have h1ne : h1 ≠ '%' := by intro he; subst he; exact absurd hx1 (by decide)
          have h2ne : h2 ≠ '%' := by intro he; subst he; exact absurd hx2 (by decide)
          unfold checkURLUnitsErrors
          simp only [hc1, Bool.not_true, beq_false_of_ne h1ne, Bool.false_eq_true, Bool.false_and, ↓reduceIte, List.nil_append]
          unfold checkURLUnitsErrors
          simp only [hc2, Bool.not_true, beq_false_of_ne h2ne, Bool.false_eq_true, Bool.false_and, ↓reduceIte, List.nil_append]
          exact hih2

private theorem parseURLUnitsList_of_no_errors (cs : List Char)
    (hno : cs.any isForbiddenHostCodePoint = false) (herr : checkURLUnitsErrors cs = []) :
    ∃ us, parseURLUnitsList isForbiddenHostCodePoint cs = some us := by
  match cs with
  | [] => exact ⟨[], rfl⟩
  | c :: rest =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hno
      rcases hno with ⟨hfc, hno_rest⟩
      have herr_rest := checkURLUnitsErrors_tail herr
      by_cases hc : c = '%'
      · subst hc
        cases rest with
        | nil =>
            unfold checkURLUnitsErrors at herr
            simp at herr
        | cons h1 rest1 =>
            cases rest1 with
            | nil =>
                unfold checkURLUnitsErrors at herr
                simp at herr
            | cons h2 tail =>
                have herr1 := checkURLUnitsErrors_tail herr
                have herr2 := checkURLUnitsErrors_tail herr1
                have herr3 := checkURLUnitsErrors_tail herr2
                simp only [List.any_cons, Bool.or_eq_false_iff] at hno_rest
                have hhex : isASCIIHexDigit h1 = true ∧ isASCIIHexDigit h2 = true := by
                  unfold checkURLUnitsErrors at herr
                  simp only [urlUnit_pct_not_urlCodePoint, Bool.not_false,
                    beq_self_eq_true, ↓reduceIte] at herr
                  have he2 := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp herr).1).2
                  split at he2
                  · next hh => exact Bool.and_eq_true _ _ |>.mp hh
                  · simp at he2
                rcases parseURLUnitsList_of_no_errors tail hno_rest.2.2 herr3 with ⟨ts, hts⟩
                rw [parseURLUnitsList_pct]
                simp only [hhex.1, hhex.2, hfc, hno_rest.1, hno_rest.2.1, Bool.not_false, Bool.and_self,
                  ↓reduceIte, hts, Option.map_some]
                exact ⟨.percentEncodedByte h1 h2 :: ts, rfl⟩
      · have hcp : isURLCodePoint c = true := by
          unfold checkURLUnitsErrors at herr
          have he1 := (List.append_eq_nil_iff.mp herr).1
          by_cases hu : isURLCodePoint c = true
          · exact hu
          · have hnb : (isURLCodePoint c == false) := by cases hb : isURLCodePoint c <;> simp_all
            simp [hu, hc] at he1
        rcases parseURLUnitsList_of_no_errors rest hno_rest herr_rest with ⟨ts, hts⟩
        rw [parseURLUnitsList_cp isForbiddenHostCodePoint hc]
        simp only [hcp, hfc, Bool.not_false, Bool.and_self, ↓reduceIte, hts, Option.map_some]
        exact ⟨.codePoint c :: ts, rfl⟩
termination_by cs.length

private theorem utf8PercentEncodeString_eq_empty_iff (s : String) (set : Char → Bool) :
    utf8PercentEncodeString s set = "" ↔ s = "" := by
  constructor
  · intro he
    have hlist : utf8PercentEncodeList set s.toList = [] := by
      have := congrArg String.toList he
      simpa [utf8PercentEncodeString] using this
    cases hs : s.toList with
    | nil => exact String.ext (by simp [hs])
    | cons c cs =>
        exfalso
        rw [hs, utf8PercentEncodeList_cons] at hlist
        have hchar_ne := (List.append_eq_nil_iff.mp hlist).1
        have hne := (utf8EncodeCharList_returns_valid_utf8_byte_ranges c).1
        cases hb : utf8EncodeCharList c with
        | nil => exact hne hb
        | cons b bs =>
            simp only [utf8PercentEncodeCharList, hb, utf8PercentEncodeBytes, List.flatMap_cons,
              utf8PercentEncodeByte] at hchar_ne
            have h1 := (List.append_eq_nil_iff.mp hchar_ne).1
            split at h1
            · simp [percentEncodeByteList] at h1
            · simp at h1
  · intro he; subst he; rfl

theorem opaqueHostGrammar_sound (d : ValidOpaqueHostParseTree) :
    hostParser_patched (ValidOpaqueHostParseTree.render d) true = ⟨some (evalOpaqueHostGrammar d), []⟩ := by
  unfold hostParser_patched
  rw [hostParser_eq_clean]
  unfold hostParserClean
  cases d with
  | ipv6 v6 =>
      simp only [ValidOpaqueHostParseTree.render, evalOpaqueHostGrammar]
      have hrl : ("[" ++ v6.render ++ "]").toList = ('[' :: v6.render.toList) ++ [']'] := by
        simp [String.toList_append]
      have hsw : ("[" ++ v6.render ++ "]").startsWith "[" = true :=
        (startsWith_lbracket_iff _).mpr ⟨v6.render.toList ++ [']'], by simp [String.toList_append]⟩
      have hew : ("[" ++ v6.render ++ "]").endsWith "]" = true := by
        rw [endsWith_rbracket_iff, hrl]; exact List.getLast?_concat
      simp only [hsw, hew, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [hrl, List.cons_append, List.drop_succ_cons, List.drop_zero, List.dropLast_concat]
      rw [show String.ofList v6.render.toList = v6.render from String.ofList_toList, ipv6Grammar_sound v6]
      rfl
  | units us hne hall =>
      simp only [ValidOpaqueHostParseTree.render, evalOpaqueHostGrammar]
      have hrl_ne : renderURLUnitsList us ≠ [] := by
        cases us with
        | nil => exact False.elim (hne rfl)
        | cons u rest =>
            cases u <;> simp [renderURLUnitsList, URLUnit.renderList]
      have hne_lb : ∀ rest, (renderURLUnits us).toList ≠ '[' :: rest := by
        intro rest he
        cases us with
        | nil => exact False.elim (hne rfl)
        | cons u tail =>
            have hu := hall u (by simp)
            cases u with
            | codePoint c =>
                simp only [renderURLUnits, renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
                  List.cons_append, List.nil_append, String.toList_ofList, List.cons.injEq] at he
                rcases he with ⟨rfl, _⟩
                simp [URLUnit.isValid, isForbiddenHostCodePoint] at hu
            | percentEncodedByte h1 h2 =>
                simp only [renderURLUnits, renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
                  List.cons_append, List.nil_append, String.toList_ofList, List.cons.injEq] at he
                cases he.1
      have hnsw : (renderURLUnits us).startsWith "[" = false := by
        apply Bool.eq_false_iff.mpr
        intro hsw
        rcases (startsWith_lbracket_iff _).mp hsw with ⟨rest, he⟩
        exact hne_lb rest he
      simp only [hnsw, Bool.false_eq_true, ↓reduceIte]
      rw [opaqueHostParser_eq_clean]
      unfold opaqueHostParserClean
      have hchk := checkURLUnitsErrors_of_validUnits us hall
      have hchk2 : opaqueHostUnitsErrors (renderURLUnitsList us) = [] :=
        (opaqueHostUnitsErrors_eq_nil_iff (renderURLUnitsList us)).mpr hchk.2
      simp only [renderURLUnits, String.toList_ofList, hchk.1, hchk2, Bool.false_eq_true, ↓reduceIte]
      have hne_enc : (utf8PercentEncodeString (String.ofList (renderURLUnitsList us)) inC0EncodeSet == "") = false := by
        apply beq_false_of_ne
        intro he
        have hs := (utf8PercentEncodeString_eq_empty_iff _ _).mp he
        have hl : renderURLUnitsList us = [] := by simpa using congrArg String.toList hs
        exact hrl_ne hl
      simp only [hne_enc, Bool.false_eq_true, ↓reduceDIte]

theorem opaqueHostGrammar_complete {inp : String} {h : Host}
    (hp : hostParser_patched inp true = ⟨some h, []⟩) :
    (inp = "" ∧ h = .empty) ∨
      ∃ d : ValidOpaqueHostParseTree, ValidOpaqueHostParseTree.render d = inp ∧ evalOpaqueHostGrammar d = h := by
  unfold hostParser_patched at hp
  rw [hostParser_eq_clean] at hp
  unfold hostParserClean at hp
  dsimp only at hp
  by_cases hsw : inp.startsWith "[" = true
  · rcases (startsWith_lbracket_iff inp).mp hsw with ⟨rest, heq⟩
    simp only [hsw, ↓reduceIte] at hp
    by_cases hew : inp.endsWith "]" = true
    · have hlast : rest.getLast? = some ']' := by
        have hgl := (endsWith_rbracket_iff inp).mp hew
        rw [heq] at hgl
        cases hrest : rest with
        | nil => simp [hrest] at hgl
        | cons _ _ => simpa [hrest] using hgl
      simp only [hew, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heq,
        List.drop_succ_cons, List.drop_zero] at hp
      rcases hipv6 : (ipv6Parser (String.ofList rest.dropLast)).1 with _ | addr
      · simp [hipv6] at hp
      · have herr : (ipv6Parser (String.ofList rest.dropLast)).2 = [] := by
          rw [hipv6] at hp; exact (Bikeshed2Lean.ParseOutcome.mk.inj hp).2
        have hp6 : ipv6Parser (String.ofList rest.dropLast) = ⟨some addr, []⟩ := by
          cases hr : ipv6Parser (String.ofList rest.dropLast) with
          | mk v e =>
              simp only [hr] at hipv6 herr
              rw [hipv6, herr]
        rcases ipv6Grammar_complete hp6 with ⟨v6, hrender, rfl⟩
        rw [hipv6] at hp
        simp only [Option.map_some, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
        rcases hp with ⟨rfl, _⟩
        have hdrop : rest.dropLast ++ [']'] = rest := dropLast_append_of_getLast?_eq hlast
        right
        refine ⟨.ipv6 v6, ?_, rfl⟩
        simp only [ValidOpaqueHostParseTree.render]
        apply String.ext
        rw [String.toList_append, String.toList_append, hrender, heq]
        simpa [List.append_assoc] using congrArg ('[' :: ·) hdrop
    · have hewf : inp.endsWith "]" = false := Bool.eq_false_iff.mpr hew
      simp only [hewf, Bool.not_false, ↓reduceIte] at hp
      cases hp
  · have hnsw : inp.startsWith "[" = false := Bool.eq_false_iff.mpr hsw
    simp only [hnsw, Bool.false_eq_true, ↓reduceIte] at hp
    rw [opaqueHostParser_eq_clean] at hp
    unfold opaqueHostParserClean at hp
    dsimp only at hp
    by_cases hfb : inp.toList.any isForbiddenHostCodePoint = true
    · simp [hfb] at hp
    · have hfb_f : inp.toList.any isForbiddenHostCodePoint = false := Bool.eq_false_iff.mpr hfb
      simp only [hfb_f, Bool.false_eq_true, ↓reduceIte] at hp
      by_cases hemp : inp = ""
      · subst hemp
        simp [utf8PercentEncodeString, utf8PercentEncodeList, utf8EncodeList, utf8PercentEncodeBytes] at hp
        left; exact ⟨rfl, hp.1.symm⟩
      · right
        have hne_enc : (utf8PercentEncodeString inp inC0EncodeSet == "") = false :=
          beq_false_of_ne (fun h0 => hemp ((utf8PercentEncodeString_eq_empty_iff inp inC0EncodeSet).mp h0))
        simp only [hne_enc, Bool.false_eq_true, ↓reduceDIte, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
        rcases hp with ⟨rfl, herr_nil⟩
        have herr_nil' := (opaqueHostUnitsErrors_eq_nil_iff inp.toList).mp herr_nil
        rcases parseURLUnitsList_of_no_errors inp.toList hfb_f herr_nil' with ⟨us, hus⟩
        rcases parseURLUnitsList_render hus with ⟨hall, hrl⟩
        have hus_ne : us ≠ [] := by
          intro h0; subst h0
          simp [renderURLUnitsList] at hrl
          exact hemp (String.ext (by simp [hrl]))
        have hr_eq : ValidOpaqueHostParseTree.render (.units us hus_ne hall) = inp := String.ext (by
          simpa [ValidOpaqueHostParseTree.render, renderURLUnits] using hrl)
        have hrend_eq : renderURLUnits us = inp := hr_eq
        exact ⟨.units us hus_ne hall, hr_eq, by simp [evalOpaqueHostGrammar, hrend_eq]⟩

theorem opaqueHostParser_valid_iff (inp : String) (h : Host) :
    hostParser_patched inp true = ⟨some h, []⟩ ↔
      (inp = "" ∧ h = .empty) ∨
        ∃ d : ValidOpaqueHostParseTree, ValidOpaqueHostParseTree.render d = inp ∧ evalOpaqueHostGrammar d = h := by
  constructor
  · exact opaqueHostGrammar_complete
  · rintro (⟨rfl, rfl⟩ | ⟨d, rfl, rfl⟩)
    · unfold hostParser_patched
      rw [hostParser_eq_clean]
      unfold hostParserClean
      have hnsw : ("" : String).startsWith "[" = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rcases (startsWith_lbracket_iff "").mp h with ⟨_, h⟩; cases h
      simp only [hnsw, Bool.false_eq_true, ↓reduceIte,
        opaqueHostParser_eq_clean, opaqueHostParserClean, utf8PercentEncodeString,
        utf8PercentEncodeList, utf8EncodeList, utf8PercentEncodeBytes, opaqueHostUnitsErrors]
      rfl
    · exact opaqueHostGrammar_sound d

theorem opaqueHostGrammar_unique {d₁ d₂ : ValidOpaqueHostParseTree}
    (h : ValidOpaqueHostParseTree.render d₁ = ValidOpaqueHostParseTree.render d₂) : d₁ = d₂ := by
  have units_no_lb : ∀ (us : List URLUnit), (∀ u ∈ us, u.isValid isForbiddenHostCodePoint = true) →
      (renderURLUnits us).toList.head? ≠ some '[' := by
    intro us hall he
    cases us with
    | nil => simp [renderURLUnits, renderURLUnitsList] at he
    | cons u rest =>
        have hu := hall u (by simp)
        cases u with
        | codePoint c =>
            simp only [renderURLUnits, renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
              List.cons_append, List.nil_append, String.toList_ofList, List.head?_cons,
              Option.some.injEq] at he
            subst he
            simp [URLUnit.isValid, isForbiddenHostCodePoint] at hu
        | percentEncodedByte h1 h2 =>
            simp only [renderURLUnits, renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
              List.cons_append, List.nil_append, String.toList_ofList, List.head?_cons,
              Option.some.injEq] at he
            cases he
  cases d₁ with
  | units us1 hne1 hall1 =>
      cases d₂ with
      | units us2 hne2 hall2 =>
          simp only [ValidOpaqueHostParseTree.render] at h
          have hlist : renderURLUnitsList us1 = renderURLUnitsList us2 := by
            have := congrArg String.toList h
            simpa [renderURLUnits] using this
          have hus := urlUnits_render_injective hall1 hall2 hlist
          subst hus; rfl
      | ipv6 v2 =>
          exfalso
          simp only [ValidOpaqueHostParseTree.render] at h
          have := units_no_lb us1 hall1
          rw [h] at this
          simp [String.toList_append] at this
  | ipv6 v1 =>
      cases d₂ with
      | units us2 hne2 hall2 =>
          exfalso
          simp only [ValidOpaqueHostParseTree.render] at h
          have := units_no_lb us2 hall2
          rw [← h] at this
          simp [String.toList_append] at this
      | ipv6 v2 =>
          simp only [ValidOpaqueHostParseTree.render] at h
          have hlist : v1.render.toList = v2.render.toList := by
            have := congrArg String.toList h
            simp only [String.toList_append] at this
            have h1 := List.append_cancel_left (by simpa [List.append_assoc] using this : ['['] ++ (v1.render.toList ++ [']']) = ['['] ++ (v2.render.toList ++ [']']))
            exact List.append_cancel_right h1
          exact congrArg ValidOpaqueHostParseTree.ipv6 (ValidIPv6AddressParseTree.render_injective (String.ext hlist))

/-- Top-level equivalence directly against the Bikeshed-compiled `ValidHostString` predicate. -/
theorem hostParser_patched_zero_errors_iff_validHostString (inp : String) :
    (∃ h, hostParser_patched inp false = ⟨some h, []⟩) ↔
      ValidHostString inp := by
  rw [validHostString_iff]
  constructor
  · rintro ⟨h, hp⟩
    rcases (hostParser_valid_iff inp h).mp hp with ⟨d, hd, _⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, rfl⟩
    exact ⟨evalHostGrammar d, hostGrammar_sound d⟩

/-- Top-level equivalence directly against the Bikeshed-compiled `ValidOpaqueHostString` predicate. -/
theorem opaqueHostParser_zero_errors_iff_validOpaqueHostString (inp : String) :
    (∃ h, hostParser_patched inp true = ⟨some h, []⟩) ↔
      inp = "" ∨ ValidOpaqueHostString inp := by
  rw [validOpaqueHostString_iff]
  constructor
  · rintro ⟨h, hp⟩
    rcases (opaqueHostParser_valid_iff inp h).mp hp with ⟨rfl, _⟩ | ⟨d, hd, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨d, hd⟩
  · rintro (rfl | ⟨d, rfl⟩)
    · exact ⟨.empty, (opaqueHostParser_valid_iff "" .empty).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨evalOpaqueHostGrammar d, opaqueHostGrammar_sound d⟩

end

end URL.Proofs
