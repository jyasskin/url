import URL.Types
import URL.Infra
import URL.Spec.Generated
import URL.UTS46
import URL.Proofs.InfraLemmas
import URL.Proofs.Semantics

/-!
Host Grammar ↔ Host Parser Equivalence, Component Alignment, and Unambiguity.

Covers:
1. `ValidIPv4Derivation` ↔ `ipv4Parser` (`ipv4Grammar_sound`, `ipv4Grammar_complete`, `ipv4Grammar_unique`).
2. `ValidIPv6Derivation` ↔ `ipv6Parser` (`ipv6Grammar_sound`, `ipv6Grammar_complete`, `ipv6Grammar_unique`).
3. `ValidHostDerivation uts.toASCII` ↔ `hostParser uts.toASCII inp false`.
4. `ValidOpaqueHostDerivation` ↔ `hostParser uts.toASCII inp true`.
-/

namespace URL

/-! ## Section 1: IPv4 Grammar ↔ Parser Equivalence -/

private theorem parseIPv4Number_of_validPart (p : ValidIPv4Part) :
    parseIPv4Number p.renderList = some (p.val, false) := by
  cases p with
  | zero => decide
  | nonzero d0 rest hd0 hne0 hrest _ =>
      have hall : (d0 :: rest).all isASCIIDigit = true := by simp [hd0, hrest]
      have hm : parseIPv4Number.match_1 (fun _ => Bool × Nat × List Char) (d0 :: rest)
          (fun rest => (true, 16, rest)) (fun rest => (true, 16, rest))
          (fun d rest => (true, 8, d :: rest)) (fun _ => (false, 10, d0 :: rest)) =
          (false, 10, d0 :: rest) := by
        split <;> simp_all
      unfold parseIPv4Number
      dsimp only [ValidIPv4Part.renderList]
      simp only [hm, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        (by decide : ((10 : Nat) == 16) = false),
        (by decide : ((10 : Nat) == 8) = false), hall]
      rfl

private theorem parseIPv4Parts_cons (part : List Char) (rest : List (List Char)) (errs : List ValidationError) :
    parseIPv4Parts (part :: rest) errs =
      match parseIPv4Number part with
      | none => (none, errs ++ [ValidationError.ipv4NonNumericPart])
      | some (n, nonDec) =>
          let errs' := if nonDec then errs ++ [ValidationError.ipv4NonDecimalPart] else errs
          let (tail, errs'') := parseIPv4Parts rest errs'
          (tail.map (n :: ·), errs'') := rfl

private theorem parseIPv4Parts_err_monotone (parts : List (List Char)) (errs : List ValidationError) :
    ∃ extra, (parseIPv4Parts parts errs).2 = errs ++ extra := by
  induction parts generalizing errs with
  | nil => exact ⟨[], by simp [parseIPv4Parts]⟩
  | cons p ps ih =>
      rw [parseIPv4Parts_cons]
      cases hnum : parseIPv4Number p with
      | none => exact ⟨[ValidationError.ipv4NonNumericPart], rfl⟩
      | some pair =>
          rcases pair with ⟨n, nonDec⟩
          dsimp only
          let errs' := if nonDec then errs ++ [ValidationError.ipv4NonDecimalPart] else errs
          rcases ih errs' with ⟨ex, hex⟩
          rw [hex]
          by_cases hnd : nonDec = true
          · subst hnd; exact ⟨ValidationError.ipv4NonDecimalPart :: ex, by simp [errs', List.append_assoc]⟩
          · have hnd' : nonDec = false := Bool.eq_false_iff.mpr hnd
            subst hnd'; exact ⟨ex, by simp [errs']⟩

private theorem parseIPv4Number_eq_some_false {cs : List Char} {n : Nat}
    (h : parseIPv4Number cs = some (n, false)) :
    parseDecNatList cs = n ∧ cs ≠ [] ∧ cs.all isASCIIDigit = true ∧
      (cs.length == 1 || cs.head? != some '0') = true := by
  unfold parseIPv4Number at h
  cases cs with
  | nil => simp at h
  | cons d0 rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h0 : d0 = '0'
      · subst h0
        cases rest with
        | nil =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              (by decide : ((10 : Nat) == 16) = false),
              (by decide : ((10 : Nat) == 8) = false),
              (by decide : ['0'].all isASCIIDigit = true)] at h
            have hn : n = 0 := by cases h; decide
            subst hn
            decide
        | cons d1 tl =>
            split at h
            · dsimp only at h
              simp only [(by decide : ((16 : Nat) == 16) = true), ↓reduceIte] at h
              split at h
              · cases h
              · split at h <;> cases h
            · dsimp only at h
              simp only [(by decide : ((16 : Nat) == 16) = true), ↓reduceIte] at h
              split at h
              · cases h
              · split at h <;> cases h
            · dsimp only at h
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                (by decide : ((8 : Nat) == 16) = false),
                (by decide : ((8 : Nat) == 8) = true)] at h
              split at h <;> cases h
            · rename_i hno1 hno2 hno3
              exact False.elim (hno3 d1 tl rfl)
      · split at h
        · exfalso; simp_all
        · exfalso; simp_all
        · exfalso; simp_all
        · dsimp only at h
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            (by decide : ((10 : Nat) == 16) = false),
            (by decide : ((10 : Nat) == 8) = false)] at h
          split at h
          · next hall =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            refine ⟨h.1, by simp, hall, ?_⟩
            cases rest <;> simp [h0]
          · cases h

theorem ipv4Grammar_sound (v4 : ValidIPv4Derivation) :
    ipv4Parser v4.render = ⟨some v4.eval, []⟩ := by
  have hsplit : splitOnChar '.' v4.render.toList =
      [v4.p0.renderList, v4.p1.renderList, v4.p2.renderList, v4.p3.renderList] := by
    have hr : v4.render.toList = v4.renderList := by simp [ValidIPv4Derivation.render]
    rw [hr, v4.renderList_eq_intercalate]
    exact splitOnChar_of_intercalate '.' _ (by simp) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ValidIPv4Part.no_dot _)
  have hp3ne : v4.p3.renderList ≠ [] := v4.p3.renderList_ne_nil
  have hnot_emp : (some v4.p3.renderList == some ([] : List Char)) = false :=
    beq_false_of_ne (fun he => hp3ne (Option.some.inj he))
  have h0 := parseIPv4Number_of_validPart v4.p0
  have h1 := parseIPv4Number_of_validPart v4.p1
  have h2 := parseIPv4Number_of_validPart v4.p2
  have h3 := parseIPv4Number_of_validPart v4.p3
  have hv0 := v4.p0.val_le
  have hv1 := v4.p1.val_le
  have hv2 := v4.p2.val_le
  have hv3 := v4.p3.val_le
  have hp3_val : pow256 3 = 16777216 := by decide
  have hp2_val : pow256 2 = 65536 := by decide
  have hp1_val : pow256 1 = 256 := by decide
  have hp0_val : pow256 0 = 1 := by decide
  unfold ipv4Parser
  dsimp only
  rw [hsplit]
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, hnot_emp, Bool.false_eq_true, ↓reduceIte,
    List.length_cons, List.length_nil, (by decide : ((4 : Nat) < 4) ↔ False)]
  simp only [parseIPv4Parts, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Option.map_some]
  have hgt255 : ([v4.p0.val, v4.p1.val, v4.p2.val, v4.p3.val].any (· > 255)) = false := by
    simp [hv0, hv1, hv2, hv3]
  have hgt255_init : ([v4.p0.val, v4.p1.val, v4.p2.val].any (· > 255)) = false := by
    simp [hv0, hv1, hv2]
  have hlast_lt : ¬ v4.p3.val ≥ 256 ^ (5 - 4) := by omega
  simp only [hgt255, Bool.false_eq_true, ↓reduceIte, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.length_cons, List.length_nil,
    hgt255_init, hlast_lt, List.foldl_cons, List.foldl_nil,
    ParseOutcome.mk.injEq, Option.some.injEq, and_true]
  unfold ValidIPv4Derivation.eval
  apply congrArg UInt32.ofNat
  rw [hp3_val, hp2_val, hp1_val, hp0_val]
  omega

theorem ipv4Grammar_complete {s : String} {v : UInt32}
    (hp : ipv4Parser s = ⟨some v, []⟩) :
    ∃ v4 : ValidIPv4Derivation, v4.render = s ∧ v4.eval = v := by
  unfold ipv4Parser at hp
  dsimp only at hp
  split at hp
  · next hlast =>
    exfalso
    split at hp
    · next hgt1 =>
      have herr := eq_nil_of_append_eq_nil_prefix
        (parseIPv4Parts_err_monotone (splitOnChar '.' s.toList).dropLast _)
        (by
          dsimp only at hp
          split at hp
          · cases hp
          · split at hp
            · cases hp
            · split at hp
              · cases hp
              · split at hp
                · cases hp
                · split at hp
                  · cases hp
                  · have hh := (ParseOutcome.mk.inj hp).2
                    split at hh
                    · exact (List.append_eq_nil_iff.mp hh).1
                    · exact hh)
      split at herr <;> cases herr
    · next hle1 =>
      have hlen1 : (splitOnChar '.' s.toList).length = 1 := by
        have hpne := splitOnChar_ne_nil '.' s.toList
        have : (splitOnChar '.' s.toList).length > 0 :=
          Nat.pos_of_ne_zero (fun hl => hpne (List.eq_nil_of_length_eq_zero hl))
        omega
      cases hsp : splitOnChar '.' s.toList with
      | nil => exact absurd hsp (splitOnChar_ne_nil '.' s.toList)
      | cons a rest =>
          rw [hsp] at hlen1
          have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by
            simp only [List.length_cons] at hlen1; omega)
          subst hnil
          have herr := eq_nil_of_append_eq_nil_prefix
            (parseIPv4Parts_err_monotone [a] _)
            (by
              dsimp only at hp
              rw [hsp] at hp
              split at hp
              · cases hp
              · split at hp
                · cases hp
                · split at hp
                  · cases hp
                  · split at hp
                    · cases hp
                    · split at hp
                      · cases hp
                      · have hh := (ParseOutcome.mk.inj hp).2
                        split at hh
                        · exact (List.append_eq_nil_iff.mp hh).1
                        · exact hh)
          simp only [List.length_singleton,
            (by decide : ((1 : Nat) < 4) ↔ True), ↓reduceIte] at herr
          cases herr
  · next hnot_last =>
    have hparts_ne : splitOnChar '.' s.toList ≠ [] := splitOnChar_ne_nil '.' s.toList
    by_cases hgt4 : (splitOnChar '.' s.toList).length > 4
    · exfalso
      simp only [hgt4, ↓reduceIte, ParseOutcome.mk.injEq, List.append_eq_nil_iff] at hp
      cases hp.2.2
    · have herr1_nil : (if (splitOnChar '.' s.toList).length < 4 then [ValidationError.ipv4TooFewParts] else []) = [] := by
        have hm := parseIPv4Parts_err_monotone (splitOnChar '.' s.toList)
          (if (splitOnChar '.' s.toList).length < 4 then [ValidationError.ipv4TooFewParts] else [])
        have hp' := hp
        simp only [hgt4, ↓reduceIte] at hp'
        split at hp'
        · cases hp'
        · split at hp'
          · cases hp'
          · split at hp'
            · cases hp'
            · split at hp'
              · cases hp'
              · exact eq_nil_of_append_eq_nil_prefix hm (by
                  have hh := (ParseOutcome.mk.inj hp').2
                  split at hh
                  · exact (List.append_eq_nil_iff.mp hh).1
                  · exact hh)
      have hlen4 : (splitOnChar '.' s.toList).length = 4 := by
        have hge4 : ¬ (splitOnChar '.' s.toList).length < 4 := by
          intro hlt; simp [hlt] at herr1_nil
        omega
      simp only [hgt4, ↓reduceIte, show ¬ (splitOnChar '.' s.toList).length < 4 from by omega] at hp
      cases hsp : splitOnChar '.' s.toList with
      | nil => exact absurd hsp hparts_ne
      | cons c0 r1 => cases r1 with
        | nil => simp [hsp] at hlen4
        | cons c1 r2 => cases r2 with
          | nil => simp [hsp] at hlen4
          | cons c2 r3 => cases r3 with
            | nil => simp [hsp] at hlen4
            | cons c3 r4 =>
                have hr4 : r4 = [] := List.eq_nil_of_length_eq_zero (by
                  rw [hsp] at hlen4; simp only [List.length_cons] at hlen4; omega)
                subst hr4
                rw [hsp] at hp
                cases hn0 : parseIPv4Number c0 with
                | none => simp [parseIPv4Parts, hn0] at hp
                | some x0 =>
                    rcases x0 with ⟨n0, nd0⟩
                    by_cases hnd0 : nd0 = true
                    · subst hnd0
                      exfalso
                      have hm := parseIPv4Parts_err_monotone [c1, c2, c3] [ValidationError.ipv4NonDecimalPart]
                      rcases hm with ⟨ex, hex⟩
                      rw [parseIPv4Parts_cons] at hp
                      simp only [hn0, ↓reduceIte, List.nil_append] at hp
                      cases htl : (parseIPv4Parts [c1, c2, c3] [ValidationError.ipv4NonDecimalPart]).1 with
                      | none => simp [htl] at hp
                      | some ts =>
                          rw [htl] at hp
                          split at hp
                          · cases hp
                          · split at hp
                            · cases hp
                            · split at hp
                              · cases hp
                              · split at hp
                                · cases hp
                                · have hh := (ParseOutcome.mk.inj hp).2
                                  split at hh <;> simp [hex] at hh
                    · have hnd0' : nd0 = false := Bool.eq_false_iff.mpr hnd0
                      subst hnd0'
                      rw [parseIPv4Parts_cons] at hp
                      simp only [hn0, Bool.false_eq_true, ↓reduceIte] at hp
                      cases hn1 : parseIPv4Number c1 with
                      | none => rw [parseIPv4Parts_cons] at hp; simp [hn1] at hp
                      | some x1 =>
                          rcases x1 with ⟨n1, nd1⟩
                          by_cases hnd1 : nd1 = true
                          · subst hnd1
                            exfalso
                            have hm := parseIPv4Parts_err_monotone [c2, c3] [ValidationError.ipv4NonDecimalPart]
                            rcases hm with ⟨ex, hex⟩
                            rw [parseIPv4Parts_cons] at hp
                            simp only [hn1, ↓reduceIte, List.nil_append] at hp
                            cases htl : (parseIPv4Parts [c2, c3] [ValidationError.ipv4NonDecimalPart]).1 with
                            | none => simp [htl] at hp
                            | some ts =>
                                rw [htl] at hp
                                split at hp
                                · cases hp
                                · split at hp
                                  · cases hp
                                  · split at hp
                                    · cases hp
                                    · split at hp
                                      · cases hp
                                      · have hh := (ParseOutcome.mk.inj hp).2
                                        split at hh <;> simp [hex] at hh
                          · have hnd1' : nd1 = false := Bool.eq_false_iff.mpr hnd1
                            subst hnd1'
                            rw [parseIPv4Parts_cons] at hp
                            simp only [hn1, Bool.false_eq_true, ↓reduceIte] at hp
                            cases hn2 : parseIPv4Number c2 with
                            | none => rw [parseIPv4Parts_cons] at hp; simp [hn2] at hp
                            | some x2 =>
                                rcases x2 with ⟨n2, nd2⟩
                                by_cases hnd2 : nd2 = true
                                · subst hnd2
                                  exfalso
                                  have hm := parseIPv4Parts_err_monotone [c3] [ValidationError.ipv4NonDecimalPart]
                                  rcases hm with ⟨ex, hex⟩
                                  rw [parseIPv4Parts_cons] at hp
                                  simp only [hn2, ↓reduceIte, List.nil_append] at hp
                                  cases htl : (parseIPv4Parts [c3] [ValidationError.ipv4NonDecimalPart]).1 with
                                  | none => simp [htl] at hp
                                  | some ts =>
                                      rw [htl] at hp
                                      split at hp
                                      · cases hp
                                      · split at hp
                                        · cases hp
                                        · split at hp
                                          · cases hp
                                          · split at hp
                                            · cases hp
                                            · have hh := (ParseOutcome.mk.inj hp).2
                                              split at hh <;> simp [hex] at hh
                                · have hnd2' : nd2 = false := Bool.eq_false_iff.mpr hnd2
                                  subst hnd2'
                                  rw [parseIPv4Parts_cons] at hp
                                  simp only [hn2, Bool.false_eq_true, ↓reduceIte] at hp
                                  cases hn3 : parseIPv4Number c3 with
                                  | none => rw [parseIPv4Parts_cons] at hp; simp [hn3] at hp
                                  | some x3 =>
                                      rcases x3 with ⟨n3, nd3⟩
                                      by_cases hnd3 : nd3 = true
                                      · subst hnd3
                                        exfalso
                                        rw [parseIPv4Parts_cons] at hp
                                        simp only [hn3, ↓reduceIte, parseIPv4Parts] at hp
                                        split at hp
                                        · cases hp
                                        · split at hp
                                          · cases hp
                                          · split at hp
                                            · cases hp
                                            · split at hp
                                              · cases hp
                                              · have hh := (ParseOutcome.mk.inj hp).2
                                                split at hh <;> simp at hh
                                      · have hnd3' : nd3 = false := Bool.eq_false_iff.mpr hnd3
                                        subst hnd3'
                                        rw [parseIPv4Parts_cons] at hp
                                        simp only [hn3, Bool.false_eq_true, ↓reduceIte,
                                          parseIPv4Parts, Option.map_some, List.reverse_cons, List.reverse_nil,
                                          List.nil_append, List.cons_append] at hp
                                        by_cases hany : ([n0, n1, n2, n3].any (· > 255)) = true
                                        · exfalso
                                          simp only [hany, ↓reduceIte] at hp
                                          split at hp
                                          · cases hp
                                          · split at hp
                                            · cases hp
                                            · cases (ParseOutcome.mk.inj hp).2
                                        · have hany_f : ([n0, n1, n2, n3].any (· > 255)) = false := Bool.eq_false_iff.mpr hany
                                          have hbounds : n0 ≤ 255 ∧ n1 ≤ 255 ∧ n2 ≤ 255 ∧ n3 ≤ 255 := by
                                            simp only [List.any_cons, List.any_nil, Bool.or_false,
                                              Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hany_f
                                            exact ⟨hany_f.1, hany_f.2.1, hany_f.2.2.1, hany_f.2.2.2⟩
                                          have hany_init : ([n0, n1, n2].any (· > 255)) = false := by simp [hbounds]
                                          have hlast_lt : ¬ n3 ≥ 256 ^ (5 - 4) := by omega
                                          simp only [hany_f, Bool.false_eq_true, ↓reduceIte, hany_init,
                                            List.length_cons, List.length_nil, hlast_lt,
                                            List.foldl_cons, List.foldl_nil, ParseOutcome.mk.injEq,
                                            Option.some.injEq, and_true] at hp
                                          rcases parseIPv4Number_eq_some_false hn0 with ⟨rfl, hne0, hdig0, hlead0⟩
                                          rcases parseIPv4Number_eq_some_false hn1 with ⟨rfl, hne1, hdig1, hlead1⟩
                                          rcases parseIPv4Number_eq_some_false hn2 with ⟨rfl, hne2, hdig2, hlead2⟩
                                          rcases parseIPv4Number_eq_some_false hn3 with ⟨rfl, hne3, hdig3, hlead3⟩
                                          have hv0 : isValidIPv4PartList c0 = true := by
                                            simp [isValidIPv4PartList, hne0, hdig0, hlead0, hbounds.1]
                                          have hv1 : isValidIPv4PartList c1 = true := by
                                            simp [isValidIPv4PartList, hne1, hdig1, hlead1, hbounds.2.1]
                                          have hv2 : isValidIPv4PartList c2 = true := by
                                            simp [isValidIPv4PartList, hne2, hdig2, hlead2, hbounds.2.2.1]
                                          have hv3 : isValidIPv4PartList c3 = true := by
                                            simp [isValidIPv4PartList, hne3, hdig3, hlead3, hbounds.2.2.2]
                                          let p0 := ValidIPv4Part.ofList c0 hv0
                                          let p1 := ValidIPv4Part.ofList c1 hv1
                                          let p2 := ValidIPv4Part.ofList c2 hv2
                                          let p3 := ValidIPv4Part.ofList c3 hv3
                                          have hp0_rl : p0.renderList = c0 := ValidIPv4Part.ofList_renderList c0 hv0
                                          have hp1_rl : p1.renderList = c1 := ValidIPv4Part.ofList_renderList c1 hv1
                                          have hp2_rl : p2.renderList = c2 := ValidIPv4Part.ofList_renderList c2 hv2
                                          have hp3_rl : p3.renderList = c3 := ValidIPv4Part.ofList_renderList c3 hv3
                                          let v4 : ValidIPv4Derivation := ⟨p0, p1, p2, p3⟩
                                          refine ⟨v4, ?_, ?_⟩
                                          · apply string_ext_list
                                            have hinter := splitOnChar_intercalate '.' s.toList
                                            rw [hsp] at hinter
                                            simp only [ValidIPv4Derivation.render, String.toList_ofList,
                                              v4, v4.renderList_eq_intercalate, hp0_rl, hp1_rl, hp2_rl, hp3_rl]
                                            exact hinter
                                          · rw [← hp]
                                            have hp3_val : pow256 3 = 16777216 := by decide
                                            have hp2_val : pow256 2 = 65536 := by decide
                                            have hp1_val : pow256 1 = 256 := by decide
                                            have hp0_val : pow256 0 = 1 := by decide
                                            apply congrArg UInt32.ofNat
                                            simp only [v4, ValidIPv4Part.val_eq_parseDecNatList,
                                              hp0_rl, hp1_rl, hp2_rl, hp3_rl, hp3_val, hp2_val, hp1_val, hp0_val]
                                            omega

theorem ipv4Grammar_unique {v₁ v₂ : ValidIPv4Derivation} (h : v₁.render = v₂.render) : v₁ = v₂ :=
  ValidIPv4Derivation.render_injective h

/-! ## Section 2: IPv6 Grammar ↔ Parser Equivalence -/

private theorem scanHex4Aux_of_digits (cs pre ds post : List Char) (val len : Nat)
    (hcs : cs = pre ++ ds ++ post)
    (hlen : len + ds.length ≤ 4)
    (hhex : ds.all isASCIIHexDigit = true)
    (hafter : post = [] ∨ len + ds.length = 4 ∨ ∃ c tl, post = c :: tl ∧ isASCIIHexDigit c = false) :
    scanHex4Aux cs pre.length val len =
      (pre.length + ds.length, ds.foldl (fun a c => a * 16 + hexDigitVal c) val, len + ds.length) := by
  induction ds generalizing pre val len with
  | nil =>
      simp only [List.append_nil] at hcs
      unfold scanHex4Aux
      rcases hafter with rfl | h4 | ⟨c, tl, rfl, hnot⟩
      · have hnotlt : ¬ pre.length < cs.length := by rw [hcs]; simp
        simp [hnotlt]
      · have hnotlt : ¬ len < 4 := by simp at h4; omega
        by_cases hlt : pre.length < cs.length <;> simp [hlt, hnotlt]
      · have hlt : pre.length < cs.length := by rw [hcs]; simp
        have hc : cs[pre.length] = c := list_getElem_of_append hcs hlt
        by_cases hl : len < 4 <;> simp [hlt, hl, hc, hnot]
  | cons d ds ih =>
      simp only [List.all_cons, Bool.and_eq_true, List.length_cons] at hhex hlen hafter
      have hlt : pre.length < cs.length := by rw [hcs]; simp
      have hlen4 : len < 4 := by omega
      have hd_get : cs[pre.length] = d := list_getElem_of_append (pre := pre) (post := ds ++ post)
        (by simpa [List.append_assoc] using hcs) hlt
      have hcs' : cs = (pre ++ [d]) ++ ds ++ post := by simpa [List.append_assoc] using hcs
      have hafter' : post = [] ∨ (len + 1) + ds.length = 4 ∨
          ∃ c tl, post = c :: tl ∧ isASCIIHexDigit c = false := by
        rcases hafter with rfl | h4 | ⟨c, tl, rfl, hnot⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr ⟨c, tl, rfl, hnot⟩)
      have hih := ih (pre ++ [d]) (val * 16 + hexDigitVal d) (len + 1) hcs' (by omega) hhex.2 hafter'
      rw [scanHex4Aux.eq_1]
      simp only [hlt, ↓reduceDIte, hlen4, ↓reduceIte, hd_get, hhex.1, List.length_append,
        List.length_nil, Nat.zero_add, List.length_cons] at hih ⊢
      rw [hih]
      simp only [List.foldl_cons, Prod.mk.injEq, true_and]
      exact ⟨by omega, by omega⟩

private theorem scanHex4Aux_props (cs : List Char) (ptr val len : Nat) (hptr : ptr ≤ cs.length) :
    let r := scanHex4Aux cs ptr val len
    let scanned := (cs.drop ptr).take (r.1 - ptr)
    ptr ≤ r.1 ∧ r.1 ≤ cs.length ∧
    r.2.2 = len + (r.1 - ptr) ∧
    scanned.length = r.1 - ptr ∧
    scanned.all isASCIIHexDigit = true ∧
    r.2.1 = scanned.foldl (fun a c => a * 16 + hexDigitVal c) val := by
  unfold scanHex4Aux
  by_cases hlt : ptr < cs.length
  · simp only [hlt, ↓reduceDIte]
    by_cases hl4 : len < 4
    · simp only [hl4, ↓reduceIte]
      by_cases hdig : isASCIIHexDigit cs[ptr]
      · simp only [hdig, ↓reduceIte]
        have ih := scanHex4Aux_props cs (ptr + 1) (val * 16 + hexDigitVal cs[ptr]) (len + 1) (by omega)
        dsimp only at ih ⊢
        rcases ih with ⟨hp1, hp2, hr2, hslen, hshex, hval⟩
        have hdrop : cs.drop ptr = cs[ptr] :: cs.drop (ptr + 1) := List.drop_eq_getElem_cons hlt
        have hsub : (scanHex4Aux cs (ptr + 1) (val * 16 + hexDigitVal cs[ptr]) (len + 1)).1 - ptr =
            ((scanHex4Aux cs (ptr + 1) (val * 16 + hexDigitVal cs[ptr]) (len + 1)).1 - (ptr + 1)) + 1 := by
          omega
        refine ⟨by omega, hp2, by omega, ?_, ?_, ?_⟩
        · rw [hdrop, hsub, List.take_succ_cons]; simp [hslen]
        · rw [hdrop, hsub, List.take_succ_cons]; simp [hdig, hshex]
        · rw [hdrop, hsub, List.take_succ_cons]; simp [hval]
      · simp [hdig, hptr]
    · simp [hl4, hptr]
  · have hpe : ptr = cs.length := by omega
    subst hpe
    simp [hlt]
termination_by cs.length - ptr
decreasing_by omega

private theorem scanIPv4InIPv6Octet_of_validPart (p : ValidIPv4Part) (cs pre post : List Char)
    (hcs : cs = pre ++ p.renderList ++ post)
    (hafter : post = [] ∨ ∃ c tl, post = c :: tl ∧ isASCIIDigit c = false) :
    scanIPv4InIPv6Octet cs pre.length none [] = (some (pre.length + p.renderList.length, p.val), []) := by
  have scan_tail : ∀ (ds : List Char) (pre' : List Char) (acc : Nat),
      cs = pre' ++ ds ++ post →
      ds.all isASCIIDigit = true →
      1 ≤ acc →
      ds.foldl (fun a c => a * 10 + decDigitVal c) acc ≤ 255 →
      scanIPv4InIPv6Octet cs pre'.length (some acc) [] =
        (some (pre'.length + ds.length, ds.foldl (fun a c => a * 10 + decDigitVal c) acc), []) := by
    intro ds
    induction ds with
    | nil =>
        intro pre' acc hcs' _ _ _
        simp only [List.append_nil] at hcs'
        unfold scanIPv4InIPv6Octet
        rcases hafter with rfl | ⟨c, tl, rfl, hnot⟩
        · have hnl : ¬ pre'.length < cs.length := by rw [hcs']; simp
          simp [hnl]
        · have hlt : pre'.length < cs.length := by rw [hcs']; simp
          have hc : cs[pre'.length] = c := list_getElem_of_append hcs' hlt
          simp [hlt, hc, hnot]
    | cons d ds ih =>
        intro pre' acc hcs' hdig hge hle
        simp only [List.all_cons, Bool.and_eq_true, List.foldl_cons, List.length_cons] at hdig hle ⊢
        have hlt : pre'.length < cs.length := by rw [hcs']; simp
        have hd : cs[pre'.length] = d := list_getElem_of_append (pre := pre') (post := ds ++ post)
          (by simpa [List.append_assoc] using hcs') hlt
        have hnz : (acc == 0) = false := beq_false_of_ne (by omega)
        have h10_ge : 1 ≤ acc * 10 + decDigitVal d := by omega
        have h10_le : acc * 10 + decDigitVal d ≤ 255 := by
          have := parseDecNatList_foldl_ge ds (acc * 10 + decDigitVal d)
          have hp : 1 ≤ 10 ^ ds.length := Nat.one_le_pow _ _ (by omega)
          have hmul : acc * 10 + decDigitVal d ≤ (acc * 10 + decDigitVal d) * 10 ^ ds.length :=
            Nat.le_mul_of_pos_right _ hp
          omega
        have hnot_gt : ¬ (acc * 10 + decDigitVal d > 255) := by omega
        have hih := ih (pre' ++ [d]) (acc * 10 + decDigitVal d) (by simpa [List.append_assoc] using hcs')
          hdig.2 h10_ge hle
        rw [scanIPv4InIPv6Octet.eq_1]
        simp only [hlt, ↓reduceDIte, hd, hdig.1, hnz, Bool.false_eq_true, ↓reduceIte, hnot_gt,
          List.length_append, List.length_singleton] at hih ⊢
        rw [hih]
        simp only [Prod.mk.injEq, Option.some.injEq, and_true]
        omega
  cases p with
  | zero =>
      simp only [ValidIPv4Part.renderList, ValidIPv4Part.val] at hcs ⊢
      have hlt : pre.length < cs.length := by rw [hcs]; simp
      have h0 : cs[pre.length] = '0' := list_getElem_of_append (pre := pre) (post := post)
        (by simpa [List.append_assoc] using hcs) hlt
      rw [scanIPv4InIPv6Octet.eq_1]
      simp only [hlt, ↓reduceDIte, h0, show isASCIIDigit '0' = true from rfl, ↓reduceIte,
        show decDigitVal '0' = 0 from rfl]
      unfold scanIPv4InIPv6Octet
      rcases hafter with rfl | ⟨c, tl, rfl, hnot⟩
      · have hnl : ¬ pre.length + 1 < cs.length := by rw [hcs]; simp
        simp [hnl]
      · have hlt1 : pre.length + 1 < cs.length := by rw [hcs]; simp
        have hc : cs[pre.length + 1] = c := list_getElem_of_append_at (pre := pre ++ ['0'])
          (by simpa [List.append_assoc] using hcs) (by simp) hlt1
        simp [hlt1, hc, hnot]
  | nonzero d0 rest hd0 hne0 hrest hle =>
      simp only [ValidIPv4Part.renderList, ValidIPv4Part.val] at hcs ⊢
      have hlt : pre.length < cs.length := by rw [hcs]; simp
      have hc0 : cs[pre.length] = d0 := list_getElem_of_append (pre := pre) (post := rest ++ post)
        (by simpa [List.append_assoc] using hcs) hlt
      have hge1 : 1 ≤ decDigitVal d0 := decDigitVal_ge_1 hd0 hne0
      have hle' : rest.foldl (fun a c => a * 10 + decDigitVal c) (decDigitVal d0) ≤ 255 := by
        simpa [parseDecNatList] using hle
      have hst := scan_tail rest (pre ++ [d0]) (decDigitVal d0)
        (by simpa [List.append_assoc] using hcs) hrest hge1 hle'
      rw [scanIPv4InIPv6Octet.eq_1]
      simp only [hlt, ↓reduceDIte, hc0, hd0, ↓reduceIte, List.length_append, List.length_nil,
        Nat.zero_add, List.length_cons] at hst ⊢
      rw [hst]
      simp only [parseDecNatList, Nat.zero_mul, Nat.zero_add, List.foldl_cons,
        Prod.mk.injEq, Option.some.injEq, and_true]
      omega

private theorem ipv4InIPv6Loop_step (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex numsSeen : Nat) (errs : List ValidationError)
    (hptr : ptr < cs.length) (hc_eq : if numsSeen > 0 then cs[ptr] = '.' ∧ numsSeen < 4 else isASCIIDigit cs[ptr] = true)
    (p2 octet : Nat) (hscan : (scanIPv4InIPv6Octet cs (if numsSeen > 0 then ptr + 1 else ptr) none errs).1 = some (p2, octet))
    (herrs : (scanIPv4InIPv6Octet cs (if numsSeen > 0 then ptr + 1 else ptr) none errs).2 = errs) :
    ipv4InIPv6Loop cs ptr address pieceIndex numsSeen errs =
      let numsSeen' := numsSeen + 1
      let pieceIdx' := if numsSeen' == 2 || numsSeen' == 4 then pieceIndex + 1 else pieceIndex
      let addr' := address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + octet))
      ipv4InIPv6Loop cs p2 addr' pieceIdx' numsSeen' errs := by
  have hC : cs[ptr]? = some cs[ptr] := List.getElem?_eq_getElem hptr
  by_cases hgt : numsSeen > 0
  · simp only [hgt, ↓reduceIte] at hc_eq hscan herrs
    have hnext_lt : ptr + 1 < cs.length := by
      have h1 := scanIPv4InIPv6Octet_bounds cs (ptr + 1) none errs p2 octet hscan
      unfold scanIPv4InIPv6Octet at hscan
      split at hscan <;> rename_i hlt'
      · exact hlt'
      · simp at hscan
    have hc1 : cs[ptr + 1]? = some cs[ptr + 1] := List.getElem?_eq_getElem hnext_lt
    have hdig1 : isASCIIDigit cs[ptr + 1] = true := by
      unfold scanIPv4InIPv6Octet at hscan
      simp only [hnext_lt, ↓reduceDIte] at hscan
      split at hscan
      · assumption
      · simp at hscan
    rw [ipv4InIPv6Loop.eq_1]
    split
    · next heq => rw [hC] at heq; cases heq
    · next c heq =>
      have hceq : c = cs[ptr] := Option.some.inj (heq.symm.trans hC)
      subst hceq
      simp only [hgt, ↓reduceIte, hc_eq.1, hc_eq.2, beq_self_eq_true, Bool.true_and, hc1, hdig1,
        Bool.not_true, Bool.false_eq_true, decide_true]
      split
      · next heq => rw [hscan] at heq; cases heq
      · next p2' oct' heq =>
        have hpeq := Option.some.inj (heq.symm.trans hscan)
        cases hpeq
        rw [herrs]
  · simp only [hgt, ↓reduceIte] at hc_eq hscan herrs
    rw [ipv4InIPv6Loop.eq_1]
    split
    · next heq => rw [hC] at heq; cases heq
    · next c heq =>
      have hceq : c = cs[ptr] := Option.some.inj (heq.symm.trans hC)
      subst hceq
      simp only [hgt, ↓reduceIte, hc_eq, Bool.not_true, Bool.false_eq_true, dite_eq_right not_false]
      split
      · next heq => rw [hscan] at heq; cases heq
      · next p2' oct' heq =>
        have hpeq := Option.some.inj (heq.symm.trans hscan)
        cases hpeq
        rw [herrs]

private theorem ipv4InIPv6Loop_of_valid (v4 : ValidIPv4Derivation) {cs pre : List Char}
    (hcs : cs = pre ++ v4.renderList)
    {address : List UInt16} {pieceIndex : Nat}
    (hlen : address.length = 8) (hp_lt : pieceIndex + 2 ≤ 8)
    (hz1 : address[pieceIndex]? = some 0) (hz2 : address[pieceIndex + 1]? = some 0) :
    ipv4InIPv6Loop cs pre.length address pieceIndex 0 [] =
      (some ((address.set pieceIndex v4.highPiece).set (pieceIndex + 1) v4.lowPiece, pieceIndex + 2), []) := by
  have hnotdot : isASCIIDigit '.' = false := by decide
  have hr : v4.renderList = v4.p0.renderList ++ '.' :: v4.p1.renderList ++ '.' :: v4.p2.renderList ++ '.' :: v4.p3.renderList := by
    simp [ValidIPv4Derivation.renderList, List.append_assoc]
  have hp0_lt : pre.length < cs.length := by
    have : 0 < v4.p0.renderList.length := by
      cases h0 : v4.p0.renderList with
      | nil => exact False.elim (v4.p0.renderList_ne_nil h0)
      | cons _ _ => simp
    rw [hcs, hr]; simp only [List.length_append, List.length_cons]; omega
  have hc0 : isASCIIDigit cs[pre.length] = true := by
    cases h0 : v4.p0.renderList with
    | nil => exact False.elim (v4.p0.renderList_ne_nil h0)
    | cons d0 tail0 =>
        have hget : cs[pre.length] = d0 := list_getElem_of_append
          (pre := pre) (post := tail0 ++ '.' :: v4.p1.renderList ++ '.' :: v4.p2.renderList ++ '.' :: v4.p3.renderList)
          (by rw [hcs, hr, h0]; simp [List.append_assoc]) hp0_lt
        rw [hget]
        exact List.all_eq_true.mp v4.p0.renderList_all_digits d0 (by rw [h0]; simp)
  have hs0 := scanIPv4InIPv6Octet_of_validPart v4.p0 cs pre
    ('.' :: (v4.p1.renderList ++ '.' :: (v4.p2.renderList ++ '.' :: v4.p3.renderList)))
    (by rw [hcs, hr]; simp [List.append_assoc]) (Or.inr ⟨'.', _, rfl, hnotdot⟩)
  have hp1_lt : pre.length + v4.p0.renderList.length < cs.length := by
    rw [hcs, hr]; simp only [List.length_append, List.length_cons]; omega
  have hc1 : cs[pre.length + v4.p0.renderList.length] = '.' :=
    list_getElem_of_append_at (pre := pre ++ v4.p0.renderList)
      (post := v4.p1.renderList ++ '.' :: (v4.p2.renderList ++ '.' :: v4.p3.renderList))
      (by rw [hcs, hr]; simp [List.append_assoc]) (by simp) hp1_lt
  have hs1 := scanIPv4InIPv6Octet_of_validPart v4.p1 cs (pre ++ v4.p0.renderList ++ ['.'])
    ('.' :: (v4.p2.renderList ++ '.' :: v4.p3.renderList))
    (by rw [hcs, hr]; simp [List.append_assoc]) (Or.inr ⟨'.', _, rfl, hnotdot⟩)
  have hp2_lt : pre.length + v4.p0.renderList.length + 1 + v4.p1.renderList.length < cs.length := by
    rw [hcs, hr]; simp only [List.length_append, List.length_cons]; omega
  have hc2 : cs[pre.length + v4.p0.renderList.length + 1 + v4.p1.renderList.length] = '.' :=
    list_getElem_of_append_at (pre := pre ++ v4.p0.renderList ++ ['.'] ++ v4.p1.renderList)
      (post := v4.p2.renderList ++ '.' :: v4.p3.renderList)
      (by rw [hcs, hr]; simp [List.append_assoc]) (by simp; omega) hp2_lt
  have hs2 := scanIPv4InIPv6Octet_of_validPart v4.p2 cs (pre ++ v4.p0.renderList ++ ['.'] ++ v4.p1.renderList ++ ['.'])
    ('.' :: v4.p3.renderList)
    (by rw [hcs, hr]; simp [List.append_assoc]) (Or.inr ⟨'.', _, rfl, hnotdot⟩)
  have hp3_lt : pre.length + v4.p0.renderList.length + 1 + v4.p1.renderList.length + 1 + v4.p2.renderList.length < cs.length := by
    rw [hcs, hr]; simp only [List.length_append, List.length_cons]; omega
  have hc3 : cs[pre.length + v4.p0.renderList.length + 1 + v4.p1.renderList.length + 1 + v4.p2.renderList.length] = '.' :=
    list_getElem_of_append_at
      (pre := pre ++ v4.p0.renderList ++ ['.'] ++ v4.p1.renderList ++ ['.'] ++ v4.p2.renderList)
      (post := v4.p3.renderList)
      (by rw [hcs, hr]; simp [List.append_assoc]) (by simp; omega) hp3_lt
  have hs3 := scanIPv4InIPv6Octet_of_validPart v4.p3 cs
    (pre ++ v4.p0.renderList ++ ['.'] ++ v4.p1.renderList ++ ['.'] ++ v4.p2.renderList ++ ['.']) []
    (by rw [hcs, hr]; simp [List.append_assoc]) (Or.inl rfl)
  have hp4_none : cs[pre.length + v4.p0.renderList.length + 1 + v4.p1.renderList.length + 1 +
      v4.p2.renderList.length + 1 + v4.p3.renderList.length]? = none := by
    rw [List.getElem?_eq_none_iff, hcs, hr]
    simp only [List.length_append, List.length_cons]
    omega
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.add_assoc] at hs1 hs2 hs3
  simp only [Nat.add_assoc] at hp1_lt hp2_lt hp3_lt hc1 hc2 hc3 hp4_none
  rw [ipv4InIPv6Loop_step cs pre.length address pieceIndex 0 [] hp0_lt hc0 _ _
    (congrArg Prod.fst hs0) (congrArg Prod.snd hs0)]
  dsimp only
  rw [ipv4InIPv6Loop_step cs _ _ _ 1 [] hp1_lt ⟨hc1, by omega⟩ _ _
    (congrArg Prod.fst hs1) (congrArg Prod.snd hs1)]
  dsimp only
  rw [ipv4InIPv6Loop_step cs _ _ _ 2 [] hp2_lt ⟨hc2, by omega⟩ _ _
    (congrArg Prod.fst hs2) (congrArg Prod.snd hs2)]
  dsimp only
  rw [ipv4InIPv6Loop_step cs _ _ _ 3 [] hp3_lt ⟨hc3, by omega⟩ _ _
    (congrArg Prod.fst hs3) (congrArg Prod.snd hs3)]
  dsimp only
  rw [ipv4InIPv6Loop.eq_1]
  split
  · simp only [Bool.false_eq_true, ↓reduceIte,
      show ((0 + 1 == 2) || (0 + 1 == 4)) = false from rfl,
      show ((1 + 1 == 2) || (1 + 1 == 4)) = true from rfl,
      show ((2 + 1 == 2) || (2 + 1 == 4)) = false from rfl,
      show ((3 + 1 == 2) || (3 + 1 == 4)) = true from rfl]
    have hv0_lt : v4.p0.val < 65536 := by have := v4.p0.val_le; omega
    have hv2_lt : v4.p2.val < 65536 := by have := v4.p2.val_le; omega
    have ha1_get : ((address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + v4.p0.val)))[pieceIndex]?.getD 0).toNat = v4.p0.val := by
      rw [hz1]; simp [List.getElem?_set_self (by omega : pieceIndex < address.length), UInt16.toNat_ofNat', Nat.mod_eq_of_lt hv0_lt]
    have ha2_eq : (address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + v4.p0.val))).set pieceIndex
        (UInt16.ofNat (((address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + v4.p0.val)))[pieceIndex]?.getD 0).toNat * 0x100 + v4.p1.val))
        = address.set pieceIndex v4.highPiece := by
      rw [ha1_get, List.set_set]; rfl
    rw [ha2_eq]
    have ha2_get_next : (address.set pieceIndex v4.highPiece)[pieceIndex + 1]? = some 0 := by
      rw [List.getElem?_set_ne (by omega)]; exact hz2
    have ha3_get : (((address.set pieceIndex v4.highPiece).set (pieceIndex + 1)
        (UInt16.ofNat (((address.set pieceIndex v4.highPiece)[pieceIndex + 1]?.getD 0).toNat * 0x100 + v4.p2.val)))[pieceIndex + 1]?.getD 0).toNat = v4.p2.val := by
      rw [ha2_get_next]
      have hlen2 : pieceIndex + 1 < (address.set pieceIndex v4.highPiece).length := by simp [hlen]; omega
      simp [List.getElem?_set_self hlen2, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hv2_lt]
    have ha4_eq : ((address.set pieceIndex v4.highPiece).set (pieceIndex + 1)
        (UInt16.ofNat (((address.set pieceIndex v4.highPiece)[pieceIndex + 1]?.getD 0).toNat * 0x100 + v4.p2.val))).set (pieceIndex + 1)
        (UInt16.ofNat ((((address.set pieceIndex v4.highPiece).set (pieceIndex + 1)
          (UInt16.ofNat (((address.set pieceIndex v4.highPiece)[pieceIndex + 1]?.getD 0).toNat * 0x100 + v4.p2.val)))[pieceIndex + 1]?.getD 0).toNat * 0x100 + v4.p3.val))
        = (address.set pieceIndex v4.highPiece).set (pieceIndex + 1) v4.lowPiece := by
      rw [ha3_get, List.set_set]; rfl
    rw [ha4_eq]
    rw [ite_eq_right (by decide)]
  · next heq =>
    rw [hp4_none] at heq; cases heq

private theorem scanIPv4InIPv6Octet_err_monotone (cs : List Char) (ptr : Nat) (piece : Option Nat) (errs : List ValidationError) :
    ∃ extra, (scanIPv4InIPv6Octet cs ptr piece errs).2 = errs ++ extra := by
  unfold scanIPv4InIPv6Octet
  by_cases hlt : ptr < cs.length
  · simp only [hlt, ↓reduceDIte]
    by_cases hdig : isASCIIDigit cs[ptr]
    · simp only [hdig, ↓reduceIte]
      cases piece with
      | none => exact scanIPv4InIPv6Octet_err_monotone cs (ptr + 1) _ errs
      | some p =>
          by_cases hp0 : p = 0
          · simp [hp0]
          · have hp0b : (p == 0) = false := beq_false_of_ne hp0
            simp only [hp0b, Bool.false_eq_true, ↓reduceIte]
            by_cases hgt : 255 < p * 10 + decDigitVal cs[ptr]
            · simp [hgt]
            · simp only [hgt, ↓reduceIte]
              exact scanIPv4InIPv6Octet_err_monotone cs (ptr + 1) _ errs
    · simp [hdig]
  · simp [hlt]
termination_by cs.length - ptr
decreasing_by all_goals omega

private theorem ipv4InIPv6Loop_err_monotone (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex numsSeen : Nat) (errs : List ValidationError) :
    ∃ extra, (ipv4InIPv6Loop cs ptr address pieceIndex numsSeen errs).2 = errs ++ extra := by
  rw [ipv4InIPv6Loop.eq_1]
  dsimp only
  cases hC : cs[ptr]? with
  | none => by_cases hns : numsSeen ≠ 4 <;> simp [hns]
  | some c =>
      by_cases hgt : numsSeen > 0
      · by_cases hcd : (c == '.' && decide (numsSeen < 4)) = true
        · simp only [hgt, hcd, ↓reduceIte]
          cases hC1 : cs[ptr + 1]? with
          | none => exact ⟨_, rfl⟩
          | some d =>
              by_cases hdig : (!isASCIIDigit d) = true
              · simp [hdig]
              · simp only [hdig, Bool.false_eq_true, ↓reduceIte]
                rcases scanIPv4InIPv6Octet_err_monotone cs (ptr + 1) none errs with ⟨ex1, hex1⟩
                cases hres : (scanIPv4InIPv6Octet cs (ptr + 1) none errs).1 with
                | none => exact ⟨ex1, hex1⟩
                | some p2o =>
                    rcases p2o with ⟨ptr2, octet⟩
                    rcases ipv4InIPv6Loop_err_monotone cs ptr2
                        (address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + octet)))
                        (if (numsSeen + 1 == 2 || numsSeen + 1 == 4) = true then pieceIndex + 1 else pieceIndex)
                        (numsSeen + 1) (scanIPv4InIPv6Octet cs (ptr + 1) none errs).2 with ⟨ex2, hex2⟩
                    exact ⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩
        · simp [hgt, hcd]
      · simp only [hgt, ↓reduceIte]
        by_cases hdig : (!isASCIIDigit c) = true
        · simp [hdig]
        · simp only [hdig, Bool.false_eq_true]
          have hstep : scanIPv4InIPv6Octet cs ptr none errs =
              scanIPv4InIPv6Octet cs (ptr + 1) (some (decDigitVal c)) errs := by
            have hlt := URL.Spec.getElem?_some_lt hC
            have hc_eq : cs[ptr] = c := by rw [List.getElem?_eq_some_iff] at hC; exact hC.2
            have hdc : isASCIIDigit c = true := by simp at hdig; exact hdig
            rw [scanIPv4InIPv6Octet.eq_1]
            simp only [hlt, ↓reduceDIte, hc_eq, hdc, ↓reduceIte]
          rw [hstep]
          simp only [dite_eq_right not_false]
          rcases scanIPv4InIPv6Octet_err_monotone cs (ptr + 1) (some (decDigitVal c)) errs with ⟨ex1, hex1⟩
          cases hres : (scanIPv4InIPv6Octet cs (ptr + 1) (some (decDigitVal c)) errs).1 with
          | none => exact ⟨ex1, hex1⟩
          | some p2o =>
              rcases p2o with ⟨ptr2, octet⟩
              rcases ipv4InIPv6Loop_err_monotone cs ptr2
                  (address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + octet)))
                  (if (numsSeen + 1 == 2 || numsSeen + 1 == 4) = true then pieceIndex + 1 else pieceIndex)
                  (numsSeen + 1) (scanIPv4InIPv6Octet cs (ptr + 1) (some (decDigitVal c)) errs).2 with ⟨ex2, hex2⟩
              exact ⟨ex1 ++ ex2, by rw [hex2, hex1, List.append_assoc]⟩
termination_by cs.length - ptr
decreasing_by
  all_goals
    first
    | exact (by
        have hb := scanIPv4InIPv6Octet_bounds cs (ptr + 1) none errs _ _ hres
        have hlt := URL.Spec.getElem?_some_lt hC
        omega)
    | exact (by
        have hb := scanIPv4InIPv6Octet_bounds cs (ptr + 1) (some (decDigitVal c)) errs _ _ hres
        have hlt := URL.Spec.getElem?_some_lt hC
        omega)

private theorem scanIPv4InIPv6Octet_complete (cs : List Char) (ptr : Nat) (piece : Option Nat)
    (p' val : Nat) (hptr : ptr ≤ cs.length) (hpiece : ∀ p, piece = some p → p ≤ 255)
    (h : scanIPv4InIPv6Octet cs ptr piece [] = (some (p', val), [])) :
    match piece with
    | none =>
        let seg := (cs.drop ptr).take (p' - ptr)
        isValidIPv4PartList seg = true ∧ parseDecNatList seg = val ∧ ptr < p' ∧ p' ≤ cs.length ∧
          (p' = cs.length ∨ ∃ c, cs[p']? = some c ∧ isASCIIDigit c = false)
    | some p =>
        (p = 0 → p' = ptr ∧ val = 0) ∧
        let seg := (cs.drop ptr).take (p' - ptr)
        seg.all isASCIIDigit = true ∧
        seg.foldl (fun a c => a * 10 + decDigitVal c) p = val ∧ val ≤ 255 ∧ ptr ≤ p' ∧ p' ≤ cs.length ∧
          (p' = cs.length ∨ ∃ c, cs[p']? = some c ∧ isASCIIDigit c = false) := by
  unfold scanIPv4InIPv6Octet at h
  by_cases hlt : ptr < cs.length
  · simp only [hlt, ↓reduceDIte] at h
    by_cases hdig : isASCIIDigit cs[ptr]
    · simp only [hdig, ↓reduceIte] at h
      have hdrop : cs.drop ptr = cs[ptr] :: cs.drop (ptr + 1) := List.drop_eq_getElem_cons hlt
      cases piece with
      | none =>
          have hd10 := decDigitVal_lt_10 hdig
          have ih := scanIPv4InIPv6Octet_complete cs (ptr + 1) (some (decDigitVal cs[ptr])) p' val
            (by omega) (fun p hp => by cases hp; omega) h
          dsimp only at ih ⊢
          rcases ih with ⟨hz0, hall, hval, hle255, hle_p', hp'_cs, hafter⟩
          have hsub : p' - ptr = (p' - (ptr + 1)) + 1 := by omega
          have hseg_eq : (cs.drop ptr).take (p' - ptr) = cs[ptr] :: (cs.drop (ptr + 1)).take (p' - (ptr + 1)) := by
            rw [hdrop, hsub]; rfl
          have hall' : ((cs.drop ptr).take (p' - ptr)).all isASCIIDigit = true := by
            rw [hseg_eq]; simp [hdig, hall]
          have hlead : (((cs.drop ptr).take (p' - ptr)).length == 1 ||
              ((cs.drop ptr).take (p' - ptr)).head? != some '0') = true := by
            by_cases h0 : cs[ptr] = '0'
            · have hdec0 : decDigitVal cs[ptr] = 0 := by rw [h0]; rfl
              rcases hz0 hdec0 with ⟨hp'_eq, _⟩
              have hlen1 : ((cs.drop ptr).take (p' - ptr)).length = 1 := by
                have hdiff : p' - ptr = 1 := by omega
                rw [hdrop, hdiff]
                simp [Nat.min_eq_left (by omega : 1 ≤ cs.length - ptr)]
              simp [hlen1]
            · rw [hseg_eq]; simp [h0]
          have hval' : parseDecNatList ((cs.drop ptr).take (p' - ptr)) = val := by
            rw [hseg_eq]; simpa [parseDecNatList] using hval
          have hvalid : isValidIPv4PartList ((cs.drop ptr).take (p' - ptr)) = true := by
            have hnb : ((cs.drop ptr).take (p' - ptr)).isEmpty = false := by rw [hseg_eq]; rfl
            simp only [isValidIPv4PartList, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
            exact ⟨⟨⟨hnb, hall'⟩, hlead⟩, by rw [hval']; exact hle255⟩
          exact ⟨hvalid, hval', by omega, hp'_cs, hafter⟩
      | some p =>
          by_cases hz : p == 0
          · simp [hz] at h
          · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hgt : p * 10 + decDigitVal cs[ptr] > 255
            · simp [hgt] at h
            · simp only [hgt, ↓reduceIte] at h
              have ih := scanIPv4InIPv6Octet_complete cs (ptr + 1) (some (p * 10 + decDigitVal cs[ptr])) p' val
                (by omega) (fun q hq => by cases hq; omega) h
              dsimp only at ih ⊢
              rcases ih with ⟨_, hall, hval, hle255, hle_p', hp'_cs, hafter⟩
              have hsub : p' - ptr = (p' - (ptr + 1)) + 1 := by omega
              have hseg_eq : (cs.drop ptr).take (p' - ptr) = cs[ptr] :: (cs.drop (ptr + 1)).take (p' - (ptr + 1)) := by
                rw [hdrop, hsub]; rfl
              have hpne : p ≠ 0 := fun h0 => hz (beq_iff_eq.mpr h0)
              refine ⟨fun h0 => False.elim (hpne h0), ?_, ?_, hle255, by omega, hp'_cs, hafter⟩
              · rw [hseg_eq]; simp [hdig, hall]
              · rw [hseg_eq]; simpa using hval
    · simp only [hdig, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Option.map_eq_some_iff,
        Prod.mk.injEq] at h
      rcases h with ⟨⟨v0, hv0, rfl, rfl⟩, _⟩
      cases piece with
      | none => simp at hv0
      | some p =>
          cases hv0
          refine ⟨fun h0 => ⟨rfl, h0⟩, by simp, by simp, hpiece v0 rfl, by omega, by omega,
            Or.inr ⟨cs[ptr], List.getElem?_eq_getElem hlt, Bool.eq_false_iff.mpr hdig⟩⟩
  · simp only [hlt, ↓reduceDIte, Prod.mk.injEq, Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨v0, hv0, rfl, rfl⟩, _⟩
    cases piece with
    | none => simp at hv0
    | some p =>
        cases hv0
        refine ⟨fun h0 => ⟨rfl, h0⟩, by simp, by simp, hpiece v0 rfl, by omega, by omega, Or.inl (by omega)⟩
termination_by cs.length - ptr
decreasing_by all_goals omega

private theorem ipv4InIPv6Loop_complete (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex : Nat) (hptr : ptr < cs.length) (hdig0 : isASCIIDigit cs[ptr] = true)
    (hlen : address.length = 8) (hp_lt : pieceIndex + 2 ≤ 8)
    (hz1 : address[pieceIndex]? = some 0) (hz2 : address[pieceIndex + 1]? = some 0)
    {addr' : List UInt16} {pIdx' : Nat}
    (h : ipv4InIPv6Loop cs ptr address pieceIndex 0 [] = (some (addr', pIdx'), [])) :
    ∃ v4 : ValidIPv4Derivation,
      cs.drop ptr = v4.renderList ∧
      pIdx' = pieceIndex + 2 ∧
      addr' = (address.set pieceIndex v4.highPiece).set (pieceIndex + 1) v4.lowPiece := by
  have hC0 : cs[ptr]? = some cs[ptr] := List.getElem?_eq_getElem hptr
  rw [ipv4InIPv6Loop.eq_1] at h
  split at h
  · next heq => rw [hC0] at heq; cases heq
  · next c0 heq0 =>
    have hc0_eq : c0 = cs[ptr] := Option.some.inj (heq0.symm.trans hC0)
    subst hc0_eq
    simp only [show ¬ (0 : Nat) > 0 from by omega, ↓reduceIte, hdig0, Bool.not_true,
      Bool.false_eq_true, dite_eq_right not_false] at h
    split at h
    · cases h
    · next p1 v0 hs0 =>
        simp only [show (0 + 1 : Nat) = 1 from rfl, show ((1 == 2) || (1 == 4)) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] at h
        have herr0 : (scanIPv4InIPv6Octet cs ptr none []).2 = [] := by
          have hm := ipv4InIPv6Loop_err_monotone cs p1
            (address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + v0)))
            pieceIndex 1 (scanIPv4InIPv6Octet cs ptr none []).2
          exact eq_nil_of_append_eq_nil_prefix hm (congrArg Prod.snd h)
        have hsc0 : scanIPv4InIPv6Octet cs ptr none [] = (some (p1, v0), []) := by
          cases hr : scanIPv4InIPv6Octet cs ptr none []
          simp only [hr] at hs0 herr0; rw [hs0, herr0]
        have h0 := scanIPv4InIPv6Octet_complete cs ptr none p1 v0 (by omega) (fun _ hc => nomatch hc) hsc0
        dsimp only at h0
        rcases h0 with ⟨hval0, hv0_eq, hp1_gt, hp1_le, hafter0⟩
        rw [herr0] at h
        -- Step 1 (`numsSeen = 1`)
        rw [ipv4InIPv6Loop.eq_1] at h
        split at h
        · simp at h
        · next c1 hC1 =>
          have hc1_dot : c1 = '.' := by
            by_cases hd : c1 == '.'
            · exact eq_of_beq hd
            · simp [hd] at h
          subst hc1_dot
          have hp1_lt : p1 < cs.length := URL.Spec.getElem?_some_lt hC1
          simp only [show (1 : Nat) > 0 from by omega, ↓reduceIte, beq_self_eq_true,
            show decide ((1 : Nat) < 4) = true from rfl, Bool.true_and] at h
          split at h
          · simp at h
          · next d1 hC11 =>
            have hp11_lt : p1 + 1 < cs.length := URL.Spec.getElem?_some_lt hC11
            have hd1_eq : d1 = cs[p1 + 1] := Option.some.inj (hC11.symm.trans (List.getElem?_eq_getElem hp11_lt))
            have hdig1 : isASCIIDigit cs[p1 + 1] = true := by
              by_cases hd : isASCIIDigit cs[p1 + 1]
              · exact hd
              · have hnd : isASCIIDigit d1 = false := by rw [hd1_eq]; exact Bool.eq_false_iff.mpr hd
                simp [hnd] at h
            simp only [hd1_eq, hdig1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases h
            · next p2 v1 hs1 =>
                simp only [show (1 + 1 : Nat) = 2 from rfl, Bool.true_or, ↓reduceIte] at h
                have herr1 : (scanIPv4InIPv6Octet cs (p1 + 1) none []).2 = [] :=
                  eq_nil_of_append_eq_nil_prefix
                    (ipv4InIPv6Loop_err_monotone cs p2 _ (pieceIndex + 1) 2 _)
                    (congrArg Prod.snd h)
                have hsc1 : scanIPv4InIPv6Octet cs (p1 + 1) none [] = (some (p2, v1), []) := by
                  cases hr : scanIPv4InIPv6Octet cs (p1 + 1) none []
                  simp only [hr] at hs1 herr1; rw [hs1, herr1]
                have h1 := scanIPv4InIPv6Octet_complete cs (p1 + 1) none p2 v1 (by omega) (fun _ hc => nomatch hc) hsc1
                dsimp only at h1
                rcases h1 with ⟨hval1, hv1_eq, hp2_gt, hp2_le, _⟩
                rw [herr1] at h
                -- Step 2 (`numsSeen = 2`)
                rw [ipv4InIPv6Loop.eq_1] at h
                split at h
                · simp at h
                · next c2 hC2 =>
                  have hc2_dot : c2 = '.' := by
                    by_cases hd : c2 == '.'
                    · exact eq_of_beq hd
                    · simp [hd] at h
                  subst hc2_dot
                  have hp2_lt : p2 < cs.length := URL.Spec.getElem?_some_lt hC2
                  simp only [show (2 : Nat) > 0 from by omega, ↓reduceIte, beq_self_eq_true,
                    show decide ((2 : Nat) < 4) = true from rfl, Bool.true_and] at h
                  split at h
                  · simp at h
                  · next d2 hC21 =>
                    have hp21_lt : p2 + 1 < cs.length := URL.Spec.getElem?_some_lt hC21
                    have hd2_eq : d2 = cs[p2 + 1] := Option.some.inj (hC21.symm.trans (List.getElem?_eq_getElem hp21_lt))
                    have hdig2 : isASCIIDigit cs[p2 + 1] = true := by
                      by_cases hd : isASCIIDigit cs[p2 + 1]
                      · exact hd
                      · have hnd : isASCIIDigit d2 = false := by rw [hd2_eq]; exact Bool.eq_false_iff.mpr hd
                        simp [hnd] at h
                    simp only [hd2_eq, hdig2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    split at h
                    · cases h
                    · next p3 v2 hs2 =>
                        simp only [show (2 + 1 : Nat) = 3 from rfl, show ((3 == 2) || (3 == 4)) = false from rfl,
                          Bool.false_eq_true, ↓reduceIte] at h
                        have herr2 : (scanIPv4InIPv6Octet cs (p2 + 1) none []).2 = [] :=
                          eq_nil_of_append_eq_nil_prefix
                            (ipv4InIPv6Loop_err_monotone cs p3 _ (pieceIndex + 1) 3 _)
                            (congrArg Prod.snd h)
                        have hsc2 : scanIPv4InIPv6Octet cs (p2 + 1) none [] = (some (p3, v2), []) := by
                          cases hr : scanIPv4InIPv6Octet cs (p2 + 1) none []
                          simp only [hr] at hs2 herr2; rw [hs2, herr2]
                        have h2 := scanIPv4InIPv6Octet_complete cs (p2 + 1) none p3 v2 (by omega) (fun _ hc => nomatch hc) hsc2
                        dsimp only at h2
                        rcases h2 with ⟨hval2, hv2_eq, hp3_gt, hp3_le, _⟩
                        rw [herr2] at h
                        -- Step 3 (`numsSeen = 3`)
                        rw [ipv4InIPv6Loop.eq_1] at h
                        split at h
                        · simp at h
                        · next c3 hC3 =>
                          have hc3_dot : c3 = '.' := by
                            by_cases hd : c3 == '.'
                            · exact eq_of_beq hd
                            · simp [hd] at h
                          subst hc3_dot
                          have hp3_lt : p3 < cs.length := URL.Spec.getElem?_some_lt hC3
                          simp only [show (3 : Nat) > 0 from by omega, ↓reduceIte, beq_self_eq_true,
                            show decide ((3 : Nat) < 4) = true from rfl, Bool.true_and] at h
                          split at h
                          · simp at h
                          · next d3 hC31 =>
                            have hp31_lt : p3 + 1 < cs.length := URL.Spec.getElem?_some_lt hC31
                            have hd3_eq : d3 = cs[p3 + 1] := Option.some.inj (hC31.symm.trans (List.getElem?_eq_getElem hp31_lt))
                            have hdig3 : isASCIIDigit cs[p3 + 1] = true := by
                              by_cases hd : isASCIIDigit cs[p3 + 1]
                              · exact hd
                              · have hnd : isASCIIDigit d3 = false := by rw [hd3_eq]; exact Bool.eq_false_iff.mpr hd
                                simp [hnd] at h
                            simp only [hd3_eq, hdig3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                            split at h
                            · cases h
                            · next p4 v3 hs3 =>
                                simp only [show (3 + 1 : Nat) = 4 from rfl, Bool.or_true, ↓reduceIte] at h
                                have herr3 : (scanIPv4InIPv6Octet cs (p3 + 1) none []).2 = [] :=
                                  eq_nil_of_append_eq_nil_prefix
                                    (ipv4InIPv6Loop_err_monotone cs p4 _ (pieceIndex + 2) 4 _)
                                    (congrArg Prod.snd h)
                                have hsc3 : scanIPv4InIPv6Octet cs (p3 + 1) none [] = (some (p4, v3), []) := by
                                  cases hr : scanIPv4InIPv6Octet cs (p3 + 1) none []
                                  simp only [hr] at hs3 herr3; rw [hs3, herr3]
                                have h3 := scanIPv4InIPv6Octet_complete cs (p3 + 1) none p4 v3 (by omega) (fun _ hc => nomatch hc) hsc3
                                dsimp only at h3
                                rcases h3 with ⟨hval3, hv3_eq, hp4_gt, hp4_le, _⟩
                                rw [herr3] at h
                                -- Step 4 (`numsSeen = 4`)
                                rw [ipv4InIPv6Loop.eq_1] at h
                                split at h
                                · next hC4 =>
                                  simp only [show ¬ (4 : Nat) ≠ 4 from by omega, ↓reduceIte,
                                    Prod.mk.injEq, Option.some.injEq, and_true] at h
                                  have hp4_eq : p4 = cs.length := by
                                    rw [List.getElem?_eq_none_iff] at hC4; omega
                                  let part0 := ValidIPv4Part.ofList ((cs.drop ptr).take (p1 - ptr)) hval0
                                  let part1 := ValidIPv4Part.ofList ((cs.drop (p1 + 1)).take (p2 - (p1 + 1))) hval1
                                  let part2 := ValidIPv4Part.ofList ((cs.drop (p2 + 1)).take (p3 - (p2 + 1))) hval2
                                  let part3 := ValidIPv4Part.ofList ((cs.drop (p3 + 1)).take (p4 - (p3 + 1))) hval3
                                  have hrl0 : part0.renderList = (cs.drop ptr).take (p1 - ptr) := ValidIPv4Part.ofList_renderList _ hval0
                                  have hrl1 : part1.renderList = (cs.drop (p1 + 1)).take (p2 - (p1 + 1)) := ValidIPv4Part.ofList_renderList _ hval1
                                  have hrl2 : part2.renderList = (cs.drop (p2 + 1)).take (p3 - (p2 + 1)) := ValidIPv4Part.ofList_renderList _ hval2
                                  have hrl3 : part3.renderList = (cs.drop (p3 + 1)).take (p4 - (p3 + 1)) := ValidIPv4Part.ofList_renderList _ hval3
                                  let v4 : ValidIPv4Derivation := ⟨part0, part1, part2, part3⟩
                                  have hdrop_split : ∀ (a b : Nat), a ≤ b → (hb : b < cs.length) →
                                      cs.drop a = (cs.drop a).take (b - a) ++ cs[b] :: cs.drop (b + 1) := by
                                    intro a b hab hb
                                    have h1 := (List.take_append_drop (b - a) (cs.drop a)).symm
                                    have h2 : (cs.drop a).drop (b - a) = cs.drop b := by
                                      rw [List.drop_drop]; congr 1; omega
                                    rwa [h2, List.drop_eq_getElem_cons hb] at h1
                                  have hdrop3 : cs.drop (p3 + 1) = (cs.drop (p3 + 1)).take (p4 - (p3 + 1)) := by
                                    rw [hp4_eq]; exact (List.take_of_length_le (by simp)).symm
                                  have hc1_eq : cs[p1] = '.' := by rw [List.getElem?_eq_some_iff] at hC1; exact hC1.2
                                  have hc2_eq : cs[p2] = '.' := by rw [List.getElem?_eq_some_iff] at hC2; exact hC2.2
                                  have hc3_eq : cs[p3] = '.' := by rw [List.getElem?_eq_some_iff] at hC3; exact hC3.2
                                  refine ⟨v4, ?_, ?_, ?_⟩
                                  · rw [hdrop_split ptr p1 (by omega) hp1_lt, hc1_eq,
                                      hdrop_split (p1 + 1) p2 (by omega) hp2_lt, hc2_eq,
                                      hdrop_split (p2 + 1) p3 (by omega) hp3_lt, hc3_eq, hdrop3]
                                    simp only [ValidIPv4Derivation.renderList, v4, hrl0, hrl1, hrl2, hrl3,
                                      List.append_assoc, List.cons_append, List.nil_append]
                                  · exact h.2.symm
                                  · rw [← h.1]
                                    have hv0_val : part0.val = v0 := by
                                      rw [part0.val_eq_parseDecNatList, hrl0, hv0_eq]
                                    have hv1_val : part1.val = v1 := by
                                      rw [part1.val_eq_parseDecNatList, hrl1, hv1_eq]
                                    have hv2_val : part2.val = v2 := by
                                      rw [part2.val_eq_parseDecNatList, hrl2, hv2_eq]
                                    have hv3_val : part3.val = v3 := by
                                      rw [part3.val_eq_parseDecNatList, hrl3, hv3_eq]
                                    have hv0_lt : v0 < 65536 := by have := part0.val_le; omega
                                    have hv2_lt : v2 < 65536 := by have := part2.val_le; omega
                                    have ha1_get : ((address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + v0)))[pieceIndex]?.getD 0).toNat = v0 := by
                                      rw [hz1]; simp [List.getElem?_set_self (by omega : pieceIndex < address.length),
                                        UInt16.toNat_ofNat', Nat.mod_eq_of_lt hv0_lt]
                                    have ha2_eq : (address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + v0))).set pieceIndex
                                        (UInt16.ofNat (((address.set pieceIndex (UInt16.ofNat ((address[pieceIndex]?.getD 0).toNat * 0x100 + v0)))[pieceIndex]?.getD 0).toNat * 0x100 + v1))
                                        = address.set pieceIndex v4.highPiece := by
                                      rw [ha1_get, List.set_set]; simp [ValidIPv4Derivation.highPiece, v4, hv0_val, hv1_val]
                                    rw [ha2_eq]
                                    have ha2_get_next : (address.set pieceIndex v4.highPiece)[pieceIndex + 1]? = some 0 := by
                                      rw [List.getElem?_set_ne (by omega)]; exact hz2
                                    have ha3_get : (((address.set pieceIndex v4.highPiece).set (pieceIndex + 1)
                                        (UInt16.ofNat (((address.set pieceIndex v4.highPiece)[pieceIndex + 1]?.getD 0).toNat * 0x100 + v2)))[pieceIndex + 1]?.getD 0).toNat = v2 := by
                                      rw [ha2_get_next]
                                      have hlen2 : pieceIndex + 1 < (address.set pieceIndex v4.highPiece).length := by simp [hlen]; omega
                                      simp [List.getElem?_set_self hlen2, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hv2_lt]
                                    have ha4_eq : ((address.set pieceIndex v4.highPiece).set (pieceIndex + 1)
                                        (UInt16.ofNat (((address.set pieceIndex v4.highPiece)[pieceIndex + 1]?.getD 0).toNat * 0x100 + v2))).set (pieceIndex + 1)
                                        (UInt16.ofNat ((((address.set pieceIndex v4.highPiece).set (pieceIndex + 1)
                                          (UInt16.ofNat (((address.set pieceIndex v4.highPiece)[pieceIndex + 1]?.getD 0).toNat * 0x100 + v2)))[pieceIndex + 1]?.getD 0).toNat * 0x100 + v3))
                                        = (address.set pieceIndex v4.highPiece).set (pieceIndex + 1) v4.lowPiece := by
                                      rw [ha3_get, List.set_set]; simp [ValidIPv4Derivation.lowPiece, v4, hv2_val, hv3_val]
                                    exact ha4_eq
                                · simp at h

private theorem ipv6CompressSwapLoop_check (swaps : Nat) :
    ∀ (addr : List UInt16) (pieceIdx compress : Nat),
      addr.length = 8 →
      pieceIdx < 8 →
      1 ≤ compress →
      compress + swaps ≤ pieceIdx + 1 →
      (∀ k, compress + swaps ≤ k → k ≤ pieceIdx → addr[k]? = some 0) →
      let res := ipv6CompressSwapLoop addr pieceIdx swaps compress
      res.length = 8 ∧
      (∀ k, k < compress → res[k]? = addr[k]?) ∧
      (let zeros := pieceIdx + 1 - (compress + swaps)
       ∀ k, compress ≤ k → k ≤ pieceIdx →
         res[k]? =
           if k < compress + zeros then some 0
           else addr[compress + (k - (compress + zeros))]?) ∧
      (∀ k, pieceIdx < k → k < 8 → res[k]? = addr[k]?) := by
  induction swaps with
  | zero =>
      intro addr pieceIdx compress hlen hp8 hcomp hcs hz
      unfold ipv6CompressSwapLoop
      simp only [show (pieceIdx != 0 && (0 : Nat) > 0) = false from by simp]
      refine ⟨hlen, fun _ _ => rfl, ?_, fun _ _ _ => rfl⟩
      intro k hkc hkp
      have hlt : k < compress + (pieceIdx + 1 - (compress + 0)) := by omega
      simp only [hlt, ↓reduceIte]
      exact hz k (by omega) hkp
  | succ s ih =>
      intro addr pieceIdx compress hlen hp8 hcomp hcs hz
      have hcond : (pieceIdx != 0 && s + 1 > 0) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact ⟨by omega, by omega⟩
      rw [ipv6CompressSwapLoop.eq_1]
      simp only [hcond, ↓reduceDIte]
      let srcIdx := compress + (s + 1) - 1
      let vDst := addr[pieceIdx]?.getD 0
      let vSrc := addr[srcIdx]?.getD 0
      let addr' := (addr.set pieceIdx vSrc).set srcIdx vDst
      have hadr' : (addr.set pieceIdx (addr[compress + (s + 1) - 1]?.getD 0)).set (compress + (s + 1) - 1)
          (addr[pieceIdx]?.getD 0) = addr' := rfl
      rw [hadr']
      simp only [Nat.add_sub_cancel]
      have hsrc_le : srcIdx ≤ pieceIdx := by dsimp [srcIdx]; omega
      have hlen' : addr'.length = 8 := by simp [addr', hlen]
      by_cases hsame : srcIdx = pieceIdx
      · have hzero_eq : addr[pieceIdx]?.getD 0 = addr[srcIdx]?.getD 0 := by rw [hsame]
        have hz' : ∀ k, compress + s ≤ k → k ≤ pieceIdx - 1 → addr'[k]? = some 0 := by
          intro k hk1 hk2
          dsimp [addr', vDst, vSrc]
          rw [hsame, List.set_set]
          have hk_lt : k < pieceIdx := by omega
          rw [List.getElem?_set_ne (by omega)]
          exact hz k (by omega) (by omega)
        have hrec := ih addr' (pieceIdx - 1) compress hlen' (by omega) hcomp (by omega) hz'
        dsimp only at hrec ⊢
        rcases hrec with ⟨hrlen, hpre, hmid, hpost⟩
        refine ⟨hrlen, ?_, ?_, ?_⟩
        · intro k hkc
          rw [hpre k hkc]
          dsimp [addr']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        · intro k hkc hkp
          have hzero0 : pieceIdx + 1 - (compress + (s + 1)) = 0 := by dsimp [srcIdx] at hsame; omega
          have hzero1 : pieceIdx - 1 + 1 - (compress + s) = 0 := by dsimp [srcIdx] at hsame; omega
          by_cases hk_eq : k = pieceIdx
          · subst hk_eq
            have hpost' := hpost k (by dsimp [srcIdx] at hsame; omega) hp8
            rw [hpost']
            have hnlt : ¬ k < compress + 0 := by omega
            simp only [hzero0, hnlt, ↓reduceIte]
            dsimp [addr', vSrc]
            rw [hsame, List.set_set, List.getElem?_set_self (by omega)]
            have hget : addr[k]? = some (addr[k]?.getD 0) := by
              cases hg : addr[k]? with
              | none => exact False.elim (by rw [List.getElem?_eq_none_iff] at hg; omega)
              | some v => rfl
            rw [← hget]
            congr 1; omega
          · have hmid' := hmid k hkc (by omega)
            rw [hmid', hzero0]
            simp only [hzero1, Nat.add_zero] at *
            have hnlt : ¬ k < compress := by omega
            simp only [hnlt, ↓reduceIte]
            dsimp [addr']
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        · intro k hkp hk8
          rw [hpost k (by omega) hk8]
          dsimp [addr']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      · have hsrc_lt : srcIdx < pieceIdx := by omega
        have hdst_zero : addr[pieceIdx]? = some 0 := hz pieceIdx (by omega) (Nat.le_refl _)
        have hvdst : vDst = 0 := by simp [vDst, hdst_zero]
        have hz' : ∀ k, compress + s ≤ k → k ≤ pieceIdx - 1 → addr'[k]? = some 0 := by
          intro k hk1 hk2
          dsimp [addr']
          by_cases hks : k = srcIdx
          · subst hks
            rw [List.getElem?_set_self (by simp [hlen]; omega), hvdst]
          · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
            exact hz k (by omega) (by omega)
        have hrec := ih addr' (pieceIdx - 1) compress hlen' (by omega) hcomp (by omega) hz'
        dsimp only at hrec ⊢
        rcases hrec with ⟨hrlen, hpre, hmid, hpost⟩
        refine ⟨hrlen, ?_, ?_, ?_⟩
        · intro k hkc
          rw [hpre k hkc]
          dsimp [addr']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        · intro k hkc hkp
          have hzeq : pieceIdx - 1 + 1 - (compress + s) = pieceIdx + 1 - (compress + (s + 1)) := by omega
          by_cases hk_eq : k = pieceIdx
          · subst hk_eq
            have hnlt : ¬ k < compress + (k + 1 - (compress + (s + 1))) := by omega
            simp only [hnlt, ↓reduceIte]
            rw [hpost k (by omega) hp8]
            dsimp [addr', vSrc]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
            have hidx : compress + (k - (compress + (k + 1 - (compress + (s + 1))))) = srcIdx := by
              dsimp [srcIdx]; omega
            rw [hidx]
            cases hg : addr[srcIdx]? with
            | none => exact False.elim (by rw [List.getElem?_eq_none_iff] at hg; omega)
            | some v => rfl
          · have hmid' := hmid k hkc (by omega)
            rw [hmid', hzeq]
            by_cases hklt : k < compress + (pieceIdx + 1 - (compress + (s + 1)))
            · simp [hklt]
            · simp only [hklt, ↓reduceIte]
              have hidx_lt : compress + (k - (compress + (pieceIdx + 1 - (compress + (s + 1))))) < srcIdx := by
                dsimp [srcIdx]; omega
              dsimp [addr']
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        · intro k hkp hk8
          rw [hpost k (by omega) hk8]
          dsimp [addr']
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

private def writePieces (addr : List UInt16) (pIdx : Nat) : List ValidIPv6Piece → List UInt16
  | [] => addr
  | p :: ps => writePieces (addr.set pIdx p.val) (pIdx + 1) ps

private theorem writePieces_props (addr : List UInt16) (pIdx : Nat) (ps : List ValidIPv6Piece)
    (hlen : pIdx + ps.length ≤ addr.length) :
    (writePieces addr pIdx ps).length = addr.length ∧
    (∀ k, k < pIdx → (writePieces addr pIdx ps)[k]? = addr[k]?) ∧
    (∀ k, k < ps.length → (writePieces addr pIdx ps)[pIdx + k]? = (ps.map (·.val))[k]?) ∧
    (∀ k, pIdx + ps.length ≤ k → (writePieces addr pIdx ps)[k]? = addr[k]?) := by
  induction ps generalizing addr pIdx with
  | nil => simp [writePieces]
  | cons p ps ih =>
      simp only [List.length_cons] at hlen
      have hset_len : (addr.set pIdx p.val).length = addr.length := List.length_set
      have ih' := ih (addr.set pIdx p.val) (pIdx + 1) (by omega)
      rcases ih' with ⟨hl, hpre, hmid, hpost⟩
      refine ⟨by simpa [writePieces, hset_len] using hl, ?_, ?_, ?_⟩
      · intro k hk
        simpa [writePieces] using (hpre k (by omega)).trans (List.getElem?_set_ne (by omega))
      · intro k hk
        cases k with
        | zero =>
            simp only [writePieces, Nat.add_zero, List.map_cons, List.getElem?_cons_zero]
            rw [hpre pIdx (by omega), List.getElem?_set_self (by omega)]
        | succ m =>
            simp only [writePieces, List.map_cons, List.getElem?_cons_succ]
            rw [show pIdx + (m + 1) = (pIdx + 1) + m by omega]
            exact hmid m (by simp at hk; omega)
      · intro k hk
        simp only [writePieces, List.length_cons] at hk ⊢
        rw [hpost k (by omega), List.getElem?_set_ne (by omega)]

private theorem ipv6Loop_match1_ne_dot {α : Type} {c : Char} (hnc : c ≠ '.') (A : α) (F : Option Char → α) :
    (match (some c : Option Char) with | some '.' => A | c1Opt => F c1Opt) = F (some c) := by
  split
  · next heq => exact False.elim (hnc (Option.some.inj heq))
  · rfl

private theorem ipv6Loop_match1_none {α : Type} (A : α) (F : Option Char → α) :
    (match (none : Option Char) with | some '.' => A | c1Opt => F c1Opt) = F none := by
  split
  · next heq => cases heq
  · rfl

private theorem ipv6Loop_match2_other {α : Type} {c : Char} (hnc : c ≠ ':') (A B C : α) :
    (match (some c : Option Char) with | some ':' => A | some _ => B | none => C) = B := by
  split
  · next heq => exact False.elim (hnc (Option.some.inj heq))
  · rfl
  · next heq => cases heq

private theorem ipv6Loop_piece_eof (cs : List Char) (ptr : Nat) (addr : List UInt16)
    (pIdx : Nat) (compress : Option Nat) (c0 : Char)
    (hC : cs[ptr]? = some c0) (hp8 : pIdx ≠ 8) (hc0 : c0 ≠ ':')
    (ptr1 v len : Nat) (hscan : scanHex4Aux cs ptr 0 0 = (ptr1, v, len))
    (hc1 : cs[ptr1]? = none) (hadv : ptr < ptr1)
    (hlead : (len > 1 && v < Nat.pow 16 (len - 1)) = false) :
    ipv6Loop cs ptr addr pIdx compress [] =
      (some (addr.set pIdx (UInt16.ofNat v), pIdx + 1, compress), []) := by
  rw [ipv6Loop.eq_1]
  split
  · next heq => rw [hC] at heq; cases heq
  · next ch heq =>
    have hceq : ch = c0 := Option.some.inj (heq.symm.trans hC)
    subst hceq
    simp only [show (pIdx == 8) = false from beq_false_of_ne hp8,
      show (ch == ':') = false from beq_false_of_ne hc0, Bool.false_eq_true, ↓reduceIte,
      hscan, hc1, hlead, hadv, ↓reduceDIte]
    rw [ipv6Loop.eq_1]
    split
    · rfl
    · next heq => rw [hc1] at heq; cases heq

private theorem ipv6Loop_piece_colon (cs : List Char) (ptr : Nat) (addr : List UInt16)
    (pIdx : Nat) (compress : Option Nat) (c0 c1 : Char)
    (hC : cs[ptr]? = some c0) (hp8 : pIdx ≠ 8) (hc0 : c0 ≠ ':')
    (ptr1 v len : Nat) (hscan : scanHex4Aux cs ptr 0 0 = (ptr1, v, len))
    (hc1 : cs[ptr1]? = some ':') (hc2 : cs[ptr1 + 1]? = some c1) (hadv : ptr < ptr1 + 1)
    (hlead : (len > 1 && v < Nat.pow 16 (len - 1)) = false) :
    ipv6Loop cs ptr addr pIdx compress [] =
      ipv6Loop cs (ptr1 + 1) (addr.set pIdx (UInt16.ofNat v)) (pIdx + 1) compress [] := by
  rw [ipv6Loop.eq_1]
  split
  · next heq => rw [hC] at heq; cases heq
  · next ch heq =>
    have hceq : ch = c0 := Option.some.inj (heq.symm.trans hC)
    subst hceq
    simp only [show (pIdx == 8) = false from beq_false_of_ne hp8,
      show (ch == ':') = false from beq_false_of_ne hc0, Bool.false_eq_true, ↓reduceIte,
      hscan]
    split
    · next heq => rw [hc1] at heq; cases heq
    · split
      · next heq => rw [hc1] at heq; simp_all
      · next ptrNext errs' heq =>
        simp [hc1, hc2] at heq
        rcases heq with ⟨rfl, rfl⟩
        simp only [hlead, Bool.false_eq_true, ↓reduceIte, hadv, ↓reduceDIte]

private theorem ipv6Loop_of_pieces_prefix (ps : List ValidIPv6Piece) (hne : ps ≠ []) :
    ∀ (cs pre post : List Char) (addr : List UInt16) (pIdx : Nat) (compress : Option Nat),
      cs = pre ++ List.intercalate [':'] (ps.map ValidIPv6Piece.renderList) ++ post →
      (post = [] → pIdx + ps.length ≤ 8 →
        ipv6Loop cs pre.length addr pIdx compress [] =
          (some (writePieces addr pIdx ps, pIdx + ps.length, compress), [])) ∧
      (∀ c tl, post = ':' :: tl → tl ≠ [] → pIdx + ps.length ≤ 8 → c = ':' →
        ipv6Loop cs pre.length addr pIdx compress [] =
          ipv6Loop cs (pre.length + (List.intercalate [':'] (ps.map ValidIPv6Piece.renderList)).length + 1)
            (writePieces addr pIdx ps) (pIdx + ps.length) compress []) := by
  induction ps with
  | nil => exact False.elim (hne rfl)
  | cons p ps ih =>
      intro cs pre post addr pIdx compress hcs
      have hp_props := p.renderList_props
      have hp_ne := hp_props.1
      have hp_hex := hp_props.2.1
      have hp_len4 := hp_props.2.2.1
      have hp_lead := hp_props.2.2.2.1
      have hp_nc := hp_props.2.2.2.2.1
      have hp_c0 : ∃ c0 cs0, p.renderList = c0 :: cs0 := by
        cases h : p.renderList with
        | nil => exact False.elim (hp_ne h)
        | cons c0 cs0 => exact ⟨c0, cs0, rfl⟩
      rcases hp_c0 with ⟨c0, cs0, hp_eq⟩
      have hc0_nc : c0 ≠ ':' := fun h => hp_nc (by rw [hp_eq, h]; simp)
      have hlead_f : (p.renderList.length > 1 && p.val.toNat < 16 ^ (p.renderList.length - 1)) = false := by
        by_cases h1 : p.renderList.length > 1
        · simp only [h1, decide_true, Bool.true_and, decide_eq_false_iff_not, Nat.not_lt]
          have hln1 : (p.renderList.length == 1) = false := beq_false_of_ne (by omega)
          rw [hln1, Bool.false_or, hp_eq, List.head?_cons, bne_iff_ne, ne_eq, Option.some.injEq] at hp_lead
          cases p with
          | zero => simp [ValidIPv6Piece.renderList] at h1
          | nonzero d0 rest hd0 hne0 hrest hlen _ =>
              have hdig : isASCIIHexDigit d0 = true := hd0
              have hge1 : 1 ≤ hexDigitVal d0 := by
                by_cases h0 : hexDigitVal d0 = 0
                · exfalso
                  unfold hexDigitVal at h0
                  split at h0
                  · next hd =>
                    have := asciiDigit_bounds hd
                    have h48 : Char.toNat '0' = 48 := by decide
                    exact hne0 (Char.toNat_inj.mp (by omega))
                  · split at h0
                    · next hu => simp only [Bool.and_eq_true, decide_eq_true_eq] at hu; omega
                    · split at h0
                      · next hl => simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; omega
                      · exfalso
                        have hd := hdig
                        simp only [isASCIIHexDigit, isASCIIDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
                        omega
                · omega
              rw [ValidIPv6Piece.val_toNat]
              simp only [ValidIPv6Piece.renderList, List.length_cons, Nat.add_sub_cancel, parseHexNatList,
                List.foldl_cons, Nat.zero_mul, Nat.zero_add]
              have step_pow : ∀ (ls : List Char) (acc : Nat),
                  acc * 16 ^ ls.length ≤ ls.foldl (fun a c => a * 16 + hexDigitVal c) acc := by
                intro ls
                induction ls with
                | nil => intro acc; simp
                | cons y ys ihy =>
                    intro acc
                    simp only [List.foldl_cons, List.length_cons]
                    have hy := ihy (acc * 16 + hexDigitVal y)
                    have h' : acc * 16 ≤ acc * 16 + hexDigitVal y := by omega
                    have := Nat.mul_le_mul_right (16 ^ ys.length) h'
                    rw [Nat.mul_assoc, ← Nat.pow_succ'] at this
                    exact Nat.le_trans this hy
              have hge : hexDigitVal d0 * 16 ^ rest.length ≤ rest.foldl (fun a c => a * 16 + hexDigitVal c) (hexDigitVal d0) :=
                step_pow rest (hexDigitVal d0)
              have hmul : 1 * 16 ^ rest.length ≤ hexDigitVal d0 * 16 ^ rest.length :=
                Nat.mul_le_mul_right _ hge1
              omega
        · simp [h1]
      cases ps with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.intercalate_singleton, List.length_cons,
            List.length_nil] at hcs ⊢
          constructor
          · intro hpost hp8
            subst hpost
            simp only [List.append_nil] at hcs
            have hlt : pre.length < cs.length := by rw [hcs, hp_eq]; simp
            have hC : cs[pre.length]? = some c0 := by
              rw [List.getElem?_eq_getElem hlt]
              exact congrArg some (list_getElem_of_append (pre := pre) (post := cs0)
                (by rw [hcs, hp_eq]) hlt)
            have hscan := scanHex4Aux_of_digits cs pre p.renderList [] 0 0
              (by simpa using hcs) (by omega) hp_hex (Or.inl rfl)
            have hnp_none : cs[pre.length + p.renderList.length]? = none := by
              rw [List.getElem?_eq_none_iff, hcs]; simp
            have hval_eq : UInt16.ofNat (p.renderList.foldl (fun a c => a * 16 + hexDigitVal c) 0) = p.val := by
              rw [p.val_eq_parseHexNatList]; rfl
            have hlead_f' : (p.renderList.length > 1 &&
                p.renderList.foldl (fun a c => a * 16 + hexDigitVal c) 0 < 16 ^ (p.renderList.length - 1)) = false := by
              have hv_eq : (p.renderList.foldl (fun a c => a * 16 + hexDigitVal c) 0) = p.val.toNat := by
                rw [p.val_toNat]; rfl
              simpa [hv_eq] using hlead_f
            have hadv : pre.length < pre.length + p.renderList.length := by rw [hp_eq]; simp
            rw [ipv6Loop_piece_eof cs pre.length addr pIdx compress c0 hC (by omega) hc0_nc
              _ _ _ hscan hnp_none hadv (by simpa using hlead_f'), hval_eq]
            simp [writePieces, Nat.zero_add]
          · intro c tl hpost htl hp8 hc
            subst hpost
            have hlt : pre.length < cs.length := by rw [hcs, hp_eq]; simp
            have hC : cs[pre.length]? = some c0 := by
              rw [List.getElem?_eq_getElem hlt]
              exact congrArg some (list_getElem_of_append (pre := pre) (post := cs0 ++ ':' :: tl)
                (by rw [hcs, hp_eq]; simp [List.append_assoc]) hlt)
            have hscan := scanHex4Aux_of_digits cs pre p.renderList (':' :: tl) 0 0
              hcs (by omega) hp_hex (Or.inr (Or.inr ⟨':', tl, rfl, by decide⟩))
            have hnp_lt : pre.length + p.renderList.length < cs.length := by rw [hcs]; simp
            have hnp_col : cs[pre.length + p.renderList.length]? = some ':' := by
              rw [List.getElem?_eq_getElem hnp_lt]
              exact congrArg some (list_getElem_of_append_at (pre := pre ++ p.renderList) (post := tl)
                (by simpa [List.append_assoc] using hcs) (by simp) hnp_lt)
            have htl_lt : pre.length + p.renderList.length + 1 < cs.length := by
              cases htl_c : tl with
              | nil => exact False.elim (htl htl_c)
              | cons _ _ => rw [hcs, htl_c]; simp; omega
            have hnp1_some : cs[pre.length + p.renderList.length + 1]? = some cs[pre.length + p.renderList.length + 1] :=
              List.getElem?_eq_getElem htl_lt
            have hval_eq : UInt16.ofNat (p.renderList.foldl (fun a c => a * 16 + hexDigitVal c) 0) = p.val := by
              rw [p.val_eq_parseHexNatList]; rfl
            have hlead_f' : (p.renderList.length > 1 &&
                p.renderList.foldl (fun a c => a * 16 + hexDigitVal c) 0 < 16 ^ (p.renderList.length - 1)) = false := by
              have hv_eq : (p.renderList.foldl (fun a c => a * 16 + hexDigitVal c) 0) = p.val.toNat := by
                rw [p.val_toNat]; rfl
              simpa [hv_eq] using hlead_f
            have hadv : pre.length < pre.length + p.renderList.length + 1 := by omega
            rw [ipv6Loop_piece_colon cs pre.length addr pIdx compress c0 _ hC (by omega) hc0_nc
              _ _ _ hscan hnp_col hnp1_some hadv (by simpa using hlead_f'), hval_eq]
            simp [writePieces, Nat.zero_add]
      | cons p1 ps1 =>
          have htail_ne : p1 :: ps1 ≠ [] := by simp
          have hinter : List.intercalate [':'] ((p :: p1 :: ps1).map ValidIPv6Piece.renderList) =
              p.renderList ++ ':' :: List.intercalate [':'] ((p1 :: ps1).map ValidIPv6Piece.renderList) := by
            simp only [List.map_cons]
            rw [List.intercalate_cons_of_ne_nil (by simp)]
            simp [List.append_assoc]
          have htail_c0 : ∃ d0 ds0, (List.intercalate [':'] ((p1 :: ps1).map ValidIPv6Piece.renderList)) = d0 :: ds0 := by
            simp only [List.map_cons]
            cases hp1_c : p1.renderList with
            | nil => exact False.elim (p1.renderList_props.1 hp1_c)
            | cons d0 ds0 =>
                cases ps1 with
                | nil => exact ⟨d0, ds0, by simp⟩
                | cons p2 ps2 =>
                    exact ⟨d0, ds0 ++ ':' :: List.intercalate [':'] (p2.renderList :: ps2.map ValidIPv6Piece.renderList),
                      by
                        simp only [List.map_cons]
                        rw [List.intercalate_cons_of_ne_nil (by simp)]
                        simp only [List.cons_append, List.append_assoc]
                        rfl⟩
          rcases htail_c0 with ⟨d0, ds0, htail_eq⟩
          have hcs1 : cs = pre ++ p.renderList ++ (':' :: List.intercalate [':'] ((p1 :: ps1).map ValidIPv6Piece.renderList) ++ post) := by
            rw [hcs, hinter]; simp [List.append_assoc]
          have hlt : pre.length < cs.length := by rw [hcs1, hp_eq]; simp
          have hC : cs[pre.length]? = some c0 := by
            rw [List.getElem?_eq_getElem hlt]
            exact congrArg some (list_getElem_of_append (pre := pre)
              (post := cs0 ++ (':' :: List.intercalate [':'] ((p1 :: ps1).map ValidIPv6Piece.renderList) ++ post))
              (by rw [hcs1, hp_eq]; simp [List.append_assoc]) hlt)
          have hscan := scanHex4Aux_of_digits cs pre p.renderList
            (':' :: List.intercalate [':'] ((p1 :: ps1).map ValidIPv6Piece.renderList) ++ post) 0 0
            (by simpa [List.append_assoc] using hcs1) (by omega) hp_hex
            (Or.inr (Or.inr ⟨':', _, rfl, by decide⟩))
          have hnp_lt : pre.length + p.renderList.length < cs.length := by rw [hcs1]; simp
          have hnp_col : cs[pre.length + p.renderList.length]? = some ':' := by
            rw [List.getElem?_eq_getElem hnp_lt]
            exact congrArg some (list_getElem_of_append_at (pre := pre ++ p.renderList)
              (post := List.intercalate [':'] ((p1 :: ps1).map ValidIPv6Piece.renderList) ++ post)
              (by simpa [List.append_assoc] using hcs1) (by simp) hnp_lt)
          have hnp1_lt : pre.length + p.renderList.length + 1 < cs.length := by
            rw [hcs1, htail_eq]; simp; omega
          have hnp1_some : cs[pre.length + p.renderList.length + 1]? = some cs[pre.length + p.renderList.length + 1] :=
            List.getElem?_eq_getElem hnp1_lt
          have hval_eq : UInt16.ofNat (p.renderList.foldl (fun a c => a * 16 + hexDigitVal c) 0) = p.val := by
            rw [p.val_eq_parseHexNatList]; rfl
          have hlead_f' : (p.renderList.length > 1 &&
              p.renderList.foldl (fun a c => a * 16 + hexDigitVal c) 0 < 16 ^ (p.renderList.length - 1)) = false := by
            have hv_eq : (p.renderList.foldl (fun a c => a * 16 + hexDigitVal c) 0) = p.val.toNat := by
              rw [p.val_toNat]; rfl
            simpa [hv_eq] using hlead_f
          have hadv : pre.length < pre.length + p.renderList.length + 1 := by omega
          have hcs2 : cs = (pre ++ p.renderList ++ [':']) ++ List.intercalate [':'] ((p1 :: ps1).map ValidIPv6Piece.renderList) ++ post := by
            rw [hcs1]; simp [List.append_assoc]
          have hih := ih htail_ne cs (pre ++ p.renderList ++ [':']) post (addr.set pIdx p.val) (pIdx + 1) compress hcs2
          have hlen_pre' : (pre ++ p.renderList ++ [':']).length = pre.length + p.renderList.length + 1 := by
            simp; omega
          constructor
          · intro hpost hp8
            rw [ipv6Loop_piece_colon cs pre.length addr pIdx compress c0 _ hC (by simp at hp8; omega) hc0_nc
              _ _ _ hscan hnp_col hnp1_some hadv (by simpa using hlead_f'), hval_eq]
            have h1 := hih.1 hpost (by simp only [List.length_cons] at hp8 ⊢; omega)
            rw [hlen_pre'] at h1
            rw [h1]
            simp [writePieces, Nat.add_assoc]
            omega
          · intro c tl hpost htl hp8 hc
            rw [ipv6Loop_piece_colon cs pre.length addr pIdx compress c0 _ hC (by simp at hp8; omega) hc0_nc
              _ _ _ hscan hnp_col hnp1_some hadv (by simpa using hlead_f'), hval_eq]
            have h2 := hih.2 c tl hpost htl (by simp only [List.length_cons] at hp8 ⊢; omega) hc
            rw [hlen_pre'] at h2
            rw [h2, hinter]
            simp only [writePieces, List.length_append, List.length_cons, Nat.add_assoc]
            rw [show (1 : Nat) + ((List.intercalate [':'] (List.map ValidIPv6Piece.renderList (p1 :: ps1))).length + 1) =
                  (List.intercalate [':'] (List.map ValidIPv6Piece.renderList (p1 :: ps1))).length + (1 + 1) by omega,
                show (1 : Nat) + (ps1.length + 1) = ps1.length + (1 + 1) by omega]

private theorem ipv6Parser_of_two_colons {s : String} {rest : List Char}
    (hs : s.toList = ':' :: ':' :: rest) :
    ipv6Parser s =
      let loop := ipv6Loop (':' :: ':' :: rest) 2 (List.replicate 8 0) 1 (some 1) []
      match loop.1 with
      | none => { value := none, errors := loop.2 }
      | some (addr, pieceIdx, compress) =>
          match compress with
          | some comp => { value := some (ipv6CompressSwapLoop addr 7 (pieceIdx - comp) comp), errors := loop.2 }
          | none =>
              if pieceIdx ≠ 8 then { value := none, errors := loop.2 ++ [ValidationError.ipv6TooFewPieces] }
              else { value := some addr, errors := loop.2 } := by
  unfold ipv6Parser
  dsimp only
  rw [hs]
  rfl

private theorem ipv6Parser_of_head_ne {s : String} (h : s.toList.head? ≠ some ':') :
    ipv6Parser s =
      let loop := ipv6Loop s.toList 0 (List.replicate 8 0) 0 none []
      match loop.1 with
      | none => { value := none, errors := loop.2 }
      | some (addr, pieceIdx, compress) =>
          match compress with
          | some comp => { value := some (ipv6CompressSwapLoop addr 7 (pieceIdx - comp) comp), errors := loop.2 }
          | none =>
              if pieceIdx ≠ 8 then { value := none, errors := loop.2 ++ [ValidationError.ipv6TooFewPieces] }
              else { value := some addr, errors := loop.2 } := by
  unfold ipv6Parser
  dsimp only
  cases hcs : s.toList with
  | nil => rfl
  | cons c0 tl =>
      have hnc : c0 ≠ ':' := fun he => h (by simp [hcs, he])
      split
      · exfalso; simp_all
      · exfalso; simp_all
      · rfl

private theorem zeros8_getElem? {k : Nat} (hk : k < 8) :
    (List.replicate 8 (0 : UInt16))[k]? = some 0 := by
  simp only [List.getElem?_replicate, hk, ↓reduceIte]

private def pv4PrePieces : ValidIPv6PiecesAndIPv4Derivation → List ValidIPv6Piece
  | .ipv4Only _ => []
  | .withPieces prePs _ => prePs.pieces

private def pv4Tail : ValidIPv6PiecesAndIPv4Derivation → ValidIPv4Derivation
  | .ipv4Only v4 => v4
  | .withPieces _ v4 => v4

private theorem ipv6_pv4_loop_step (pv4 : ValidIPv6PiecesAndIPv4Derivation)
    (cs pre : List Char) (addr : List UInt16) (pIdx : Nat) (compress : Option Nat)
    (hcs : cs = pre ++ pv4.renderList)
    (hle : pIdx + pv4.effectiveLength ≤ 8)
    (haddr : addr.length = 8)
    (hz1 : ∀ k, pIdx ≤ k → k < 8 → addr[k]? = some 0) :
    let ps := pv4PrePieces pv4
    let addr1 := writePieces addr pIdx ps
    let v4 := pv4Tail pv4
    ipv6Loop cs pre.length addr pIdx compress [] =
      (some ((addr1.set (pIdx + ps.length) v4.highPiece).set (pIdx + ps.length + 1) v4.lowPiece,
        pIdx + pv4.effectiveLength, compress), []) := by
  have ipv4Only_step : ∀ (v4 : ValidIPv4Derivation) (cs' pre' : List Char)
      (addr' : List UInt16) (pIdx' : Nat) (compress' : Option Nat),
      cs' = pre' ++ v4.renderList →
      pIdx' + 2 ≤ 8 →
      addr'.length = 8 →
      addr'[pIdx']? = some 0 →
      addr'[pIdx' + 1]? = some 0 →
      ipv6Loop cs' pre'.length addr' pIdx' compress' [] =
        (some ((addr'.set pIdx' v4.highPiece).set (pIdx' + 1) v4.lowPiece, pIdx' + 2, compress'), []) := by
    intro v4 cs' pre' addr' pIdx' compress' hcs' hp' hlen' ha0 ha1
    have hp0_ne := v4.p0.renderList_ne_nil
    have hp0_dig := v4.p0.renderList_all_digits
    have hp0_hex : v4.p0.renderList.all isASCIIHexDigit = true := by
      simp only [List.all_eq_true] at hp0_dig ⊢
      intro c hc; simp [isASCIIHexDigit, hp0_dig c hc]
    have hp0_len : v4.p0.renderList.length ≤ 3 := by
      cases v4.p0 with
      | zero => simp [ValidIPv4Part.renderList]
      | nonzero d0 rest hd0 hne0 hrest hle_v =>
          have hge1 := decDigitVal_ge_1 hd0 hne0
          have hge := parseDecNatList_foldl_ge rest (decDigitVal d0)
          have hl : parseDecNatList (d0 :: rest) = rest.foldl (fun a c => a * 10 + decDigitVal c) (decDigitVal d0) := by
            simp [parseDecNatList]
          simp only [ValidIPv4Part.renderList, List.length_cons]
          by_cases hgt : 3 < rest.length + 1
          · exfalso
            have h3 : 3 ≤ rest.length := by omega
            have hpow : 1000 ≤ 10 ^ rest.length := by
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 10) h3
              have h10 : 10 ^ 3 = 1000 := by decide
              omega
            have hmul : 1000 ≤ decDigitVal d0 * 10 ^ rest.length :=
              Nat.le_trans hpow (Nat.le_mul_of_pos_left _ hge1)
            omega
          · omega
    have hr : v4.renderList = v4.p0.renderList ++ '.' :: (v4.p1.renderList ++ '.' :: (v4.p2.renderList ++ '.' :: v4.p3.renderList)) := by
      simp [ValidIPv4Derivation.renderList, List.append_assoc]
    have hcs_scan : cs' = pre' ++ v4.p0.renderList ++ ('.' :: (v4.p1.renderList ++ '.' :: (v4.p2.renderList ++ '.' :: v4.p3.renderList))) := by
      rw [hcs', hr]; simp [List.append_assoc]
    have hscan := scanHex4Aux_of_digits cs' pre' v4.p0.renderList
      ('.' :: (v4.p1.renderList ++ '.' :: (v4.p2.renderList ++ '.' :: v4.p3.renderList))) 0 0
      hcs_scan (by omega) hp0_hex (Or.inr (Or.inr ⟨'.', _, rfl, by decide⟩))
    have hp0_head : ∃ c0 cs0, v4.p0.renderList = c0 :: cs0 ∧ isASCIIDigit c0 = true := by
      cases hp0c : v4.p0.renderList with
      | nil => exact False.elim (hp0_ne hp0c)
      | cons c0 cs0 => exact ⟨c0, cs0, rfl, List.all_eq_true.mp hp0_dig c0 (by rw [hp0c]; simp)⟩
    rcases hp0_head with ⟨c0, cs0, hp0c, hc0_dig⟩
    have hc0_nc : c0 ≠ ':' := by intro h; subst h; cases hc0_dig
    have hptr : pre'.length < cs'.length := by rw [hcs_scan, hp0c]; simp
    have hC : cs'[pre'.length]? = some c0 := by
      rw [List.getElem?_eq_getElem hptr]
      exact congrArg some (list_getElem_of_append (pre := pre')
        (post := cs0 ++ '.' :: (v4.p1.renderList ++ '.' :: (v4.p2.renderList ++ '.' :: v4.p3.renderList)))
        (by rw [hcs_scan, hp0c]; simp [List.append_assoc]) hptr)
    have hnp_lt : pre'.length + v4.p0.renderList.length < cs'.length := by rw [hcs_scan]; simp
    have hC_dot : cs'[pre'.length + v4.p0.renderList.length]? = some '.' := by
      rw [List.getElem?_eq_getElem hnp_lt]
      exact congrArg some (list_getElem_of_append_at (pre := pre' ++ v4.p0.renderList)
        (post := v4.p1.renderList ++ '.' :: (v4.p2.renderList ++ '.' :: v4.p3.renderList))
        (by simpa [List.append_assoc] using hcs_scan) (by simp) hnp_lt)
    have hlen_nz : (v4.p0.renderList.length == 0) = false := by rw [hp0c]; rfl
    have hv4_res := ipv4InIPv6Loop_of_valid v4 hcs' hlen' hp' ha0 ha1
    rw [ipv6Loop.eq_1]
    split
    · next heq => rw [hC] at heq; cases heq
    · next ch heq =>
      have hceq : ch = c0 := Option.some.inj (heq.symm.trans hC)
      subst hceq
      simp only [show (pIdx' == 8) = false from beq_false_of_ne (by omega),
        show (ch == ':') = false from beq_false_of_ne hc0_nc, Bool.false_eq_true, ↓reduceIte]
      rw [hscan]
      dsimp only
      simp only [Nat.zero_add, hC_dot]
      simp only [hlen_nz, Bool.false_eq_true, ↓reduceIte,
        show ¬ pIdx' > 6 from by omega, Nat.add_sub_cancel, hv4_res, Option.map_some]
  cases pv4 with
  | ipv4Only v4 =>
      simp only [pv4PrePieces, pv4Tail, ValidIPv6PiecesAndIPv4Derivation.renderList,
        ValidIPv6PiecesAndIPv4Derivation.effectiveLength, List.length_nil, Nat.add_zero] at hcs hle haddr hz1 ⊢
      simpa [writePieces] using ipv4Only_step v4 cs pre addr pIdx compress hcs hle haddr
        (hz1 pIdx (by omega) (by omega)) (hz1 (pIdx + 1) (by omega) (by omega))
  | withPieces prePs v4 =>
      simp only [pv4PrePieces, pv4Tail, ValidIPv6PiecesAndIPv4Derivation.renderList,
        ValidIPv6PiecesAndIPv4Derivation.effectiveLength, ValidIPv6PiecesDerivation.renderList,
        ValidIPv6PiecesDerivation.effectiveLength] at hcs hle haddr hz1 ⊢
      have hv4_ne : v4.renderList ≠ [] := by
        intro hEq
        have hsp := congrArg (splitOnChar '.') hEq
        rw [v4.renderList_eq_intercalate, splitOnChar_of_intercalate '.' _ (by simp) (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact ValidIPv4Part.no_dot _)] at hsp
        simp [splitOnChar] at hsp
      have hcs1 : cs = pre ++ List.intercalate [':'] (prePs.pieces.map ValidIPv6Piece.renderList) ++ (':' :: v4.renderList) := by
        rw [hcs]; simp [List.append_assoc]
      have hpref := (ipv6Loop_of_pieces_prefix prePs.pieces prePs.nonempty cs pre (':' :: v4.renderList)
        addr pIdx compress hcs1).2 ':' v4.renderList rfl hv4_ne (by omega) rfl
      rw [hpref]
      let addr1 := writePieces addr pIdx prePs.pieces
      have hwp := writePieces_props addr pIdx prePs.pieces (by omega)
      have hcs_v4 : cs = (pre ++ List.intercalate [':'] (prePs.pieces.map ValidIPv6Piece.renderList) ++ [':']) ++ v4.renderList := by
        rw [hcs]; simp [List.append_assoc]
      have hpre_len : (pre ++ List.intercalate [':'] (prePs.pieces.map ValidIPv6Piece.renderList) ++ [':']).length =
          pre.length + (List.intercalate [':'] (prePs.pieces.map ValidIPv6Piece.renderList)).length + 1 := by
        simp; omega
      have hz_a : addr1[pIdx + prePs.pieces.length]? = some 0 := by
        rw [hwp.2.2.2 (pIdx + prePs.pieces.length) (by omega)]
        exact hz1 _ (by omega) (by omega)
      have hz_b : addr1[pIdx + prePs.pieces.length + 1]? = some 0 := by
        rw [hwp.2.2.2 (pIdx + prePs.pieces.length + 1) (by omega)]
        exact hz1 _ (by omega) (by omega)
      have hstep := ipv4Only_step v4 cs
        (pre ++ List.intercalate [':'] (prePs.pieces.map ValidIPv6Piece.renderList) ++ [':'])
        addr1 (pIdx + prePs.pieces.length) compress hcs_v4 (by omega) (by rw [hwp.1]; exact haddr) hz_a hz_b
      rw [hpre_len] at hstep
      simpa [Nat.add_assoc] using hstep

theorem ipv6Grammar_sound (d : ValidIPv6Derivation) :
    ipv6Parser d.render = ⟨some d.eval, []⟩ := by
  have head_ne_colon_pieces : ∀ (ps : ValidIPv6PiecesDerivation),
      ps.renderList.head? ≠ some ':' := by
    intro ps
    cases hps : ps.pieces with
    | nil => exact False.elim (ps.nonempty hps)
    | cons p0 rest =>
        have hp0 := p0.renderList_props
        cases hc0 : p0.renderList with
        | nil => exact False.elim (hp0.1 hc0)
        | cons c0 cs0 =>
            have hc0_nc : c0 ≠ ':' := fun h => hp0.2.2.2.2.1 (by rw [hc0, h]; simp)
            simp only [ValidIPv6PiecesDerivation.renderList, hps, List.map_cons]
            cases rest with
            | nil => simp [hc0, hc0_nc]
            | cons p1 r1 =>
                rw [List.intercalate_cons_of_ne_nil (by simp)]
                simp [hc0, hc0_nc]
  have head_ne_colon_pv4 : ∀ (pv4 : ValidIPv6PiecesAndIPv4Derivation),
      pv4.renderList.head? ≠ some ':' := by
    intro pv4
    cases pv4 with
    | withPieces prePs _ =>
        cases hps : prePs.pieces with
        | nil => exact False.elim (prePs.nonempty hps)
        | cons p0 rest =>
            have hp0 := p0.renderList_props
            cases hc0 : p0.renderList with
            | nil => exact False.elim (hp0.1 hc0)
            | cons c0 cs0 =>
                have hc0_nc : c0 ≠ ':' := fun h => hp0.2.2.2.2.1 (by rw [hc0, h]; simp)
                simp only [ValidIPv6PiecesAndIPv4Derivation.renderList, ValidIPv6PiecesDerivation.renderList,
                  hps, List.map_cons]
                cases rest with
                | nil => simp [hc0, hc0_nc]
                | cons p1 r1 =>
                    rw [List.intercalate_cons_of_ne_nil (by simp)]
                    simp [hc0, hc0_nc]
    | ipv4Only v4 =>
        simp only [ValidIPv6PiecesAndIPv4Derivation.renderList, ValidIPv4Derivation.renderList]
        cases h0 : v4.p0.renderList with
        | nil => exact False.elim (v4.p0.renderList_ne_nil h0)
        | cons c0 _ =>
            have hc0_nc : c0 ≠ ':' := by
              intro h; subst h
              have hdig := List.all_eq_true.mp v4.p0.renderList_all_digits ':' (by rw [h0]; simp)
              cases hdig
            simp [hc0_nc]
  have writePieces_eval : ∀ (addr : List UInt16) (pIdx : Nat) (ps : List ValidIPv6Piece),
      pIdx + ps.length ≤ addr.length →
      ∀ k, k < addr.length →
        (writePieces addr pIdx ps)[k]? =
          if k < pIdx then addr[k]?
          else if k < pIdx + ps.length then (ps.map ValidIPv6Piece.val)[k - pIdx]?
          else addr[k]? := by
    intro addr pIdx ps hlen k hk
    have hwp := writePieces_props addr pIdx ps hlen
    by_cases h1 : k < pIdx
    · simp only [h1, ↓reduceIte]; exact hwp.2.1 k h1
    · by_cases h2 : k < pIdx + ps.length
      · simp only [h1, ↓reduceIte, h2]
        have hadd : pIdx + (k - pIdx) = k := by omega
        have hk_ps : k - pIdx < ps.length := by omega
        have hmid := hwp.2.2.1 (k - pIdx) hk_ps
        rw [hadd] at hmid
        exact hmid
      · simp only [h1, ↓reduceIte, h2]; exact hwp.2.2.2 k (by omega)
  cases d with
  | fullPieces ps h8 =>
      simp only [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList, ValidIPv6Derivation.eval,
        ValidIPv6PiecesDerivation.effectiveLength] at h8 ⊢
      rw [ipv6Parser_of_head_ne (by simpa using head_ne_colon_pieces ps)]
      simp only [String.toList_ofList]
      have hloop := (ipv6Loop_of_pieces_prefix ps.pieces ps.nonempty ps.renderList [] []
        (List.replicate 8 0) 0 none (by simp [ValidIPv6PiecesDerivation.renderList])).1 rfl (by simp [h8])
      simp only [List.length_nil] at hloop
      rw [hloop]
      simp only [h8, ne_eq, not_true_eq_false, ↓reduceIte, ParseOutcome.mk.injEq, Option.some.injEq, and_true]
      apply List.ext_getElem
      · rw [(writePieces_props (List.replicate 8 0) 0 ps.pieces (by simp [h8])).1]
        simp [ValidIPv6PiecesDerivation.vals, h8]
      · intro k hk1 hk2
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hk1, ← List.getElem?_eq_getElem hk2]
        have hlen8 : (List.replicate 8 (0 : UInt16)).length = 8 := List.length_replicate
        rw [writePieces_eval (List.replicate 8 0) 0 ps.pieces (by omega) k (by
          simp [ValidIPv6PiecesDerivation.vals] at hk2; omega)]
        have hk_ps : k < ps.pieces.length := by simp [ValidIPv6PiecesDerivation.vals] at hk2; omega
        simp only [Nat.not_lt_zero, ↓reduceIte, show k < 0 + ps.pieces.length from by omega,
          Nat.sub_zero, ValidIPv6PiecesDerivation.vals]
  | fullPiecesAndIPv4 pv4 h8 =>
      simp only [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList, ValidIPv6Derivation.eval] at h8 ⊢
      rw [ipv6Parser_of_head_ne (by simpa using head_ne_colon_pv4 pv4)]
      simp only [String.toList_ofList]
      have hloop := ipv6_pv4_loop_step pv4 pv4.renderList [] (List.replicate 8 0) 0 none
        rfl (by omega) List.length_replicate (fun k _ hk => zeros8_getElem? hk)
      simp only [List.length_nil, Nat.zero_add] at hloop
      rw [hloop]
      simp only [h8, ne_eq, not_true_eq_false, ↓reduceIte, ParseOutcome.mk.injEq, Option.some.injEq, and_true]
      cases pv4 with
      | ipv4Only v4 =>
          simp only [ValidIPv6PiecesAndIPv4Derivation.effectiveLength] at h8
          omega
      | withPieces prePs v4 =>
          simp only [pv4PrePieces, pv4Tail, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
            ValidIPv6PiecesDerivation.effectiveLength] at h8 ⊢
          have hwp := writePieces_props (List.replicate 8 0) 0 prePs.pieces (by simp; omega)
          have hlen6 : prePs.pieces.length = 6 := by omega
          have hvlen : (ValidIPv6PiecesAndIPv4Derivation.withPieces prePs v4).vals.length = 8 := by
            simp [ValidIPv6PiecesAndIPv4Derivation.vals, ValidIPv6PiecesDerivation.vals, hlen6]
          apply List.ext_getElem
          · rw [List.length_set, List.length_set, hwp.1, List.length_replicate, hvlen]
          · intro k hk1 hk2
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem hk1, ← List.getElem?_eq_getElem hk2]
            rw [List.length_set, List.length_set, hwp.1, List.length_replicate] at hk1
            by_cases hk6 : k < 6
            · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              have hk_pre := hwp.2.2.1 k (by omega)
              rw [Nat.zero_add] at hk_pre
              rw [hk_pre]
              simp only [ValidIPv6PiecesAndIPv4Derivation.vals, ValidIPv6PiecesDerivation.vals]
              rw [List.getElem?_append_left (by simp [hlen6]; omega)]
            · rcases (by omega : k = 6 ∨ k = 7) with rfl | rfl
              · rw [List.getElem?_set_ne (by omega), show prePs.pieces.length = 6 from hlen6,
                  List.getElem?_set_self (by rw [hwp.1]; simp)]
                simp [ValidIPv6PiecesAndIPv4Derivation.vals, ValidIPv6PiecesDerivation.vals, hlen6]
              · rw [show prePs.pieces.length + 1 = 7 from by omega,
                  List.getElem?_set_self (by rw [List.length_set, hwp.1]; simp)]
                simp [ValidIPv6PiecesAndIPv4Derivation.vals, ValidIPv6PiecesDerivation.vals, hlen6]
  | compressed pre post hle7 =>
      have handle_tail : ∀ (t : IPv6CompressedTail) (cs' pre' : List Char)
          (addr' : List UInt16) (pIdx' : Nat),
          cs' = pre' ++ t.renderList →
          pIdx' ≤ 8 →
          pIdx' + t.effectiveLength ≤ 8 →
          addr'.length = 8 →
          (∀ k, pIdx' ≤ k → k < 8 → addr'[k]? = some 0) →
          ∃ resAddr,
            ipv6Loop cs' pre'.length addr' pIdx' (some pIdx') [] =
              (some (resAddr, pIdx' + t.effectiveLength, some pIdx'), []) ∧
            resAddr.length = 8 ∧
            (∀ k, k < pIdx' → resAddr[k]? = addr'[k]?) ∧
            (∀ k, k < t.effectiveLength → resAddr[pIdx' + k]? = t.vals[k]?) ∧
            (∀ k, pIdx' + t.effectiveLength ≤ k → k < 8 → resAddr[k]? = some 0) := by
        intro t cs' pre' addr' pIdx' hcs' hp8 hsum hlen' hz'
        cases t with
        | none =>
            have hnone : cs'[pre'.length]? = none := by
              rw [List.getElem?_eq_none_iff, hcs']; simp [IPv6CompressedTail.renderList]
            refine ⟨addr', ?_, hlen', fun _ _ => rfl, fun _ hk => by simp [IPv6CompressedTail.effectiveLength] at hk, hz'⟩
            rw [ipv6Loop.eq_1]
            split
            · rfl
            · next heq => rw [hnone] at heq; cases heq
        | pieces qs =>
            have hcs_qs : cs' = pre' ++ List.intercalate [':'] (qs.pieces.map ValidIPv6Piece.renderList) ++ [] := by
              simpa [IPv6CompressedTail.renderList, ValidIPv6PiecesDerivation.renderList] using hcs'
            have hsum_qs : pIdx' + qs.pieces.length ≤ 8 := by
              simpa [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength] using hsum
            have hloop := (ipv6Loop_of_pieces_prefix qs.pieces qs.nonempty cs' pre' []
              addr' pIdx' (some pIdx') hcs_qs).1 rfl hsum_qs
            have hwp := writePieces_props addr' pIdx' qs.pieces (by rw [hlen']; exact hsum_qs)
            refine ⟨writePieces addr' pIdx' qs.pieces,
              by simpa [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength] using hloop,
              by rw [hwp.1, hlen'], hwp.2.1, ?_, fun k hk1 hk2 => ?_⟩
            · intro k hk
              simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength,
                IPv6CompressedTail.vals, ValidIPv6PiecesDerivation.vals] at hk ⊢
              exact hwp.2.2.1 k hk
            · simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength] at hk1
              rw [hwp.2.2.2 k hk1]
              exact hz' k (by omega) hk2
        | piecesAndIPv4 pv4 =>
            have hcs_pv4 : cs' = pre' ++ pv4.renderList := by
              simpa [IPv6CompressedTail.renderList] using hcs'
            have hsum_pv4 : pIdx' + pv4.effectiveLength ≤ 8 := by
              simpa [IPv6CompressedTail.effectiveLength] using hsum
            have hloop := ipv6_pv4_loop_step pv4 cs' pre' addr' pIdx' (some pIdx') hcs_pv4 hsum_pv4 hlen' hz'
            cases pv4 with
            | ipv4Only v4 =>
                simp only [pv4PrePieces, pv4Tail, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                  List.length_nil, Nat.add_zero, writePieces] at hsum_pv4 hloop
                let res := (addr'.set pIdx' v4.highPiece).set (pIdx' + 1) v4.lowPiece
                refine ⟨res, by simpa [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength] using hloop,
                  by simp [res, hlen'], ?_, ?_, ?_⟩
                · intro k hk
                  simp only [res]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                · intro k hk
                  simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                    IPv6CompressedTail.vals, ValidIPv6PiecesAndIPv4Derivation.vals] at hk ⊢
                  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
                  · simp only [res, Nat.add_zero, List.getElem?_set_ne (by omega : pIdx' + 1 ≠ pIdx'),
                      List.getElem?_set_self (by omega : pIdx' < addr'.length)]
                    rfl
                  · dsimp only [res]
                    rw [List.getElem?_set_self (by rw [List.length_set, hlen']; omega)]
                    simp
                · intro k hk1 hk2
                  simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength] at hk1
                  simp only [res]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  exact hz' k (by omega) hk2
            | withPieces prePs v4 =>
                simp only [pv4PrePieces, pv4Tail, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                  ValidIPv6PiecesDerivation.effectiveLength] at hsum_pv4 hloop
                let addr1 := writePieces addr' pIdx' prePs.pieces
                let res := (addr1.set (pIdx' + prePs.pieces.length) v4.highPiece).set (pIdx' + prePs.pieces.length + 1) v4.lowPiece
                have hwp := writePieces_props addr' pIdx' prePs.pieces (by rw [hlen']; omega)
                refine ⟨res, by simpa [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                    ValidIPv6PiecesDerivation.effectiveLength] using hloop,
                  by simp only [res, addr1, List.length_set, hwp.1, hlen'], ?_, ?_, ?_⟩
                · intro k hk
                  simp only [res]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  exact hwp.2.1 k hk
                · intro k hk
                  simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                    ValidIPv6PiecesDerivation.effectiveLength, IPv6CompressedTail.vals,
                    ValidIPv6PiecesAndIPv4Derivation.vals, ValidIPv6PiecesDerivation.vals] at hk ⊢
                  by_cases hkp : k < prePs.pieces.length
                  · simp only [res]
                    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                      hwp.2.2.1 k hkp, List.getElem?_append_left (by simp; omega)]
                  · rcases (by omega : k = prePs.pieces.length ∨ k = prePs.pieces.length + 1) with rfl | rfl
                    · simp only [res]
                      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [hwp.1, hlen']; omega),
                        List.getElem?_append_right (by simp)]
                      simp
                    · simp only [res]
                      rw [show pIdx' + (prePs.pieces.length + 1) = pIdx' + prePs.pieces.length + 1 by omega,
                        List.getElem?_set_self (by rw [List.length_set, hwp.1, hlen']; omega),
                        List.getElem?_append_right (by simp)]
                      simp
                · intro k hk1 hk2
                  simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                    ValidIPv6PiecesDerivation.effectiveLength] at hk1
                  simp only [res]
                  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                    hwp.2.2.2 k (by omega)]
                  exact hz' k (by omega) hk2
      have eval_compressed_check : ∀ (preVals : List UInt16) (post : IPv6CompressedTail) (resAddr : List UInt16)
          (cIdx : Nat),
          cIdx = preVals.length + 1 →
          preVals.length + post.effectiveLength ≤ 7 →
          resAddr.length = 8 →
          (∀ k, k < preVals.length → resAddr[k]? = preVals[k]?) →
          resAddr[preVals.length]? = some 0 →
          (∀ k, k < post.effectiveLength → resAddr[cIdx + k]? = post.vals[k]?) →
          (∀ k, cIdx + post.effectiveLength ≤ k → k < 8 → resAddr[k]? = some 0) →
          ipv6CompressSwapLoop resAddr 7 post.effectiveLength cIdx =
            preVals ++ List.replicate (8 - (preVals.length + post.vals.length)) (0 : UInt16) ++ post.vals := by
        intro preVals post resAddr cIdx hcIdx hle7' hresLen hpreV hzAt hpostV hzTail
        have hsw := ipv6CompressSwapLoop_check post.effectiveLength resAddr 7 cIdx
          hresLen (by decide) (by omega) (by omega) (fun k hk1 hk2 => hzTail k hk1 (by omega))
        dsimp only at hsw
        rcases hsw with ⟨hswLen, hswPre, hswMid, _⟩
        apply List.ext_getElem
        · rw [hswLen]; simp [List.length_append, List.length_replicate, post.vals_length]; omega
        · intro k hk1 hk2
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hk1, ← List.getElem?_eq_getElem hk2]
          have hk8 : k < 8 := by omega
          by_cases hk_pre : k < preVals.length
          · rw [hswPre k (by omega), hpreV k hk_pre, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_left hk_pre]
          · by_cases hk_zero : k = preVals.length
            · rcases hk_zero with rfl
              rw [hswPre preVals.length (by omega), hzAt,
                List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, post.vals_length]; omega),
                List.getElem?_append_right (Nat.le_refl _), List.getElem?_replicate]
              simp [show 0 < 8 - (preVals.length + post.vals.length) from by rw [post.vals_length]; omega]
            · have hk_ge : cIdx ≤ k := by omega
              have hmid := hswMid k hk_ge (by omega)
              rw [hmid]
              let zeros := 7 + 1 - (cIdx + post.effectiveLength)
              have hz_eq : 8 - (preVals.length + post.vals.length) = 1 + zeros := by
                rw [post.vals_length]; dsimp [zeros]; omega
              by_cases hlt_z : k < cIdx + zeros
              · have hlt_z' : k < cIdx + (7 + 1 - (cIdx + post.effectiveLength)) := hlt_z
                simp only [hlt_z', ↓reduceIte]
                rw [List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, hz_eq]; omega),
                  List.getElem?_append_right (by omega), List.getElem?_replicate]
                simp [show k - preVals.length < 8 - (preVals.length + post.vals.length) from by rw [hz_eq]; omega]
              · have hge_z' : ¬ k < cIdx + (7 + 1 - (cIdx + post.effectiveLength)) := hlt_z
                simp only [hge_z', ↓reduceIte]
                have hk_post : k - (cIdx + zeros) < post.effectiveLength := by dsimp [zeros] at hlt_z; omega
                rw [hpostV (k - (cIdx + zeros)) hk_post]
                rw [List.getElem?_append_right (by simp only [List.length_append, List.length_replicate, hz_eq]; omega)]
                simp only [List.length_append, List.length_replicate]
                congr 1; rw [hz_eq]; omega
      cases pre with
      | none =>
          simp only [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList, ValidIPv6Derivation.eval] at hle7 ⊢
          rw [ipv6Parser_of_two_colons (rest := post.renderList) (by simp)]
          rcases handle_tail post ([':', ':'] ++ post.renderList) [':', ':'] (List.replicate 8 0) 1
            rfl (by omega) (by omega) (by simp) (fun k _ hk => zeros8_getElem? hk) with
            ⟨resAddr, hloop, hresLen, hpreA, hpostA, hzerosA⟩
          simp only [List.length_cons, List.length_nil, Nat.zero_add,
            List.cons_append, List.nil_append, show (1 + 1 : Nat) = 2 from rfl] at hloop
          rw [hloop]
          simp only [Nat.add_sub_cancel_left, ParseOutcome.mk.injEq, Option.some.injEq, and_true]
          exact eval_compressed_check [] post resAddr 1 rfl (by simpa using hle7) hresLen
            (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
            (by rw [List.length_nil, hpreA 0 (by omega)]; exact zeros8_getElem? (by decide))
            hpostA hzerosA
      | some ps =>
          simp only [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList, ValidIPv6Derivation.eval] at hle7 ⊢
          have hhead : (ps.renderList ++ [':', ':'] ++ post.renderList).head? ≠ some ':' := by
            have hh := head_ne_colon_pieces ps
            cases hrl : ps.renderList with
            | nil =>
                exfalso
                cases hps : ps.pieces with
                | nil => exact ps.nonempty hps
                | cons p0 r =>
                    rw [ValidIPv6PiecesDerivation.renderList, hps, List.map_cons] at hrl
                    cases r with
                    | nil => simp at hrl; exact p0.renderList_props.1 hrl
                    | cons _ _ =>
                        rw [List.intercalate_cons_of_ne_nil (by simp)] at hrl
                        simp at hrl
            | cons c0 cs0 => simpa [hrl] using hh
          rw [ipv6Parser_of_head_ne (by simpa using hhead)]
          simp only [String.toList_ofList]
          have hcs_pre : ps.renderList ++ [':', ':'] ++ post.renderList =
              [] ++ ps.renderList ++ (':' :: (':' :: post.renderList)) := by simp [List.append_assoc]
          have hpref := (ipv6Loop_of_pieces_prefix ps.pieces ps.nonempty
            (ps.renderList ++ [':', ':'] ++ post.renderList) [] (':' :: (':' :: post.renderList))
            (List.replicate 8 0) 0 none hcs_pre).2 ':' (':' :: post.renderList) rfl (by simp)
            (by dsimp only [ValidIPv6PiecesDerivation.effectiveLength] at hle7; omega) rfl
          simp only [List.length_nil, Nat.zero_add] at hpref
          change ipv6Loop (ps.renderList ++ [':', ':'] ++ post.renderList) 0 (List.replicate 8 0) 0 none [] =
              ipv6Loop (ps.renderList ++ [':', ':'] ++ post.renderList) (ps.renderList.length + 1)
                (writePieces (List.replicate 8 0) 0 ps.pieces) ps.pieces.length none [] at hpref
          rw [hpref]
          let addrMid := writePieces (List.replicate 8 0) 0 ps.pieces
          have hwp := writePieces_props (List.replicate 8 0) 0 ps.pieces (by
            simp; dsimp only [ValidIPv6PiecesDerivation.effectiveLength] at hle7; omega)
          have hptr_c : ps.renderList.length + 1 < (ps.renderList ++ [':', ':'] ++ post.renderList).length := by simp
          have hC_c : (ps.renderList ++ [':', ':'] ++ post.renderList)[ps.renderList.length + 1]? = some ':' := by
            rw [List.getElem?_eq_getElem hptr_c]
            exact congrArg some (list_getElem_of_append_at (pre := ps.renderList ++ [':']) (post := post.renderList)
              (by simp [List.append_assoc]) (by simp) hptr_c)
          have hnot8 : (ps.pieces.length == 8) = false := beq_false_of_ne (by
            dsimp only [ValidIPv6PiecesDerivation.effectiveLength] at hle7; omega)
          have hcol2 : ipv6Loop (ps.renderList ++ [':', ':'] ++ post.renderList) (ps.renderList.length + 1)
              addrMid ps.pieces.length none [] =
              ipv6Loop (ps.renderList ++ [':', ':'] ++ post.renderList) (ps.renderList.length + 1 + 1)
              addrMid (ps.pieces.length + 1) (some (ps.pieces.length + 1)) [] := by
            rw [ipv6Loop.eq_1]
            split
            · next heq => rw [hC_c] at heq; cases heq
            · next ch heq =>
              have hceq : ch = ':' := Option.some.inj (heq.symm.trans hC_c)
              subst hceq
              simp [hnot8]
          rw [hcol2]
          have hcs_post : ps.renderList ++ [':', ':'] ++ post.renderList =
              (ps.renderList ++ [':', ':']) ++ post.renderList := by simp [List.append_assoc]
          have hmid_zero : ∀ k, ps.pieces.length ≤ k → k < 8 → addrMid[k]? = some 0 := by
            intro k hk1 hk2
            rw [hwp.2.2.2 k (by omega)]
            exact zeros8_getElem? hk2
          rcases handle_tail post (ps.renderList ++ [':', ':'] ++ post.renderList)
            (ps.renderList ++ [':', ':']) addrMid (ps.pieces.length + 1) hcs_post
            (by dsimp only [ValidIPv6PiecesDerivation.effectiveLength] at hle7; omega)
            (by dsimp only [ValidIPv6PiecesDerivation.effectiveLength] at hle7; omega)
            (by dsimp only [addrMid]; rw [hwp.1]; simp) (fun k hk1 hk2 => hmid_zero k (by omega) hk2) with
            ⟨resAddr, hloop, hresLen, hpreA, hpostA, hzerosA⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at hloop
          have hidx_eq : ps.renderList.length + (1 + 1) = ps.renderList.length + 1 + 1 := by omega
          rw [hidx_eq]
          simp only [hloop, Nat.add_sub_cancel_left, ParseOutcome.mk.injEq, Option.some.injEq, and_true]
          refine eval_compressed_check ps.vals post resAddr (ps.pieces.length + 1)
            (by simp [ValidIPv6PiecesDerivation.vals])
            (by simpa [ValidIPv6PiecesDerivation.vals_length, ValidIPv6PiecesDerivation.effectiveLength] using hle7)
            hresLen ?_ ?_ hpostA hzerosA
          · intro k hk
            simp only [ValidIPv6PiecesDerivation.vals, List.length_map] at hk
            rw [hpreA k (by omega)]
            dsimp only [addrMid]
            rw [← Nat.zero_add k, hwp.2.2.1 k hk]
            simp only [Nat.zero_add, ValidIPv6PiecesDerivation.vals]
          · simp only [ValidIPv6PiecesDerivation.vals, List.length_map]
            rw [hpreA ps.pieces.length (by omega)]
            exact hmid_zero ps.pieces.length (Nat.le_refl _) (by
              dsimp only [ValidIPv6PiecesDerivation.effectiveLength] at hle7; omega)

private theorem ipv6Loop_err_monotone (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex : Nat) (compress : Option Nat) (errs : List ValidationError) :
    ∃ extra, (ipv6Loop cs ptr address pieceIndex compress errs).2 = errs ++ extra := by
  rw [ipv6Loop.eq_1]
  split
  · exact ⟨[], by simp⟩
  · next c hC =>
    have hlt : ptr < cs.length := URL.Spec.getElem?_some_lt hC
    split
    · exact ⟨_, rfl⟩
    · split
      · split
        · exact ⟨_, rfl⟩
        · exact ipv6Loop_err_monotone cs (ptr + 1) address (pieceIndex + 1) (some (pieceIndex + 1)) errs
      · dsimp only
        have hb := scanHex4Aux_bounds cs ptr 0 0
        dsimp only at hb
        split
        · split
          · exact ⟨_, rfl⟩
          · split
            · exact ⟨_, rfl⟩
            · exact ipv4InIPv6Loop_err_monotone cs _ address pieceIndex 0 errs
        · split
          · exact ⟨_, rfl⟩
          · next ptrNext errs' hptr2 =>
            let errs'' := if (scanHex4Aux cs ptr 0 0).2.2 > 1 &&
                (scanHex4Aux cs ptr 0 0).2.1 < Nat.pow 16 ((scanHex4Aux cs ptr 0 0).2.2 - 1)
              then errs' ++ [ValidationError.ipv6PieceLeadingZero] else errs'
            have herr'_eq : errs' = errs := by
              split at hptr2
              · split at hptr2 <;> cases hptr2; rfl
              · cases hptr2
              · cases hptr2; rfl
            have herr''_pref : ∃ e1, errs'' = errs ++ e1 := by
              dsimp only [errs'']
              rw [herr'_eq]
              split
              · exact ⟨[ValidationError.ipv6PieceLeadingZero], rfl⟩
              · exact ⟨[], by simp⟩
            rcases herr''_pref with ⟨e1, he1⟩
            by_cases hadv : ptr < ptrNext
            · simp only [hadv, ↓reduceDIte]
              rcases ipv6Loop_err_monotone cs ptrNext _ (pieceIndex + 1) compress errs'' with ⟨e2, he2⟩
              exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
            · simp only [hadv, ↓reduceDIte]
              exact ⟨e1, he1⟩
termination_by cs.length - ptr
decreasing_by all_goals omega

private theorem ipv6Loop_compress_preserves (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex cIdx : Nat) (errs : List ValidationError)
    {addr' : List UInt16} {pIdx' : Nat} {comp' : Option Nat} {errs' : List ValidationError}
    (h : ipv6Loop cs ptr address pieceIndex (some cIdx) errs = (some (addr', pIdx', comp'), errs')) :
    comp' = some cIdx := by
  rw [ipv6Loop.eq_1] at h
  split at h
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact h.1.2.2.symm
  · next c hC =>
    have hlt : ptr < cs.length := URL.Spec.getElem?_some_lt hC
    split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h4 : (ipv4InIPv6Loop cs ((scanHex4Aux cs ptr 0 0).1 - (scanHex4Aux cs ptr 0 0).2.2) address pieceIndex 0 errs).1 with
              | none =>
                  have hf := (Prod.mk.inj h).1
                  simp only [h4, Option.map_none] at hf
                  cases hf
              | some res4 =>
                  have hf := (Prod.mk.inj h).1
                  simp only [h4, Option.map_some, Prod.mk.injEq, Option.some.injEq] at hf
                  exact hf.2.2.symm
        · split at h
          · cases h
          · next ptrNext errs1 hptr2 =>
            split at h
            · exact ipv6Loop_compress_preserves cs ptrNext _ (pieceIndex + 1) cIdx _ h
            · simp only [Prod.mk.injEq, Option.some.injEq] at h
              exact h.1.2.2.symm

private theorem validIPv6Piece_of_hexScan (seg : List Char) (hne : seg ≠ []) (hlen : seg.length ≤ 4)
    (hhex : seg.all isASCIIHexDigit = true)
    (hnolead : ¬ (seg.length > 1 ∧ parseHexNatList seg < Nat.pow 16 (seg.length - 1))) :
    isValidIPv6PieceList seg = true := by
  have hlead : (seg.length == 1 || seg.head? != some '0') = true := by
    cases hcs : seg with
    | nil => exact False.elim (hne hcs)
    | cons c0 rest =>
        cases rest with
        | nil => simp
        | cons c1 rs =>
            simp only [List.length_cons, beq_false_of_ne (by omega : rs.length + 2 ≠ 1), Bool.false_or,
              List.head?_cons, bne_iff_ne, ne_eq, Option.some.injEq]
            intro hc0; subst hc0
            apply hnolead
            refine ⟨by rw [hcs]; simp, ?_⟩
            have hfold : parseHexNatList ('0' :: c1 :: rs) =
                (c1 :: rs).foldl (fun a c => a * 16 + hexDigitVal c) 0 := by
              simp [parseHexNatList, hexDigitVal]
            rw [hcs, hfold]
            have hall' : (c1 :: rs).all isASCIIHexDigit = true := by
              rw [hcs] at hhex; simp only [List.all_cons, Bool.and_eq_true] at hhex
              simp only [List.all_cons, Bool.and_eq_true]; exact hhex.2
            have hlt := parseHexNatList_foldl_lt (c1 :: rs) 0
            simpa [hcs] using hlt
  simp [isValidIPv6PieceList, hne, hhex, hlen, hlead]

private theorem ipv6Loop_afterCompress_complete (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex cIdx : Nat) :
    ptr ≤ cs.length →
    cIdx ≤ pieceIndex →
    pieceIndex ≤ 8 →
    address.length = 8 →
    (∀ k, pieceIndex ≤ k → k < 8 → address[k]? = some 0) →
    ∀ addr' pIdx' comp',
      ipv6Loop cs ptr address pieceIndex (some cIdx) [] = (some (addr', pIdx', comp'), []) →
      ∃ tail : IPv6CompressedTail,
        cs.drop ptr = tail.renderList ∧
        comp' = some cIdx ∧
        pIdx' = pieceIndex + tail.effectiveLength ∧
        pIdx' ≤ 8 ∧
        addr'.length = 8 ∧
        (∀ k, k < pieceIndex → addr'[k]? = address[k]?) ∧
        (∀ k, k < tail.effectiveLength → addr'[pieceIndex + k]? = tail.vals[k]?) ∧
        (∀ k, pIdx' ≤ k → k < 8 → addr'[k]? = some 0) := by
  intro hptr hci hp8 had8 hz addr' pIdx' comp' h
  have hcomp_eq : comp' = some cIdx := ipv6Loop_compress_preserves cs ptr address pieceIndex cIdx [] h
  subst hcomp_eq
  rw [ipv6Loop.eq_1] at h
  split at h
  · next hC =>
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨⟨rfl, rfl, _⟩, _⟩
      have hpe : ptr = cs.length := by rw [List.getElem?_eq_none_iff] at hC; omega
      exact ⟨.none, by simp [IPv6CompressedTail.renderList, hpe], rfl, rfl, hp8, had8,
        fun _ _ => rfl, fun _ hk => by simp [IPv6CompressedTail.effectiveLength] at hk, hz⟩
  · next c hC =>
      have hlt : ptr < cs.length := URL.Spec.getElem?_some_lt hC
      by_cases hpi8 : pieceIndex == 8
      · simp [hpi8] at h
      · have hpi_lt8 : pieceIndex < 8 := by have : pieceIndex ≠ 8 := fun he => hpi8 (beq_iff_eq.mpr he); omega
        simp only [hpi8, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hc_col : c == ':'
        · simp [hc_col] at h
        · have hc_nc : c ≠ ':' := fun he => hc_col (beq_iff_eq.mpr he)
          simp only [hc_col, Bool.false_eq_true, ↓reduceIte] at h
          have hsc := scanHex4Aux_props cs ptr 0 0 hptr
          dsimp only at hsc
          rcases hsc with ⟨hptr1_ge, hptr1_le, hlen_eq, hseglen, hseghex, hval_eq⟩
          have hlen_le4 : (scanHex4Aux cs ptr 0 0).2.2 ≤ 4 := by
            have hb := scanHex4Aux_bounds cs ptr 0 0; dsimp only at hb; omega
          cases hc1 : cs[(scanHex4Aux cs ptr 0 0).1]? with
          | some c1 =>
              rw [hc1] at h
              by_cases hc1_dot : c1 = '.'
              · subst hc1_dot
                by_cases hlen0 : (scanHex4Aux cs ptr 0 0).2.2 == 0
                · simp [hlen0] at h
                · have hlen_nz : (scanHex4Aux cs ptr 0 0).2.2 ≠ 0 := fun he => hlen0 (beq_iff_eq.mpr he)
                  simp only [hlen0, Bool.false_eq_true, ↓reduceIte] at h
                  have hback : (scanHex4Aux cs ptr 0 0).1 - (scanHex4Aux cs ptr 0 0).2.2 = ptr := by omega
                  rw [hback] at h
                  by_cases hgt6 : pieceIndex > 6
                  · simp [hgt6] at h
                  · have hpi6 : pieceIndex + 2 ≤ 8 := by omega
                    simp only [hgt6, ↓reduceIte] at h
                    have hdig0 : isASCIIDigit cs[ptr] = true := by
                      by_cases hd : isASCIIDigit cs[ptr]
                      · exact hd
                      · have hv4' : ipv4InIPv6Loop cs ptr address pieceIndex 0 [] =
                            (none, [ValidationError.ipv4InIPv6InvalidCodePoint]) := by
                          rw [ipv4InIPv6Loop.eq_1]
                          split
                          · next heq => rw [hC] at heq; cases heq
                          · next c' heq =>
                            have heq_c' : c' = cs[ptr] := by
                              rw [hC] at heq; cases heq; rw [List.getElem?_eq_some_iff] at hC; exact hC.2.symm
                            simp [heq_c', show ¬ (0 : Nat) > 0 from by omega, hd]
                        rw [hv4'] at h; simp at h
                    cases hv4' : (ipv4InIPv6Loop cs ptr address pieceIndex 0 []).1 with
                    | none => simp [hv4'] at h
                    | some pair4 =>
                        rcases pair4 with ⟨a4, pi4⟩
                        have herr4 : (ipv4InIPv6Loop cs ptr address pieceIndex 0 []).2 = [] := by
                          rw [hv4'] at h; exact (Prod.mk.inj h).2
                        have hv4_eq : ipv4InIPv6Loop cs ptr address pieceIndex 0 [] = (some (a4, pi4), []) := by
                          cases hr : ipv4InIPv6Loop cs ptr address pieceIndex 0 []
                          simp only [hr] at hv4' herr4; rw [hv4', herr4]
                        rw [hv4', herr4] at h
                        simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
                        rcases h with ⟨⟨rfl, rfl, _⟩, _⟩
                        rcases ipv4InIPv6Loop_complete cs ptr address pieceIndex hlt hdig0 had8 hpi6
                          (hz pieceIndex (Nat.le_refl _) hpi_lt8) (hz (pieceIndex + 1) (by omega) (by omega)) hv4_eq with
                          ⟨v4, hdrop4, rfl, ha4⟩
                        refine ⟨.piecesAndIPv4 (.ipv4Only v4), hdrop4, rfl, rfl, hpi6, by simp [ha4, had8], ?_, ?_, ?_⟩
                        · intro k hk
                          rw [ha4, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                        · intro k hk
                          simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                            IPv6CompressedTail.vals, ValidIPv6PiecesAndIPv4Derivation.vals] at hk ⊢
                          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
                          · rw [Nat.add_zero, ha4, List.getElem?_set_ne (by omega : pieceIndex + 1 ≠ pieceIndex),
                              List.getElem?_set_self (by rw [had8]; omega)]; simp
                          · rw [ha4, List.getElem?_set_self (by rw [List.length_set, had8]; omega)]; simp
                        · intro k hk1 hk2
                          rw [ha4, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                          exact hz k (by omega) hk2
              · by_cases hc1_col : c1 = ':'
                · subst hc1_col
                  have hptr1_lt : (scanHex4Aux cs ptr 0 0).1 < cs.length := URL.Spec.getElem?_some_lt hc1
                  have hlen_nz : (scanHex4Aux cs ptr 0 0).2.2 ≠ 0 := by
                    intro hz0
                    have hpeq : (scanHex4Aux cs ptr 0 0).1 = ptr := by omega
                    rw [hpeq, hC] at hc1
                    cases hc1; exact hc_nc rfl
                  cases hc2 : cs[(scanHex4Aux cs ptr 0 0).1 + 1]? with
                  | none => simp [hc2] at h
                  | some c2 =>
                      rw [hc2] at h
                      dsimp only at h
                      split at h
                      · next heq => cases heq
                      have hptr2_le : (scanHex4Aux cs ptr 0 0).1 + 1 ≤ cs.length := by
                        have := URL.Spec.getElem?_some_lt hc2; omega
                      have herr_lead : ¬ ((scanHex4Aux cs ptr 0 0).2.2 > 1 &&
                          (scanHex4Aux cs ptr 0 0).2.1 < Nat.pow 16 ((scanHex4Aux cs ptr 0 0).2.2 - 1)) := by
                        intro hbad
                        simp only [hbad, ↓reduceIte] at h
                        have hm := ipv6Loop_err_monotone cs ((scanHex4Aux cs ptr 0 0).1 + 1)
                          (address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1))
                          (pieceIndex + 1) (some cIdx) [ValidationError.ipv6PieceLeadingZero]
                        rcases hm with ⟨ex, hex⟩
                        by_cases hadv : ptr < (scanHex4Aux cs ptr 0 0).1 + 1
                        · simp only [hadv, ↓reduceDIte, List.nil_append] at h
                          rw [(Prod.mk.inj h).2] at hex; cases hex
                        · simp only [hadv, ↓reduceDIte, List.nil_append] at h
                          cases (Prod.mk.inj h).2
                      have hlead_f : ((scanHex4Aux cs ptr 0 0).2.2 > 1 &&
                          (scanHex4Aux cs ptr 0 0).2.1 < Nat.pow 16 ((scanHex4Aux cs ptr 0 0).2.2 - 1)) = false :=
                        Bool.eq_false_iff.mpr herr_lead
                      have hadv : ptr < (scanHex4Aux cs ptr 0 0).1 + 1 := by omega
                      simp only [hlead_f, Bool.false_eq_true, ↓reduceIte, hadv, ↓reduceDIte] at h
                      let seg := (cs.drop ptr).take ((scanHex4Aux cs ptr 0 0).1 - ptr)
                      have hseg_valid : isValidIPv6PieceList seg = true := by
                        apply validIPv6Piece_of_hexScan seg
                        · intro hn; have hl := congrArg List.length hn; dsimp only [seg] at hl; simp only [hseglen, List.length_nil] at hl; omega
                        · dsimp only [seg]; rw [hseglen]; omega
                        · exact hseghex
                        · intro ⟨hgt1, hltp⟩
                          apply herr_lead
                          simp only [Bool.and_eq_true, decide_eq_true_eq]
                          dsimp only [seg] at hgt1 hltp
                          simp only [parseHexNatList] at hltp
                          refine ⟨by rw [hseglen] at hgt1; omega, ?_⟩
                          rw [hval_eq, hlen_eq, Nat.zero_add]
                          simpa [hseglen] using hltp
                      let p := ValidIPv6Piece.ofList seg hseg_valid
                      have hp_rl : p.renderList = seg := ValidIPv6Piece.ofList_renderList seg hseg_valid
                      have hp_val : p.val = UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1 := by
                        rw [p.val_eq_parseHexNatList, hp_rl]
                        simp [seg, parseHexNatList, hval_eq]
                      have hz' : ∀ k, pieceIndex + 1 ≤ k → k < 8 →
                          (address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1))[k]? = some 0 := by
                        intro k hk1 hk2; rw [List.getElem?_set_ne (by omega)]; exact hz k (by omega) hk2
                      rcases ipv6Loop_afterCompress_complete cs ((scanHex4Aux cs ptr 0 0).1 + 1)
                          (address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1))
                          (pieceIndex + 1) cIdx hptr2_le (by omega) (by omega) (by simp [had8]) hz'
                          addr' pIdx' (some cIdx) h with
                        ⟨tail, hdrop_t, _, hp_t, hp_t8, had_t8, hpre_t, hvals_t, hz_t⟩
                      have hc1_eq : cs[(scanHex4Aux cs ptr 0 0).1] = ':' := by
                        rw [List.getElem?_eq_some_iff] at hc1; exact hc1.2
                      have hdrop_split : cs.drop ptr = seg ++ ':' :: cs.drop ((scanHex4Aux cs ptr 0 0).1 + 1) := by
                        have h1 := (List.take_append_drop ((scanHex4Aux cs ptr 0 0).1 - ptr) (cs.drop ptr)).symm
                        have h2 : (cs.drop ptr).drop ((scanHex4Aux cs ptr 0 0).1 - ptr) = cs.drop (scanHex4Aux cs ptr 0 0).1 := by
                          rw [List.drop_drop]; congr 1; omega
                        rwa [h2, List.drop_eq_getElem_cons hptr1_lt, hc1_eq] at h1
                      cases tail with
                      | none =>
                          exfalso
                          simp only [IPv6CompressedTail.renderList] at hdrop_t
                          have hlt2 := URL.Spec.getElem?_some_lt hc2
                          have hlen0' : (cs.drop ((scanHex4Aux cs ptr 0 0).1 + 1)).length = 0 := by rw [hdrop_t]; rfl
                          simp only [List.length_drop] at hlen0'
                          omega
                      | pieces qs =>
                          refine ⟨.pieces ⟨p :: qs.pieces, by simp⟩, ?_, rfl, ?_, hp_t8, had_t8, ?_, ?_, hz_t⟩
                          · rw [hdrop_split, hdrop_t]
                            simp only [IPv6CompressedTail.renderList, ValidIPv6PiecesDerivation.renderList, List.map_cons]
                            rw [List.intercalate_cons_of_ne_nil (by simp [qs.nonempty])]
                            simp [hp_rl, List.append_assoc]
                          · simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength, List.length_cons] at hp_t ⊢; omega
                          · intro k hk; rw [hpre_t k (by omega), List.getElem?_set_ne (by omega)]
                          · intro k hk
                            simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength,
                              IPv6CompressedTail.vals, ValidIPv6PiecesDerivation.vals, List.length_cons] at hk ⊢
                            cases k with
                            | zero =>
                                rw [Nat.add_zero, hpre_t pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val]; rfl
                            | succ m =>
                                rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                                  hvals_t m (by simp [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength]; omega)]
                                simp [IPv6CompressedTail.vals, ValidIPv6PiecesDerivation.vals]
                      | piecesAndIPv4 pv4 =>
                          cases pv4 with
                          | ipv4Only v4 =>
                              refine ⟨.piecesAndIPv4 (.withPieces ⟨[p], by simp⟩ v4), ?_, rfl, ?_, hp_t8, had_t8, ?_, ?_, hz_t⟩
                              · rw [hdrop_split, hdrop_t]
                                simp [IPv6CompressedTail.renderList, ValidIPv6PiecesAndIPv4Derivation.renderList,
                                  ValidIPv6PiecesDerivation.renderList, hp_rl]
                              · simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                                  ValidIPv6PiecesDerivation.effectiveLength] at hp_t ⊢; omega
                              · intro k hk; rw [hpre_t k (by omega), List.getElem?_set_ne (by omega)]
                              · intro k hk
                                simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                                  ValidIPv6PiecesDerivation.effectiveLength, IPv6CompressedTail.vals,
                                  ValidIPv6PiecesAndIPv4Derivation.vals, ValidIPv6PiecesDerivation.vals, List.length_singleton] at hk ⊢
                                cases k with
                                | zero =>
                                    rw [Nat.add_zero, hpre_t pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val]; rfl
                                | succ m =>
                                    rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                                      hvals_t m (by simp [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength]; omega)]
                                    simp [IPv6CompressedTail.vals, ValidIPv6PiecesAndIPv4Derivation.vals]
                          | withPieces pps v4 =>
                              refine ⟨.piecesAndIPv4 (.withPieces ⟨p :: pps.pieces, by simp⟩ v4), ?_, rfl, ?_, hp_t8, had_t8, ?_, ?_, hz_t⟩
                              · rw [hdrop_split, hdrop_t]
                                simp only [IPv6CompressedTail.renderList, ValidIPv6PiecesAndIPv4Derivation.renderList,
                                  ValidIPv6PiecesDerivation.renderList, List.map_cons]
                                rw [List.intercalate_cons_of_ne_nil (by simp [pps.nonempty])]
                                simp [hp_rl, List.append_assoc]
                              · simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                                  ValidIPv6PiecesDerivation.effectiveLength, List.length_cons] at hp_t ⊢; omega
                              · intro k hk; rw [hpre_t k (by omega), List.getElem?_set_ne (by omega)]
                              · intro k hk
                                simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                                  ValidIPv6PiecesDerivation.effectiveLength, IPv6CompressedTail.vals,
                                  ValidIPv6PiecesAndIPv4Derivation.vals, ValidIPv6PiecesDerivation.vals, List.length_cons] at hk ⊢
                                cases k with
                                | zero =>
                                    rw [Nat.add_zero, hpre_t pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val]; rfl
                                | succ m =>
                                    rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                                      hvals_t m (by simp [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                                        ValidIPv6PiecesDerivation.effectiveLength]; omega)]
                                    simp [IPv6CompressedTail.vals, ValidIPv6PiecesAndIPv4Derivation.vals, ValidIPv6PiecesDerivation.vals]
                · split at h
                  · simp_all
                  · split at h <;> simp_all
          | none =>
              rw [hc1] at h
              have hptr1_eq : (scanHex4Aux cs ptr 0 0).1 = cs.length := by
                rw [List.getElem?_eq_none_iff] at hc1; omega
              have hlen_nz : (scanHex4Aux cs ptr 0 0).2.2 ≠ 0 := by omega
              have herr_lead : ¬ ((scanHex4Aux cs ptr 0 0).2.2 > 1 &&
                  (scanHex4Aux cs ptr 0 0).2.1 < Nat.pow 16 ((scanHex4Aux cs ptr 0 0).2.2 - 1)) := by
                intro hbad
                simp only [hbad, ↓reduceIte] at h
                have hm := ipv6Loop_err_monotone cs (scanHex4Aux cs ptr 0 0).1
                  (address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1)) (pieceIndex + 1)
                  (some cIdx) [ValidationError.ipv6PieceLeadingZero]
                rcases hm with ⟨ex, hex⟩
                by_cases hadv : ptr < (scanHex4Aux cs ptr 0 0).1
                · simp only [hadv, ↓reduceDIte, List.nil_append] at h
                  rw [(Prod.mk.inj h).2] at hex; cases hex
                · simp only [hadv, ↓reduceDIte, List.nil_append] at h
                  cases (Prod.mk.inj h).2
              have hlead_f : ((scanHex4Aux cs ptr 0 0).2.2 > 1 &&
                  (scanHex4Aux cs ptr 0 0).2.1 < Nat.pow 16 ((scanHex4Aux cs ptr 0 0).2.2 - 1)) = false :=
                Bool.eq_false_iff.mpr herr_lead
              simp only [hlead_f, Bool.false_eq_true, ↓reduceIte,
                show ptr < (scanHex4Aux cs ptr 0 0).1 from by omega, ↓reduceDIte] at h
              have hres : addr' = address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1) ∧
                  pIdx' = pieceIndex + 1 := by
                rw [ipv6Loop.eq_1] at h
                split at h
                · simp only [Prod.mk.injEq, Option.some.injEq, and_true] at h
                  exact ⟨h.1.symm, h.2.symm⟩
                · next heq => rw [hc1] at heq; cases heq
              rcases hres with ⟨rfl, rfl⟩
              let seg := (cs.drop ptr).take ((scanHex4Aux cs ptr 0 0).1 - ptr)
              have hseg_valid : isValidIPv6PieceList seg = true := by
                apply validIPv6Piece_of_hexScan seg
                · intro hn; have hl := congrArg List.length hn; dsimp only [seg] at hl; simp only [hseglen, List.length_nil] at hl; omega
                · dsimp only [seg]; rw [hseglen]; omega
                · exact hseghex
                · intro ⟨hgt1, hltp⟩
                  apply herr_lead
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  dsimp only [seg] at hgt1 hltp
                  simp only [parseHexNatList] at hltp
                  refine ⟨by rw [hseglen] at hgt1; omega, ?_⟩
                  rw [hval_eq, hlen_eq, Nat.zero_add]
                  simpa [hseglen] using hltp
              let p := ValidIPv6Piece.ofList seg hseg_valid
              have hp_rl : p.renderList = seg := ValidIPv6Piece.ofList_renderList seg hseg_valid
              have hp_val : p.val = UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1 := by
                rw [p.val_eq_parseHexNatList, hp_rl]
                simp [seg, parseHexNatList, hval_eq]
              have hdrop_eq : cs.drop ptr = seg := by
                dsimp [seg]; rw [hptr1_eq]
                exact (List.take_of_length_le (by simp)).symm
              refine ⟨.pieces ⟨[p], by simp⟩, ?_, rfl, by simp [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength],
                by omega, by simp [had8], ?_, ?_, ?_⟩
              · simpa [IPv6CompressedTail.renderList, ValidIPv6PiecesDerivation.renderList, hp_rl] using hdrop_eq
              · intro k hk; rw [List.getElem?_set_ne (by omega)]
              · intro k hk
                simp only [IPv6CompressedTail.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength,
                  IPv6CompressedTail.vals, ValidIPv6PiecesDerivation.vals, List.length_singleton] at hk ⊢
                have hk0 : k = 0 := by omega
                subst hk0
                rw [Nat.add_zero, List.getElem?_set_self (by omega), ← hp_val]; rfl
              · intro k hk1 hk2
                rw [List.getElem?_set_ne (by omega)]
                exact hz k (by omega) hk2
termination_by cs.length - ptr
decreasing_by all_goals omega

private inductive BeforeCompressRes where
  | pieces (ps : ValidIPv6PiecesDerivation)
  | piecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation)
  | compressed (pre : ValidIPv6PiecesDerivation) (post : IPv6CompressedTail)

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
            comp' = none ∧ pIdx' = pieceIndex + ps.effectiveLength ∧ pIdx' ≤ 8 ∧ addr'.length = 8 ∧
            (∀ k, k < pieceIndex → addr'[k]? = address[k]?) ∧
            (∀ k, k < ps.effectiveLength → addr'[pieceIndex + k]? = ps.vals[k]?) ∧
            (∀ k, pIdx' ≤ k → k < 8 → addr'[k]? = some 0)
        | .piecesAndIPv4 pv4 =>
            comp' = none ∧ pIdx' = pieceIndex + pv4.effectiveLength ∧ pIdx' ≤ 8 ∧ addr'.length = 8 ∧
            (∀ k, k < pieceIndex → addr'[k]? = address[k]?) ∧
            (∀ k, k < pv4.effectiveLength → addr'[pieceIndex + k]? = pv4.vals[k]?) ∧
            (∀ k, pIdx' ≤ k → k < 8 → addr'[k]? = some 0)
        | .compressed pre post =>
            comp' = some (pieceIndex + pre.effectiveLength + 1) ∧
            pIdx' = pieceIndex + pre.effectiveLength + 1 + post.effectiveLength ∧
            pIdx' ≤ 8 ∧ addr'.length = 8 ∧
            (∀ k, k < pieceIndex → addr'[k]? = address[k]?) ∧
            (∀ k, k < pre.effectiveLength → addr'[pieceIndex + k]? = pre.vals[k]?) ∧
            addr'[pieceIndex + pre.effectiveLength]? = some 0 ∧
            (∀ k, k < post.effectiveLength → addr'[pieceIndex + pre.effectiveLength + 1 + k]? = post.vals[k]?) ∧
            (∀ k, pIdx' ≤ k → k < 8 → addr'[k]? = some 0) := by
  intro hptrl hc_nc hp8 had8 hz addr' pIdx' comp' h
  have hC : cs[ptr]? = some cs[ptr] := List.getElem?_eq_getElem hptrl
  rw [ipv6Loop.eq_1] at h
  split at h
  · next heq => rw [hC] at heq; cases heq
  · next ch heq =>
    have hceq : ch = cs[ptr] := Option.some.inj (heq.symm.trans hC)
    subst hceq
    by_cases hpi8 : pieceIndex == 8
    · simp [hpi8] at h
    have hpi_lt8 : pieceIndex < 8 := by have : pieceIndex ≠ 8 := fun he => hpi8 (beq_iff_eq.mpr he); omega
    simp only [hpi8, Bool.false_eq_true, ↓reduceIte,
      show (cs[ptr] == ':') = false from beq_false_of_ne hc_nc] at h
    have hsc := scanHex4Aux_props cs ptr 0 0 (Nat.le_of_lt hptrl)
    dsimp only at hsc
    rcases hsc with ⟨hptr1_ge, hptr1_le, hlen_eq, hseglen, hseghex, hval_eq⟩
    have hlen_le4 : (scanHex4Aux cs ptr 0 0).2.2 ≤ 4 := by
      have hb := scanHex4Aux_bounds cs ptr 0 0; dsimp only at hb; omega
    cases hc1 : cs[(scanHex4Aux cs ptr 0 0).1]? with
    | some c1 =>
        rw [hc1] at h
        by_cases hc1_dot : c1 = '.'
        · subst hc1_dot
          · by_cases hlen0 : (scanHex4Aux cs ptr 0 0).2.2 == 0
            · simp [hlen0] at h
            · simp only [hlen0, Bool.false_eq_true, ↓reduceIte] at h
              have hback : (scanHex4Aux cs ptr 0 0).1 - (scanHex4Aux cs ptr 0 0).2.2 = ptr := by omega
              rw [hback] at h
              by_cases hgt6 : pieceIndex > 6
              · simp [hgt6] at h
              have hpi6 : pieceIndex + 2 ≤ 8 := by omega
              simp only [hgt6, ↓reduceIte] at h
              have hdig0 : isASCIIDigit cs[ptr] = true := by
                by_cases hd : isASCIIDigit cs[ptr]
                · exact hd
                · have hv4' : ipv4InIPv6Loop cs ptr address pieceIndex 0 [] =
                      (none, [ValidationError.ipv4InIPv6InvalidCodePoint]) := by
                    rw [ipv4InIPv6Loop.eq_1]
                    split
                    · next heq => rw [hC] at heq; cases heq
                    · next c' heq => rw [hC] at heq; cases heq; simp [show ¬ (0 : Nat) > 0 from by omega, hd]
                  rw [hv4'] at h; simp at h
              cases hv4' : (ipv4InIPv6Loop cs ptr address pieceIndex 0 []).1 with
              | none => simp [hv4'] at h
              | some pair4 =>
                  rcases pair4 with ⟨a4, pi4⟩
                  have herr4 : (ipv4InIPv6Loop cs ptr address pieceIndex 0 []).2 = [] := by
                    rw [hv4'] at h; exact (Prod.mk.inj h).2
                  have hv4_eq : ipv4InIPv6Loop cs ptr address pieceIndex 0 [] = (some (a4, pi4), []) := by
                    cases hr : ipv4InIPv6Loop cs ptr address pieceIndex 0 []
                    simp only [hr] at hv4' herr4; rw [hv4', herr4]
                  rw [hv4', herr4] at h
                  simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
                  rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                  rcases ipv4InIPv6Loop_complete cs ptr address pieceIndex hptrl hdig0 had8 hpi6
                    (hz pieceIndex (Nat.le_refl _) hpi_lt8) (hz (pieceIndex + 1) (by omega) (by omega)) hv4_eq with
                    ⟨v4, hdrop4, rfl, ha4⟩
                  refine ⟨.piecesAndIPv4 (.ipv4Only v4), hdrop4, rfl, rfl, hpi6, by simp [ha4, had8], ?_, ?_, ?_⟩
                  · intro k hk; rw [ha4, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                  · intro k hk
                    simp only [ValidIPv6PiecesAndIPv4Derivation.effectiveLength, ValidIPv6PiecesAndIPv4Derivation.vals] at hk ⊢
                    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
                    · rw [Nat.add_zero, ha4, List.getElem?_set_ne (by omega : pieceIndex + 1 ≠ pieceIndex),
                        List.getElem?_set_self (by rw [had8]; omega)]; simp
                    · rw [ha4, List.getElem?_set_self (by rw [List.length_set, had8]; omega)]; simp
                  · intro k hk1 hk2
                    rw [ha4, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    exact hz k (by omega) hk2
        · by_cases hc1_col : c1 = ':'
          · subst hc1_col
            have hptr1_lt : (scanHex4Aux cs ptr 0 0).1 < cs.length := URL.Spec.getElem?_some_lt hc1
            have hlen_nz : (scanHex4Aux cs ptr 0 0).2.2 ≠ 0 := by
              intro hz0
              have hpeq : (scanHex4Aux cs ptr 0 0).1 = ptr := by omega
              rw [hpeq] at hc1
              exact hc_nc (Option.some.inj (hC.symm.trans hc1))
            cases hc2 : cs[(scanHex4Aux cs ptr 0 0).1 + 1]? with
            | none => simp [hc2] at h
            | some c2 =>
                rw [hc2] at h
                split at h
                · next heq => cases heq
                have hptr2_lt : (scanHex4Aux cs ptr 0 0).1 + 1 < cs.length := URL.Spec.getElem?_some_lt hc2
                have herr_lead : ¬ ((scanHex4Aux cs ptr 0 0).2.2 > 1 &&
                    (scanHex4Aux cs ptr 0 0).2.1 < Nat.pow 16 ((scanHex4Aux cs ptr 0 0).2.2 - 1)) := by
                  intro hbad
                  simp only [hbad, ↓reduceIte] at h
                  have hm := ipv6Loop_err_monotone cs ((scanHex4Aux cs ptr 0 0).1 + 1)
                    (address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1))
                    (pieceIndex + 1) none [ValidationError.ipv6PieceLeadingZero]
                  rcases hm with ⟨ex, hex⟩
                  simp only [show ptr < (scanHex4Aux cs ptr 0 0).1 + 1 from by omega, ↓reduceDIte, List.nil_append] at h
                  rw [(Prod.mk.inj h).2] at hex; cases hex
                have hlead_f : ((scanHex4Aux cs ptr 0 0).2.2 > 1 &&
                    (scanHex4Aux cs ptr 0 0).2.1 < Nat.pow 16 ((scanHex4Aux cs ptr 0 0).2.2 - 1)) = false :=
                  Bool.eq_false_iff.mpr herr_lead
                simp only [hlead_f, Bool.false_eq_true, ↓reduceIte,
                  show ptr < (scanHex4Aux cs ptr 0 0).1 + 1 from by omega, ↓reduceDIte] at h
                let seg := (cs.drop ptr).take ((scanHex4Aux cs ptr 0 0).1 - ptr)
                have hseg_valid : isValidIPv6PieceList seg = true := by
                  apply validIPv6Piece_of_hexScan seg
                  · intro hn; have hl := congrArg List.length hn; dsimp only [seg] at hl; simp only [hseglen, List.length_nil] at hl; omega
                  · dsimp only [seg]; rw [hseglen]; omega
                  · exact hseghex
                  · intro ⟨hgt1, hltp⟩
                    apply herr_lead
                    simp only [Bool.and_eq_true, decide_eq_true_eq]
                    dsimp only [seg] at hgt1 hltp
                    simp only [parseHexNatList] at hltp
                    refine ⟨by rw [hseglen] at hgt1; omega, ?_⟩
                    rw [hval_eq, hlen_eq, Nat.zero_add]
                    simpa [hseglen] using hltp
                let p := ValidIPv6Piece.ofList seg hseg_valid
                have hp_rl : p.renderList = seg := ValidIPv6Piece.ofList_renderList seg hseg_valid
                have hp_val : p.val = UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1 := by
                  rw [p.val_eq_parseHexNatList, hp_rl]
                  simp [seg, parseHexNatList, hval_eq]
                have hz' : ∀ k, pieceIndex + 1 ≤ k → k < 8 →
                    (address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1))[k]? = some 0 := by
                  intro k hk1 hk2; rw [List.getElem?_set_ne (by omega)]; exact hz k (by omega) hk2
                have hc1_eq : cs[(scanHex4Aux cs ptr 0 0).1] = ':' := by
                  rw [List.getElem?_eq_some_iff] at hc1; exact hc1.2
                have hdrop_split : cs.drop ptr = seg ++ ':' :: cs.drop ((scanHex4Aux cs ptr 0 0).1 + 1) := by
                  have h1 := (List.take_append_drop ((scanHex4Aux cs ptr 0 0).1 - ptr) (cs.drop ptr)).symm
                  have h2 : (cs.drop ptr).drop ((scanHex4Aux cs ptr 0 0).1 - ptr) = cs.drop (scanHex4Aux cs ptr 0 0).1 := by
                    rw [List.drop_drop]; congr 1; omega
                  rwa [h2, List.drop_eq_getElem_cons hptr1_lt, hc1_eq] at h1
                by_cases hc2_col : c2 = ':'
                · subst hc2_col
                  rw [ipv6Loop.eq_1] at h
                  split at h
                  · next heq => rw [hc2] at heq; cases heq
                  · next c2' heq =>
                    have hc2'_eq : c2' = ':' := Option.some.inj (heq.symm.trans hc2)
                    subst hc2'_eq
                    by_cases hpi1_8 : pieceIndex + 1 == 8
                    · simp [hpi1_8] at h
                    · have hpi2_8 : pieceIndex + 2 ≤ 8 := by
                        have : pieceIndex + 1 ≠ 8 := fun he => hpi1_8 (beq_iff_eq.mpr he); omega
                      simp only [hpi1_8, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.add_assoc] at h
                      have hz'' : ∀ k, pieceIndex + 2 ≤ k → k < 8 →
                          (address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1))[k]? = some 0 := by
                        intro k hk1 hk2; exact hz' k (by omega) hk2
                      rcases ipv6Loop_afterCompress_complete cs ((scanHex4Aux cs ptr 0 0).1 + 2)
                          (address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1))
                          (pieceIndex + 2) (pieceIndex + 2) (by omega) (Nat.le_refl _) hpi2_8 (by simp [had8]) hz''
                          addr' pIdx' comp' h with
                        ⟨tail, hdrop_t, rfl, hp_t, hp_t8, had_t8, hpre_t, hvals_t, hz_t⟩
                      have hc2_eq : cs[(scanHex4Aux cs ptr 0 0).1 + 1] = ':' := by
                        rw [List.getElem?_eq_some_iff] at hc2; exact hc2.2
                      have hdrop_c2 : cs.drop ((scanHex4Aux cs ptr 0 0).1 + 1) = ':' :: cs.drop ((scanHex4Aux cs ptr 0 0).1 + 2) := by
                        rw [List.drop_eq_getElem_cons hptr2_lt, hc2_eq]
                      refine ⟨.compressed ⟨[p], by simp⟩ tail, ?_, rfl, ?_, hp_t8, had_t8, ?_, ?_, ?_, ?_, hz_t⟩
                      · rw [hdrop_split, hdrop_c2, hdrop_t]
                        simp [BeforeCompressRes.renderList, ValidIPv6PiecesDerivation.renderList,
                          hp_rl, List.append_assoc]
                      · simp only [ValidIPv6PiecesDerivation.effectiveLength, List.length_singleton] at *
                        omega
                      · intro k hk; rw [hpre_t k (by omega), List.getElem?_set_ne (by omega)]
                      · intro k hk
                        simp only [ValidIPv6PiecesDerivation.effectiveLength, List.length_singleton,
                          ValidIPv6PiecesDerivation.vals, List.map_cons, List.map_nil] at hk ⊢
                        have hk0 : k = 0 := by omega
                        subst hk0
                        rw [Nat.add_zero, hpre_t pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val]; rfl
                      · simp only [ValidIPv6PiecesDerivation.effectiveLength, List.length_singleton]
                        rw [hpre_t (pieceIndex + 1) (by omega)]
                        exact hz' (pieceIndex + 1) (Nat.le_refl _) (by omega)
                      · intro k hk
                        simp only [ValidIPv6PiecesDerivation.effectiveLength, List.length_singleton]
                        rw [show pieceIndex + 1 + 1 + k = pieceIndex + 2 + k by omega]
                        exact hvals_t k hk
                · have hc2_eq : cs[(scanHex4Aux cs ptr 0 0).1 + 1] = c2 := by
                    rw [List.getElem?_eq_some_iff] at hc2; exact hc2.2
                  have hne2_col : cs[(scanHex4Aux cs ptr 0 0).1 + 1] ≠ ':' := by rw [hc2_eq]; exact hc2_col
                  rcases ipv6Loop_beforeCompress_complete cs ((scanHex4Aux cs ptr 0 0).1 + 1)
                      (address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1))
                      (pieceIndex + 1) hptr2_lt hne2_col (by omega) (by simp [had8]) hz'
                      addr' pIdx' comp' h with ⟨res, hdrop_r, hmatch⟩
                  cases res with
                  | pieces qs =>
                      rcases hmatch with ⟨rfl, rfl, hp_r8, had_r8, hpre_r, hvals_r, hz_r⟩
                      refine ⟨.pieces ⟨p :: qs.pieces, by simp⟩, ?_, rfl, ?_, hp_r8, had_r8, ?_, ?_, hz_r⟩
                      · rw [hdrop_split, hdrop_r]
                        simp only [BeforeCompressRes.renderList, ValidIPv6PiecesDerivation.renderList, List.map_cons]
                        rw [List.intercalate_cons_of_ne_nil (by simp [qs.nonempty])]
                        simp [hp_rl, List.append_assoc]
                      · simp only [ValidIPv6PiecesDerivation.effectiveLength, List.length_cons]; omega
                      · intro k hk; rw [hpre_r k (by omega), List.getElem?_set_ne (by omega)]
                      · intro k hk
                        simp only [ValidIPv6PiecesDerivation.effectiveLength, ValidIPv6PiecesDerivation.vals,
                          List.length_cons] at hk ⊢
                        cases k with
                        | zero =>
                            rw [Nat.add_zero, hpre_r pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val]; rfl
                        | succ m =>
                            rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                              hvals_r m (by simp [ValidIPv6PiecesDerivation.effectiveLength]; omega)]
                            simp [ValidIPv6PiecesDerivation.vals]
                  | piecesAndIPv4 pv4 =>
                      rcases hmatch with ⟨rfl, rfl, hp_r8, had_r8, hpre_r, hvals_r, hz_r⟩
                      cases pv4 with
                      | ipv4Only v4 =>
                          refine ⟨.piecesAndIPv4 (.withPieces ⟨[p], by simp⟩ v4), ?_, rfl, ?_, hp_r8, had_r8, ?_, ?_, hz_r⟩
                          · rw [hdrop_split, hdrop_r]
                            simp [BeforeCompressRes.renderList, ValidIPv6PiecesAndIPv4Derivation.renderList,
                              ValidIPv6PiecesDerivation.renderList, hp_rl]
                          · simp only [ValidIPv6PiecesAndIPv4Derivation.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength,
                              List.length_singleton] at *
                          · intro k hk; rw [hpre_r k (by omega), List.getElem?_set_ne (by omega)]
                          · intro k hk
                            simp only [ValidIPv6PiecesAndIPv4Derivation.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength,
                              ValidIPv6PiecesAndIPv4Derivation.vals, ValidIPv6PiecesDerivation.vals, List.length_singleton] at hk ⊢
                            cases k with
                            | zero =>
                                rw [Nat.add_zero, hpre_r pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val]; rfl
                            | succ m =>
                                rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                                  hvals_r m (by simp [ValidIPv6PiecesAndIPv4Derivation.effectiveLength]; omega)]
                                simp [ValidIPv6PiecesAndIPv4Derivation.vals]
                      | withPieces pps v4 =>
                          refine ⟨.piecesAndIPv4 (.withPieces ⟨p :: pps.pieces, by simp⟩ v4), ?_, rfl, ?_, hp_r8, had_r8, ?_, ?_, hz_r⟩
                          · rw [hdrop_split, hdrop_r]
                            simp only [BeforeCompressRes.renderList, ValidIPv6PiecesAndIPv4Derivation.renderList,
                              ValidIPv6PiecesDerivation.renderList, List.map_cons]
                            rw [List.intercalate_cons_of_ne_nil (by simp [pps.nonempty])]
                            simp [hp_rl, List.append_assoc]
                          · simp only [ValidIPv6PiecesAndIPv4Derivation.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength,
                              List.length_cons] at *; omega
                          · intro k hk; rw [hpre_r k (by omega), List.getElem?_set_ne (by omega)]
                          · intro k hk
                            simp only [ValidIPv6PiecesAndIPv4Derivation.effectiveLength, ValidIPv6PiecesDerivation.effectiveLength,
                              ValidIPv6PiecesAndIPv4Derivation.vals, ValidIPv6PiecesDerivation.vals, List.length_cons] at hk ⊢
                            cases k with
                            | zero =>
                                rw [Nat.add_zero, hpre_r pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val]; rfl
                            | succ m =>
                                rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                                  hvals_r m (by simp [ValidIPv6PiecesAndIPv4Derivation.effectiveLength,
                                    ValidIPv6PiecesDerivation.effectiveLength]; omega)]
                                simp [ValidIPv6PiecesAndIPv4Derivation.vals, ValidIPv6PiecesDerivation.vals]
                  | compressed prePs post =>
                      rcases hmatch with ⟨rfl, rfl, hp_r8, had_r8, hpre_r, hvals_r, hzero_r, hpost_r, hz_r⟩
                      refine ⟨.compressed ⟨p :: prePs.pieces, by simp⟩ post, ?_, ?_, ?_, hp_r8, had_r8, ?_, ?_, ?_, ?_, hz_r⟩
                      · rw [hdrop_split, hdrop_r]
                        simp only [BeforeCompressRes.renderList, ValidIPv6PiecesDerivation.renderList, List.map_cons]
                        rw [List.intercalate_cons_of_ne_nil (by simp [prePs.nonempty])]
                        simp [hp_rl, List.append_assoc]
                      · simp only [ValidIPv6PiecesDerivation.effectiveLength, List.length_cons]; congr 1; omega
                      · simp only [ValidIPv6PiecesDerivation.effectiveLength, List.length_cons]; omega
                      · intro k hk; rw [hpre_r k (by omega), List.getElem?_set_ne (by omega)]
                      · intro k hk
                        simp only [ValidIPv6PiecesDerivation.effectiveLength, ValidIPv6PiecesDerivation.vals,
                          List.length_cons] at hk ⊢
                        cases k with
                        | zero =>
                            rw [Nat.add_zero, hpre_r pieceIndex (by omega), List.getElem?_set_self (by omega), ← hp_val]; rfl
                        | succ m =>
                            rw [show pieceIndex + (m + 1) = (pieceIndex + 1) + m by omega,
                              hvals_r m (by simp [ValidIPv6PiecesDerivation.effectiveLength]; omega)]
                            simp [ValidIPv6PiecesDerivation.vals]
                      · simp only [ValidIPv6PiecesDerivation.effectiveLength, List.length_cons] at hzero_r ⊢
                        rw [show pieceIndex + (prePs.pieces.length + 1) = pieceIndex + 1 + prePs.pieces.length by omega]
                        exact hzero_r
                      · intro k hk
                        simp only [ValidIPv6PiecesDerivation.effectiveLength, List.length_cons] at hpost_r ⊢
                        have hpk := hpost_r k hk
                        rw [show pieceIndex + (prePs.pieces.length + 1) + 1 + k = pieceIndex + 1 + prePs.pieces.length + 1 + k by omega]
                        exact hpk
          · split at h
            · simp_all
            · split at h <;> simp_all
    | none =>
        rw [hc1] at h
        have hptr1_eq : (scanHex4Aux cs ptr 0 0).1 = cs.length := by
          rw [List.getElem?_eq_none_iff] at hc1; omega
        have hlen_nz : (scanHex4Aux cs ptr 0 0).2.2 ≠ 0 := by omega
        have herr_lead : ¬ ((scanHex4Aux cs ptr 0 0).2.2 > 1 &&
            (scanHex4Aux cs ptr 0 0).2.1 < Nat.pow 16 ((scanHex4Aux cs ptr 0 0).2.2 - 1)) := by
          intro hbad
          simp only [hbad, ↓reduceIte] at h
          have hm := ipv6Loop_err_monotone cs (scanHex4Aux cs ptr 0 0).1
            (address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1)) (pieceIndex + 1)
            none [ValidationError.ipv6PieceLeadingZero]
          rcases hm with ⟨ex, hex⟩
          simp only [show ptr < (scanHex4Aux cs ptr 0 0).1 from by omega, ↓reduceDIte, List.nil_append] at h
          rw [(Prod.mk.inj h).2] at hex; cases hex
        have hlead_f : ((scanHex4Aux cs ptr 0 0).2.2 > 1 &&
            (scanHex4Aux cs ptr 0 0).2.1 < Nat.pow 16 ((scanHex4Aux cs ptr 0 0).2.2 - 1)) = false :=
          Bool.eq_false_iff.mpr herr_lead
        simp only [hlead_f, Bool.false_eq_true, ↓reduceIte,
          show ptr < (scanHex4Aux cs ptr 0 0).1 from by omega, ↓reduceDIte] at h
        have hres : addr' = address.set pieceIndex (UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1) ∧
            pIdx' = pieceIndex + 1 ∧ comp' = none := by
          rw [ipv6Loop.eq_1] at h
          split at h
          · simp only [Prod.mk.injEq, Option.some.injEq, and_true] at h
            exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
          · next heq => rw [hc1] at heq; cases heq
        rcases hres with ⟨rfl, rfl, rfl⟩
        let seg := (cs.drop ptr).take ((scanHex4Aux cs ptr 0 0).1 - ptr)
        have hseg_valid : isValidIPv6PieceList seg = true := by
          apply validIPv6Piece_of_hexScan seg
          · intro hn; have hl := congrArg List.length hn; dsimp only [seg] at hl; simp only [hseglen, List.length_nil] at hl; omega
          · dsimp only [seg]; rw [hseglen]; omega
          · exact hseghex
          · intro ⟨hgt1, hltp⟩
            apply herr_lead
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            dsimp only [seg] at hgt1 hltp
            simp only [parseHexNatList] at hltp
            refine ⟨by rw [hseglen] at hgt1; omega, ?_⟩
            rw [hval_eq, hlen_eq, Nat.zero_add]
            simpa [hseglen] using hltp
        let p := ValidIPv6Piece.ofList seg hseg_valid
        have hp_rl : p.renderList = seg := ValidIPv6Piece.ofList_renderList seg hseg_valid
        have hp_val : p.val = UInt16.ofNat (scanHex4Aux cs ptr 0 0).2.1 := by
          rw [p.val_eq_parseHexNatList, hp_rl]
          simp [seg, parseHexNatList, hval_eq]
        have hdrop_eq : cs.drop ptr = seg := by
          dsimp [seg]; rw [hptr1_eq]
          exact (List.take_of_length_le (by simp)).symm
        refine ⟨.pieces ⟨[p], by simp⟩, ?_, rfl, by simp [ValidIPv6PiecesDerivation.effectiveLength],
          by omega, by simp [had8], ?_, ?_, ?_⟩
        · simpa [BeforeCompressRes.renderList, ValidIPv6PiecesDerivation.renderList, hp_rl] using hdrop_eq
        · intro k hk; rw [List.getElem?_set_ne (by omega)]
        · intro k hk
          simp only [ValidIPv6PiecesDerivation.effectiveLength, ValidIPv6PiecesDerivation.vals,
            List.length_singleton] at hk ⊢
          have hk0 : k = 0 := by omega
          subst hk0
          rw [Nat.add_zero, List.getElem?_set_self (by omega), ← hp_val]; rfl
        · intro k hk1 hk2
          rw [List.getElem?_set_ne (by omega)]
          exact hz k (by omega) hk2
termination_by cs.length - ptr
decreasing_by all_goals omega

theorem ipv6Grammar_complete {s : String} {addr : List UInt16}
    (hp : ipv6Parser s = ⟨some addr, []⟩) :
    ∃ d : ValidIPv6Derivation, d.render = s ∧ d.eval = addr := by
  have eval_from_swap : ∀ (preVals : List UInt16) (post : IPv6CompressedTail) (resAddr : List UInt16)
      (cIdx : Nat),
      cIdx = preVals.length + 1 →
      preVals.length + post.effectiveLength ≤ 7 →
      resAddr.length = 8 →
      (∀ k, k < preVals.length → resAddr[k]? = preVals[k]?) →
      resAddr[preVals.length]? = some 0 →
      (∀ k, k < post.effectiveLength → resAddr[cIdx + k]? = post.vals[k]?) →
      (∀ k, cIdx + post.effectiveLength ≤ k → k < 8 → resAddr[k]? = some 0) →
      ipv6CompressSwapLoop resAddr 7 post.effectiveLength cIdx =
        preVals ++ List.replicate (8 - (preVals.length + post.vals.length)) (0 : UInt16) ++ post.vals := by
    intro preVals post resAddr cIdx hcIdx hle7' hresLen hpreV hzAt hpostV hzTail
    have hsw := ipv6CompressSwapLoop_check post.effectiveLength resAddr 7 cIdx
      hresLen (by decide) (by omega) (by omega) (fun k hk1 hk2 => hzTail k hk1 (by omega))
    dsimp only at hsw
    rcases hsw with ⟨hswLen, hswPre, hswMid, _⟩
    apply List.ext_getElem
    · rw [hswLen]; simp [List.length_append, List.length_replicate, post.vals_length]; omega
    · intro k hk1 hk2
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hk1, ← List.getElem?_eq_getElem hk2]
      have hk8 : k < 8 := by omega
      by_cases hk_pre : k < preVals.length
      · rw [hswPre k (by omega), hpreV k hk_pre, List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left hk_pre]
      · by_cases hk_zero : k = preVals.length
        · rcases hk_zero with rfl
          rw [hswPre preVals.length (by omega), hzAt,
            List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, post.vals_length]; omega),
            List.getElem?_append_right (Nat.le_refl _), List.getElem?_replicate]
          simp [show 0 < 8 - (preVals.length + post.vals.length) from by rw [post.vals_length]; omega]
        · have hk_ge : cIdx ≤ k := by omega
          have hmid := hswMid k hk_ge (by omega)
          rw [hmid]
          let zeros := 7 + 1 - (cIdx + post.effectiveLength)
          have hz_eq : 8 - (preVals.length + post.vals.length) = 1 + zeros := by
            rw [post.vals_length]; dsimp [zeros]; omega
          by_cases hlt_z : k < cIdx + zeros
          · have hlt_z' : k < cIdx + (7 + 1 - (cIdx + post.effectiveLength)) := hlt_z
            simp only [hlt_z', ↓reduceIte]
            rw [List.getElem?_append_left (by simp only [List.length_append, List.length_replicate, hz_eq]; omega),
              List.getElem?_append_right (by omega), List.getElem?_replicate]
            simp [show k - preVals.length < 8 - (preVals.length + post.vals.length) from by rw [hz_eq]; omega]
          · have hge_z' : ¬ k < cIdx + (7 + 1 - (cIdx + post.effectiveLength)) := hlt_z
            simp only [hge_z', ↓reduceIte]
            have hk_post : k - (cIdx + zeros) < post.effectiveLength := by dsimp [zeros] at hlt_z; omega
            rw [hpostV (k - (cIdx + zeros)) hk_post]
            rw [List.getElem?_append_right (by simp only [List.length_append, List.length_replicate, hz_eq]; omega)]
            simp only [List.length_append, List.length_replicate]
            congr 1; rw [hz_eq]; omega
  cases hcs : s.toList with
  | nil =>
      exfalso
      have hemp : s = "" := string_ext_list hcs
      subst hemp
      simp [ipv6Parser, ipv6Loop] at hp
  | cons c0 tl =>
      by_cases hc0_col : c0 = ':'
      · subst hc0_col
        cases tl with
        | nil =>
            exfalso
            unfold ipv6Parser at hp
            simp [hcs] at hp
        | cons c1 tl2 =>
            by_cases hc1_col : c1 = ':'
            · subst hc1_col
              have hcol := ipv6Parser_of_two_colons (s := s) (rest := tl2) hcs
              have hp' := hp
              rw [hcol] at hp'
              dsimp only at hp'
              cases hlp : (ipv6Loop (':' :: ':' :: tl2) 2 (List.replicate 8 0) 1 (some 1) []).1 with
              | none =>
                  simp only [List.replicate_succ, List.replicate_zero] at hlp
                  simp [hlp] at hp'
              | some tr =>
                  rcases tr with ⟨addr1, pIdx1, comp1⟩
                  have herr : (ipv6Loop (':' :: ':' :: tl2) 2 (List.replicate 8 0) 1 (some 1) []).2 = [] := by
                    rw [hlp] at hp'
                    cases comp1 with
                    | none =>
                        dsimp only at hp'
                        split at hp'
                        · cases hp'
                        · exact (ParseOutcome.mk.inj hp').2
                    | some _ =>
                        simp only [ParseOutcome.mk.injEq] at hp'
                        exact hp'.2
                  have hlp_eq : ipv6Loop (':' :: ':' :: tl2) 2 (List.replicate 8 0) 1 (some 1) [] =
                      (some (addr1, pIdx1, comp1), []) := by
                    cases hr : ipv6Loop (':' :: ':' :: tl2) 2 (List.replicate 8 0) 1 (some 1) []
                    simp only [hr] at hlp herr; rw [hlp, herr]
                  rcases ipv6Loop_afterCompress_complete (':' :: ':' :: tl2) 2 (List.replicate 8 0) 1 1
                      (by simp) (Nat.le_refl _) (by decide) (by simp) (fun k _ hk => zeros8_getElem? hk)
                      addr1 pIdx1 comp1 hlp_eq with
                    ⟨tail, hdrop, rfl, hpIdx1, hp8, had1, hpre, hvals, hzeros⟩
                  rw [hlp, herr] at hp'
                  simp only [ParseOutcome.mk.injEq, Option.some.injEq, and_true] at hp'
                  have hle7 : (match (none : Option ValidIPv6PiecesDerivation) with | none => 0 | some p => p.effectiveLength) +
                      tail.effectiveLength ≤ 7 := by dsimp only; omega
                  refine ⟨.compressed none tail hle7, ?_, ?_⟩
                  · apply string_ext_list
                    simp only [ValidIPv6Derivation.render, String.toList_ofList, ValidIPv6Derivation.renderList,
                      List.nil_append, hcs]
                    simpa using hdrop.symm
                  · rw [← hp', hpIdx1, Nat.add_sub_cancel_left]
                    have hev := eval_from_swap [] tail addr1 1 rfl (by simpa using hle7) had1
                      (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
                      (by simp only [List.length_nil]; rw [hpre 0 (by omega)]; exact zeros8_getElem? (by decide))
                      hvals (fun k hk1 hk2 => hzeros k (by omega) hk2)
                    simpa [ValidIPv6Derivation.eval, Nat.zero_add] using hev.symm
            · exfalso
              unfold ipv6Parser at hp
              simp [hcs, hc1_col] at hp
      · have hhead : s.toList.head? ≠ some ':' := by simp [hcs, hc0_col]
        rw [ipv6Parser_of_head_ne hhead] at hp
        dsimp only at hp
        cases hlp : (ipv6Loop s.toList 0 (List.replicate 8 0) 0 none []).1 with
        | none => simp only [List.replicate_succ, List.replicate_zero] at hlp; simp [hlp] at hp
        | some tr =>
            rcases tr with ⟨addr1, pIdx1, comp1⟩
            have herr : (ipv6Loop s.toList 0 (List.replicate 8 0) 0 none []).2 = [] := by
              rw [hlp] at hp
              cases comp1 with
              | some _ => simp at hp; exact hp.2
              | none =>
                  simp only at hp
                  split at hp
                  · cases hp
                  · exact (ParseOutcome.mk.inj hp).2
            have hlp_eq : ipv6Loop s.toList 0 (List.replicate 8 0) 0 none [] =
                (some (addr1, pIdx1, comp1), []) := by
              cases hr : ipv6Loop s.toList 0 (List.replicate 8 0) 0 none []
              simp only [hr] at hlp herr; rw [hlp, herr]
            have hlt0 : 0 < s.toList.length := by rw [hcs]; simp
            have hnc0 : s.toList[0] ≠ ':' := by simp [hcs, hc0_col]
            rcases ipv6Loop_beforeCompress_complete s.toList 0 (List.replicate 8 0) 0
                hlt0 hnc0 (by decide) (by simp) (fun k _ hk => zeros8_getElem? hk)
                addr1 pIdx1 comp1 hlp_eq with ⟨res, hdrop, hmatch⟩
            simp only [List.drop_zero] at hdrop
            cases res with
            | pieces ps =>
                rcases hmatch with ⟨rfl, hpIdx1, hp8, had1, _, hvals, _⟩
                rw [hlp, herr] at hp
                simp only [Nat.zero_add] at hpIdx1
                have hne8 : pIdx1 = 8 := by
                  by_cases hne : pIdx1 = 8
                  · exact hne
                  · simp [hne] at hp
                simp only [hne8, ne_eq, not_true_eq_false, ↓reduceIte, ParseOutcome.mk.injEq,
                  Option.some.injEq, and_true] at hp
                have h8' : ps.effectiveLength = 8 := by omega
                refine ⟨.fullPieces ps h8', ?_, ?_⟩
                · apply string_ext_list
                  simpa [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList, BeforeCompressRes.renderList] using hdrop.symm
                · rw [← hp]
                  apply List.ext_getElem
                  · rw [had1]; simp [ValidIPv6Derivation.eval, ps.vals_length, h8']
                  · intro k hk1 hk2
                    apply Option.some.inj
                    rw [← List.getElem?_eq_getElem hk1, ← List.getElem?_eq_getElem hk2]
                    have hk_ps : k < ps.effectiveLength := by
                      rw [← ps.vals_length]
                      simpa [ValidIPv6Derivation.eval] using hk1
                    simpa [ValidIPv6Derivation.eval] using (hvals k hk_ps).symm
            | piecesAndIPv4 pv4 =>
                rcases hmatch with ⟨rfl, hpIdx1, hp8, had1, _, hvals, _⟩
                rw [hlp, herr] at hp
                simp only [Nat.zero_add] at hpIdx1
                have hne8 : pIdx1 = 8 := by
                  by_cases hne : pIdx1 = 8
                  · exact hne
                  · simp [hne] at hp
                simp only [hne8, ne_eq, not_true_eq_false, ↓reduceIte, ParseOutcome.mk.injEq,
                  Option.some.injEq, and_true] at hp
                have h8' : pv4.effectiveLength = 8 := by omega
                refine ⟨.fullPiecesAndIPv4 pv4 h8', ?_, ?_⟩
                · apply string_ext_list
                  simpa [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList, BeforeCompressRes.renderList] using hdrop.symm
                · rw [← hp]
                  apply List.ext_getElem
                  · rw [had1]; simp [ValidIPv6Derivation.eval, pv4.vals_length, h8']
                  · intro k hk1 hk2
                    apply Option.some.inj
                    rw [← List.getElem?_eq_getElem hk1, ← List.getElem?_eq_getElem hk2]
                    have hk_pv : k < pv4.effectiveLength := by
                      rw [← pv4.vals_length]
                      simpa [ValidIPv6Derivation.eval] using hk1
                    simpa [ValidIPv6Derivation.eval] using (hvals k hk_pv).symm
            | compressed pre post =>
                rcases hmatch with ⟨rfl, hpIdx1, hp8, had1, _, hvals, hzAt, hpost, hzTail⟩
                rw [hlp, herr] at hp
                simp only [Nat.zero_add] at hpIdx1 hvals hzAt hpost
                simp only [ParseOutcome.mk.injEq, Option.some.injEq, and_true] at hp
                have hle7 : (match (some pre) with | none => 0 | some p => p.effectiveLength) +
                    post.effectiveLength ≤ 7 := by dsimp only; omega
                refine ⟨.compressed (some pre) post hle7, ?_, ?_⟩
                · apply string_ext_list
                  simpa [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList, BeforeCompressRes.renderList] using hdrop.symm
                · rw [← hp]
                  have hsub : pre.effectiveLength + 1 + post.effectiveLength - (0 + pre.effectiveLength + 1) =
                      post.effectiveLength := by omega
                  rw [hpIdx1, hsub]
                  have hev := eval_from_swap pre.vals post addr1 (pre.effectiveLength + 1)
                    (by simp [ValidIPv6PiecesDerivation.vals_length])
                    (by simpa [ValidIPv6PiecesDerivation.vals_length] using hle7)
                    had1
                    (fun k hk => by rw [ValidIPv6PiecesDerivation.vals_length] at hk; exact hvals k hk)
                    (by simpa [ValidIPv6PiecesDerivation.vals_length] using hzAt)
                    (fun k hk => by simpa [Nat.add_assoc] using hpost k hk)
                    (fun k hk1 hk2 => hzTail k (by omega) hk2)
                  simpa [ValidIPv6Derivation.eval, List.append_assoc, Nat.zero_add] using hev.symm

private theorem ValidIPv6PiecesDerivation.renderList_injective {p₁ p₂ : ValidIPv6PiecesDerivation}
    (h : p₁.renderList = p₂.renderList) : p₁ = p₂ := by
  have h1 := splitOnChar_of_intercalate ':' (p₁.pieces.map ValidIPv6Piece.renderList)
    (by simp [p₁.nonempty]) (fun s hs => by
      simp only [List.mem_map] at hs
      rcases hs with ⟨p, _, rfl⟩
      exact p.renderList_props.2.2.2.2.1)
  have h2 := splitOnChar_of_intercalate ':' (p₂.pieces.map ValidIPv6Piece.renderList)
    (by simp [p₂.nonempty]) (fun s hs => by
      simp only [List.mem_map] at hs
      rcases hs with ⟨p, _, rfl⟩
      exact p.renderList_props.2.2.2.2.1)
  have hsp := congrArg (splitOnChar ':') h
  change splitOnChar ':' (List.intercalate [':'] _) = splitOnChar ':' (List.intercalate [':'] _) at hsp
  rw [h1, h2] at hsp
  have hmap : p₁.pieces = p₂.pieces := by
    have list_map_inj : ∀ l₁ l₂ : List ValidIPv6Piece,
        l₁.map ValidIPv6Piece.renderList = l₂.map ValidIPv6Piece.renderList → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ h'; cases l₂ <;> simp_all
      | cons a as ih =>
          intro l₂ h'
          cases l₂ with
          | nil => simp at h'
          | cons b bs =>
              simp only [List.map_cons, List.cons.injEq] at h'
              rw [ValidIPv6Piece.renderList_injective h'.1, ih bs h'.2]
    exact list_map_inj p₁.pieces p₂.pieces hsp
  cases p₁; cases p₂; simp only [ValidIPv6PiecesDerivation.mk.injEq]; exact hmap

private def ValidIPv6PiecesAndIPv4Derivation.segs : ValidIPv6PiecesAndIPv4Derivation → List (List Char)
  | .ipv4Only v4 => [v4.renderList]
  | .withPieces pre v4 => pre.pieces.map ValidIPv6Piece.renderList ++ [v4.renderList]

private theorem ValidIPv6PiecesAndIPv4Derivation.segs_props (pv4 : ValidIPv6PiecesAndIPv4Derivation) :
    pv4.segs ≠ [] ∧
    pv4.renderList = List.intercalate [':'] pv4.segs ∧
    (∀ s ∈ pv4.segs, s ≠ [] ∧ ':' ∉ s) ∧
    (∃ l, pv4.segs.getLast? = some l ∧ '.' ∈ l) := by
  have hv4_ne : pv4.renderList ≠ [] := by
    cases pv4 with
    | ipv4Only v4 =>
        intro h0
        have hsp := congrArg (splitOnChar '.') h0
        dsimp only [ValidIPv6PiecesAndIPv4Derivation.renderList] at hsp
        rw [v4.renderList_eq_intercalate, splitOnChar_of_intercalate '.' _ (by simp) (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact ValidIPv4Part.no_dot _)] at hsp
        simp [splitOnChar] at hsp
    | withPieces pre v4 =>
        simp [ValidIPv6PiecesAndIPv4Derivation.renderList]
  have v4_props : ∀ v4 : ValidIPv4Derivation, v4.renderList ≠ [] ∧ ':' ∉ v4.renderList ∧ '.' ∈ v4.renderList := by
    intro v4
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hsp := congrArg (splitOnChar '.') h0
      rw [v4.renderList_eq_intercalate, splitOnChar_of_intercalate '.' _ (by simp) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact ValidIPv4Part.no_dot _)] at hsp
      simp [splitOnChar] at hsp
    · intro hm
      simp only [ValidIPv4Derivation.renderList, List.mem_append, List.mem_singleton] at hm
      rcases hm with (((((h0 | hc) | h1) | hc) | h2) | hc) | h3
      · have := List.all_eq_true.mp v4.p0.renderList_all_digits ':' h0; cases this
      · cases hc
      · have := List.all_eq_true.mp v4.p1.renderList_all_digits ':' h1; cases this
      · cases hc
      · have := List.all_eq_true.mp v4.p2.renderList_all_digits ':' h2; cases this
      · cases hc
      · have := List.all_eq_true.mp v4.p3.renderList_all_digits ':' h3; cases this
    · simp [ValidIPv4Derivation.renderList]
  cases pv4 with
  | ipv4Only v4 =>
      have vp := v4_props v4
      refine ⟨by simp [ValidIPv6PiecesAndIPv4Derivation.segs],
        by simp [ValidIPv6PiecesAndIPv4Derivation.renderList, ValidIPv6PiecesAndIPv4Derivation.segs], ?_,
        ⟨v4.renderList, by simp [ValidIPv6PiecesAndIPv4Derivation.segs], vp.2.2⟩⟩
      intro s hs; simp [ValidIPv6PiecesAndIPv4Derivation.segs] at hs; subst hs; exact ⟨vp.1, vp.2.1⟩
  | withPieces pre v4 =>
      have vp := v4_props v4
      refine ⟨by simp [ValidIPv6PiecesAndIPv4Derivation.segs], ?_, ?_, ⟨v4.renderList, by simp [ValidIPv6PiecesAndIPv4Derivation.segs], vp.2.2⟩⟩
      · simp only [ValidIPv6PiecesAndIPv4Derivation.renderList, ValidIPv6PiecesAndIPv4Derivation.segs,
          ValidIPv6PiecesDerivation.renderList]
        clear vp hv4_ne
        have : ∀ l : List (List Char), l ≠ [] →
            List.intercalate [':'] l ++ [':'] ++ v4.renderList = List.intercalate [':'] (l ++ [v4.renderList]) := by
          intro l hne
          induction l with
          | nil => exact False.elim (hne rfl)
          | cons a as ih =>
              cases as with
              | nil => simp
              | cons b bs =>
                  conv => lhs; rw [List.intercalate_cons_of_ne_nil (by simp)]
                  conv => rhs; rw [List.cons_append, List.intercalate_cons_of_ne_nil (by simp)]
                  rw [← ih (by simp)]
                  simp [List.append_assoc]
        exact this _ (by simp [pre.nonempty])
      · intro s hs
        simp only [ValidIPv6PiecesAndIPv4Derivation.segs, List.mem_append, List.mem_map, List.mem_singleton] at hs
        rcases hs with ⟨p, _, rfl⟩ | rfl
        · exact ⟨p.renderList_props.1, p.renderList_props.2.2.2.2.1⟩
        · exact ⟨vp.1, vp.2.1⟩

private theorem ValidIPv6PiecesAndIPv4Derivation.renderList_injective {a b : ValidIPv6PiecesAndIPv4Derivation}
    (h : a.renderList = b.renderList) : a = b := by
  have ha := a.segs_props
  have hb := b.segs_props
  have hsp := congrArg (splitOnChar ':') h
  rw [ha.2.1, hb.2.1, splitOnChar_of_intercalate ':' a.segs ha.1 (fun s hs => (ha.2.2.1 s hs).2),
    splitOnChar_of_intercalate ':' b.segs hb.1 (fun s hs => (hb.2.2.1 s hs).2)] at hsp
  cases a with
  | ipv4Only v1 =>
      cases b with
      | ipv4Only v2 =>
          simp only [ValidIPv6PiecesAndIPv4Derivation.segs, List.cons.injEq, and_true] at hsp
          exact congrArg ValidIPv6PiecesAndIPv4Derivation.ipv4Only (ValidIPv4Derivation.renderList_injective hsp)
      | withPieces pre2 v2 =>
          exfalso
          simp only [ValidIPv6PiecesAndIPv4Derivation.segs] at hsp
          cases hps2 : pre2.pieces with
          | nil => exact pre2.nonempty hps2
          | cons p r =>
              rw [hps2] at hsp
              have hlen := congrArg List.length hsp
              simp at hlen
  | withPieces pre1 v1 =>
      cases b with
      | ipv4Only v2 =>
          exfalso
          simp only [ValidIPv6PiecesAndIPv4Derivation.segs] at hsp
          cases hps1 : pre1.pieces with
          | nil => exact pre1.nonempty hps1
          | cons p r =>
              rw [hps1] at hsp
              have hlen := congrArg List.length hsp
              simp at hlen
      | withPieces pre2 v2 =>
          simp only [ValidIPv6PiecesAndIPv4Derivation.segs] at hsp
          have hlast := List.append_inj_right' hsp (by simp)
          have hpre_l := List.append_inj_left' hsp (by simp)
          have hv := ValidIPv4Derivation.renderList_injective (by simpa using hlast)
          have hps := ValidIPv6PiecesDerivation.renderList_injective (by
            have := congrArg (List.intercalate [':']) hpre_l
            simpa [ValidIPv6PiecesDerivation.renderList] using this)
          subst hv; subst hps; rfl

private theorem intercalate_append_empty_cons (sep : List Char) (A B : List (List Char))
    (hA : A ≠ []) (hB : B ≠ []) :
    List.intercalate sep (A ++ [] :: B) = List.intercalate sep A ++ sep ++ sep ++ List.intercalate sep B := by
  induction A with
  | nil => exact False.elim (hA rfl)
  | cons a1 rest1 ih =>
      cases rest1 with
      | nil =>
          rw [List.singleton_append, List.intercalate_cons_of_ne_nil (by simp),
            List.intercalate_cons_of_ne_nil hB]
          simp [List.append_assoc]
      | cons a2 rest2 =>
          have ih' := ih (by simp)
          rw [List.cons_append, List.intercalate_cons_of_ne_nil (by simp),
            List.intercalate_cons_of_ne_nil (by simp), ih']
          simp [List.append_assoc]

private def IPv6CompressedTail.segs : IPv6CompressedTail → List (List Char)
  | .none => [[]]
  | .pieces qs => qs.pieces.map ValidIPv6Piece.renderList
  | .piecesAndIPv4 pv4 => pv4.segs

private theorem IPv6CompressedTail.segs_props (t : IPv6CompressedTail) :
    t.segs ≠ [] ∧
    t.renderList = (match t with | .none => [] | _ => List.intercalate [':'] t.segs) ∧
    (∀ s ∈ t.segs, ':' ∉ s) ∧
    match t with
    | .none => t.segs = [[]]
    | .pieces _ => (∀ s ∈ t.segs, s ≠ [] ∧ '.' ∉ s)
    | .piecesAndIPv4 _ => (∀ s ∈ t.segs, s ≠ []) ∧ (∃ l, t.segs.getLast? = some l ∧ '.' ∈ l) := by
  cases t with
  | none => simp [IPv6CompressedTail.segs, IPv6CompressedTail.renderList]
  | pieces qs =>
      refine ⟨by simp [IPv6CompressedTail.segs, qs.nonempty], rfl, ?_, ?_⟩
      · intro s hs; simp [IPv6CompressedTail.segs] at hs
        rcases hs with ⟨p, _, rfl⟩; exact p.renderList_props.2.2.2.2.1
      · intro s hs; simp [IPv6CompressedTail.segs] at hs
        rcases hs with ⟨p, _, rfl⟩
        refine ⟨p.renderList_props.1, ?_⟩
        intro hm
        have := List.all_eq_true.mp p.renderList_props.2.1 '.' hm; cases this
  | piecesAndIPv4 pv4 =>
      rcases pv4.segs_props with ⟨hne, hr, hmem, hgl⟩
      refine ⟨hne, hr, fun s hs => (hmem s hs).2, fun s hs => (hmem s hs).1, hgl⟩

private theorem IPv6CompressedTail.segs_injective {t₁ t₂ : IPv6CompressedTail}
    (h : t₁.segs = t₂.segs) : t₁ = t₂ := by
  have hp1 := t₁.segs_props.2.2.2
  have hp2 := t₂.segs_props.2.2.2
  cases t₁ with
  | none =>
      cases t₂ with
      | none => rfl
      | pieces qs2 =>
          exfalso; rw [show IPv6CompressedTail.none.segs = [[]] from rfl] at h
          exact (hp2 [] (by rw [← h]; simp)).1 rfl
      | piecesAndIPv4 pv42 =>
          exfalso; rw [show IPv6CompressedTail.none.segs = [[]] from rfl] at h
          exact hp2.1 [] (by rw [← h]; simp) rfl
  | pieces qs1 =>
      cases t₂ with
      | none =>
          exfalso; rw [show IPv6CompressedTail.none.segs = [[]] from rfl] at h
          exact (hp1 [] (by rw [h]; simp)).1 rfl
      | pieces qs2 =>
          have hps : qs1.renderList = qs2.renderList := by
            have := congrArg (List.intercalate [':']) h
            simpa [IPv6CompressedTail.segs, ValidIPv6PiecesDerivation.renderList] using this
          exact congrArg IPv6CompressedTail.pieces (ValidIPv6PiecesDerivation.renderList_injective hps)
      | piecesAndIPv4 pv42 =>
          exfalso
          rcases hp2.2 with ⟨last, hgl, hdot⟩
          rw [← h] at hgl
          exact (hp1 last (List.mem_of_getLast? hgl)).2 hdot
  | piecesAndIPv4 pv41 =>
      cases t₂ with
      | none =>
          exfalso; rw [show IPv6CompressedTail.none.segs = [[]] from rfl] at h
          exact hp1.1 [] (by rw [h]; simp) rfl
      | pieces qs2 =>
          exfalso
          rcases hp1.2 with ⟨last, hgl, hdot⟩
          rw [h] at hgl
          exact (hp2 last (List.mem_of_getLast? hgl)).2 hdot
      | piecesAndIPv4 pv42 =>
          have hrl : pv41.renderList = pv42.renderList := by
            rw [pv41.segs_props.2.1, pv42.segs_props.2.1]
            exact congrArg (List.intercalate [':']) (by simpa [IPv6CompressedTail.segs] using h)
          exact congrArg IPv6CompressedTail.piecesAndIPv4 (ValidIPv6PiecesAndIPv4Derivation.renderList_injective hrl)

private def ValidIPv6Derivation.segs : ValidIPv6Derivation → List (List Char)
  | .fullPieces ps _ => ps.pieces.map ValidIPv6Piece.renderList
  | .fullPiecesAndIPv4 pv4 _ => pv4.segs
  | .compressed none post _ => [] :: [] :: post.segs
  | .compressed (some ps) post _ => ps.pieces.map ValidIPv6Piece.renderList ++ [] :: post.segs

private theorem ValidIPv6Derivation.segs_props (d : ValidIPv6Derivation) :
    d.segs ≠ [] ∧ splitOnChar ':' d.renderList = d.segs := by
  have split_inter : ∀ (segs : List (List Char)), segs ≠ [] → (∀ s ∈ segs, ':' ∉ s) →
      d.renderList = List.intercalate [':'] segs → segs ≠ [] ∧ splitOnChar ':' d.renderList = segs := by
    intro segs hne hnc hr
    rw [hr]
    exact ⟨hne, splitOnChar_of_intercalate ':' segs hne hnc⟩
  cases d with
  | fullPieces ps _ =>
      apply split_inter (ps.pieces.map ValidIPv6Piece.renderList) (by simp [ps.nonempty])
      · intro s hs; simp only [List.mem_map] at hs
        rcases hs with ⟨p, _, rfl⟩; exact p.renderList_props.2.2.2.2.1
      · rfl
  | fullPiecesAndIPv4 pv4 _ =>
      exact ⟨pv4.segs_props.1, (by
        rw [show (ValidIPv6Derivation.fullPiecesAndIPv4 pv4 _).renderList = pv4.renderList from rfl, pv4.segs_props.2.1]
        exact splitOnChar_of_intercalate ':' pv4.segs pv4.segs_props.1 (fun s hs => (pv4.segs_props.2.2.1 s hs).2))⟩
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
          · simp only [ValidIPv6Derivation.renderList, List.nil_append]
            rw [List.intercalate_cons_of_ne_nil (by simp), List.intercalate_cons_of_ne_nil htne]
            cases post with
            | none => simp [IPv6CompressedTail.segs, IPv6CompressedTail.renderList]
            | pieces qs => simp [IPv6CompressedTail.segs, IPv6CompressedTail.renderList, ValidIPv6PiecesDerivation.renderList]
            | piecesAndIPv4 pv4 => simp [IPv6CompressedTail.segs, IPv6CompressedTail.renderList, pv4.segs_props.2.1]
      | some ps =>
          apply split_inter (ps.pieces.map ValidIPv6Piece.renderList ++ [] :: post.segs) (by simp [ps.nonempty])
          · intro s hs; simp only [List.mem_append, List.mem_cons, List.mem_map] at hs
            rcases hs with ⟨p, _, rfl⟩ | rfl | hs
            · exact p.renderList_props.2.2.2.2.1
            · simp
            · exact htnc s hs
          · simp only [ValidIPv6Derivation.renderList]
            rw [intercalate_append_empty_cons [':'] (ps.pieces.map ValidIPv6Piece.renderList) post.segs (by simp [ps.nonempty]) htne]
            cases post with
            | none => simp [IPv6CompressedTail.segs, IPv6CompressedTail.renderList, ValidIPv6PiecesDerivation.renderList, List.append_assoc]
            | pieces qs => simp [IPv6CompressedTail.segs, IPv6CompressedTail.renderList, ValidIPv6PiecesDerivation.renderList, List.append_assoc]
            | piecesAndIPv4 pv4 =>
                simp only [IPv6CompressedTail.segs, IPv6CompressedTail.renderList, ValidIPv6PiecesDerivation.renderList,
                  pv4.segs_props.2.1, List.append_assoc]
                rfl

theorem ValidIPv6Derivation.render_injective {d₁ d₂ : ValidIPv6Derivation}
    (h : d₁.render = d₂.render) : d₁ = d₂ := by
  have hrl : d₁.renderList = d₂.renderList := by
    have := congrArg String.toList h
    simpa [ValidIPv6Derivation.render] using this
  have hsegs : d₁.segs = d₂.segs := by
    rw [← d₁.segs_props.2, ← d₂.segs_props.2, hrl]
  have not_mem_empty_pieces : ∀ (ps : ValidIPv6PiecesDerivation), [] ∉ ps.pieces.map ValidIPv6Piece.renderList := by
    intro ps hm; simp only [List.mem_map] at hm
    rcases hm with ⟨p, _, hp⟩; exact p.renderList_props.1 hp
  have not_mem_empty_pv4 : ∀ (pv4 : ValidIPv6PiecesAndIPv4Derivation), [] ∉ pv4.segs := by
    intro pv4 hm; exact (pv4.segs_props.2.2.1 [] hm).1 rfl
  have not_mem_empty_compressed : ∀ (pre : Option ValidIPv6PiecesDerivation) (post : IPv6CompressedTail) (hle : _),
      [] ∈ (ValidIPv6Derivation.compressed pre post hle).segs := by
    intro pre post _; cases pre <;> simp [ValidIPv6Derivation.segs]
  have list_split_empty_unique : ∀ (A₁ A₂ B₁ B₂ : List (List Char)),
      A₁ ++ [] :: B₁ = A₂ ++ [] :: B₂ → (∀ x ∈ A₁, x ≠ []) → (∀ x ∈ A₂, x ≠ []) → A₁ = A₂ ∧ B₁ = B₂ := by
    intro A₁
    induction A₁ with
    | nil =>
        intro A₂ B₁ B₂ heq _ ha2
        cases A₂ with
        | nil => simp only [List.nil_append, List.cons.injEq, true_and] at heq; exact ⟨rfl, heq⟩
        | cons x xs =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            exact False.elim (ha2 x (by simp) heq.1.symm)
    | cons a1 as1 ih =>
        intro A₂ B₁ B₂ heq ha1 ha2
        cases A₂ with
        | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
            exact False.elim (ha1 a1 (by simp) heq.1)
        | cons a2 as2 =>
            simp only [List.cons_append, List.cons.injEq] at heq
            have hr := ih as2 B₁ B₂ heq.2 (fun x hx => ha1 x (by simp [hx])) (fun x hx => ha2 x (by simp [hx]))
            exact ⟨by rw [heq.1, hr.1], hr.2⟩
  cases d₁ with
  | fullPieces ps1 hlen1 =>
      cases d₂ with
      | fullPieces ps2 hlen2 =>
          have hps := ValidIPv6PiecesDerivation.renderList_injective (by
            have := congrArg (List.intercalate [':']) (by simpa [ValidIPv6Derivation.segs] using hsegs)
            simpa [ValidIPv6PiecesDerivation.renderList] using this)
          subst hps; rfl
      | fullPiecesAndIPv4 pv42 hlen2 =>
          exfalso
          rcases pv42.segs_props.2.2.2 with ⟨l, hgl, hdot⟩
          have hsegs' : ps1.pieces.map ValidIPv6Piece.renderList = pv42.segs := hsegs
          have hmem : l ∈ ps1.pieces.map ValidIPv6Piece.renderList := by rw [hsegs']; exact List.mem_of_getLast? hgl
          simp only [List.mem_map] at hmem
          rcases hmem with ⟨p, _, rfl⟩
          have := List.all_eq_true.mp p.renderList_props.2.1 '.' hdot; cases this
      | compressed pre2 post2 hle2 =>
          exfalso
          have hm := not_mem_empty_compressed pre2 post2 hle2
          rw [← hsegs] at hm
          exact not_mem_empty_pieces ps1 hm
  | fullPiecesAndIPv4 pv41 hlen1 =>
      cases d₂ with
      | fullPieces ps2 hlen2 =>
          exfalso
          rcases pv41.segs_props.2.2.2 with ⟨l, hgl, hdot⟩
          have hsegs' : ps2.pieces.map ValidIPv6Piece.renderList = pv41.segs := hsegs.symm
          have hmem : l ∈ ps2.pieces.map ValidIPv6Piece.renderList := by rw [hsegs']; exact List.mem_of_getLast? hgl
          simp only [List.mem_map] at hmem
          rcases hmem with ⟨p, _, rfl⟩
          have := List.all_eq_true.mp p.renderList_props.2.1 '.' hdot; cases this
      | fullPiecesAndIPv4 pv42 hlen2 =>
          have hrl_pv4 : pv41.renderList = pv42.renderList := by
            rw [pv41.segs_props.2.1, pv42.segs_props.2.1]
            exact congrArg (List.intercalate [':']) hsegs
          have hpv4 := ValidIPv6PiecesAndIPv4Derivation.renderList_injective hrl_pv4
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
                  simp only [ValidIPv6Derivation.segs, List.cons.injEq, true_and] at hsegs
                  have hpost := IPv6CompressedTail.segs_injective hsegs
                  subst hpost; rfl
              | some ps2 =>
                  exfalso
                  simp only [ValidIPv6Derivation.segs] at hsegs
                  cases hps2 : ps2.pieces with
                  | nil => exact ps2.nonempty hps2
                  | cons p2 rest2 =>
                      rw [hps2] at hsegs
                      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hsegs
                      exact p2.renderList_props.1 hsegs.1.symm
          | some ps1 =>
              cases pre2 with
              | none =>
                  exfalso
                  simp only [ValidIPv6Derivation.segs] at hsegs
                  cases hps1 : ps1.pieces with
                  | nil => exact ps1.nonempty hps1
                  | cons p1 rest1 =>
                      rw [hps1] at hsegs
                      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hsegs
                      exact p1.renderList_props.1 hsegs.1
              | some ps2 =>
                  simp only [ValidIPv6Derivation.segs] at hsegs
                  have hsp := list_split_empty_unique
                    (ps1.pieces.map ValidIPv6Piece.renderList) (ps2.pieces.map ValidIPv6Piece.renderList)
                    post1.segs post2.segs hsegs
                    (fun s hs => by intro hn; rw [hn] at hs; exact not_mem_empty_pieces ps1 hs)
                    (fun s hs => by intro hn; rw [hn] at hs; exact not_mem_empty_pieces ps2 hs)
                  have hps_eq : ps1 = ps2 := ValidIPv6PiecesDerivation.renderList_injective (by
                    have := congrArg (List.intercalate [':']) hsp.1
                    simpa [ValidIPv6PiecesDerivation.renderList] using this)
                  have hpost_eq : post1 = post2 := IPv6CompressedTail.segs_injective hsp.2
                  subst hps_eq; subst hpost_eq; rfl

theorem ipv6Grammar_unique {d₁ d₂ : ValidIPv6Derivation} (h : d₁.render = d₂.render) : d₁ = d₂ :=
  ValidIPv6Derivation.render_injective h

/-! ## Section 4: Host & Opaque-Host Grammar ↔ Parser Equivalence and Unambiguity -/

theorem ValidIPv4Derivation.isValidIPv4String (d : ValidIPv4Derivation) :
    URL.isValidIPv4String d.render = true := by
  simp only [URL.isValidIPv4String, ValidIPv4Derivation.render, String.toList_ofList,
    d.renderList_eq_intercalate]
  rw [splitOnChar_of_intercalate '.' _ (by simp) (by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ValidIPv4Part.no_dot _)]
  simp [ValidIPv4Part.isValid]

theorem ValidIPv4Derivation.no_pct_char (d : ValidIPv4Derivation) : '%' ∉ d.render.toList := by
  simp only [ValidIPv4Derivation.render, String.toList_ofList, ValidIPv4Derivation.renderList,
    List.mem_append, List.mem_singleton]
  rintro ((((((h0 | hdot1) | h1) | hdot2) | h2) | hdot3) | h3)
  · exact Bool.noConfusion (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits d.p0) '%' h0)
  · cases hdot1
  · exact Bool.noConfusion (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits d.p1) '%' h1)
  · cases hdot2
  · exact Bool.noConfusion (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits d.p2) '%' h2)
  · cases hdot3
  · exact Bool.noConfusion (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits d.p3) '%' h3)

theorem ValidIPv4Derivation.isASCIIString (d : ValidIPv4Derivation) : URL.isASCIIString d.render = true := by
  simp only [URL.isASCIIString, ValidIPv4Derivation.render, String.toList_ofList,
    ValidIPv4Derivation.renderList, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨List.all_eq_true.mpr (ValidIPv4Part.isASCII d.p0), by decide⟩,
    List.all_eq_true.mpr (ValidIPv4Part.isASCII d.p1)⟩, by decide⟩,
    List.all_eq_true.mpr (ValidIPv4Part.isASCII d.p2)⟩, by decide⟩,
    List.all_eq_true.mpr (ValidIPv4Part.isASCII d.p3)⟩

theorem ValidIPv4Derivation.head_ne_lbracket (d : ValidIPv4Derivation) :
    d.render.toList.head? ≠ some '[' := by
  simp only [ValidIPv4Derivation.render, String.toList_ofList, ValidIPv4Derivation.renderList,
    List.append_assoc]
  cases hp0 : d.p0.renderList with
  | nil => exact False.elim (d.p0.renderList_ne_nil hp0)
  | cons c _ =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq, ne_eq]
      intro hc; subst hc
      have hd := List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits d.p0) '[' (by rw [hp0]; simp)
      cases hd

theorem ValidIPv4Derivation.endsInNumber_true (d : ValidIPv4Derivation) : URL.endsInNumber d.render = true := by
  have hne_p0 : d.p0.renderList ≠ [] := d.p0.renderList_ne_nil
  have hne_p3 : d.p3.renderList ≠ [] := d.p3.renderList_ne_nil
  have hne_rend : d.render.isEmpty = false := by
    cases hd : d.render.isEmpty
    · rfl
    · exfalso
      have hemp : d.render = "" := String.isEmpty_iff.mp hd
      have hl : d.renderList = [] := by
        simpa [ValidIPv4Derivation.render] using congrArg String.toList hemp
      have hne_list : d.renderList ≠ [] := by
        simp only [ValidIPv4Derivation.renderList, List.append_assoc]
        cases hp0 : d.p0.renderList with
        | nil => exact False.elim (hne_p0 hp0)
        | cons _ _ => simp
      exact hne_list hl
  have hsp : splitOnChar '.' d.render.toList = [d.p0.renderList, d.p1.renderList, d.p2.renderList, d.p3.renderList] := by
    simp only [ValidIPv4Derivation.render, String.toList_ofList, d.renderList_eq_intercalate]
    exact splitOnChar_of_intercalate '.' _ (by simp) (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ValidIPv4Part.no_dot _)
  cases hp3 : d.p3.renderList with
  | nil => exact False.elim (hne_p3 hp3)
  | cons c3 r3 =>
      have hall3 : isASCIIDigit c3 = true ∧ r3.all isASCIIDigit = true := by
        simpa [hp3, List.all_cons, Bool.and_eq_true] using ValidIPv4Part.renderList_all_digits d.p3
      unfold URL.endsInNumber
      rw [hne_rend]
      simp only [Bool.false_eq_true, ↓reduceIte, hsp, hp3]
      simp [hall3.1, hall3.2]

private theorem domainParser_strict_iff (uts : UTS46) (domain : String) :
    (∃ r, domainParser uts.toASCII domain false = ⟨some r, []⟩) ↔
      (∃ r, uts.toASCII domain true = some r) := by
  constructor
  · rintro ⟨r, h⟩
    unfold domainParser at h
    dsimp only at h
    cases hst : uts.toASCII domain true with
    | none =>
        exfalso
        simp only [hst, Option.isNone_none, ↓reduceIte, Bool.false_eq_true] at h
        have herr_nil : ([ValidationError.domainToASCII] : List ValidationError) = [] := by
          split at h
          · exact (ParseOutcome.mk.inj h).2
          · split at h <;> exact (ParseOutcome.mk.inj h).2
        cases herr_nil
    | some sr => exact ⟨sr, rfl⟩
  · rintro ⟨r, hst⟩
    have hv := uts.strict_valid domain r hst
    unfold domainParser
    dsimp only
    rw [hst]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    have hres : (if isASCIIString domain then some (asciiLowercase domain) else uts.toASCII domain false) = some r := by
      by_cases hasc : isASCIIString domain = true
      · simp only [hasc, ↓reduceIte, Option.some.injEq]
        exact (uts.strict_ascii_eq_lower domain r hasc hst).symm
      · have hfalse : isASCIIString domain = false := Bool.eq_false_iff.mpr hasc
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact uts.strict_implies_relaxed domain r hfalse hst
    rw [hres]
    dsimp only
    have hne : (r == "") = false := beq_false_of_ne hv.1
    have hforb : r.toList.any isForbiddenDomainCP = false := by
      cases hb : r.toList.any isForbiddenDomainCP
      · rfl
      · exfalso
        rcases List.any_eq_true.mp hb with ⟨c, hcm, hfc⟩
        have := hv.2.2 c hcm
        simp [hfc] at this
    simp only [hne, hforb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨r, rfl⟩

private theorem domainParser_strict_sound (uts : UTS46) (domain r : String)
    (hst : uts.toASCII domain true = some r) :
    domainParser uts.toASCII domain false = ⟨some r, []⟩ := by
  rcases (domainParser_strict_iff uts domain).mpr ⟨r, hst⟩ with ⟨r', hr'⟩
  have hsame : r' = r := by
    unfold domainParser at hr'
    dsimp only at hr'
    rw [hst] at hr'
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hr'
    have hres : (if isASCIIString domain then some (asciiLowercase domain) else uts.toASCII domain false) = some r := by
      by_cases hasc : isASCIIString domain = true
      · simp only [hasc, ↓reduceIte, Option.some.injEq]
        exact (uts.strict_ascii_eq_lower domain r hasc hst).symm
      · have hfalse : isASCIIString domain = false := Bool.eq_false_iff.mpr hasc
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact uts.strict_implies_relaxed domain r hfalse hst
    rw [hres] at hr'
    dsimp only at hr'
    split at hr'
    · exact False.elim (by have hv := congrArg ParseOutcome.value hr'; cases hv)
    · exact (Option.some.inj (ParseOutcome.mk.inj hr').1).symm
  rw [hsame] at hr'
  exact hr'

private theorem asciiLowerChar_of_digit_or_dot {c x : Char}
    (hx : isASCIIDigit x = true ∨ x = '.') (h : asciiLowerChar c = x) : c = x := by
  unfold asciiLowerChar isASCIIUpperAlpha at h
  split at h
  · next hup =>
    exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hup
    have hx_nat : x.toNat ≤ 0x39 := by
      rcases hx with hd | rfl
      · simp only [isASCIIDigit, Bool.and_eq_true, decide_eq_true_eq] at hd; omega
      · decide
    have hc_lt : c.toNat + 32 < 0xD800 := by omega
    have hn := congrArg Char.toNat h
    rw [char_ofNat_toNat_lt (Or.inl hc_lt)] at hn
    omega
  · exact h

private theorem asciiLowercase_eq_ipv4_imp {s : String} {v4 : ValidIPv4Derivation}
    (h : asciiLowercase s = v4.render) : s = v4.render := by
  have hlist : s.toList.map asciiLowerChar = v4.renderList := by
    have := congrArg String.toList h
    simpa [asciiLowercase, ValidIPv4Derivation.render] using this
  have hall : ∀ x ∈ v4.renderList, isASCIIDigit x = true ∨ x = '.' := by
    intro x hx
    have hrl : v4.renderList = v4.p0.renderList ++ '.' :: v4.p1.renderList ++ '.' :: v4.p2.renderList ++ '.' :: v4.p3.renderList := by
      simp [ValidIPv4Derivation.renderList, List.append_assoc]
    rw [hrl] at hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with ((h0 | rfl | h1) | rfl | h2) | rfl | h3
    · exact Or.inl (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits v4.p0) x h0)
    · exact Or.inr rfl
    · exact Or.inl (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits v4.p1) x h1)
    · exact Or.inr rfl
    · exact Or.inl (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits v4.p2) x h2)
    · exact Or.inr rfl
    · exact Or.inl (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits v4.p3) x h3)
  apply string_ext_list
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
  simpa [ValidIPv4Derivation.render] using this s.toList v4.renderList hall hlist

private theorem match_bom_of_ne {c : Char} (hc : c ≠ '\uFEFF') (tail : List Char) (s : String) :
    (match c :: tail with | '\uFEFF' :: rest => String.ofList rest | _ => s) = s := by
  split
  · next heq => exact False.elim (hc (List.cons.inj heq).1)
  · rfl

theorem hostGrammar_sound (uts : UTS46) (d : ValidHostDerivation uts.toASCII) :
    hostParser uts.toASCII (renderHost d) false = ⟨some (evalHostGrammar d), []⟩ := by
  cases d with
  | ipv6 v6 =>
      simp only [renderHost, ValidHostDerivation.render, evalHostGrammar, hostParser]
      have hrl : ("[" ++ v6.render ++ "]").toList = ('[' :: v6.render.toList) ++ [']'] := by
        simp [String.toList_append]
      have hhead : ((('[' :: v6.render.toList) ++ [']']).head? == some '[') = true := by simp
      have hlast : ¬ ((('[' :: v6.render.toList) ++ [']']).getLast? ≠ some ']') := by
        rw [List.getLast?_concat]; exact fun h => h rfl
      have hinner : ((('[' :: v6.render.toList) ++ [']']).drop 1).dropLast = v6.render.toList := by
        simp
      simp only [hrl, hhead, ↓reduceIte, hlast, hinner,
        show String.ofList v6.render.toList = v6.render from String.ofList_toList,
        ipv6Grammar_sound v6]
      rfl
  | ipv4 v4 =>
      simp only [renderHost, ValidHostDerivation.render, evalHostGrammar, hostParser]
      have hne_lb : (v4.render.toList.head? == some '[') = false := beq_false_of_ne v4.head_ne_lbracket
      have hne_emp : v4.render.toList.isEmpty = false := by
        cases hp0 : v4.p0.renderList with
        | nil => exact False.elim (v4.p0.renderList_ne_nil hp0)
        | cons _ _ =>
            simp [ValidIPv4Derivation.render, ValidIPv4Derivation.renderList, List.append_assoc, hp0]
      have hno_pct : hasPercentEncodedByte v4.render = false :=
        hasPercentEncodedByte_false_of_no_pct v4.no_pct_char
      have hbom_f : v4.render.toList.head? ≠ some '\uFEFF' := by
        intro hEq
        cases hc : v4.render.toList with
        | nil => rw [hc] at hEq; cases hEq
        | cons c rest =>
            rw [hc] at hEq
            simp only [List.head?_cons, Option.some.injEq] at hEq
            subst hEq
            have hasc : isASCII '\uFEFF' = true :=
              List.all_eq_true.mp (by simpa [URL.isASCIIString] using v4.isASCIIString) '\uFEFF' (by rw [hc]; simp)
            cases hasc
      have hdom_eq : utf8DecodeWithoutBOM (percentDecodeString v4.render) = v4.render := by
        rw [utf8DecodeWithoutBOM_percentDecode_of_no_pct hno_pct]
        cases hc : v4.render.toList with
        | nil => rfl
        | cons c rest =>
            by_cases hbom : c = '\uFEFF'
            · subst hbom; rw [hc] at hbom_f; exact False.elim (hbom_f rfl)
            · split
              · next heq => cases heq; exact False.elim (hbom rfl)
              · rfl
      have hst : uts.toASCII v4.render true = some v4.render :=
        uts.strict_ipv4 v4.render v4.isValidIPv4String
      have hdp := domainParser_strict_sound uts v4.render v4.render hst
      simp only [hne_lb, hne_emp, Bool.false_eq_true, ↓reduceIte, hno_pct, hdom_eq, hdp,
        List.nil_append, v4.endsInNumber_true, v4.isASCIIString, Bool.not_true, ipv4Grammar_sound v4]
      rfl
  | domain dom =>
      simp only [renderHost, ValidHostDerivation.render, evalHostGrammar, hostParser]
      rcases dom.props with ⟨asc, hst, hascii, hend, hne_asc, _, _, hdelim, _⟩
      have hne_lb : (dom.domain.toList.head? == some '[') = false := by
        apply beq_false_of_ne
        intro heq
        have hmem : '[' ∈ dom.domain.toList := List.mem_of_getElem? (by simpa [List.head?_eq_getElem?] using heq)
        have hd := hdelim '[' hmem
        cases hd
      have hne_emp : dom.domain.toList.isEmpty = false := by
        cases hc : dom.domain.toList.isEmpty
        · rfl
        · exfalso
          have hl : dom.domain.toList = [] := List.isEmpty_iff.mp hc
          have hdom_e : dom.domain = "" := string_ext_list hl
          rw [hdom_e] at hst
          have hlow := uts.strict_ascii_eq_lower "" asc (by decide) hst
          have hemp_l : asciiLowercase "" = "" := rfl
          rw [hemp_l] at hlow
          exact hne_asc hlow
      have hno_pct : hasPercentEncodedByte dom.domain = false := by
        apply hasPercentEncodedByte_false_of_no_pct
        intro hmem
        have hd := hdelim '%' hmem
        cases hd
      have hdom_st : uts.toASCII (utf8DecodeWithoutBOM (percentDecodeString dom.domain)) true = some asc := by
        rw [utf8DecodeWithoutBOM_percentDecode_of_no_pct hno_pct]
        cases hc : dom.domain.toList with
        | nil => simpa using hst
        | cons c rest =>
            by_cases hbom : c = '\uFEFF'
            · subst hbom
              have hraw_eq : dom.domain = "\uFEFF" ++ String.ofList rest := string_ext_list (by
                simp [String.toList_append, hc])
              have hst' := hst
              rw [hraw_eq, uts.leading_bom_ignored] at hst'
              exact hst'
            · split
              · next heq => cases heq; exact False.elim (hbom rfl)
              · exact hst
      have hdp := domainParser_strict_sound uts (utf8DecodeWithoutBOM (percentDecodeString dom.domain)) asc hdom_st
      simp only [hne_lb, hne_emp, Bool.false_eq_true, ↓reduceIte, hno_pct, hdp, List.nil_append,
        hend, hascii]

theorem hostGrammar_complete (uts : UTS46) {inp : String} {h : Host}
    (hp : hostParser uts.toASCII inp false = ⟨some h, []⟩) :
    ∃ d : ValidHostDerivation uts.toASCII, renderHost d = inp ∧ evalHostGrammar d = h := by
  unfold hostParser at hp
  dsimp only at hp
  by_cases hhead : (inp.toList.head? == some '[') = true
  · simp only [hhead, ↓reduceIte] at hp
    by_cases hlast : inp.toList.getLast? = some ']'
    · have hnl : ¬ (inp.toList.getLast? ≠ some ']') := fun h => h hlast
      simp only [hnl, ↓reduceIte] at hp
      cases hcs : inp.toList with
      | nil => simp [hcs] at hhead
      | cons c0 rest =>
          rw [hcs] at hhead hlast
          have hc0 : c0 = '[' := eq_of_beq (by simpa using hhead)
          subst hc0
          have hne_r : rest ≠ [] := by
            intro hr; subst hr; cases hlast
          have hlast_r : rest.getLast? = some ']' := by
            cases hrl : rest with
            | nil => exact False.elim (hne_r hrl)
            | cons _ _ => simpa [hrl] using hlast
          have hdrop : rest.dropLast ++ [']'] = rest := dropLast_append_of_getLast?_eq hlast_r
          have hinner : (inp.toList.drop 1).dropLast = rest.dropLast := by simp [hcs]
          rw [hinner] at hp
          rcases hipv6 : (ipv6Parser (String.ofList rest.dropLast)).1 with _ | addr
          · simp [hipv6] at hp
          · have herr : (ipv6Parser (String.ofList rest.dropLast)).2 = [] := by
              rw [hipv6] at hp; exact (ParseOutcome.mk.inj hp).2
            have hp6 : ipv6Parser (String.ofList rest.dropLast) = ⟨some addr, []⟩ := by
              cases hr : ipv6Parser (String.ofList rest.dropLast) with
              | mk v e => simp only [hr] at hipv6 herr; rw [hipv6, herr]
            rcases ipv6Grammar_complete hp6 with ⟨v6, hrender, rfl⟩
            rw [hipv6] at hp
            simp only [Option.map_some, ParseOutcome.mk.injEq, Option.some.injEq] at hp
            rcases hp with ⟨rfl, _⟩
            refine ⟨.ipv6 v6, ?_, rfl⟩
            simp only [renderHost, ValidHostDerivation.render]
            apply string_ext_list
            rw [String.toList_append, String.toList_append, hrender, hcs]
            simpa [List.append_assoc] using congrArg ('[' :: ·) hdrop
    · split at hp <;> simp_all
  · have hhead_f : (inp.toList.head? == some '[') = false := Bool.eq_false_iff.mpr hhead
    simp only [hhead_f, Bool.false_eq_true, ↓reduceIte] at hp
    by_cases hemp : inp.toList.isEmpty = true
    · simp [hemp] at hp
    · have hemp_f : inp.toList.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hemp_f, Bool.false_eq_true, ↓reduceIte] at hp
      have herr1_nil : hasPercentEncodedByte inp = false := by
        by_cases hpct : hasPercentEncodedByte inp = true
        · exfalso
          simp only [hpct, ↓reduceIte] at hp
          split at hp
          · cases hp
          · split at hp
            · split at hp
              · exact False.elim (List.append_ne_nil_of_left_ne_nil (by simp) _ (ParseOutcome.mk.inj hp).2)
              · exact False.elim (List.append_ne_nil_of_left_ne_nil (by simp) _ (ParseOutcome.mk.inj hp).2)
            · exact False.elim (List.append_ne_nil_of_left_ne_nil (by simp) _ (ParseOutcome.mk.inj hp).2)
        · exact Bool.eq_false_iff.mpr hpct
      simp only [herr1_nil, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hp
      let domain := utf8DecodeWithoutBOM (percentDecodeString inp)
      cases hdom : domainParser uts.toASCII (utf8DecodeWithoutBOM (percentDecodeString inp)) false with
      | mk domVal domErrs =>
          rw [hdom] at hp
          change domainParser uts.toASCII domain false = ⟨domVal, domErrs⟩ at hdom
          cases domVal with
          | none => simp at hp
          | some asciiDomain =>
              have hdom_err : domErrs = [] := by
                by_cases hend0 : endsInNumber asciiDomain = true
                · simp only [hend0, ↓reduceIte, ParseOutcome.mk.injEq] at hp
                  have h1 := (List.append_eq_nil_iff.mp hp.2).1
                  split at h1
                  · exact False.elim (List.append_ne_nil_of_right_ne_nil _ (by simp) h1)
                  · exact h1
                · have hend0_f : endsInNumber asciiDomain = false := Bool.eq_false_iff.mpr hend0
                  simp only [hend0_f, Bool.false_eq_true, ↓reduceIte, ParseOutcome.mk.injEq] at hp
                  exact hp.2
              have hdom_eq : domainParser uts.toASCII domain false = ⟨some asciiDomain, []⟩ := by
                rw [hdom, hdom_err]
              rcases (domainParser_strict_iff uts domain).mp ⟨asciiDomain, hdom_eq⟩ with ⟨strictAscii, hstrict⟩
              have hascii_eq : asciiDomain = strictAscii := by
                have hs := domainParser_strict_sound uts domain strictAscii hstrict
                rw [hdom_eq] at hs
                exact Option.some.inj (ParseOutcome.mk.inj hs).1
              subst hascii_eq
              have hinp_st : uts.toASCII inp true = some asciiDomain := by
                have hdec := utf8DecodeWithoutBOM_percentDecode_of_no_pct herr1_nil
                cases hcs : inp.toList with
                | nil =>
                    have : domain = inp := string_ext_list (by simp [domain, hdec, hcs])
                    rw [← this]; exact hstrict
                | cons c tail =>
                    by_cases hbom : c = '\uFEFF'
                    · subst hbom
                      have hdom_s : domain = String.ofList tail := by simp [domain, hdec, hcs]
                      have hinp_s : inp = "\uFEFF" ++ domain := string_ext_list (by simp [String.toList_append, hcs, hdom_s])
                      rw [hinp_s, uts.leading_bom_ignored]
                      exact hstrict
                    · have hdom_eq : domain = inp := by
                        simp only [domain, hdec, hcs]
                        exact match_bom_of_ne hbom tail inp
                      rw [← hdom_eq]; exact hstrict
              dsimp only at hp
              by_cases hend : endsInNumber asciiDomain = true
              · simp only [hend, ↓reduceIte] at hp
                have hasc_inp : isASCIIString inp = true := by
                  by_cases ha : isASCIIString inp = true
                  · exact ha
                  · exfalso
                    have hb : (!isASCIIString inp) = true := by simp [ha]
                    simp only [hb, ↓reduceIte] at hp
                    exact List.append_ne_nil_of_left_ne_nil
                      (List.append_ne_nil_of_right_ne_nil _ (by simp)) _ (ParseOutcome.mk.inj hp).2
                simp only [hasc_inp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                rcases hv4 : (ipv4Parser asciiDomain).value with _ | ipVal
                · simp [hv4] at hp
                · have hv4_err : (ipv4Parser asciiDomain).errors = [] := by
                    rw [hv4] at hp
                    exact List.append_eq_nil_iff.mp (ParseOutcome.mk.inj hp).2 |>.2
                  have hv4_eq : ipv4Parser asciiDomain = ⟨some ipVal, []⟩ := by
                    cases hr : ipv4Parser asciiDomain with
                    | mk v e =>
                        rw [hr] at hv4 hv4_err
                        simp only at hv4 hv4_err
                        rw [hv4, hv4_err]
                  rcases ipv4Grammar_complete hv4_eq with ⟨v4, hv4_render, hv4_eval⟩
                  rw [hv4] at hp
                  simp only [Option.map_some, ParseOutcome.mk.injEq, Option.some.injEq] at hp
                  rcases hp with ⟨rfl, _⟩
                  have hno_bom : domain = inp := by
                    have hdec := utf8DecodeWithoutBOM_percentDecode_of_no_pct herr1_nil
                    cases hcs : inp.toList with
                    | nil => simp [domain, hdec, hcs]
                    | cons c tail =>
                        have hca : isASCII c = true := List.all_eq_true.mp (by simpa [URL.isASCIIString] using hasc_inp) c (by rw [hcs]; simp)
                        have hcb : c ≠ '\uFEFF' := by intro he; subst he; cases hca
                        simp only [domain, hdec, hcs]
                        exact match_bom_of_ne hcb tail inp
                  have hlower : asciiDomain = asciiLowercase inp := by
                    rw [← hno_bom]
                    exact uts.strict_ascii_eq_lower domain asciiDomain (by rwa [hno_bom]) hstrict
                  have hinp_eq : inp = v4.render := asciiLowercase_eq_ipv4_imp (hlower.symm.trans hv4_render.symm)
                  exact ⟨.ipv4 v4, hinp_eq.symm, by simp [evalHostGrammar, hv4_eval]⟩
              · have hend_f : endsInNumber asciiDomain = false := Bool.eq_false_iff.mpr hend
                simp only [hend_f, Bool.false_eq_true, ↓reduceIte, ParseOutcome.mk.injEq, Option.some.injEq] at hp
                rcases hp with ⟨rfl, _⟩
                have hisv : isValidDomain uts.toASCII inp = true := by
                  simp [isValidDomain, domainParser, hinp_st, hend_f]
                refine ⟨.domain ⟨inp, hisv⟩, rfl, ?_⟩
                simp [evalHostGrammar, ValidDomainDerivation.ascii, hinp_st]

theorem hostParser_valid_iff (uts : UTS46) (inp : String) (h : Host) :
    hostParser uts.toASCII inp false = ⟨some h, []⟩ ↔
      ∃ d : ValidHostDerivation uts.toASCII, renderHost d = inp ∧ evalHostGrammar d = h := by
  constructor
  · exact hostGrammar_complete uts
  · rintro ⟨d, rfl, rfl⟩
    exact hostGrammar_sound uts d

theorem hostGrammar_unique (uts : UTS46) {d₁ d₂ : ValidHostDerivation uts.toASCII}
    (h : renderHost d₁ = renderHost d₂) : d₁ = d₂ := by
  have dom_no_lb : ∀ (dom : ValidDomainDerivation uts.toASCII), '[' ∉ dom.domain.toList := by
    intro dom hm
    rcases dom.props with ⟨_, _, _, _, _, _, _, hdelim, _⟩
    exact Bool.noConfusion (hdelim '[' hm)
  cases d₁ with
  | domain dom1 =>
      rcases dom1.props with ⟨asc1, hst1, _, hend1, _, _, _, _, _⟩
      cases d₂ with
      | domain dom2 =>
          simp only [renderHost, ValidHostDerivation.render] at h
          cases dom1; cases dom2; simp at h; subst h; rfl
      | ipv4 v4 =>
          exfalso
          simp only [renderHost, ValidHostDerivation.render] at h
          have h2 := uts.strict_ipv4 v4.render v4.isValidIPv4String
          rw [h, h2] at hst1
          have ha := Option.some.inj hst1
          have he := v4.endsInNumber_true
          rw [ha, hend1] at he
          cases he
      | ipv6 v6 =>
          exfalso
          simp only [renderHost, ValidHostDerivation.render] at h
          have hm : '[' ∈ dom1.domain.toList := by rw [h]; simp [String.toList_append]
          exact dom_no_lb dom1 hm
  | ipv4 v1 =>
      cases d₂ with
      | domain dom2 =>
          exfalso
          simp only [renderHost, ValidHostDerivation.render] at h
          rcases dom2.props with ⟨asc2, hst2, _, hend2, _, _, _, _, _⟩
          have h2 := uts.strict_ipv4 v1.render v1.isValidIPv4String
          rw [← h, h2] at hst2
          have ha := Option.some.inj hst2
          have he := v1.endsInNumber_true
          rw [ha, hend2] at he
          cases he
      | ipv4 v2 =>
          simp only [renderHost, ValidHostDerivation.render] at h
          exact congrArg ValidHostDerivation.ipv4 (ValidIPv4Derivation.render_injective h)
      | ipv6 v6 =>
          exfalso
          simp only [renderHost, ValidHostDerivation.render] at h
          have := v1.head_ne_lbracket
          rw [h] at this
          simp [String.toList_append] at this
  | ipv6 v1 =>
      cases d₂ with
      | domain dom2 =>
          exfalso
          simp only [renderHost, ValidHostDerivation.render] at h
          have hm : '[' ∈ dom2.domain.toList := by rw [← h]; simp [String.toList_append]
          exact dom_no_lb dom2 hm
      | ipv4 v2 =>
          exfalso
          simp only [renderHost, ValidHostDerivation.render] at h
          have := v2.head_ne_lbracket
          rw [← h] at this
          simp [String.toList_append] at this
      | ipv6 v2 =>
          simp only [renderHost, ValidHostDerivation.render] at h
          have hlist : v1.render.toList = v2.render.toList := by
            have := congrArg String.toList h
            simp only [String.toList_append] at this
            have h1 := List.append_cancel_left (by simpa [List.append_assoc] using this : ['['] ++ (v1.render.toList ++ [']']) = ['['] ++ (v2.render.toList ++ [']']))
            exact List.append_cancel_right h1
          exact congrArg ValidHostDerivation.ipv6 (ValidIPv6Derivation.render_injective (string_ext_list hlist))

private theorem opaqueHostUnitsErrors_tail {c : Char} {rest : List Char}
    (h : opaqueHostUnitsErrors (c :: rest) = []) : opaqueHostUnitsErrors rest = [] := by
  unfold opaqueHostUnitsErrors at h
  exact (List.append_eq_nil_iff.mp h).2

private theorem opaqueHostUnitsErrors_of_validUnits (us : List URLUnit)
    (hv : ∀ u ∈ us, u.valid isForbiddenHostCP = true) :
    (renderURLUnitsList us).any isForbiddenHostCP = false ∧
    opaqueHostUnitsErrors (renderURLUnitsList us) = [] := by
  induction us with
  | nil => simp [renderURLUnitsList, opaqueHostUnitsErrors]
  | cons u rest ih =>
      have hu := hv u (by simp)
      have hih := ih (fun x hx => hv x (by simp [hx]))
      have hih1 : (rest.flatMap URLUnit.renderList).any isForbiddenHostCP = false := hih.1
      have hih2 : opaqueHostUnitsErrors (rest.flatMap URLUnit.renderList) = [] := hih.2
      cases u with
      | cp c =>
          simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hu
          have hne_pct : c ≠ '%' := by intro he; subst he; simp [urlUnit_pct_not_urlCodePoint] at hu
          have hbeq : (c == '%') = false := beq_false_of_ne hne_pct
          simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList, List.cons_append,
            List.nil_append, List.any_cons, hu.2, hih1, Bool.false_or, true_and]
          unfold opaqueHostUnitsErrors
          simp only [hu.1, Bool.not_true, Bool.false_and, hbeq]
          exact hih2
      | pct h1 h2 =>
          simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hu
          have hfb1 : isForbiddenHostCP '%' = false := by decide
          have hfb2 : isForbiddenHostCP h1 = false := hu.1.2
          have hfb3 : isForbiddenHostCP h2 = false := hu.2
          have hx1 : isASCIIHexDigit h1 = true := hu.1.1.1.1
          have hx2 : isASCIIHexDigit h2 = true := hu.1.1.1.2
          have hc1 : isURLCodePoint h1 = true := isASCIIHexDigit_isURLCodePoint hx1
          have hc2 : isURLCodePoint h2 = true := isASCIIHexDigit_isURLCodePoint hx2
          have h1ne : h1 ≠ '%' := by intro he; subst he; cases hx1
          have h2ne : h2 ≠ '%' := by intro he; subst he; cases hx2
          simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList, List.cons_append,
            List.nil_append, List.any_cons, hfb1, hfb2, hfb3, hih1, Bool.false_or, true_and]
          unfold opaqueHostUnitsErrors
          simp only [urlUnit_pct_not_urlCodePoint, Bool.not_false, bne_self_eq_false, Bool.and_false,
            Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx1, hx2, Bool.and_self, List.nil_append]
          unfold opaqueHostUnitsErrors
          simp only [hc1, Bool.not_true, Bool.false_and, beq_false_of_ne h1ne]
          unfold opaqueHostUnitsErrors
          simp only [hc2, Bool.not_true, Bool.false_and, beq_false_of_ne h2ne]
          exact hih2

private theorem parseURLUnitsList_of_opaqueHost_no_errors (cs : List Char)
    (hno : cs.any isForbiddenHostCP = false) (herr : opaqueHostUnitsErrors cs = []) :
    ∃ us, parseURLUnitsList isForbiddenHostCP cs = some us := by
  match cs with
  | [] => exact ⟨[], rfl⟩
  | c :: rest =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hno
      rcases hno with ⟨hfc, hno_rest⟩
      have herr_rest := opaqueHostUnitsErrors_tail herr
      by_cases hc : c = '%'
      · subst hc
        cases rest with
        | nil =>
            unfold opaqueHostUnitsErrors at herr
            simp at herr
        | cons h1 rest1 =>
            cases rest1 with
            | nil =>
                unfold opaqueHostUnitsErrors at herr
                simp at herr
            | cons h2 tail =>
                have herr1 := opaqueHostUnitsErrors_tail herr
                have herr2 := opaqueHostUnitsErrors_tail herr1
                have herr3 := opaqueHostUnitsErrors_tail herr2
                simp only [List.any_cons, Bool.or_eq_false_iff] at hno_rest
                have hhex : isASCIIHexDigit h1 = true ∧ isASCIIHexDigit h2 = true := by
                  unfold opaqueHostUnitsErrors at herr
                  simp only [urlUnit_pct_not_urlCodePoint, Bool.not_false, bne_self_eq_false,
                    Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at herr
                  have he1 := (List.append_eq_nil_iff.mp herr).1
                  split at he1
                  · next hh => exact Bool.and_eq_true _ _ |>.mp hh
                  · simp at he1
                rcases parseURLUnitsList_of_opaqueHost_no_errors tail hno_rest.2.2 herr3 with ⟨ts, hts⟩
                rw [parseURLUnitsList_pct]
                simp only [hhex.1, hhex.2, hfc, hno_rest.1, hno_rest.2.1, Bool.not_false, Bool.and_self,
                  ↓reduceIte, hts, Option.map_some]
                exact ⟨.pct h1 h2 :: ts, rfl⟩
      · have hcp : isURLCodePoint c = true := by
          unfold opaqueHostUnitsErrors at herr
          have he1 := (List.append_eq_nil_iff.mp herr).1
          by_cases hu : isURLCodePoint c = true
          · exact hu
          · have hnb : (!isURLCodePoint c && c != '%') = true := by
              simp [hu, hc]
            simp [beq_false_of_ne hc, hnb] at he1
        rcases parseURLUnitsList_of_opaqueHost_no_errors rest hno_rest herr_rest with ⟨ts, hts⟩
        rw [parseURLUnitsList_cp isForbiddenHostCP hc]
        simp only [hcp, hfc, Bool.not_false, Bool.and_self, ↓reduceIte, hts, Option.map_some]
        exact ⟨.cp c :: ts, rfl⟩
termination_by cs.length

private theorem utf8PercentEncodeString_eq_empty_iff (inSet : Char → Bool) (s : String) :
    utf8PercentEncodeString inSet s = "" ↔ s = "" := by
  constructor
  · intro he
    have hlist : utf8PercentEncodeCharList inSet s.toList = [] := by
      have := congrArg String.toList he
      simpa [utf8PercentEncodeString, utf8PercentEncodeList] using this
    cases hs : s.toList with
    | nil => exact string_ext_list (by simp [hs])
    | cons c cs =>
        exfalso
        rw [hs, utf8PercentEncodeList_cons] at hlist
        have hchar_ne := (List.append_eq_nil_iff.mp hlist).1
        have hne := (utf8EncodeCharList_nonempty_and_range c).1
        cases hb : utf8EncodeCharList c with
        | nil => exact hne hb
        | cons b bs =>
            simp only [utf8PercentEncodeCharList, utf8PercentEncodeBytes, utf8EncodeList,
              List.flatMap_cons, hb, List.flatMap_append, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte] at hchar_ne
            have h1 := (List.append_eq_nil_iff.mp hchar_ne).1
            split at h1
            · cases h1
            · simp [percentEncodeByteList] at h1
  · intro he; subst he; rfl

theorem opaqueHostGrammar_sound (uts : UTS46) (d : ValidOpaqueHostDerivation) :
    hostParser uts.toASCII (renderOpaqueHost d) true = ⟨some (evalOpaqueHostGrammar d), []⟩ := by
  cases d with
  | ipv6 v6 =>
      simp only [renderOpaqueHost, ValidOpaqueHostDerivation.render, evalOpaqueHostGrammar, hostParser]
      have hrl : ("[" ++ v6.render ++ "]").toList = ('[' :: v6.render.toList) ++ [']'] := by
        simp [String.toList_append]
      have hhead : ((('[' :: v6.render.toList) ++ [']']).head? == some '[') = true := by simp
      have hlast : ¬ ((('[' :: v6.render.toList) ++ [']']).getLast? ≠ some ']') := by
        rw [List.getLast?_concat]; exact fun h => h rfl
      have hinner : ((('[' :: v6.render.toList) ++ [']']).drop 1).dropLast = v6.render.toList := by
        simp
      simp only [hrl, hhead, ↓reduceIte, hlast, hinner,
        show String.ofList v6.render.toList = v6.render from String.ofList_toList,
        ipv6Grammar_sound v6]
      rfl
  | units us hne hall =>
      simp only [renderOpaqueHost, ValidOpaqueHostDerivation.render, evalOpaqueHostGrammar, hostParser]
      have hne_lb : ((renderURLUnits us).toList.head? == some '[') = false := by
        apply beq_false_of_ne
        intro he
        cases us with
        | nil => exact False.elim (hne rfl)
        | cons u tail =>
            have hu := hall u (by simp)
            cases u with
            | cp c =>
                simp only [renderURLUnits, renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
                  List.cons_append, List.nil_append, String.toList_ofList, List.head?_cons,
                  Option.some.injEq] at he
                subst he
                simp [URLUnit.valid, isForbiddenHostCP] at hu
            | pct h1 h2 =>
                simp only [renderURLUnits, renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
                  List.cons_append, List.nil_append, String.toList_ofList, List.head?_cons,
                  Option.some.injEq] at he
                cases he
      simp only [hne_lb, Bool.false_eq_true, ↓reduceIte]
      unfold opaqueHostParser
      have hchk := opaqueHostUnitsErrors_of_validUnits us hall
      simp only [renderURLUnits, String.toList_ofList, hchk.1, hchk.2, Bool.false_eq_true, ↓reduceIte]
      have hrl_ne : renderURLUnitsList us ≠ [] := by
        cases us with
        | nil => exact False.elim (hne rfl)
        | cons u rest => cases u <;> simp [renderURLUnitsList, URLUnit.renderList]
      have hne_enc : (utf8PercentEncodeString inC0EncodeSet (String.ofList (renderURLUnitsList us)) == "") = false := by
        apply beq_false_of_ne
        intro he
        have hs := (utf8PercentEncodeString_eq_empty_iff _ _).mp he
        have hl : renderURLUnitsList us = [] := by simpa using congrArg String.toList hs
        exact hrl_ne hl
      simp only [hne_enc, Bool.false_eq_true, ↓reduceIte]

theorem opaqueHostGrammar_complete (uts : UTS46) {inp : String} {h : Host}
    (hp : hostParser uts.toASCII inp true = ⟨some h, []⟩) :
    (inp = "" ∧ h = .empty) ∨
      ∃ d : ValidOpaqueHostDerivation, renderOpaqueHost d = inp ∧ evalOpaqueHostGrammar d = h := by
  unfold hostParser at hp
  dsimp only at hp
  by_cases hhead : (inp.toList.head? == some '[') = true
  · simp only [hhead, ↓reduceIte] at hp
    by_cases hlast : inp.toList.getLast? = some ']'
    · have hnl : ¬ (inp.toList.getLast? ≠ some ']') := fun h => h hlast
      simp only [hnl, ↓reduceIte] at hp
      cases hcs : inp.toList with
      | nil => simp [hcs] at hhead
      | cons c0 rest =>
          rw [hcs] at hhead hlast
          have hc0 : c0 = '[' := eq_of_beq (by simpa using hhead)
          subst hc0
          have hne_r : rest ≠ [] := by
            intro hr; subst hr; cases hlast
          have hlast_r : rest.getLast? = some ']' := by
            cases hrl : rest with
            | nil => exact False.elim (hne_r hrl)
            | cons _ _ => simpa [hrl] using hlast
          have hdrop : rest.dropLast ++ [']'] = rest := dropLast_append_of_getLast?_eq hlast_r
          have hinner : (inp.toList.drop 1).dropLast = rest.dropLast := by simp [hcs]
          rw [hinner] at hp
          rcases hipv6 : (ipv6Parser (String.ofList rest.dropLast)).1 with _ | addr
          · simp [hipv6] at hp
          · have herr : (ipv6Parser (String.ofList rest.dropLast)).2 = [] := by
              rw [hipv6] at hp; exact (ParseOutcome.mk.inj hp).2
            have hp6 : ipv6Parser (String.ofList rest.dropLast) = ⟨some addr, []⟩ := by
              cases hr : ipv6Parser (String.ofList rest.dropLast) with
              | mk v e => simp only [hr] at hipv6 herr; rw [hipv6, herr]
            rcases ipv6Grammar_complete hp6 with ⟨v6, hrender, rfl⟩
            rw [hipv6] at hp
            simp only [Option.map_some, ParseOutcome.mk.injEq, Option.some.injEq] at hp
            rcases hp with ⟨rfl, _⟩
            right
            refine ⟨.ipv6 v6, ?_, rfl⟩
            simp only [renderOpaqueHost, ValidOpaqueHostDerivation.render]
            apply string_ext_list
            rw [String.toList_append, String.toList_append, hrender, hcs]
            simpa [List.append_assoc] using congrArg ('[' :: ·) hdrop
    · split at hp <;> simp_all
  · have hhead_f : (inp.toList.head? == some '[') = false := Bool.eq_false_iff.mpr hhead
    simp only [hhead_f, Bool.false_eq_true, ↓reduceIte] at hp
    unfold opaqueHostParser at hp
    dsimp only at hp
    by_cases hfb : inp.toList.any isForbiddenHostCP = true
    · simp [hfb] at hp
    · have hfb_f : inp.toList.any isForbiddenHostCP = false := Bool.eq_false_iff.mpr hfb
      simp only [hfb_f, Bool.false_eq_true, ↓reduceIte] at hp
      by_cases hemp : inp = ""
      · subst hemp
        simp [utf8PercentEncodeString, utf8PercentEncodeList, utf8PercentEncodeCharList,
          utf8EncodeList, utf8PercentEncodeBytes] at hp
        left; exact ⟨rfl, hp.1.symm⟩
      · right
        have hne_enc : (utf8PercentEncodeString inC0EncodeSet inp == "") = false :=
          beq_false_of_ne (fun h0 => hemp ((utf8PercentEncodeString_eq_empty_iff inC0EncodeSet inp).mp h0))
        simp only [hne_enc, Bool.false_eq_true, ↓reduceIte, ParseOutcome.mk.injEq, Option.some.injEq] at hp
        rcases hp with ⟨rfl, herr_nil⟩
        rcases parseURLUnitsList_of_opaqueHost_no_errors inp.toList hfb_f herr_nil with ⟨us, hus⟩
        rcases parseURLUnitsList_of_valid isForbiddenHostCP inp.toList us hus with ⟨hall, hrl⟩
        have hus_ne : us ≠ [] := by
          intro h0; subst h0
          simp [renderURLUnitsList] at hrl
          exact hemp (string_ext_list (by simp [hrl]))
        have hr_eq : renderOpaqueHost (.units us hus_ne hall) = inp := string_ext_list (by
          simpa [renderOpaqueHost, ValidOpaqueHostDerivation.render, renderURLUnits] using hrl)
        have hrend_eq : renderURLUnits us = inp := hr_eq
        exact ⟨.units us hus_ne hall, hr_eq, by simp [evalOpaqueHostGrammar, hrend_eq]⟩

theorem opaqueHostParser_valid_iff (uts : UTS46) (inp : String) (h : Host) :
    hostParser uts.toASCII inp true = ⟨some h, []⟩ ↔
      (inp = "" ∧ h = .empty) ∨
        ∃ d : ValidOpaqueHostDerivation, renderOpaqueHost d = inp ∧ evalOpaqueHostGrammar d = h := by
  constructor
  · exact opaqueHostGrammar_complete uts
  · rintro (⟨rfl, rfl⟩ | ⟨d, rfl, rfl⟩)
    · simp [hostParser, opaqueHostParser, utf8PercentEncodeString, utf8PercentEncodeList,
        utf8PercentEncodeCharList, utf8EncodeList, utf8PercentEncodeBytes, opaqueHostUnitsErrors]
    · exact opaqueHostGrammar_sound uts d

theorem opaqueHostGrammar_unique {d₁ d₂ : ValidOpaqueHostDerivation}
    (h : renderOpaqueHost d₁ = renderOpaqueHost d₂) : d₁ = d₂ := by
  have units_no_lb : ∀ (us : List URLUnit), (∀ u ∈ us, u.valid isForbiddenHostCP = true) →
      (renderURLUnits us).toList.head? ≠ some '[' := by
    intro us hall he
    cases us with
    | nil => simp [renderURLUnits, renderURLUnitsList] at he
    | cons u rest =>
        have hu := hall u (by simp)
        cases u with
        | cp c =>
            simp only [renderURLUnits, renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
              List.cons_append, List.nil_append, String.toList_ofList, List.head?_cons,
              Option.some.injEq] at he
            subst he
            simp [URLUnit.valid, isForbiddenHostCP] at hu
        | pct h1 h2 =>
            simp only [renderURLUnits, renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
              List.cons_append, List.nil_append, String.toList_ofList, List.head?_cons,
              Option.some.injEq] at he
            cases he
  cases d₁ with
  | units us1 hne1 hall1 =>
      cases d₂ with
      | units us2 hne2 hall2 =>
          simp only [renderOpaqueHost, ValidOpaqueHostDerivation.render] at h
          have hlist : renderURLUnitsList us1 = renderURLUnitsList us2 := by
            have := congrArg String.toList h
            simpa [renderURLUnits] using this
          have hus := urlUnits_render_injective hall1 hall2 hlist
          subst hus; rfl
      | ipv6 v2 =>
          exfalso
          simp only [renderOpaqueHost, ValidOpaqueHostDerivation.render] at h
          have := units_no_lb us1 hall1
          rw [h] at this
          simp [String.toList_append] at this
  | ipv6 v1 =>
      cases d₂ with
      | units us2 hne2 hall2 =>
          exfalso
          simp only [renderOpaqueHost, ValidOpaqueHostDerivation.render] at h
          have := units_no_lb us2 hall2
          rw [← h] at this
          simp [String.toList_append] at this
      | ipv6 v2 =>
          simp only [renderOpaqueHost, ValidOpaqueHostDerivation.render] at h
          have hlist : v1.render.toList = v2.render.toList := by
            have := congrArg String.toList h
            simp only [String.toList_append] at this
            have h1 := List.append_cancel_left (by simpa [List.append_assoc] using this : ['['] ++ (v1.render.toList ++ [']']) = ['['] ++ (v2.render.toList ++ [']']))
            exact List.append_cancel_right h1
          exact congrArg ValidOpaqueHostDerivation.ipv6 (ValidIPv6Derivation.render_injective (string_ext_list hlist))

end URL
