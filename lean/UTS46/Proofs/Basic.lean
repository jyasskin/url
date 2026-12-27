module

public import UTS46.Spec

/-!
# Basic & Structural Proofs for Standalone `UTS46`

Proves 8 of the 9 challenge theorems (all except `strict_toASCII_is_idempotent`, which depends on
the RFC 3492 Punycode round-trip theorem in `UTS46.Proofs.Punycode`) plus shared helper
lemmas reused by `UTS46.Proofs.Punycode`.
-/

namespace UTS46.Proofs

open UTS46

@[expose] public section

/-! ## Core Utility Helpers -/

theorem char_toNat_ofNat_lt (n : Nat) (h : n < 0xD800) : (Char.ofNat n).toNat = n := by
  have hv : Nat.isValidChar n := Or.inl h
  simp only [Char.ofNat, hv, ↓reduceDIte, Char.ofNatAux, Char.toNat]
  rfl

theorem charLike_toNat_eq (c : Char) : Bikeshed2Lean.CharLike.toNat c = c.toNat := rfl

theorem charLike_ofNat_eq (n : Nat) : (Bikeshed2Lean.CharLike.ofNat n : Char) = Char.ofNat n := rfl

theorem list_map_eq_self {α : Type} {f : α → α} :
    ∀ (l : List α), (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.map_cons, h x List.mem_cons_self,
        list_map_eq_self xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem startsWithXN_eq_true (lbl : List Char) (h : startsWithXN lbl = true) :
    ∃ t, lbl = 'x' :: 'n' :: '-' :: '-' :: t := by
  unfold startsWithXN at h
  split at h
  · rename_i t; exact ⟨t, rfl⟩
  · simp at h

theorem hasHyphensAtPositions3And4_eq_true (lbl : List Char) (h : hasHyphensAtPositions3And4 lbl = true) :
    ∃ a b t, lbl = a :: b :: '-' :: '-' :: t := by
  unfold hasHyphensAtPositions3And4 at h
  split at h
  · rename_i a b t; exact ⟨a, b, t, rfl⟩
  · simp at h

/-! ## ASCII & Character Helpers -/

theorem isASCIIString_iff (s : String) :
    Infra.isASCIIString s = true ↔ ∀ c ∈ s.toList, c.toNat < 0x80 := by
  unfold Infra.isASCIIString Infra.isASCIICodePoint
  simp only [List.all_eq_true, charLike_toNat_eq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h c hc => by have := h c hc; omega, fun h c hc => by have := h c hc; omega⟩

theorem asciiLowerChar_toNat_lt (c : Char) (h : c.toNat < 0x80) :
    (Infra.asciiLowerChar c).toNat < 0x80 := by
  unfold Infra.asciiLowerChar
  simp only [charLike_toNat_eq, charLike_ofNat_eq]
  split
  · rename_i hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
    rw [char_toNat_ofNat_lt (c.toNat + 32) (by omega)]
    omega
  · exact h

theorem asciiLowerChar_eq_self (c : Char) (h : Infra.isASCIIUpperAlpha c = false) :
    Infra.asciiLowerChar c = c := by
  unfold Infra.isASCIIUpperAlpha at h
  simp only [charLike_toNat_eq] at h
  simp [Infra.asciiLowerChar, h]

theorem isSTD3HostChar_ascii (c : Char) (h : isSTD3HostChar c = true) : c.toNat < 0x80 := by
  unfold isSTD3HostChar Infra.isASCIIDigit Infra.isASCIILowerAlpha at h
  simp only [charLike_toNat_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ((rfl | rfl) | ⟨_, h2⟩) | ⟨_, h2⟩
  · decide
  · decide
  · omega
  · omega

theorem isSTD3HostChar_not_upper (c : Char) (h : isSTD3HostChar c = true) :
    Infra.isASCIIUpperAlpha c = false := by
  unfold isSTD3HostChar Infra.isASCIIDigit Infra.isASCIILowerAlpha at h
  unfold Infra.isASCIIUpperAlpha
  simp only [charLike_toNat_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [charLike_toNat_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rcases h with ((rfl | rfl) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · decide
  · decide
  · left; omega
  · right; omega

theorem isNonComposingNonSTD3ASCII_props (c : Char) (h : isNonComposingNonSTD3ASCII c = true) :
    c.toNat < 0x80 ∧ isSTD3HostChar c = false ∧ Infra.isASCIIUpperAlpha c = false ∧
    c ≠ '<' ∧ c ≠ '=' ∧ c ≠ '>' ∧ c ≠ '.' ∧ c ≠ '-' ∧ Infra.isASCIIAlpha c = false := by
  unfold isNonComposingNonSTD3ASCII at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hlt, hstd⟩, hup⟩, hltc⟩, heqc⟩, hgtc⟩
  have hne_dot : c ≠ '.' := by
    intro heq; subst heq; simp [isSTD3HostChar] at hstd
  have hne_dash : c ≠ '-' := by
    intro heq; subst heq; simp [isSTD3HostChar] at hstd
  have hnot_low : Infra.isASCIILowerAlpha c = false := by
    cases hl : Infra.isASCIILowerAlpha c
    · rfl
    · simp [isSTD3HostChar, hl] at hstd
  have hnot_alpha : Infra.isASCIIAlpha c = false := by
    simp [Infra.isASCIIAlpha, hup, hnot_low]
  exact ⟨hlt, hstd, hup, hltc, heqc, hgtc, hne_dot, hne_dash, hnot_alpha⟩

theorem decodeDigit_none_of_nonComposing (c : Char) (h : isNonComposingNonSTD3ASCII c = true) :
    decodeDigit c = none := by
  have ⟨_, hstd, hup, _, _, _, _, _, _⟩ := isNonComposingNonSTD3ASCII_props c h
  have hnot_dig : Infra.isASCIIDigit c = false := by
    cases hd : Infra.isASCIIDigit c
    · rfl
    · simp [isSTD3HostChar, hd] at hstd
  have hnot_low : Infra.isASCIILowerAlpha c = false := by
    cases hl : Infra.isASCIILowerAlpha c
    · rfl
    · simp [isSTD3HostChar, hl] at hstd
  unfold Infra.isASCIIDigit at hnot_dig
  unfold Infra.isASCIIUpperAlpha at hup
  unfold Infra.isASCIILowerAlpha at hnot_low
  simp only [charLike_toNat_eq] at hnot_dig hup hnot_low
  unfold decodeDigit
  dsimp only
  rw [hnot_dig, hup, hnot_low]
  rfl

/-! ## `splitDot` & `joinDot` -/

theorem splitDot_ne_nil (cs : List Char) : splitDot cs ≠ [] := by
  induction cs with
  | nil => simp [splitDot]
  | cons c cs ih =>
      unfold splitDot
      split
      · simp
      · cases h : splitDot cs with
        | nil => simp
        | cons p ps => simp

theorem splitDot_no_dot (cs : List Char) : ∀ lbl ∈ splitDot cs, '.' ∉ lbl := by
  induction cs with
  | nil => simp [splitDot]
  | cons c cs ih =>
      unfold splitDot
      split
      · intro lbl hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · simp
        · exact ih lbl hmem
      · rename_i hne
        have hc : c ≠ '.' := by simpa [beq_iff_eq] using hne
        cases h : splitDot cs with
        | nil => exact absurd h (splitDot_ne_nil cs)
        | cons p ps =>
            intro lbl hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · intro hdot
              simp only [List.mem_cons] at hdot
              rcases hdot with rfl | hdot
              · exact hc rfl
              · exact ih p (by simp [h]) hdot
            · exact ih lbl (by simp [h, hmem])

theorem mem_splitDot_of_mem (cs : List Char) (c : Char) (hc : c ≠ '.') (hmem : c ∈ cs) :
    ∃ lbl ∈ splitDot cs, c ∈ lbl := by
  induction cs with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [List.mem_cons] at hmem
      unfold splitDot
      split
      · rename_i hxdot
        have hx : x = '.' := by simpa [beq_iff_eq] using hxdot
        rcases hmem with rfl | hmem
        · exact absurd hx hc
        · obtain ⟨lbl, hlbl, hcl⟩ := ih hmem
          exact ⟨lbl, List.mem_cons_of_mem _ hlbl, hcl⟩
      · cases h : splitDot xs with
        | nil => exact absurd h (splitDot_ne_nil xs)
        | cons p ps =>
            rcases hmem with rfl | hmem
            · exact ⟨c :: p, List.mem_cons_self, List.mem_cons_self⟩
            · obtain ⟨lbl, hlbl, hcl⟩ := ih hmem
              rw [h] at hlbl
              simp only [List.mem_cons] at hlbl
              rcases hlbl with rfl | hlbl
              · exact ⟨x :: lbl, List.mem_cons_self, List.mem_cons_of_mem _ hcl⟩
              · exact ⟨lbl, List.mem_cons_of_mem _ hlbl, hcl⟩

theorem mem_of_mem_splitDot (cs : List Char) (lbl : List Char) (hlbl : lbl ∈ splitDot cs)
    (c : Char) (hc : c ∈ lbl) : c ∈ cs := by
  induction cs generalizing lbl with
  | nil =>
      simp only [splitDot, List.mem_singleton] at hlbl
      subst hlbl
      cases hc
  | cons x xs ih =>
      unfold splitDot at hlbl
      split at hlbl
      · simp only [List.mem_cons] at hlbl
        rcases hlbl with rfl | hlbl
        · cases hc
        · exact List.mem_cons_of_mem _ (ih lbl hlbl hc)
      · cases h : splitDot xs with
        | nil => exact absurd h (splitDot_ne_nil xs)
        | cons p ps =>
            rw [h] at hlbl
            simp only [List.mem_cons] at hlbl
            rcases hlbl with rfl | hlbl
            · simp only [List.mem_cons] at hc
              rcases hc with rfl | hc
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih p (by simp [h]) hc)
            · exact List.mem_cons_of_mem _ (ih lbl (by simp [h, hlbl]) hc)

theorem joinDot_singleton (lbl : List Char) : joinDot [lbl] = lbl := by
  simp [joinDot, List.intercalate]

theorem joinDot_cons_cons (l1 l2 : List Char) (ls : List (List Char)) :
    joinDot (l1 :: l2 :: ls) = l1 ++ '.' :: joinDot (l2 :: ls) := by
  simp [joinDot, List.intercalate, List.intersperse]

theorem joinDot_mem (labels : List (List Char)) (c : Char) (h : c ∈ joinDot labels) :
    c = '.' ∨ ∃ lbl ∈ labels, c ∈ lbl := by
  match labels with
  | [] => simp [joinDot, List.intercalate] at h
  | [l] =>
      rw [joinDot_singleton] at h
      exact Or.inr ⟨l, List.mem_singleton_self _, h⟩
  | l1 :: l2 :: ls =>
      rw [joinDot_cons_cons] at h
      simp only [List.mem_append, List.mem_cons] at h
      rcases h with h1 | rfl | h2
      · exact Or.inr ⟨l1, List.mem_cons_self, h1⟩
      · exact Or.inl rfl
      · rcases joinDot_mem (l2 :: ls) c h2 with rfl | ⟨lbl, hlbl, hcl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨lbl, List.mem_cons_of_mem _ hlbl, hcl⟩

theorem joinDot_splitDot (cs : List Char) : joinDot (splitDot cs) = cs := by
  induction cs with
  | nil => simp [splitDot, joinDot, List.intercalate]
  | cons c cs ih =>
      unfold splitDot
      split
      · rename_i hdot
        have hc : c = '.' := by simpa [beq_iff_eq] using hdot
        subst hc
        cases h : splitDot cs with
        | nil => exact absurd h (splitDot_ne_nil cs)
        | cons p ps =>
            rw [joinDot_cons_cons, List.nil_append, ← h, ih]
      · cases h : splitDot cs with
        | nil => exact absurd h (splitDot_ne_nil cs)
        | cons p ps =>
            cases ps with
            | nil =>
                rw [joinDot_singleton]
                rw [h, joinDot_singleton] at ih
                rw [ih]
            | cons q qs =>
                rw [joinDot_cons_cons]
                rw [h, joinDot_cons_cons] at ih
                simp [ih]

theorem splitDot_append_dot (l : List Char) (rest : List Char) (hnodot : '.' ∉ l) :
    splitDot (l ++ '.' :: rest) = l :: splitDot rest := by
  induction l with
  | nil => simp [splitDot]
  | cons c cs ih =>
      have hc : c ≠ '.' := fun heq => hnodot (by simp [heq])
      have hcs : '.' ∉ cs := fun hmem => hnodot (List.mem_cons_of_mem _ hmem)
      simp only [List.cons_append]
      rw [splitDot]
      have hbeq : (c == '.') = false := by simp [hc]
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, ih hcs]

theorem splitDot_no_dot_eq (l : List Char) (hnodot : '.' ∉ l) :
    splitDot l = [l] := by
  induction l with
  | nil => simp [splitDot]
  | cons c cs ih =>
      have hc : c ≠ '.' := fun heq => hnodot (by simp [heq])
      have hcs : '.' ∉ cs := fun hmem => hnodot (List.mem_cons_of_mem _ hmem)
      rw [splitDot]
      have hbeq : (c == '.') = false := by simp [hc]
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, ih hcs]

theorem splitDot_joinDot (labels : List (List Char)) (hne : labels ≠ [])
    (hnodot : ∀ lbl ∈ labels, '.' ∉ lbl) :
    splitDot (joinDot labels) = labels := by
  match labels with
  | [] => exact absurd rfl hne
  | [l] =>
      rw [joinDot_singleton]
      exact splitDot_no_dot_eq l (hnodot l (List.mem_singleton_self _))
  | l1 :: l2 :: ls =>
      rw [joinDot_cons_cons]
      have h1 : '.' ∉ l1 := hnodot l1 List.mem_cons_self
      rw [splitDot_append_dot l1 _ h1]
      congr 1
      exact splitDot_joinDot (l2 :: ls) (by simp) (fun lbl hl => hnodot lbl (List.mem_cons_of_mem _ hl))

/-! ## `mapChars` & `nfc` Structural Lemmas -/

theorem mapCodePoint_ascii (c : Char) (h : c.toNat < 0x80) :
    mapCodePoint c = if Infra.isASCIIUpperAlpha c then .mapped [Infra.asciiLowerChar c] else .valid := by
  unfold mapCodePoint
  simp [h]

theorem mapChars_ascii (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 0x80) :
    mapChars cs = some (cs.map Infra.asciiLowerChar) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc : c.toNat < 0x80 := h c List.mem_cons_self
      have hcs : ∀ x ∈ cs, x.toNat < 0x80 := fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [mapChars, mapCodePoint_ascii c hc]
      cases hu : Infra.isASCIIUpperAlpha c with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ih hcs, Option.map_some, List.map_cons]
          rw [asciiLowerChar_eq_self c hu]
      | true =>
          simp [ih hcs]

theorem mapChars_bom (cs : List Char) :
    mapChars ('\uFEFF' :: cs) = mapChars cs := by
  rw [mapChars]
  have hbom : mapCodePoint '\uFEFF' = .ignored := by
    unfold mapCodePoint
    decide
  rw [hbom]

theorem mapChars_preserves_nonComposing (cs mapped : List Char) (c : Char)
    (hnc : isNonComposingNonSTD3ASCII c = true) (hmem : c ∈ cs)
    (hmap : mapChars cs = some mapped) : c ∈ mapped := by
  have ⟨hlt, _, hup, _, _, _, _, _, _⟩ := isNonComposingNonSTD3ASCII_props c hnc
  induction cs generalizing mapped with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [List.mem_cons] at hmem
      rw [mapChars] at hmap
      rcases hmem with rfl | hmem
      · rw [mapCodePoint_ascii c hlt, hup] at hmap
        simp only [Bool.false_eq_true, ↓reduceIte] at hmap
        cases hxs : mapChars xs with
        | none => simp [hxs] at hmap
        | some m =>
            simp [hxs] at hmap
            subst hmap
            exact List.mem_cons_self
      · cases hmp : mapCodePoint x with
        | valid =>
            simp only [hmp] at hmap
            cases hxs : mapChars xs with
            | none => simp [hxs] at hmap
            | some m =>
                simp [hxs] at hmap
                subst hmap
                exact List.mem_cons_of_mem _ (ih m hmem hxs)
        | ignored =>
            simp only [hmp] at hmap
            exact ih mapped hmem hmap
        | mapped rep =>
            simp only [hmp] at hmap
            cases hxs : mapChars xs with
            | none => simp [hxs] at hmap
            | some m =>
                simp [hxs] at hmap
                subst hmap
                exact List.mem_append_right _ (ih m hmem hxs)
        | disallowed =>
            simp [hmp] at hmap

theorem fullDecomp_ascii (c : Char) (h : c.toNat < 0x80) : fullDecomp c = [c] := by
  unfold fullDecomp
  simp [h]

theorem decomposeAll_ascii (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 0x80) :
    decomposeAll cs = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      unfold decomposeAll
      simp only [List.flatMap_cons]
      rw [fullDecomp_ascii c (h c List.mem_cons_self)]
      exact congrArg (c :: ·) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem decomposeAll_preserves_ascii (cs : List Char) (c : Char)
    (hlt : c.toNat < 0x80) (hmem : c ∈ cs) : c ∈ decomposeAll cs := by
  unfold decomposeAll
  rw [List.mem_flatMap]
  exact ⟨c, hmem, by rw [fullDecomp_ascii c hlt]; exact List.mem_cons_self⟩

theorem ccc_ascii (c : Char) (h : c.toNat < 0x80) : canonicalCombiningClass c = 0 := by
  unfold canonicalCombiningClass
  simp [h]

theorem isCombiningMark_ascii (c : Char) (h : c.toNat < 0x80) : isCombiningMark c = false := by
  unfold isCombiningMark
  simp [h]

theorem composePair_ascii_right (a b : Char) (hb : b.toNat < 0x80) : composePair a b = none := by
  unfold composePair
  simp [hb]

theorem composePair_nonComposing_left (a b : Char) (ha : isNonComposingNonSTD3ASCII a = true) :
    composePair a b = none := by
  have ⟨hlt, _, _, h1, h2, h3, _, _, hna⟩ := isNonComposingNonSTD3ASCII_props a ha
  unfold composePair
  dsimp only
  by_cases hb : b.toNat < 0x80
  · simp [hb]
  · simp [hb, hlt, h1, h2, h3, hna]

theorem insertByCombiningClass_mem (c x : Char) (xs : List Char) :
    x ∈ insertByCombiningClass c xs ↔ x = c ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertByCombiningClass]
  | cons y ys ih =>
      unfold insertByCombiningClass
      split
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem sortRunByCombiningClass_mem (x : Char) (xs : List Char) :
    x ∈ sortRunByCombiningClass xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortRunByCombiningClass]
  | cons y ys ih =>
      simp [sortRunByCombiningClass, insertByCombiningClass_mem, ih]

theorem canonicalOrderLoop_mem (run cs : List Char) (x : Char) :
    x ∈ canonicalOrderLoop run cs ↔ x ∈ run ∨ x ∈ cs := by
  induction cs generalizing run with
  | nil => simp [canonicalOrderLoop, sortRunByCombiningClass_mem]
  | cons c cs ih =>
      rw [canonicalOrderLoop]
      split
      · simp only [List.mem_append, sortRunByCombiningClass_mem, List.mem_cons, ih, List.not_mem_nil, false_or]
      · simp only [ih, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((h | rfl) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr h

theorem canonicalOrder_mem (cs : List Char) (x : Char) :
    x ∈ canonicalOrder cs ↔ x ∈ cs := by
  simp [canonicalOrder, canonicalOrderLoop_mem]

theorem canonicalOrder_ascii (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 0x80) :
    canonicalOrder cs = cs := by
  unfold canonicalOrder
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      rw [canonicalOrderLoop]
      have hc : canonicalCombiningClass c = 0 := ccc_ascii c (h c List.mem_cons_self)
      simp only [hc, beq_self_eq_true, ↓reduceIte, sortRunByCombiningClass, List.nil_append]
      exact congrArg (c :: ·) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem canonicalComposeFrom_ascii (starter : Char) (rest : List Char)
    (hrest : ∀ c ∈ rest, c.toNat < 0x80) :
    canonicalComposeFrom starter [] 0 rest = starter :: rest := by
  induction rest generalizing starter with
  | nil => rfl
  | cons ch tl ih =>
      have hch : ch.toNat < 0x80 := hrest ch List.mem_cons_self
      have htl : ∀ c ∈ tl, c.toNat < 0x80 := fun c hc => hrest c (List.mem_cons_of_mem _ hc)
      rw [canonicalComposeFrom]
      rw [ccc_ascii ch hch, composePair_ascii_right starter ch hch]
      simp [ih ch htl]

theorem canonicalCompose_ascii (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 0x80) :
    canonicalCompose cs = cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
      rw [canonicalCompose, ccc_ascii c (h c List.mem_cons_self)]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact canonicalComposeFrom_ascii c rest (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem nfc_ascii (cs : List Char) (h : ∀ c ∈ cs, c.toNat < 0x80) :
    nfc cs = cs := by
  unfold nfc
  rw [decomposeAll_ascii cs h, canonicalOrder_ascii cs h, canonicalCompose_ascii cs h]

theorem canonicalComposeFrom_preserves_starter (c : Char)
    (hnc : isNonComposingNonSTD3ASCII c = true) (marksRev rest : List Char) (lastCC : UInt8) :
    c ∈ canonicalComposeFrom c marksRev lastCC rest := by
  induction rest generalizing marksRev lastCC with
  | nil => simp [canonicalComposeFrom]
  | cons ch tl ih =>
      rw [canonicalComposeFrom]
      rw [composePair_nonComposing_left c ch hnc]
      cases hcond : (lastCC < canonicalCombiningClass ch || lastCC == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hcc : (canonicalCombiningClass ch == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (ch :: marksRev) (canonicalCombiningClass ch)
        · simp
      · simp only [↓reduceIte]
        cases hcc : (canonicalCombiningClass ch == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih (ch :: marksRev) (canonicalCombiningClass ch)
        · simp

theorem canonicalComposeFrom_preserves_nonComposing (c : Char)
    (hnc : isNonComposingNonSTD3ASCII c = true) (starter : Char) (marksRev rest : List Char)
    (lastCC : UInt8) (hmem : c ∈ rest) :
    c ∈ canonicalComposeFrom starter marksRev lastCC rest := by
  have ⟨hlt, _, _, _, _, _, _, _, _⟩ := isNonComposingNonSTD3ASCII_props c hnc
  induction rest generalizing starter marksRev lastCC with
  | nil => cases hmem
  | cons ch tl ih =>
      simp only [List.mem_cons] at hmem
      rw [canonicalComposeFrom]
      rcases hmem with rfl | hmem
      · rw [ccc_ascii c hlt, composePair_ascii_right starter c hlt]
        cases hcond : (lastCC < 0 || lastCC == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.mem_append]
          exact Or.inr (canonicalComposeFrom_preserves_starter c hnc [] tl 0)
        · simp only [↓reduceIte, beq_self_eq_true, List.mem_append]
          exact Or.inr (canonicalComposeFrom_preserves_starter c hnc [] tl 0)
      · cases hcond : (lastCC < canonicalCombiningClass ch || lastCC == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hcc : (canonicalCombiningClass ch == 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih starter (ch :: marksRev) (canonicalCombiningClass ch) hmem
          · simp only [↓reduceIte]
            exact List.mem_append_right _ (ih ch [] 0 hmem)
        · simp only [↓reduceIte]
          cases composePair starter ch with
          | some comp => exact ih comp marksRev lastCC hmem
          | none =>
              cases hcc : (canonicalCombiningClass ch == 0)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact ih starter (ch :: marksRev) (canonicalCombiningClass ch) hmem
              · simp only [↓reduceIte]
                exact List.mem_append_right _ (ih ch [] 0 hmem)

theorem canonicalCompose_preserves_nonComposing (cs : List Char) (c : Char)
    (hnc : isNonComposingNonSTD3ASCII c = true) (hmem : c ∈ cs) :
    c ∈ canonicalCompose cs := by
  have ⟨hlt, _, _, _, _, _, _, _, _⟩ := isNonComposingNonSTD3ASCII_props c hnc
  induction cs with
  | nil => cases hmem
  | cons ch tl ih =>
      simp only [List.mem_cons] at hmem
      rw [canonicalCompose]
      rcases hmem with rfl | hmem
      · rw [ccc_ascii c hlt]
        simp only [beq_self_eq_true, ↓reduceIte]
        exact canonicalComposeFrom_preserves_starter c hnc [] tl 0
      · split
        · exact canonicalComposeFrom_preserves_nonComposing c hnc ch [] tl 0 hmem
        · exact List.mem_cons_of_mem _ (ih hmem)

theorem nfc_preserves_nonComposing (cs : List Char) (c : Char)
    (hnc : isNonComposingNonSTD3ASCII c = true) (hmem : c ∈ cs) :
    c ∈ nfc cs := by
  have ⟨hlt, _, _, _, _, _, _, _, _⟩ := isNonComposingNonSTD3ASCII_props c hnc
  unfold nfc
  apply canonicalCompose_preserves_nonComposing _ c hnc
  rw [canonicalOrder_mem]
  exact decomposeAll_preserves_ascii cs c hlt hmem

/-! ## Punycode Character & Membership Lemmas -/

theorem encodeDigit_props (d : Nat) (hd : d < 36) :
    (encodeDigit d).toNat < 0x80 ∧ isSTD3HostChar (encodeDigit d) = true ∧
    encodeDigit d ≠ '.' ∧ encodeDigit d ≠ '-' := by
  unfold encodeDigit
  split
  · rename_i h26
    have hnat : (Char.ofNat (d + 97)).toNat = d + 97 := char_toNat_ofNat_lt _ (by omega)
    have hlow : Infra.isASCIILowerAlpha (Char.ofNat (d + 97)) = true := by
      unfold Infra.isASCIILowerAlpha
      simp only [charLike_toNat_eq, Bool.and_eq_true, decide_eq_true_eq, hnat]
      omega
    refine ⟨by omega, by simp [isSTD3HostChar, hlow], ?_, ?_⟩
    · intro heq; have h1 := congrArg Char.toNat heq; rw [hnat] at h1; change d + 97 = 46 at h1; omega
    · intro heq; have h1 := congrArg Char.toNat heq; rw [hnat] at h1; change d + 97 = 45 at h1; omega
  · have hnat : (Char.ofNat (d + 22)).toNat = d + 22 := char_toNat_ofNat_lt _ (by omega)
    have hdig : Infra.isASCIIDigit (Char.ofNat (d + 22)) = true := by
      unfold Infra.isASCIIDigit
      simp only [charLike_toNat_eq, Bool.and_eq_true, decide_eq_true_eq, hnat]
      omega
    refine ⟨by omega, by simp [isSTD3HostChar, hdig], ?_, ?_⟩
    · intro heq; have h1 := congrArg Char.toNat heq; rw [hnat] at h1; change d + 22 = 46 at h1; omega
    · intro heq; have h1 := congrArg Char.toNat heq; rw [hnat] at h1; change d + 22 = 45 at h1; omega

theorem threshold_bounds (k bias : Nat) : 1 ≤ threshold k bias ∧ threshold k bias ≤ 26 := by
  unfold threshold
  split
  · omega
  · split <;> omega

theorem encodeVarInt_all (P : Char → Prop)
    (hP : ∀ d, d < 36 → P (encodeDigit d)) (q k bias : Nat) :
    ∀ c ∈ encodeVarInt q k bias, P c := by
  induction q using Nat.strongRecOn generalizing k with
  | ind q ih =>
      rw [encodeVarInt]
      dsimp only
      have ht := threshold_bounds k bias
      split
      · rename_i hlt
        intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        exact hP q (by omega)
      · rename_i hge
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · apply hP
          have hmod : (q - threshold k bias) % (36 - threshold k bias) < 36 - threshold k bias :=
            Nat.mod_lt _ (by omega)
          omega
        · have hdiv : (q - threshold k bias) / (36 - threshold k bias) ≤ q - threshold k bias :=
            Nat.div_le_self _ _
          exact ih ((q - threshold k bias) / (36 - threshold k bias)) (by omega) (k + 36) c hc

theorem punycodeEncodePass_all (P : Char → Prop)
    (hP : ∀ d, d < 36 → P (encodeDigit d)) (m b : Nat) :
    ∀ (cs : List Char) (h delta bias : Nat) (acc : List Char),
      (∀ c ∈ acc, P c) → ∀ c ∈ (punycodeEncodePass m b cs h delta bias acc).1, P c := by
  intro cs
  induction cs with
  | nil => intro h delta bias acc hacc; exact hacc
  | cons x xs ih =>
      intro h delta bias acc hacc
      rw [punycodeEncodePass]
      split
      · exact ih h (delta + 1) bias acc hacc
      · split
        · apply ih (h + 1) 0 (adapt delta (h + 1) (h == b)) (acc ++ encodeVarInt delta 36 bias)
          intro c hc
          simp only [List.mem_append] at hc
          rcases hc with hc | hc
          · exact hacc c hc
          · exact encodeVarInt_all P hP delta 36 bias c hc
        · exact ih h delta bias acc hacc

theorem punycodeEncodeLoop_all (P : Char → Prop)
    (hP : ∀ d, d < 36 → P (encodeDigit d)) (cps : List Char) (b : Nat) :
    ∀ (rem h n delta bias : Nat) (acc : List Char),
      cps.length - h ≤ rem →
      (∀ c ∈ acc, P c) →
      ∀ c ∈ punycodeEncodeLoop cps b h n delta bias acc, P c := by
  intro rem
  induction rem with
  | zero =>
      intro h n delta bias acc hrem hacc
      rw [punycodeEncodeLoop]
      have hge : ¬(h < cps.length) := by omega
      simp only [hge, ↓reduceDIte]
      exact hacc
  | succ rem ih =>
      intro h n delta bias acc hrem hacc
      rw [punycodeEncodeLoop]
      split
      · rename_i hlt
        dsimp only
        split
        · have hpass := punycodeEncodePass_all P hP (minCodePointGe cps n) b cps h
            (delta + (minCodePointGe cps n - n) * (h + 1)) bias acc hacc
          split
          · rename_i hinc
            exact ih _ _ _ _ _ (by omega) hpass
          · exact hpass
        · exact hacc
      · exact hacc

theorem punycodeEncode_all (P : Char → Prop)
    (hP : ∀ d, d < 36 → P (encodeDigit d)) (hdash : P '-') (cps : List Char)
    (hbasic : ∀ c ∈ cps, c.toNat < 0x80 → P c) :
    ∀ c ∈ punycodeEncode cps, P c := by
  unfold punycodeEncode
  dsimp only
  let basic := cps.filter (fun c => c.toNat < 0x80)
  refine punycodeEncodeLoop_all P hP cps basic.length (cps.length - basic.length)
    basic.length 128 0 72 (if basic.length > 0 then basic ++ ['-'] else []) (Nat.le_refl _) ?_
  intro c hc
  split at hc
  · simp only [basic, List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq] at hc
    rcases hc with ⟨hmem, hlt⟩ | rfl
    · exact hbasic c hmem hlt
    · exact hdash
  · cases hc

theorem punycodeEncode_all_ascii (cps : List Char) :
    ∀ c ∈ punycodeEncode cps, c.toNat < 0x80 :=
  punycodeEncode_all (fun c => c.toNat < 0x80)
    (fun d hd => (encodeDigit_props d hd).1) (by decide) cps (fun _ _ h => h)

theorem encodeLabel_all_ascii (lbl : List Char) :
    ∀ c ∈ encodeLabel lbl, c.toNat < 0x80 := by
  unfold encodeLabel
  split
  · rename_i hall
    rw [List.all_eq_true] at hall
    intro c hc
    simpa using hall c hc
  · intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl) | hc
    · decide
    · decide
    · decide
    · decide
    · exact punycodeEncode_all_ascii lbl c hc

theorem encodeLabel_all_std3 (lbl : List Char)
    (hbasic : ∀ c ∈ lbl, c.toNat < 0x80 → isSTD3HostChar c = true ∧ c ≠ '.') :
    ∀ c ∈ encodeLabel lbl, isSTD3HostChar c = true ∧ c ≠ '.' := by
  unfold encodeLabel
  split
  · rename_i hall
    rw [List.all_eq_true] at hall
    intro c hc
    have hlt : c.toNat < 0x80 := by simpa using hall c hc
    exact hbasic c hc hlt
  · intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl) | hc
    · decide
    · decide
    · decide
    · decide
    · exact punycodeEncode_all (fun x => isSTD3HostChar x = true ∧ x ≠ '.')
        (fun d hd => ⟨(encodeDigit_props d hd).2.1, (encodeDigit_props d hd).2.2.1⟩)
        (by decide) lbl hbasic c hc

theorem splitLastDash_mem (enc basic encoded : List Char)
    (h : splitLastDash enc = some (basic, encoded)) (c : Char) (hc : c ∈ enc) :
    c ∈ basic ∨ c = '-' ∨ c ∈ encoded := by
  induction enc generalizing basic encoded with
  | nil => simp [splitLastDash] at h
  | cons x xs ih =>
      rw [splitLastDash] at h
      cases hxs : splitLastDash xs with
      | some p =>
          rw [hxs] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact Or.inl List.mem_cons_self
          · rcases ih p.1 p.2 hxs hc with h1 | h2 | h3
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
      | none =>
          rw [hxs] at h
          by_cases hdash : (x == '-') = true
          · simp only [hdash, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hx : x = '-' := by simp [beq_iff_eq] at hdash; exact hdash
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · exact Or.inr (Or.inl hx)
            · exact Or.inr (Or.inr hc)
          · simp [hdash] at h

theorem decodeVarInt_consumed_digits (cs : List Char) (k bias i w maxI i' : Nat) (rest : List Char)
    (h : decodeVarInt cs k bias i w maxI = some (i', rest)) :
    ∀ x ∈ cs, x ∉ rest → (decodeDigit x).isSome := by
  induction cs generalizing k i w with
  | nil => simp [decodeVarInt] at h
  | cons c tl ih =>
      rw [decodeVarInt] at h
      cases hd : decodeDigit c with
      | none => simp [hd] at h
      | some d =>
          simp only [hd] at h
          split at h
          · simp at h
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              intro x hx hnot
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · simp [hd]
              · exact absurd hx hnot
            · intro x hx hnot
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · simp [hd]
              · exact ih (k + 36) (i + d * w) (w * (36 - threshold k bias)) h x hx hnot

theorem punycodeDecodeLoop_all_digits (rest out dec : List Char) (n i bias : Nat)
    (h : punycodeDecodeLoop rest out n i bias = some dec) :
    ∀ x ∈ rest, (decodeDigit x).isSome := by
  suffices ∀ (len : Nat) (rest out : List Char) (n i bias : Nat),
      rest.length = len → punycodeDecodeLoop rest out n i bias = some dec →
      ∀ x ∈ rest, (decodeDigit x).isSome from this rest.length rest out n i bias rfl h
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
      intro rest out n i bias hlen hloop
      cases rest with
      | nil => intro x hx; cases hx
      | cons c cs =>
          rw [punycodeDecodeLoop] at hloop
          split at hloop
          · simp at hloop
          · dsimp only at hloop
            split at hloop
            · simp at hloop
            · rename_i i' rest' hdec
              split at hloop
              · simp at hloop
              · have hlt := decodeVarInt_length_lt (c :: cs) 36 bias i 1 _ i' rest' hdec
                have htail := ih rest'.length (by omega) rest' _ _ _ _ rfl hloop
                intro x hx
                by_cases hxr : x ∈ rest'
                · exact htail x hxr
                · exact decodeVarInt_consumed_digits (c :: cs) 36 bias i 1 _ i' rest' hdec x hx hxr

theorem punycodeDecodeLoop_preserves_out (rest out dec : List Char) (n i bias : Nat)
    (h : punycodeDecodeLoop rest out n i bias = some dec) :
    ∀ x ∈ out, x ∈ dec := by
  suffices ∀ (len : Nat) (rest out : List Char) (n i bias : Nat),
      rest.length = len → punycodeDecodeLoop rest out n i bias = some dec →
      ∀ x ∈ out, x ∈ dec from this rest.length rest out n i bias rfl h
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
      intro rest out n i bias hlen hloop
      cases rest with
      | nil =>
          simp only [punycodeDecodeLoop, Option.some.injEq] at hloop
          subst hloop
          exact fun _ hx => hx
      | cons c cs =>
          rw [punycodeDecodeLoop] at hloop
          split at hloop
          · simp at hloop
          · dsimp only at hloop
            split at hloop
            · simp at hloop
            · rename_i i' rest' hdec
              split at hloop
              · simp at hloop
              · have hlt := decodeVarInt_length_lt (c :: cs) 36 bias i 1 _ i' rest' hdec
                have hnext := ih rest'.length (by omega) rest' _ _ _ _ rfl hloop
                intro x hx
                apply hnext
                have hsplit : out = out.take (i' % (out.length + 1)) ++ out.drop (i' % (out.length + 1)) :=
                  (List.take_append_drop _ _).symm
                rw [hsplit, List.mem_append] at hx
                rcases hx with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)

theorem punycodeDecodeRaw_preserves_nonComposing (enc dec : List Char) (c : Char)
    (hnc : isNonComposingNonSTD3ASCII c = true) (hmem : c ∈ enc)
    (hdec : punycodeDecodeRaw enc = some dec) : c ∈ dec := by
  have ⟨_, _, _, _, _, _, _, hne_dash, _⟩ := isNonComposingNonSTD3ASCII_props c hnc
  have hnodig : decodeDigit c = none := decodeDigit_none_of_nonComposing c hnc
  unfold punycodeDecodeRaw at hdec
  split at hdec
  · simp at hdec
  · dsimp only at hdec
    cases hs : splitLastDash enc with
    | none =>
        rw [hs] at hdec
        cases hloop : punycodeDecodeLoop enc [] 128 0 72 with
        | none => simp [hloop] at hdec
        | some out =>
            have hdig := punycodeDecodeLoop_all_digits enc [] out 128 0 72 hloop c hmem
            simp [hnodig] at hdig
    | some p =>
        rcases p with ⟨basic, encoded⟩
        rw [hs] at hdec
        by_cases hemp : encoded.isEmpty = true
        · simp [hemp] at hdec
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hdec
          cases hloop : punycodeDecodeLoop encoded basic 128 0 72 with
          | none => simp [hloop] at hdec
          | some out =>
              rw [hloop] at hdec
              by_cases hany : out.any (fun c => c.toNat ≥ 0x80) = true
              · simp only [hany, ↓reduceIte, Option.some.injEq] at hdec
                subst hdec
                rcases splitLastDash_mem enc basic encoded hs c hmem with h1 | h2 | h3
                · exact punycodeDecodeLoop_preserves_out encoded basic out 128 0 72 hloop c h1
                · exact absurd h2 hne_dash
                · have hdig := punycodeDecodeLoop_all_digits encoded basic out 128 0 72 hloop c h3
                  simp [hnodig] at hdig
              · simp [hany] at hdec

theorem punycodeDecodeRaw_has_nonASCII (enc dec : List Char)
    (hraw : punycodeDecodeRaw enc = some dec) :
    dec.any (fun c => c.toNat ≥ 0x80) = true := by
  unfold punycodeDecodeRaw at hraw
  split at hraw
  · simp at hraw
  · dsimp only at hraw
    split at hraw
    · simp at hraw
    · rename_i out _
      split at hraw
      · rename_i hany
        simp only [Option.some.injEq] at hraw
        subst hraw
        exact hany
      · simp at hraw

/-! ## `validateLabel`, `processLabel`, `processLabels` Lemmas -/

theorem validateLabel_std3 (lbl : List Char) (fp : Bool)
    (h : validateLabel lbl true true fp = true) :
    ∀ c ∈ lbl, c ≠ '.' ∧ (c.toNat < 0x80 → isSTD3HostChar c = true) := by
  unfold validateLabel at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hall := h.1.2
  intro c hc
  have hc' := hall c hc
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hc'
  refine ⟨hc'.1.1, fun hlt => ?_⟩
  rcases hc'.2 with (hfalse | hge) | hstd
  · simp at hfalse
  · omega
  · exact hstd

theorem processLabels_all {beStrict : Bool} {P : List Char → Prop}
    (labels outLabels : List (List Char))
    (hproc : processLabels beStrict labels = some outLabels)
    (hP : ∀ lbl l', lbl ∈ labels → processLabel lbl beStrict = some l' → P l') :
    ∀ l' ∈ outLabels, P l' := by
  induction labels generalizing outLabels with
  | nil =>
      simp only [processLabels, Option.some.injEq] at hproc
      subst hproc
      intro l' hl'; cases hl'
  | cons lbl rest ih =>
      rw [processLabels] at hproc
      cases hp : processLabel lbl beStrict with
      | none => simp [hp] at hproc
      | some l' =>
          cases hps : processLabels beStrict rest with
          | none => simp [hp, hps] at hproc
          | some ls' =>
              simp only [hp, hps, Option.some.injEq] at hproc
              subst hproc
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hP lbl x List.mem_cons_self hp
              · exact ih ls' hps (fun a b ha hb => hP a b (List.mem_cons_of_mem _ ha) hb) x hx

theorem processLabels_exists (beStrict : Bool) (labels outLabels : List (List Char))
    (hproc : processLabels beStrict labels = some outLabels)
    (lbl : List Char) (hlbl : lbl ∈ labels) :
    ∃ l' ∈ outLabels, processLabel lbl beStrict = some l' := by
  induction labels generalizing outLabels with
  | nil => cases hlbl
  | cons x xs ih =>
      rw [processLabels] at hproc
      cases hp : processLabel x beStrict with
      | none => simp [hp] at hproc
      | some l' =>
          cases hps : processLabels beStrict xs with
          | none => simp [hp, hps] at hproc
          | some ls' =>
              simp only [hp, hps, Option.some.injEq] at hproc
              subst hproc
              simp only [List.mem_cons] at hlbl
              rcases hlbl with rfl | hlbl
              · exact ⟨l', List.mem_cons_self, hp⟩
              · obtain ⟨y, hy, hpy⟩ := ih ls' hps hlbl
                exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩

/-! ## Challenge Theorems 1–6, 8–9 -/

theorem toASCII_returns_ascii (domain : String) (beStrict : Bool) (out : String)
    (h : toASCII domain beStrict = some out) :
    Infra.isASCIIString out = true := by
  unfold toASCII at h
  cases hp : processing domain beStrict with
  | none => simp [hp] at h
  | some outLabels =>
      simp only [hp] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        subst h
        rw [isASCIIString_iff]
        intro c hc
        rw [String.toList_ofList] at hc
        rcases joinDot_mem (outLabels.map encodeLabel) c hc with rfl | ⟨al, hal, hcal⟩
        · decide
        · rw [List.mem_map] at hal
          obtain ⟨lbl, _, rfl⟩ := hal
          exact encodeLabel_all_ascii lbl c hcal

theorem strict_toASCII_returns_nonempty (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    out ≠ "" := by
  unfold toASCII at h
  cases hp : processing domain true with
  | none => simp [hp] at h
  | some outLabels =>
      simp only [hp, Bool.true_and, Bool.not_eq_true'] at h
      split at h
      · simp at h
      · rename_i hvd
        have hvd' : verifyDnsLength (outLabels.map encodeLabel) = true := by
          cases h1 : verifyDnsLength (outLabels.map encodeLabel)
          · exact absurd h1 hvd
          · rfl
        unfold verifyDnsLength at hvd'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvd'
        simp only [Option.some.injEq] at h
        subst h
        intro hemp
        have hlen := congrArg (fun s => s.toList.length) hemp
        rw [String.toList_ofList] at hlen
        have h0 : ("" : String).toList.length = 0 := rfl
        rw [h0] at hlen
        omega

theorem strict_toASCII_returns_std3_host_chars (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    ∀ c ∈ out.toList, isSTD3HostChar c = true := by
  unfold toASCII at h
  cases hp : processing domain true with
  | none => simp [hp] at h
  | some outLabels =>
      simp only [hp] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        subst h
        unfold processing at hp
        cases hm : mapChars domain.toList with
        | none => simp [hm] at hp
        | some mapped =>
            simp only [hm] at hp
            cases hpl : processLabels true (splitDot (nfc mapped)) with
            | none => simp [hpl] at hp
            | some ls =>
                simp only [hpl] at hp
                split at hp
                · simp only [Option.some.injEq] at hp
                  subst hp
                  have hlbl_std3 : ∀ lbl ∈ ls, ∀ c ∈ lbl, c.toNat < 0x80 →
                      isSTD3HostChar c = true ∧ c ≠ '.' := by
                    refine processLabels_all (P := fun l => ∀ c ∈ l, c.toNat < 0x80 → isSTD3HostChar c = true ∧ c ≠ '.')
                      (splitDot (nfc mapped)) ls hpl ?_
                    intro lbl l' _ hproc
                    unfold processLabel at hproc
                    split at hproc
                    · split at hproc
                      · simp at hproc
                      · cases hd : punycodeDecode (lbl.drop 4) with
                        | none => simp [hd] at hproc
                        | some dec =>
                            simp only [hd] at hproc
                            split at hproc
                            · rename_i hval
                              simp only [Option.some.injEq] at hproc
                              subst hproc
                              intro c hc hlt
                              have ⟨hnd, hstd⟩ := validateLabel_std3 dec true hval c hc
                              exact ⟨hstd hlt, hnd⟩
                            · simp at hproc
                    · split at hproc
                      · rename_i hval
                        simp only [Option.some.injEq] at hproc
                        subst hproc
                        intro c hc hlt
                        have ⟨hnd, hstd⟩ := validateLabel_std3 lbl false hval c hc
                        exact ⟨hstd hlt, hnd⟩
                      · simp at hproc
                  intro c hc
                  rw [String.toList_ofList] at hc
                  rcases joinDot_mem (ls.map encodeLabel) c hc with rfl | ⟨al, hal, hcal⟩
                  · decide
                  · rw [List.mem_map] at hal
                    obtain ⟨lbl, hlbl, rfl⟩ := hal
                    exact (encodeLabel_all_std3 lbl (hlbl_std3 lbl hlbl) c hcal).1
                · simp at hp

theorem strict_toASCII_rejects_non_composing_disallowed_ascii (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    ∀ c ∈ domain.toList, isNonComposingNonSTD3ASCII c = false := by
  intro c hmem
  cases hnc : isNonComposingNonSTD3ASCII c
  · rfl
  · exfalso
    have ⟨hlt, hstd, _, _, _, _, hne_dot, _, _⟩ := isNonComposingNonSTD3ASCII_props c hnc
    unfold toASCII at h
    cases hp : processing domain true with
    | none => simp [hp] at h
    | some outLabels =>
        unfold processing at hp
        cases hm : mapChars domain.toList with
        | none => simp [hm] at hp
        | some mapped =>
            simp only [hm] at hp
            cases hpl : processLabels true (splitDot (nfc mapped)) with
            | none => simp [hpl] at hp
            | some ls =>
                have hc_map : c ∈ mapped := mapChars_preserves_nonComposing _ _ c hnc hmem hm
                have hc_nfc : c ∈ nfc mapped := nfc_preserves_nonComposing mapped c hnc hc_map
                obtain ⟨lbl, hlbl, hc_lbl⟩ := mem_splitDot_of_mem (nfc mapped) c hne_dot hc_nfc
                obtain ⟨l', _, hproc⟩ := processLabels_exists true _ ls hpl lbl hlbl
                unfold processLabel at hproc
                split at hproc
                · rename_i hxn
                  obtain ⟨tail, rfl⟩ := startsWithXN_eq_true lbl hxn
                  dsimp only [List.drop] at hproc
                  split at hproc
                  · simp at hproc
                  · cases hdec : punycodeDecode tail with
                    | none => simp [hdec] at hproc
                    | some dec =>
                        simp only [hdec] at hproc
                        split at hproc
                        · rename_i hval
                          have hc_tail : c ∈ tail := by
                            simp only [List.mem_cons] at hc_lbl
                            rcases hc_lbl with rfl | rfl | rfl | rfl | ht
                            · simp [isSTD3HostChar, Infra.isASCIILowerAlpha] at hstd
                            · simp [isSTD3HostChar, Infra.isASCIILowerAlpha] at hstd
                            · simp [isSTD3HostChar] at hstd
                            · simp [isSTD3HostChar] at hstd
                            · exact ht
                          unfold punycodeDecode at hdec
                          cases hraw : punycodeDecodeRaw tail with
                          | none => simp [hraw] at hdec
                          | some d =>
                              simp only [hraw] at hdec
                              split at hdec
                              · simp only [Option.some.injEq] at hdec
                                subst hdec
                                have hc_d : c ∈ d :=
                                  punycodeDecodeRaw_preserves_nonComposing tail d c hnc hc_tail hraw
                                have hcs := (validateLabel_std3 d true hval c hc_d).2 hlt
                                simp [hstd] at hcs
                              · simp at hdec
                        · simp at hproc
                · split at hproc
                  · rename_i hval
                    have hcs := (validateLabel_std3 lbl false hval c hc_lbl).2 hlt
                    simp [hstd] at hcs
                  · simp at hproc

theorem processLabel_ascii_encode (lbl dec : List Char)
    (hasc : ∀ c ∈ lbl, c.toNat < 0x80) (hproc : processLabel lbl true = some dec) :
    encodeLabel dec = lbl := by
  unfold processLabel at hproc
  split at hproc
  · rename_i hxn
    obtain ⟨tail, rfl⟩ := startsWithXN_eq_true lbl hxn
    dsimp only [List.drop] at hproc
    split at hproc
    · simp at hproc
    · cases hdec : punycodeDecode tail with
      | none => simp [hdec] at hproc
      | some d =>
          simp only [hdec] at hproc
          split at hproc
          · simp only [Option.some.injEq] at hproc
            subst hproc
            unfold punycodeDecode at hdec
            cases hraw : punycodeDecodeRaw tail with
            | none => simp [hraw] at hdec
            | some d' =>
                simp only [hraw] at hdec
                split at hdec
                · rename_i heq
                  simp only [Option.some.injEq] at hdec
                  subst hdec
                  have heq' : punycodeEncode d' = tail := by simpa [beq_iff_eq] using heq
                  have hnonasc : d'.any (fun c => c.toNat ≥ 0x80) = true :=
                    punycodeDecodeRaw_has_nonASCII tail d' hraw
                  have hall_false : d'.all (fun c => c.toNat < 0x80) = false := by
                    rw [List.any_eq_true] at hnonasc
                    obtain ⟨c, hc, hge⟩ := hnonasc
                    simp only [decide_eq_true_eq] at hge
                    cases hall : d'.all (fun c => c.toNat < 0x80)
                    · rfl
                    · rw [List.all_eq_true] at hall
                      have hlt := hall c hc
                      simp only [decide_eq_true_eq] at hlt
                      omega
                  unfold encodeLabel
                  rw [hall_false]
                  simp [heq']
                · simp at hdec
          · simp at hproc
  · split at hproc
    · simp only [Option.some.injEq] at hproc
      subst hproc
      unfold encodeLabel
      have hall : lbl.all (fun c => c.toNat < 0x80) = true := by
        rw [List.all_eq_true]
        intro c hc
        simp [hasc c hc]
      simp [hall]
    · simp at hproc

theorem processLabels_ascii_encode (labels outLabels : List (List Char))
    (hasc : ∀ lbl ∈ labels, ∀ c ∈ lbl, c.toNat < 0x80)
    (hproc : processLabels true labels = some outLabels) :
    outLabels.map encodeLabel = labels := by
  induction labels generalizing outLabels with
  | nil =>
      simp only [processLabels, Option.some.injEq] at hproc
      subst hproc
      rfl
  | cons lbl rest ih =>
      rw [processLabels] at hproc
      cases hp : processLabel lbl true with
      | none => simp [hp] at hproc
      | some l' =>
          cases hps : processLabels true rest with
          | none => simp [hp, hps] at hproc
          | some ls' =>
              simp only [hp, hps, Option.some.injEq] at hproc
              subst hproc
              simp only [List.map_cons]
              congr 1
              · exact processLabel_ascii_encode lbl l' (hasc lbl List.mem_cons_self) hp
              · exact ih ls' (fun l hl => hasc l (List.mem_cons_of_mem _ hl)) hps

theorem strict_toASCII_lowercases_ascii (domain : String) (out : String)
    (hasc : Infra.isASCIIString domain = true) (h : toASCII domain true = some out) :
    out = Infra.asciiLowercase domain := by
  rw [isASCIIString_iff] at hasc
  unfold toASCII at h
  cases hp : processing domain true with
  | none => simp [hp] at h
  | some outLabels =>
      simp only [hp] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        subst h
        unfold processing at hp
        rw [mapChars_ascii domain.toList hasc] at hp
        dsimp only at hp
        have hlow_asc : ∀ c ∈ domain.toList.map Infra.asciiLowerChar, c.toNat < 0x80 := by
          intro c hc
          rw [List.mem_map] at hc
          obtain ⟨x, hx, rfl⟩ := hc
          exact asciiLowerChar_toNat_lt x (hasc x hx)
        rw [nfc_ascii _ hlow_asc] at hp
        cases hpl : processLabels true (splitDot (domain.toList.map Infra.asciiLowerChar)) with
        | none => simp [hpl] at hp
        | some ls =>
            simp only [hpl] at hp
            split at hp
            · simp only [Option.some.injEq] at hp
              subst hp
              have hlbl_asc : ∀ lbl ∈ splitDot (domain.toList.map Infra.asciiLowerChar),
                  ∀ c ∈ lbl, c.toNat < 0x80 := fun lbl hlbl c hc =>
                hlow_asc c (mem_of_mem_splitDot _ lbl hlbl c hc)
              rw [processLabels_ascii_encode _ ls hlbl_asc hpl, joinDot_splitDot]
              simp only [Infra.asciiLowercase, Bikeshed2Lean.StringLike.toChars_string,
                Bikeshed2Lean.StringLike.ofChars_string]
            · simp at hp

theorem validateLabel_strict_to_relaxed (lbl : List Char) (fp : Bool)
    (h : validateLabel lbl true true fp = true) :
    validateLabel lbl false false fp = true := by
  unfold validateLabel at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨⟨⟨⟨⟨h.1.1.1.1.1, by simp⟩, h.1.1.1.2⟩, h.1.1.2⟩, ?_⟩, h.2⟩
  intro c hc
  have hc' := h.1.2 c hc
  exact ⟨hc'.1, by simp⟩

theorem processLabel_strict_to_relaxed (lbl dec : List Char)
    (h : processLabel lbl true = some dec) :
    processLabel lbl false = some dec := by
  unfold processLabel at h ⊢
  cases hxn : startsWithXN lbl
  · simp only [hxn, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hval : validateLabel lbl true true false
    · simp [hval] at h
    · simp only [hval, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [validateLabel_strict_to_relaxed lbl false hval]
  · simp only [hxn, ↓reduceIte] at h ⊢
    cases hasc : (!lbl.all (fun c => c.toNat < 0x80))
    · simp only [hasc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hd : punycodeDecode (lbl.drop 4) with
      | none => simp [hd] at h
      | some d =>
          simp only [hd] at h ⊢
          cases hval : validateLabel d true true true
          · simp [hval] at h
          · simp only [hval, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp [validateLabel_strict_to_relaxed d true hval]
    · simp [hasc] at h

theorem processLabels_strict_to_relaxed (labels outLabels : List (List Char))
    (h : processLabels true labels = some outLabels) :
    processLabels false labels = some outLabels := by
  induction labels generalizing outLabels with
  | nil => simpa [processLabels] using h
  | cons lbl rest ih =>
      rw [processLabels] at h ⊢
      cases hp : processLabel lbl true with
      | none => simp [hp] at h
      | some l' =>
          cases hps : processLabels true rest with
          | none => simp [hp, hps] at h
          | some ls' =>
              simp only [hp, hps, Option.some.injEq] at h
              subst h
              rw [processLabel_strict_to_relaxed lbl l' hp, ih ls' hps]

theorem strict_toASCII_matches_relaxed (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    toASCII domain false = some out := by
  unfold toASCII at h ⊢
  cases hp : processing domain true with
  | none => simp [hp] at h
  | some outLabels =>
      simp only [hp] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        subst h
        unfold processing at hp ⊢
        cases hm : mapChars domain.toList with
        | none => simp [hm] at hp
        | some mapped =>
            simp only [hm] at hp ⊢
            cases hpl : processLabels true (splitDot (nfc mapped)) with
            | none => simp [hpl] at hp
            | some ls =>
                simp only [hpl] at hp
                split at hp
                · rename_i hbidi
                  simp only [Option.some.injEq] at hp
                  subst hp
                  rw [processLabels_strict_to_relaxed _ ls hpl]
                  simp [hbidi]
                · simp at hp

theorem checkContextJLoop_ascii (revPrev cs : List Char)
    (hcs : ∀ c ∈ cs, c.toNat < 0x80) :
    checkContextJLoop revPrev cs = true := by
  induction cs generalizing revPrev with
  | nil => rfl
  | cons c tl ih =>
      unfold checkContextJLoop
      have hlt := hcs c List.mem_cons_self
      have h1 : (c == '\u200C') = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq; subst heq; revert hlt; decide
      have h2 : (c == '\u200D') = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq; subst heq; revert hlt; decide
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      exact ih (c :: revPrev) (fun x hx => hcs x (List.mem_cons_of_mem _ hx))

theorem strict_toASCII_preserves_alphanumeric_labels (domain : String)
    (hnonempty : domain ≠ "")
    (hlen : domain.toList.length ≤ 253)
    (hlabels : ∀ lbl ∈ splitDot domain.toList,
      1 ≤ lbl.length ∧ lbl.length ≤ 63 ∧
      ∀ c ∈ lbl, Infra.isASCIIDigit c = true ∨ Infra.isASCIILowerAlpha c = true) :
    toASCII domain true = some domain := by
  have hchar_props : ∀ c ∈ domain.toList,
      c.toNat < 0x80 ∧ Infra.isASCIIUpperAlpha c = false := by
    intro c hc
    by_cases hdot : c = '.'
    · subst hdot; decide
    · obtain ⟨lbl, hlbl, hcl⟩ := mem_splitDot_of_mem domain.toList c hdot hc
      rcases (hlabels lbl hlbl).2.2 c hcl with hdig | hlow
      · have hstd : isSTD3HostChar c = true := by simp [isSTD3HostChar, hdig]
        exact ⟨isSTD3HostChar_ascii c hstd, isSTD3HostChar_not_upper c hstd⟩
      · have hstd : isSTD3HostChar c = true := by simp [isSTD3HostChar, hlow]
        exact ⟨isSTD3HostChar_ascii c hstd, isSTD3HostChar_not_upper c hstd⟩
  have hasc : ∀ c ∈ domain.toList, c.toNat < 0x80 := fun c hc => (hchar_props c hc).1
  have hlow_id : domain.toList.map Infra.asciiLowerChar = domain.toList :=
    list_map_eq_self domain.toList (fun c hc => asciiLowerChar_eq_self c (hchar_props c hc).2)
  have hlbl_proc : ∀ lbl ∈ splitDot domain.toList, processLabel lbl true = some lbl := by
    intro lbl hlbl
    have hchars := (hlabels lbl hlbl).2.2
    have hlbl_asc : ∀ c ∈ lbl, c.toNat < 0x80 := fun c hc =>
      hasc c (mem_of_mem_splitDot domain.toList lbl hlbl c hc)
    have hno_dash : ∀ c ∈ lbl, c ≠ '-' := by
      intro c hc heq; subst heq
      rcases hchars '-' hc with h1 | h2
      · simp [Infra.isASCIIDigit] at h1
      · simp [Infra.isASCIILowerAlpha] at h2
    have hno_xn : startsWithXN lbl = false := by
      cases hxn : startsWithXN lbl
      · rfl
      · exfalso
        obtain ⟨t, rfl⟩ := startsWithXN_eq_true lbl hxn
        exact hno_dash '-' (by simp) rfl
    have hno_h34 : hasHyphensAtPositions3And4 lbl = false := by
      cases hh : hasHyphensAtPositions3And4 lbl
      · rfl
      · exfalso
        obtain ⟨a, b, t, rfl⟩ := hasHyphensAtPositions3And4_eq_true lbl hh
        exact hno_dash '-' (by simp) rfl
    have hhead : (lbl.head? != some '-') = true := by
      cases lbl with
      | nil => rfl
      | cons c cs => simp [hno_dash c List.mem_cons_self]
    have hlast : (lbl.getLast? != some '-') = true := by
      simp only [bne_iff_ne, ne_eq]
      intro heq
      exact hno_dash '-' (List.mem_of_getLast? heq) rfl
    have hall_valid : lbl.all (fun c =>
        c != '.' && (mapCodePoint c == .valid) &&
        (c.toNat ≥ 0x80 || isSTD3HostChar c)) = true := by
      rw [List.all_eq_true]
      intro c hc
      have hlt := hlbl_asc c hc
      have hstd : isSTD3HostChar c = true := by
        rcases hchars c hc with h1 | h2
        · simp [isSTD3HostChar, h1]
        · simp [isSTD3HostChar, h2]
      have hnotup := isSTD3HostChar_not_upper c hstd
      have hndot : c ≠ '.' := fun heq => splitDot_no_dot domain.toList lbl hlbl (heq ▸ hc)
      simp [hndot, mapCodePoint_ascii c hlt, hnotup, hstd]
    unfold processLabel
    rw [hno_xn]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hval : validateLabel lbl true true false = true := by
      unfold validateLabel
      simp only [nfc_ascii lbl hlbl_asc, beq_self_eq_true, hno_h34, hhead, hlast,
        checkContextJ, checkContextJLoop_ascii [] lbl hlbl_asc,
        Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_or, Bool.true_or, Bool.and_true]
      rw [hall_valid, Bool.and_true]
      cases lbl with
      | nil => rfl
      | cons c cs => simp [isCombiningMark_ascii c (hlbl_asc c List.mem_cons_self)]
    simp [hval]
  have hpl : processLabels true (splitDot domain.toList) = some (splitDot domain.toList) := by
    suffices ∀ ls : List (List Char), (∀ l ∈ ls, processLabel l true = some l) →
        processLabels true ls = some ls from this _ hlbl_proc
    intro ls hls
    induction ls with
    | nil => rfl
    | cons l rest ih =>
        rw [processLabels, hls l List.mem_cons_self, ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))]
  have hbidi : checkDomainBidi (splitDot domain.toList) = true := by
    unfold checkDomainBidi
    have hno_rtl : (splitDot domain.toList).any
        (fun lbl => lbl.any (fun c => isRTLBidi (bidiClass c))) = false := by
      rw [List.any_eq_false]
      intro lbl hlbl
      have hinner : lbl.any (fun c => isRTLBidi (bidiClass c)) = false := by
        rw [List.any_eq_false]
        intro c hc
        have hlt := hasc c (mem_of_mem_splitDot domain.toList lbl hlbl c hc)
        unfold bidiClass
        simp only [hlt, ↓reduceIte]
        rcases (hlabels lbl hlbl).2.2 c hc with hdig | hlow
        · unfold Infra.isASCIIDigit at hdig
          simp only [charLike_toNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hdig
          unfold asciiBidiClass
          have h1 : ¬((0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) ∨ (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x7A)) := by omega
          have h2 : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 := hdig
          simp [h1, h2, isRTLBidi]
        · unfold Infra.isASCIILowerAlpha at hlow
          simp only [charLike_toNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hlow
          unfold asciiBidiClass
          have h1 : (0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) ∨ (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x7A) := Or.inr hlow
          simp [h1, isRTLBidi]
      simp [hinner]
    simp [hno_rtl]
  have henc : (splitDot domain.toList).map encodeLabel = splitDot domain.toList := by
    apply list_map_eq_self
    intro lbl hlbl
    unfold encodeLabel
    have hall : lbl.all (fun c => c.toNat < 0x80) = true := by
      rw [List.all_eq_true]
      intro c hc
      simp [hasc c (mem_of_mem_splitDot domain.toList lbl hlbl c hc)]
    simp [hall]
  have hvd : verifyDnsLength (splitDot domain.toList) = true := by
    unfold verifyDnsLength
    rw [joinDot_splitDot]
    have hpos : 1 ≤ domain.toList.length := by
      cases hcs : domain.toList with
      | nil =>
          exfalso
          apply hnonempty
          have h1 : domain = String.ofList domain.toList := (String.ofList_toList).symm
          rw [h1, hcs]
      | cons _ _ => simp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨hpos, hlen⟩, fun lbl hlbl => ⟨(hlabels lbl hlbl).1, (hlabels lbl hlbl).2.1⟩⟩
  unfold toASCII processing
  rw [mapChars_ascii domain.toList hasc, hlow_id]
  dsimp only
  rw [nfc_ascii domain.toList hasc, hpl]
  simp only [hbidi, ↓reduceIte, henc, hvd, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    joinDot_splitDot, String.ofList_toList]

theorem toASCII_ignores_leading_bom (domain : String) (beStrict : Bool) :
    toASCII ("\uFEFF" ++ domain) beStrict = toASCII domain beStrict := by
  unfold toASCII processing
  have hlist : ("\uFEFF" ++ domain).toList = '\uFEFF' :: domain.toList := by
    rw [String.toList_append]
    rfl
  rw [hlist, mapChars_bom]

end

end UTS46.Proofs
