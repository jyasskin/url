import URL.Spec.Infra

/-!
# Slice Algebra & URL-Unit Unique Tokenization Proofs

Proves slice algebra properties (`splitFirstChar`, `splitLastChar`, `splitOnChar`),
`URLUnit` unique tokenization (`urlUnits_render_injective`, `parseURLUnitsList_eq_some_iff`),
and `isURLCodePoint` character properties against `URL.Spec.Infra`.
-/

namespace URL

/-! ### Slice Algebra Lemmas -/

theorem splitFirstChar_eq_none_iff (p : Char → Bool) (cs : List Char) :
    (splitFirstChar p cs).2 = none ↔ (splitFirstChar p cs).1 = cs ∧ ∀ c ∈ cs, p c = false := by
  induction cs with
  | nil => simp [splitFirstChar]
  | cons x xs ih =>
      simp only [splitFirstChar]
      cases hx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp, hx, true_and] at ih ⊢
        constructor
        · intro h
          rcases ih.mp h with ⟨h1, h2⟩
          exact ⟨congrArg (x :: ·) h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ih.mpr ⟨(List.cons.inj h1).2, h2⟩
      · simp [hx]

theorem splitFirstChar_eq_some_iff (p : Char → Bool) (cs pre : List Char) (c : Char) (post : List Char) :
    splitFirstChar p cs = (pre, some (c, post)) ↔
      cs = pre ++ c :: post ∧ p c = true ∧ ∀ x ∈ pre, p x = false := by
  induction cs generalizing pre with
  | nil => simp [splitFirstChar]
  | cons x xs ih =>
      simp only [splitFirstChar]
      cases hx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h
          cases pre with
          | nil =>
              simp only [Prod.mk.injEq] at h
              cases h.1
          | cons y ys =>
              have hxy : x = y := (List.cons.inj (Prod.mk.inj h).1).1
              have hys : splitFirstChar p xs = (ys, some (c, post)) :=
                Prod.ext (List.cons.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2
              rcases (ih ys).mp hys with ⟨hxs, hc, hpre_ys⟩
              subst hxy
              refine ⟨by simp [hxs], hc, ?_⟩
              intro z hz
              simp only [List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact hx
              · exact hpre_ys z hz
        · rintro ⟨hcs, hc, hpre⟩
          cases pre with
          | nil =>
              simp only [List.nil_append] at hcs
              cases hcs
              simp [hc] at hx
          | cons y ys =>
              simp only [List.cons_append] at hcs
              cases hcs
              have hys : splitFirstChar p (ys ++ c :: post) = (ys, some (c, post)) :=
                (ih ys).mpr ⟨rfl, hc, fun z hz => hpre z (by simp [hz])⟩
              simp [hys]
      · simp only [↓reduceIte, Prod.mk.injEq, Option.some.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, hx, fun _ h => nomatch h⟩
        · rintro ⟨hcs, hc, hpre⟩
          cases pre with
          | nil =>
              simp only [List.nil_append] at hcs
              cases hcs
              exact ⟨rfl, rfl, rfl⟩
          | cons y ys =>
              simp only [List.cons_append] at hcs
              cases hcs
              have := hpre x (by simp)
              simp [hx] at this

theorem splitFirstChar_some_unique {p : Char → Bool} {pre₁ pre₂ post₁ post₂ : List Char} {c₁ c₂ : Char}
    (hEq : pre₁ ++ c₁ :: post₁ = pre₂ ++ c₂ :: post₂)
    (hc₁ : p c₁ = true) (hc₂ : p c₂ = true)
    (hpre₁ : ∀ x ∈ pre₁, p x = false) (hpre₂ : ∀ x ∈ pre₂, p x = false) :
    pre₁ = pre₂ ∧ c₁ = c₂ ∧ post₁ = post₂ := by
  have h1 := (splitFirstChar_eq_some_iff p (pre₁ ++ c₁ :: post₁) pre₁ c₁ post₁).mpr ⟨rfl, hc₁, hpre₁⟩
  have h2 := (splitFirstChar_eq_some_iff p (pre₂ ++ c₂ :: post₂) pre₂ c₂ post₂).mpr ⟨rfl, hc₂, hpre₂⟩
  rw [hEq] at h1
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl, rfl⟩

theorem splitFirstChar_none_vs_some {p : Char → Bool} {cs pre post : List Char} {c : Char}
    (hNone : ∀ x ∈ cs, p x = false)
    (hEq : cs = pre ++ c :: post)
    (hc : p c = true) : False := by
  have := hNone c (by rw [hEq]; simp)
  simp [hc] at this

theorem splitLastChar_eq_none_iff (p : Char → Bool) (cs : List Char) :
    splitLastChar p cs = none ↔ ∀ x ∈ cs, p x = false := by
  induction cs with
  | nil => simp [splitLastChar]
  | cons x xs ih =>
      simp only [splitLastChar]
      cases hxs : splitLastChar p xs with
      | some res =>
          rcases res with ⟨pre', c', post'⟩
          constructor
          · intro h; cases h
          · intro hAll
            have hne : splitLastChar p xs ≠ none := by simp [hxs]
            exact False.elim (hne (ih.mpr fun z hz => hAll z (by simp [hz])))
      | none =>
          have hNo := ih.mp hxs
          cases hx : p x
          · simp only [Bool.false_eq_true, ↓reduceIte, true_iff, List.mem_cons, forall_eq_or_imp]
            exact ⟨hx, hNo⟩
          · simp [hx]

theorem splitLastChar_eq_some_iff (p : Char → Bool) (cs pre : List Char) (c : Char) (post : List Char) :
    splitLastChar p cs = some (pre, c, post) ↔
      cs = pre ++ c :: post ∧ p c = true ∧ ∀ x ∈ post, p x = false := by
  induction cs generalizing pre c post with
  | nil => simp [splitLastChar]
  | cons x xs ih =>
      simp only [splitLastChar]
      cases hxs : splitLastChar p xs with
      | some res =>
          rcases res with ⟨pre', c', post'⟩
          have ih' := (ih pre' c' post').mp hxs
          simp only [Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl⟩
            exact ⟨by simp [ih'.1], ih'.2.1, ih'.2.2⟩
          · rintro ⟨hcs, hc, hpost⟩
            cases pre with
            | nil =>
                simp only [List.nil_append] at hcs
                cases hcs
                have hmem : c' ∈ xs := by rw [ih'.1]; simp
                have := hpost c' hmem
                simp [ih'.2.1] at this
            | cons y ys =>
                simp only [List.cons_append] at hcs
                cases hcs
                have hys := (ih ys c post).mpr ⟨rfl, hc, hpost⟩
                rw [hxs] at hys
                cases hys
                exact ⟨rfl, rfl, rfl⟩
      | none =>
          have hNo := (splitLastChar_eq_none_iff p xs).mp hxs
          cases hx : p x
          · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
            rintro ⟨hcs, hc, _⟩
            cases pre with
            | nil =>
                simp only [List.nil_append] at hcs
                cases hcs
                simp [hc] at hx
            | cons y ys =>
                simp only [List.cons_append] at hcs
                cases hcs
                have := hNo c (by simp)
                simp [hc] at this
          · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, rfl, rfl⟩
              exact ⟨rfl, hx, hNo⟩
            · rintro ⟨hcs, hc, _⟩
              cases pre with
              | nil =>
                  simp only [List.nil_append] at hcs
                  cases hcs
                  exact ⟨rfl, rfl, rfl⟩
              | cons y ys =>
                  simp only [List.cons_append] at hcs
                  cases hcs
                  have := hNo c (by simp)
                  simp [hc] at this

theorem splitLastChar_unique {p : Char → Bool} {pre₁ pre₂ post₁ post₂ : List Char} {c₁ c₂ : Char}
    (hEq : pre₁ ++ c₁ :: post₁ = pre₂ ++ c₂ :: post₂)
    (hc₁ : p c₁ = true) (hc₂ : p c₂ = true)
    (hpost₁ : ∀ x ∈ post₁, p x = false) (hpost₂ : ∀ x ∈ post₂, p x = false) :
    pre₁ = pre₂ ∧ c₁ = c₂ ∧ post₁ = post₂ := by
  have h1 := (splitLastChar_eq_some_iff p (pre₁ ++ c₁ :: post₁) pre₁ c₁ post₁).mpr ⟨rfl, hc₁, hpost₁⟩
  have h2 := (splitLastChar_eq_some_iff p (pre₂ ++ c₂ :: post₂) pre₂ c₂ post₂).mpr ⟨rfl, hc₂, hpost₂⟩
  rw [hEq] at h1
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl, rfl⟩

theorem splitOnChar_ne_nil (sep : Char) (cs : List Char) :
    splitOnChar sep cs ≠ [] := by
  induction cs with
  | nil => simp [splitOnChar]
  | cons c cs ih =>
      simp only [splitOnChar]
      split
      · simp
      · cases h : splitOnChar sep cs with
        | nil => exact False.elim (ih h)
        | cons _ _ => simp

theorem splitOnChar_no_sep (sep : Char) (cs : List Char) :
    ∀ seg ∈ splitOnChar sep cs, sep ∉ seg := by
  induction cs with
  | nil => simp [splitOnChar]
  | cons c cs ih =>
      simp only [splitOnChar]
      split
      · intro seg hseg
        simp only [List.mem_cons] at hseg
        rcases hseg with rfl | hseg
        · simp
        · exact ih seg hseg
      · next hne =>
        cases h : splitOnChar sep cs with
        | nil => exact False.elim (splitOnChar_ne_nil sep cs h)
        | cons s rest =>
            intro seg hseg
            simp only [List.mem_cons] at hseg
            rcases hseg with rfl | hseg
            · simp only [List.mem_cons, not_or]
              refine ⟨?_, ih s (by rw [h]; simp)⟩
              intro hEq; subst hEq; simp at hne
            · exact ih seg (by rw [h]; simp [hseg])

theorem splitOnChar_intercalate (sep : Char) (cs : List Char) :
    List.intercalate [sep] (splitOnChar sep cs) = cs := by
  induction cs with
  | nil => simp [splitOnChar]
  | cons c cs ih =>
      simp only [splitOnChar]
      by_cases hc : c == sep
      · have hceq : c = sep := eq_of_beq hc
        subst hceq
        simp only [hc, ↓reduceIte]
        have hne := splitOnChar_ne_nil c cs
        cases hsp : splitOnChar c cs with
        | nil => exact False.elim (hne hsp)
        | cons s rest =>
            rw [hsp] at ih
            simpa [List.intercalate_cons_of_ne_nil] using ih
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        cases h : splitOnChar sep cs with
        | nil => exact False.elim (splitOnChar_ne_nil sep cs h)
        | cons s rest =>
            rw [h] at ih
            cases rest with
            | nil => simpa [List.intercalate, List.intersperse] using ih
            | cons r rs =>
                rw [List.intercalate_cons_of_ne_nil] at ih ⊢
                · simpa using ih
                · simp
                · simp

theorem splitOnChar_of_intercalate (sep : Char) (segs : List (List Char))
    (hne : segs ≠ []) (hnosep : ∀ seg ∈ segs, sep ∉ seg) :
    splitOnChar sep (List.intercalate [sep] segs) = segs := by
  induction segs with
  | nil => exact False.elim (hne rfl)
  | cons seg rest ih =>
      cases rest with
      | nil =>
          simp only [List.intercalate_singleton]
          have hs : sep ∉ seg := hnosep seg (by simp)
          clear ih hne hnosep
          induction seg with
          | nil => simp [splitOnChar]
          | cons c cs ihc =>
              have hne' : (c == sep) = false := by
                cases h : c == sep
                · rfl
                · exact False.elim (hs (by simp [eq_of_beq h]))
              simp only [splitOnChar, hne', Bool.false_eq_true, ↓reduceIte]
              rw [ihc (fun hmem => hs (by simp [hmem]))]
      | cons r rs =>
          have ih' := ih (by simp) (fun s hs => hnosep s (by simp [hs]))
          have hs : sep ∉ seg := hnosep seg (by simp)
          rw [List.intercalate_cons_of_ne_nil]
          · clear ih hne hnosep
            induction seg with
            | nil =>
                simp only [List.nil_append, List.cons_append, splitOnChar, beq_self_eq_true, ↓reduceIte]
                exact congrArg ([] :: ·) ih'
            | cons c cs ihc =>
                have hne' : (c == sep) = false := by
                  cases h : c == sep
                  · rfl
                  · exact False.elim (hs (by simp [eq_of_beq h]))
                simp only [List.cons_append, splitOnChar, hne', Bool.false_eq_true, ↓reduceIte]
                rw [ihc (fun hmem => hs (by simp [hmem]))]
          · simp

theorem intercalate_injective (sep : Char) {segs₁ segs₂ : List (List Char)}
    (hne₁ : segs₁ ≠ []) (hne₂ : segs₂ ≠ [])
    (hns₁ : ∀ s ∈ segs₁, sep ∉ s) (hns₂ : ∀ s ∈ segs₂, sep ∉ s)
    (hEq : List.intercalate [sep] segs₁ = List.intercalate [sep] segs₂) :
    segs₁ = segs₂ := by
  have h1 := splitOnChar_of_intercalate sep segs₁ hne₁ hns₁
  have h2 := splitOnChar_of_intercalate sep segs₂ hne₂ hns₂
  rw [← h1, ← h2, hEq]

/-! ### URL Unit Lemmas -/

theorem urlUnit_pct_not_urlCodePoint : isURLCodePoint '%' = false := by
  decide

theorem parseURLUnitsList_render {excluded : Char → Bool} {cs : List Char} {us : List URLUnit}
    (h : parseURLUnitsList excluded cs = some us) :
    (∀ u ∈ us, u.valid excluded = true) ∧ renderURLUnitsList us = cs := by
  match cs with
  | [] =>
      unfold parseURLUnitsList at h
      simp only [Option.some.injEq] at h
      subst h
      simp [renderURLUnitsList]
  | c :: rest =>
      unfold parseURLUnitsList at h
      split at h
      · next hc =>
        have hceq : c = '%' := eq_of_beq hc
        subst hceq
        match rest with
        | h1 :: h2 :: tail =>
            simp only at h
            split at h
            · next hcond =>
              cases hrec : parseURLUnitsList excluded tail with
              | none => simp [hrec] at h
              | some ts =>
                  simp only [hrec, Option.map_some, Option.some.injEq] at h
                  subst h
                  have ih := parseURLUnitsList_render hrec
                  refine ⟨?_, ?_⟩
                  · intro u hu
                    simp only [List.mem_cons] at hu
                    rcases hu with rfl | hu
                    · simp [URLUnit.valid, hcond]
                    · exact ih.1 u hu
                  · simp [renderURLUnitsList, URLUnit.renderList]
                    exact ih.2
            · simp at h
        | [] => simp at h
        | [_] => simp at h
      · split at h
        · next hcond =>
          cases hrec : parseURLUnitsList excluded rest with
          | none => simp [hrec] at h
          | some ts =>
              simp only [hrec, Option.map_some, Option.some.injEq] at h
              subst h
              have ih := parseURLUnitsList_render hrec
              refine ⟨?_, ?_⟩
              · intro u hu
                simp only [List.mem_cons] at hu
                rcases hu with rfl | hu
                · simp [URLUnit.valid, hcond]
                · exact ih.1 u hu
              · simp [renderURLUnitsList, URLUnit.renderList]
                exact ih.2
        · simp at h

theorem parseURLUnitsList_pct (excluded : Char → Bool) (h1 h2 : Char) (tail : List Char) :
    parseURLUnitsList excluded ('%' :: h1 :: h2 :: tail) =
      if isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2 then
        (parseURLUnitsList excluded tail).map (.pct h1 h2 :: ·)
      else none := rfl

theorem parseURLUnitsList_cp (excluded : Char → Bool) {c : Char} (hne : c ≠ '%') (rest : List Char) :
    parseURLUnitsList excluded (c :: rest) =
      if isURLCodePoint c && !excluded c then
        (parseURLUnitsList excluded rest).map (.cp c :: ·)
      else none := by
  have hbeq : (c == '%') = false := by
    cases h : c == '%'
    · rfl
    · exact False.elim (hne (eq_of_beq h))
  conv => lhs; unfold parseURLUnitsList
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

/-- **URL units unique tokenization lemma**: valid URL unit lists with equal renderings are identical. -/
theorem urlUnits_render_injective {excluded : Char → Bool} {us₁ us₂ : List URLUnit}
    (hv₁ : ∀ u ∈ us₁, u.valid excluded = true)
    (hv₂ : ∀ u ∈ us₂, u.valid excluded = true)
    (hEq : renderURLUnitsList us₁ = renderURLUnitsList us₂) :
    us₁ = us₂ := by
  induction us₁ generalizing us₂ with
  | nil =>
      cases us₂ with
      | nil => rfl
      | cons u₂ t₂ =>
          cases u₂ <;> simp [renderURLUnitsList, URLUnit.renderList] at hEq
  | cons u₁ t₁ ih =>
      cases us₂ with
      | nil =>
          cases u₁ <;> simp [renderURLUnitsList, URLUnit.renderList] at hEq
      | cons u₂ t₂ =>
          have hv_u1 := hv₁ u₁ (by simp)
          have hv_u2 := hv₂ u₂ (by simp)
          cases u₁ with
          | cp c₁ =>
              cases u₂ with
              | cp c₂ =>
                  simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
                    List.cons_append, List.nil_append, List.cons.injEq] at hEq
                  rcases hEq with ⟨rfl, htail⟩
                  exact congrArg (.cp c₁ :: ·)
                    (ih (fun u hu => hv₁ u (by simp [hu])) (fun u hu => hv₂ u (by simp [hu])) htail)
              | pct b1 b2 =>
                  simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
                    List.cons_append, List.nil_append, List.cons.injEq] at hEq
                  have hcp := (Bool.and_eq_true _ _).mp hv_u1 |>.1
                  rw [hEq.1, urlUnit_pct_not_urlCodePoint] at hcp
                  cases hcp
          | pct a1 a2 =>
              cases u₂ with
              | cp c₂ =>
                  simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
                    List.cons_append, List.nil_append, List.cons.injEq] at hEq
                  have hcp := (Bool.and_eq_true _ _).mp hv_u2 |>.1
                  rw [← hEq.1, urlUnit_pct_not_urlCodePoint] at hcp
                  cases hcp
              | pct b1 b2 =>
                  simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
                    List.cons_append, List.nil_append, List.cons.injEq] at hEq
                  rcases hEq with ⟨_, rfl, rfl, htail⟩
                  exact congrArg (.pct a1 a2 :: ·)
                    (ih (fun u hu => hv₁ u (by simp [hu])) (fun u hu => hv₂ u (by simp [hu])) htail)

theorem parseURLUnitsList_of_valid {excluded : Char → Bool} {us : List URLUnit}
    (hv : ∀ u ∈ us, u.valid excluded = true) :
    parseURLUnitsList excluded (renderURLUnitsList us) = some us := by
  induction us with
  | nil => simp [renderURLUnitsList, parseURLUnitsList]
  | cons u t ih =>
      have hu := hv u (by simp)
      have iht := ih (fun x hx => hv x (by simp [hx]))
      cases u with
      | pct h1 h2 =>
          simp only [URLUnit.valid] at hu
          have hcond : (isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2) = true := by
            simpa [Bool.and_assoc] using hu
          simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList, List.cons_append, List.nil_append]
          rw [parseURLUnitsList_pct]
          simp only [hcond, ↓reduceIte]
          rw [← show renderURLUnitsList t = List.flatMap URLUnit.renderList t from rfl, iht]
          rfl
      | cp c =>
          simp only [URLUnit.valid] at hu
          have hne : c ≠ '%' := by
            intro hEq; subst hEq; simp [urlUnit_pct_not_urlCodePoint] at hu
          simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList, List.cons_append, List.nil_append]
          rw [parseURLUnitsList_cp excluded hne]
          simp only [hu, ↓reduceIte]
          rw [← show renderURLUnitsList t = List.flatMap URLUnit.renderList t from rfl, iht]
          rfl

theorem parseURLUnitsList_eq_some_iff {excluded : Char → Bool} {cs : List Char} {us : List URLUnit} :
    parseURLUnitsList excluded cs = some us ↔
      (∀ u ∈ us, u.valid excluded = true) ∧ renderURLUnitsList us = cs := by
  constructor
  · exact parseURLUnitsList_render
  · rintro ⟨hv, rfl⟩
    exact parseURLUnitsList_of_valid hv

end URL
