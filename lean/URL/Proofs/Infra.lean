module

public import URL.Proofs.Compat
public import URL.Proofs.GrammarModel

/-!
Core Infra, List Splitting, URLUnit, Percent-Encoding, and UTF-8 Round-Trip Lemmas,
proved directly against `URL.Spec` and `URL.Generated`.
-/

namespace URL.Proofs

open URL

@[expose] public section

/-! ## Small `UInt8` / `Char` arithmetic lemmas -/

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

/-! ## `splitFirstChar` Lemmas -/

theorem splitFirstChar_eq_none_iff (p : Char → Bool) (cs : List Char) :
    (splitFirstChar p cs).2 = none ↔ (splitFirstChar p cs).1 = cs ∧ ∀ x ∈ cs, p x = false := by
  induction cs with
  | nil => simp [splitFirstChar, Bikeshed2Lean.splitFirst]
  | cons x xs ih =>
      simp only [splitFirstChar, Bikeshed2Lean.splitFirst]
      cases hx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hnone
          rcases ih.mp hnone with ⟨h1, h2⟩
          refine ⟨by rw [h1], ?_⟩
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hx
          · exact h2 z hz
        · rintro ⟨h1, h2⟩
          simp only [List.cons.injEq, true_and] at h1
          exact ih.mpr ⟨h1, fun z hz => h2 z (by simp [hz])⟩
      · simp [hx]

theorem splitFirstChar_eq_some_iff (p : Char → Bool) (cs pre : List Char) (c : Char) (post : List Char) :
    splitFirstChar p cs = (pre, some (c, post)) ↔
      cs = pre ++ c :: post ∧ (∀ x ∈ pre, p x = false) ∧ p c = true := by
  induction cs generalizing pre c post with
  | nil =>
      simp only [splitFirstChar, Bikeshed2Lean.splitFirst, Prod.mk.injEq, reduceCtorEq, and_false, false_iff]
      rintro ⟨hcs, _⟩
      cases pre <;> simp at hcs
  | cons x xs ih =>
      simp only [splitFirstChar, Bikeshed2Lean.splitFirst]
      cases hx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
        constructor
        · rintro ⟨hpre, heq⟩
          have heq' : (splitFirstChar p xs).2 = some (c, post) := by simpa using heq
          have hs := (ih (splitFirstChar p xs).1 c post).mp (Prod.ext rfl heq')
          rw [← hpre]
          refine ⟨congrArg (x :: ·) hs.1, ?_, hs.2.2⟩
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hx
          · exact hs.2.1 z hz
        · rintro ⟨hcs, hpre, hc⟩
          cases pre with
          | nil =>
              simp only [List.nil_append, List.cons.injEq] at hcs
              rcases hcs with ⟨rfl, rfl⟩
              simp [hc] at hx
          | cons y ys =>
              simp only [List.cons_append, List.cons.injEq] at hcs
              rcases hcs with ⟨rfl, rfl⟩
              have hrec := (ih ys c post).mpr ⟨rfl, fun z hz => hpre z (by simp [hz]), hc⟩
              have h1 := congrArg Prod.fst hrec
              have h2 := congrArg Prod.snd hrec
              exact ⟨by rw [h1], h2⟩
      · simp only [↓reduceIte, Prod.mk.injEq, Option.some.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, (fun _ h => by cases h), hx⟩
        · rintro ⟨hcs, hpre, hc⟩
          cases pre with
          | nil =>
              simp only [List.nil_append, List.cons.injEq] at hcs
              rcases hcs with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl, rfl⟩
          | cons y ys =>
              simp only [List.cons_append, List.cons.injEq] at hcs
              have hy := hpre y (by simp)
              rw [hcs.1] at hx
              simp [hx] at hy

theorem splitFirstChar_some_unique {p : Char → Bool} {pre₁ pre₂ post₁ post₂ : List Char} {c₁ c₂ : Char}
    (hEq : pre₁ ++ c₁ :: post₁ = pre₂ ++ c₂ :: post₂)
    (hpre₁ : ∀ x ∈ pre₁, p x = false) (hc₁ : p c₁ = true)
    (hpre₂ : ∀ x ∈ pre₂, p x = false) (hc₂ : p c₂ = true) :
    pre₁ = pre₂ ∧ c₁ = c₂ ∧ post₁ = post₂ := by
  have h1 := (splitFirstChar_eq_some_iff p (pre₁ ++ c₁ :: post₁) pre₁ c₁ post₁).mpr ⟨rfl, hpre₁, hc₁⟩
  have h2 := (splitFirstChar_eq_some_iff p (pre₂ ++ c₂ :: post₂) pre₂ c₂ post₂).mpr ⟨rfl, hpre₂, hc₂⟩
  rw [hEq] at h1
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl, rfl⟩

theorem splitFirstChar_none_vs_some {p : Char → Bool} {cs pre post : List Char} {c : Char}
    (hAll : ∀ x ∈ cs, p x = false) (hEq : cs = pre ++ c :: post) (hc : p c = true) : False := by
  have := hAll c (by rw [hEq]; simp)
  simp [hc] at this

/-! ## `splitLastChar` and `splitOnChar` Lemmas -/

theorem splitLastChar_eq_none_iff (p : Char → Bool) (cs : List Char) :
    splitLastChar p cs = none ↔ ∀ x ∈ cs, p x = false := by
  induction cs with
  | nil => simp [splitLastChar, Bikeshed2Lean.splitLast]
  | cons x xs ih =>
      simp only [splitLastChar, Bikeshed2Lean.splitLast]
      cases hxs : Bikeshed2Lean.splitLast p xs with
      | some res =>
          rcases res with ⟨pre, c, post⟩
          simp only [reduceCtorEq, false_iff]
          intro hAll
          have hne : splitLastChar p xs ≠ none := by simp [splitLastChar, hxs]
          exact hne (ih.mpr fun z hz => hAll z (by simp [hz]))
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
  | nil => simp [splitLastChar, Bikeshed2Lean.splitLast]
  | cons x xs ih =>
      simp only [splitLastChar, Bikeshed2Lean.splitLast]
      cases hxs : Bikeshed2Lean.splitLast p xs with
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
                rw [splitLastChar, hxs] at hys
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

/-! ## `URLUnit` Parsing & Injectivity Lemmas -/

theorem urlUnit_pct_not_urlCodePoint : isURLCodePoint '%' = false := by
  decide

theorem parseURLUnitsList_render {excluded : Char → Bool} {cs : List Char} {us : List URLUnit}
    (h : parseURLUnitsList excluded cs = some us) :
    (∀ u ∈ us, u.isValid excluded = true) ∧ renderURLUnitsList us = cs := by
  cases cs with
  | nil =>
      simp only [parseURLUnitsList, Option.some.injEq] at h
      subst h
      exact ⟨(fun _ hm => by cases hm), rfl⟩
  | cons c rest =>
      by_cases hpct : c = '%'
      · subst hpct
        cases rest with
        | nil => simp [parseURLUnitsList] at h
        | cons h1 tail0 =>
            cases tail0 with
            | nil => simp [parseURLUnitsList] at h
            | cons h2 tail =>
                simp only [parseURLUnitsList, beq_self_eq_true, ↓reduceIte] at h
                by_cases hok : (isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2) = true
                · simp only [hok, ↓reduceIte] at h
                  cases hts : parseURLUnitsList excluded tail with
                  | none => simp [hts] at h
                  | some ts =>
                      simp only [hts, Option.map_some, Option.some.injEq] at h
                      subst h
                      have ih := parseURLUnitsList_render hts
                      refine ⟨?_, ?_⟩
                      · intro u hu
                        simp only [List.mem_cons] at hu
                        rcases hu with rfl | hu
                        · simpa [URLUnit.isValid] using hok
                        · exact ih.1 u hu
                      · have htail := ih.2
                        unfold renderURLUnitsList at htail
                        simp [renderURLUnitsList, URLUnit.renderList, htail]
                · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
                  cases h
      · have hne : (c == '%') = false := by
          cases hb : c == '%'
          · rfl
          · exact False.elim (hpct (eq_of_beq hb))
        unfold parseURLUnitsList at h
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hok : (isURLCodePoint c && !excluded c) = true
        · simp only [hok, ↓reduceIte] at h
          cases hts : parseURLUnitsList excluded rest with
          | none => simp [hts] at h
          | some ts =>
              simp only [hts, Option.map_some, Option.some.injEq] at h
              subst h
              have ih := parseURLUnitsList_render hts
              refine ⟨?_, ?_⟩
              · intro u hu
                simp only [List.mem_cons] at hu
                rcases hu with rfl | hu
                · simpa [URLUnit.isValid] using hok
                · exact ih.1 u hu
              · have htail := ih.2
                unfold renderURLUnitsList at htail
                simp [renderURLUnitsList, URLUnit.renderList, htail]
        · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
          cases h

theorem parseURLUnitsList_pct (excluded : Char → Bool) (h1 h2 : Char) (tail : List Char) :
    parseURLUnitsList excluded ('%' :: h1 :: h2 :: tail) =
      if isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2 then
        (parseURLUnitsList excluded tail).map (.percentEncodedByte h1 h2 :: ·)
      else none := rfl

theorem parseURLUnitsList_cp (excluded : Char → Bool) {c : Char} (hne : c ≠ '%') (rest : List Char) :
    parseURLUnitsList excluded (c :: rest) =
      if isURLCodePoint c && !excluded c then
        (parseURLUnitsList excluded rest).map (.codePoint c :: ·)
      else none := by
  have hbeq : (c == '%') = false := by
    cases hb : c == '%'
    · rfl
    · exact False.elim (hne (eq_of_beq hb))
  conv => lhs; unfold parseURLUnitsList
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

theorem parseURLUnitsList_of_valid {excluded : Char → Bool} {us : List URLUnit}
    (hvalid : ∀ u ∈ us, u.isValid excluded = true) :
    parseURLUnitsList excluded (renderURLUnitsList us) = some us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      have hu := hvalid u (by simp)
      have hus := ih (fun x hx => hvalid x (by simp [hx]))
      cases u with
      | codePoint c =>
          simp only [URLUnit.isValid, Bool.and_eq_true] at hu
          have hne : c ≠ '%' := fun heq => by subst heq; simp [urlUnit_pct_not_urlCodePoint] at hu
          simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList, List.singleton_append]
          rw [parseURLUnitsList_cp excluded hne]
          simp [hu.1, hu.2, show List.flatMap URLUnit.renderList us = renderURLUnitsList us from rfl, hus]
      | percentEncodedByte h1 h2 =>
          simp only [URLUnit.isValid] at hu
          simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList, List.cons_append, List.nil_append]
          rw [parseURLUnitsList_pct]
          simp [hu, show List.flatMap URLUnit.renderList us = renderURLUnitsList us from rfl, hus]

theorem urlUnits_render_injective {excluded : Char → Bool} {us₁ us₂ : List URLUnit}
    (h₁ : ∀ u ∈ us₁, u.isValid excluded = true)
    (h₂ : ∀ u ∈ us₂, u.isValid excluded = true)
    (hEq : renderURLUnitsList us₁ = renderURLUnitsList us₂) :
    us₁ = us₂ := by
  have hp₁ := parseURLUnitsList_of_valid h₁
  have hp₂ := parseURLUnitsList_of_valid h₂
  rw [hEq, hp₂] at hp₁
  exact (Option.some.inj hp₁).symm

theorem parseURLUnitsList_eq_some_iff {excluded : Char → Bool} {cs : List Char} {us : List URLUnit} :
    parseURLUnitsList excluded cs = some us ↔
      (∀ u ∈ us, u.isValid excluded = true) ∧ renderURLUnitsList us = cs :=
  ⟨parseURLUnitsList_render, fun ⟨hv, hr⟩ => by rw [← hr]; exact parseURLUnitsList_of_valid hv⟩

/-! ## Percent-Encoding Algebraic Lemmas & Non-ASCII Encode Sets -/

private theorem isDecodedHexByte_eq_isASCIIHexByte (b : UInt8) :
    isDecodedHexByte b = isASCIIHexByte b := rfl

theorem utf8PercentEncodeList_append (set : Char → Bool) (xs ys : List Char) :
    utf8PercentEncodeList set (xs ++ ys) =
      utf8PercentEncodeList set xs ++ utf8PercentEncodeList set ys := by
  simp [utf8PercentEncodeList, utf8EncodeList, utf8PercentEncodeBytes, List.flatMap_append]

theorem utf8PercentEncodeList_cons (set : Char → Bool) (x : Char) (xs : List Char) :
    utf8PercentEncodeList set (x :: xs) =
      utf8PercentEncodeCharList set x ++ utf8PercentEncodeList set xs := by
  simp [utf8PercentEncodeList, utf8EncodeList, utf8PercentEncodeCharList, utf8PercentEncodeBytes]

theorem upperHexDigitChar_isASCII (n : Nat) (hn : n < 16) :
    isASCII (upperHexDigitChar n) = true := by
  unfold upperHexDigitChar Bikeshed2Lean.upperHexDigitChar isASCII Infra.isASCIICodePoint
  simp only [Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq]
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

theorem utf8PercentEncodeBytes_isASCII {set : Char → Bool}
    (hNonASCII : ∀ c : Char, c.toNat > 0x7E → set c = true) (bs : List UInt8) :
    ∀ c ∈ utf8PercentEncodeBytes set bs, isASCII c = true := by
  intro c hc
  simp only [utf8PercentEncodeBytes, List.mem_flatMap] at hc
  rcases hc with ⟨b, _, hcb⟩
  simp only [utf8PercentEncodeByte] at hcb
  cases hset : set (Char.ofNat b.toNat)
  · rw [hset] at hcb
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hcb
    subst hcb
    have hle : (Char.ofNat b.toNat).toNat ≤ 0x7E := by
      cases Decidable.em ((Char.ofNat b.toNat).toNat > 0x7E) with
      | inl hgt => have := hNonASCII (Char.ofNat b.toNat) hgt; simp [hset] at this
      | inr hng => omega
    simp only [isASCII, Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
      Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rw [hset] at hcb
    simp only [↓reduceIte] at hcb
    exact percentEncodeByteList_isASCII b c hcb

theorem inC0EncodeSet_nonASCII (c : Char) (h : c.toNat > 0x7E) : inC0EncodeSet c = true := by
  simp [inC0EncodeSet, h]

theorem inFragmentEncodeSet_nonASCII (c : Char) (h : c.toNat > 0x7E) : inFragmentEncodeSet c = true := by
  simp [inFragmentEncodeSet, inC0EncodeSet, h]

theorem inQueryEncodeSet_nonASCII (c : Char) (h : c.toNat > 0x7E) : inQueryEncodeSet c = true := by
  simp [inQueryEncodeSet, inC0EncodeSet, h]

theorem inSpecialQueryEncodeSet_nonASCII (c : Char) (h : c.toNat > 0x7E) : inSpecialQueryEncodeSet c = true := by
  simp [inSpecialQueryEncodeSet, inQueryEncodeSet, inC0EncodeSet, h]

theorem inPathEncodeSet_nonASCII (c : Char) (h : c.toNat > 0x7E) : inPathEncodeSet c = true := by
  simp [inPathEncodeSet, inQueryEncodeSet, inC0EncodeSet, h]

theorem inUserinfoEncodeSet_nonASCII (c : Char) (h : c.toNat > 0x7E) : inUserinfoEncodeSet c = true := by
  simp [inUserinfoEncodeSet, inPathEncodeSet, inQueryEncodeSet, inC0EncodeSet, h]

theorem upperHexDigitChar_ne_slash (n : Nat) (hn : n < 16) :
    upperHexDigitChar n ≠ '/' := by
  unfold upperHexDigitChar Bikeshed2Lean.upperHexDigitChar
  split <;> intro h <;> have hnat := congrArg Char.toNat h
  · have hlt : (0x30 + n) < 0xD800 := by omega
    rw [char_ofNat_toNat_lt (Or.inl hlt)] at hnat
    have : ('/').toNat = 0x2F := rfl; omega
  · have hlt : (0x41 + (n - 10)) < 0xD800 := by omega
    rw [char_ofNat_toNat_lt (Or.inl hlt)] at hnat
    have : ('/').toNat = 0x2F := rfl; omega

theorem percentEncodeByteList_no_slash (b : UInt8) :
    '/' ∉ percentEncodeByteList b := by
  simp only [percentEncodeByteList, List.mem_cons, List.not_mem_nil, or_false, not_or]
  have h16a : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  have h16b : b.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
  refine ⟨by decide, fun h => upperHexDigitChar_ne_slash _ h16a h.symm,
    fun h => upperHexDigitChar_ne_slash _ h16b h.symm⟩

theorem utf8PercentEncodeCharList_inPath_no_slash {c : Char} (hc : c ≠ '/') :
    '/' ∉ utf8PercentEncodeCharList inPathEncodeSet c := by
  simp only [utf8PercentEncodeCharList, utf8PercentEncodeBytes, List.mem_flatMap, not_exists, not_and]
  intro b hb hmem
  simp only [utf8PercentEncodeByte] at hmem
  cases hset : inPathEncodeSet (Char.ofNat b.toNat)
  · rw [hset] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmem
    have hb_valid : b.toNat < 0xD800 := by have := b.toNat_lt; omega
    have hbnat : b.toNat = 0x2F := by
      have hnat := congrArg Char.toNat hmem
      rw [char_ofNat_toNat_lt (Or.inl hb_valid)] at hnat
      have : ('/').toNat = 0x2F := rfl; omega
    have hcp7f : c.toNat ≤ 0x7F := by
      by_cases h1 : c.toNat ≤ 0x7F
      · exact h1
      · simp only [utf8EncodeCharList, h1, ↓reduceIte] at hb
        by_cases h2 : c.toNat ≤ 0x7FF
        · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> rw [uint8_ofNat_toNat] at hbnat <;> omega
        · simp only [h2, ↓reduceIte] at hb
          by_cases h3 : c.toNat ≤ 0xFFFF
          · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl <;> rw [uint8_ofNat_toNat] at hbnat <;> omega
          · have hvalid := char_toNat_valid c
            have hcp_lt : c.toNat < 1114112 := by omega
            simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl <;> rw [uint8_ofNat_toNat] at hbnat <;> omega
    simp only [utf8EncodeCharList, hcp7f, ↓reduceIte, List.mem_singleton] at hb
    subst hb
    rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at hbnat
    exact hc (Char.toNat_inj.mp (by rw [hbnat]; rfl))
  · rw [hset] at hmem
    simp only [↓reduceIte] at hmem
    exact percentEncodeByteList_no_slash b hmem

theorem utf8PercentEncodeList_inPath_no_slash {cs : List Char} (h : '/' ∉ cs) :
    '/' ∉ utf8PercentEncodeList inPathEncodeSet cs := by
  induction cs with
  | nil => simp [utf8PercentEncodeList, utf8EncodeList, utf8PercentEncodeBytes]
  | cons x xs ih =>
      rw [utf8PercentEncodeList_cons, List.mem_append, not_or]
      refine ⟨utf8PercentEncodeCharList_inPath_no_slash (fun hx => h (by simp [hx])),
        ih (fun hx => h (by simp [hx]))⟩

theorem utf8PercentEncodeChar_urlUnit_pct (set : Char → Bool)
    (hPct : set '%' = false) (h1 h2 : Char)
    (hh1 : isASCIIHexDigit h1 = true) (hh2 : isASCIIHexDigit h2 = true)
    (hNoHex : ∀ c : Char, isASCIIHexDigit c = true → set c = false) :
    utf8PercentEncodeList set ['%', h1, h2] = ['%', h1, h2] := by
  have hhexASCII : ∀ c : Char, isASCIIHexDigit c = true → c.toNat ≤ 0x7F := by
    intro c hc
    simp only [isASCIIHexDigit, Infra.isASCIIHexDigit, Infra.isASCIIUpperHexDigit,
      Infra.isASCIILowerHexDigit, Infra.isASCIIDigit, Bikeshed2Lean.CharLike.toNat_char,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  have hc1 : h1.toNat ≤ 0x7F := hhexASCII h1 hh1
  have hc2 : h2.toNat ≤ 0x7F := hhexASCII h2 hh2
  have hs1 := hNoHex h1 hh1
  have hs2 := hNoHex h2 hh2
  have hpct_nat : ('%').toNat ≤ 0x7F := by decide
  simp only [utf8PercentEncodeList, utf8EncodeList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    utf8EncodeCharList, hpct_nat, hc1, hc2, ↓reduceIte, utf8PercentEncodeBytes,
    List.cons_append, List.nil_append, utf8PercentEncodeByte]
  rw [show Char.ofNat (UInt8.ofNat ('%').toNat).toNat = '%' from rfl,
      char_ofNat_uint8_toNat hc1, char_ofNat_uint8_toNat hc2, hPct, hs1, hs2]
  simp

theorem utf8PercentEncodeChar_ascii_unencoded {set : Char → Bool} {c : Char}
    (hc : isASCII c = true) (hnot : set c = false) :
    utf8PercentEncodeCharList set c = [c] := by
  have hle : c.toNat ≤ 0x7F := by
    simp only [isASCII, Infra.isASCIICodePoint, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2
  simp only [utf8PercentEncodeCharList, utf8EncodeCharList, hle, ↓reduceIte,
    utf8PercentEncodeBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    utf8PercentEncodeByte, char_ofNat_uint8_toNat hle, hnot, Bool.false_eq_true]

/-- Re-exported from `Encoding` (zero duplicated UTF-8 proofs). -/
abbrev utf8EncodeCharList_returns_valid_utf8_byte_ranges := Encoding.utf8EncodeCharList_returns_valid_utf8_byte_ranges

/-! ## Percent-Decode Round-Trip Lemmas -/

private theorem isASCIIHexByte_false_of_ge80 : ∀ b : UInt8, b ≥ 0x80 → isASCIIHexByte b = false := by
  decide

private theorem ne_0x25_of_ge80 : ∀ b : UInt8, b ≥ 0x80 → b ≠ 0x25 := by
  decide

private theorem percentDecodeBytesClean_nil : percentDecodeBytesClean [] = [] := rfl

private theorem percentDecodeBytesClean_cons_nonpct {b : UInt8} (hb : b ≠ 0x25) (rest : List UInt8) :
    percentDecodeBytesClean (b :: rest) = b :: percentDecodeBytesClean rest := by
  have hbeq : (b == 0x25) = false := by
    cases h : b == 0x25
    · rfl
    · exact False.elim (hb (eq_of_beq h))
  cases rest with
  | nil => rfl
  | cons b1 bs1 =>
      cases bs1 with
      | nil => rfl
      | cons b2 bs2 =>
          simp [percentDecodeBytesClean, hbeq]

private theorem percentDecodeBytesClean_cons_pct_no_hex (rest : List UInt8)
    (h : match rest with | b1 :: b2 :: _ => (isASCIIHexByte b1 && isASCIIHexByte b2) = false | _ => True) :
    percentDecodeBytesClean (0x25 :: rest) = 0x25 :: percentDecodeBytesClean rest := by
  cases rest with
  | nil => rfl
  | cons b1 bs1 =>
      cases bs1 with
      | nil => simp [percentDecodeBytesClean]
      | cons b2 bs2 =>
          simp only at h
          simp only [percentDecodeBytesClean, beq_self_eq_true, Bool.true_and,
            isDecodedHexByte_eq_isASCIIHexByte, h, Bool.false_eq_true, ↓reduceIte]

private theorem isASCIIHexDigit_of_isASCIIHexByte {c : Char} (hc : c.toNat ≤ 0x7F)
    (hb : isASCIIHexByte (UInt8.ofNat c.toNat) = true) : isASCIIHexDigit c = true := by
  have hfin : ∀ n : Fin 128, isASCIIHexByte (UInt8.ofNat n.val) = true →
      (0x30 ≤ n.val ∧ n.val ≤ 0x39) ∨ (0x41 ≤ n.val ∧ n.val ≤ 0x46) ∨ (0x61 ≤ n.val ∧ n.val ≤ 0x66) := by
    decide
  have h := hfin ⟨c.toNat, by omega⟩ hb
  simp only [isASCIIHexDigit, Infra.isASCIIHexDigit, Infra.isASCIIUpperHexDigit,
    Infra.isASCIILowerHexDigit, Infra.isASCIIDigit, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  rcases h with h1 | h2 | h3
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr (Or.inr h3)

theorem percentDecodeBytesClean_utf8EncodeList_of_no_pct {cs : List Char}
    (hno : hasPercentEncodedByteList cs = false) :
    percentDecodeBytesClean (utf8EncodeList cs) = utf8EncodeList cs := by
  induction cs with
  | nil => exact percentDecodeBytesClean_nil
  | cons c rest ih =>
      by_cases hpct : c = '%'
      · subst hpct
        have hrest_no : hasPercentEncodedByteList rest = false := by
          simp only [hasPercentEncodedByteList, Bikeshed2Lean.hasPairMatching, beq_self_eq_true, ↓reduceIte] at hno
          cases rest with
          | nil => rfl
          | cons x xs =>
              cases xs with
              | nil => exact hno
              | cons y ys =>
                  simp only at hno
                  split at hno
                  · cases hno
                  · exact hno
        have hih := ih hrest_no
        simp only [utf8EncodeList, List.flatMap_cons, utf8EncodeCharList]
        have hle : ('%').toNat ≤ 0x7F := by decide
        simp only [hle, ↓reduceIte, List.singleton_append]
        rw [show UInt8.ofNat ('%').toNat = (0x25 : UInt8) from rfl]
        cases rest with
        | nil =>
            rw [percentDecodeBytesClean_cons_pct_no_hex _ trivial]
            simp [percentDecodeBytesClean_nil]
        | cons x xs =>
            cases xs with
            | nil =>
                have hx := utf8EncodeCharList_returns_valid_utf8_byte_ranges x
                by_cases hx7f : x.toNat ≤ 0x7F
                · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hx.2.1 hx7f]
                  rw [percentDecodeBytesClean_cons_pct_no_hex _ trivial]
                  by_cases hxpct : UInt8.ofNat x.toNat = 0x25
                  · rw [hxpct, percentDecodeBytesClean_cons_pct_no_hex _ trivial, percentDecodeBytesClean_nil]
                  · rw [percentDecodeBytesClean_cons_nonpct hxpct, percentDecodeBytesClean_nil]
                · have hge := hx.2.2 (by omega)
                  cases hxbytes : utf8EncodeCharList x with
                  | nil => exact False.elim (hx.1 hxbytes)
                  | cons b0 bs0 =>
                      cases bs0 with
                      | nil =>
                          simp only [utf8EncodeList, List.flatMap_cons, List.flatMap_nil, List.append_nil, hxbytes] at hih ⊢
                          rw [percentDecodeBytesClean_cons_pct_no_hex _ trivial, hih]
                      | cons b1 bs1 =>
                          have hb0 : b0 ≥ 0x80 := hge b0 (by rw [hxbytes]; simp)
                          have hnothex : isASCIIHexByte b0 = false := isASCIIHexByte_false_of_ge80 b0 hb0
                          simp only [utf8EncodeList, List.flatMap_cons, List.flatMap_nil, List.append_nil, hxbytes] at hih ⊢
                          rw [percentDecodeBytesClean_cons_pct_no_hex _ (by simp [hnothex]), hih]
            | cons y ys =>
                have hno_xy : ¬ (isASCIIHexDigit x = true ∧ isASCIIHexDigit y = true) := by
                  intro ⟨hx, hy⟩
                  simp [hasPercentEncodedByteList, Bikeshed2Lean.hasPairMatching, hx, hy] at hno
                have hx := utf8EncodeCharList_returns_valid_utf8_byte_ranges x
                have hy := utf8EncodeCharList_returns_valid_utf8_byte_ranges y
                by_cases hx7f : x.toNat ≤ 0x7F
                · by_cases hy7f : y.toNat ≤ 0x7F
                  · have hnothex : (isASCIIHexByte (UInt8.ofNat x.toNat) && isASCIIHexByte (UInt8.ofNat y.toNat)) = false := by
                      cases hbx : isASCIIHexByte (UInt8.ofNat x.toNat)
                      · simp
                      · cases hby : isASCIIHexByte (UInt8.ofNat y.toNat)
                        · simp
                        · exfalso
                          exact hno_xy ⟨isASCIIHexDigit_of_isASCIIHexByte hx7f hbx, isASCIIHexDigit_of_isASCIIHexByte hy7f hby⟩
                    have hrest_eq : utf8EncodeList (x :: y :: ys) = UInt8.ofNat x.toNat :: UInt8.ofNat y.toNat :: utf8EncodeList ys := by
                      simp [utf8EncodeList, hx.2.1 hx7f, hy.2.1 hy7f]
                    rw [show List.flatMap utf8EncodeCharList (x :: y :: ys) = utf8EncodeList (x :: y :: ys) from rfl, hrest_eq]
                    rw [percentDecodeBytesClean_cons_pct_no_hex _ hnothex, ← hrest_eq, hih]
                  · have hge := hy.2.2 (by omega)
                    cases hybytes : utf8EncodeCharList y with
                    | nil => exact False.elim (hy.1 hybytes)
                    | cons by0 bys =>
                        have hby0 : by0 ≥ 0x80 := hge by0 (by rw [hybytes]; simp)
                        have hnothex : isASCIIHexByte by0 = false := isASCIIHexByte_false_of_ge80 by0 hby0
                        have hrest_eq : utf8EncodeList (x :: y :: ys) = UInt8.ofNat x.toNat :: by0 :: (bys ++ utf8EncodeList ys) := by
                          simp [utf8EncodeList, hx.2.1 hx7f, hybytes]
                        rw [show List.flatMap utf8EncodeCharList (x :: y :: ys) = utf8EncodeList (x :: y :: ys) from rfl, hrest_eq]
                        rw [percentDecodeBytesClean_cons_pct_no_hex _ (by simp [hnothex]), ← hrest_eq, hih]
                · have hge := hx.2.2 (by omega)
                  cases hxbytes : utf8EncodeCharList x with
                  | nil => exact False.elim (hx.1 hxbytes)
                  | cons bx0 bxs =>
                      have hbx0 : bx0 ≥ 0x80 := hge bx0 (by rw [hxbytes]; simp)
                      have hnothex : isASCIIHexByte bx0 = false := isASCIIHexByte_false_of_ge80 bx0 hbx0
                      have hy_ne : utf8EncodeList (y :: ys) ≠ [] := by
                        simp only [utf8EncodeList, List.flatMap_cons]
                        intro heq
                        exact hy.1 (List.append_eq_nil_iff.mp heq).1
                      cases htail : (bxs ++ utf8EncodeList (y :: ys)) with
                      | nil =>
                          exact False.elim (hy_ne (List.append_eq_nil_iff.mp htail).2)
                      | cons b1 bs1 =>
                          have hrest_eq : utf8EncodeList (x :: y :: ys) = bx0 :: b1 :: bs1 := by
                            simp only [utf8EncodeList, List.flatMap_cons, hxbytes, List.cons_append]
                            rw [← show utf8EncodeList (y :: ys) = utf8EncodeCharList y ++ List.flatMap utf8EncodeCharList ys from rfl, htail]
                          rw [show List.flatMap utf8EncodeCharList (x :: y :: ys) = utf8EncodeList (x :: y :: ys) from rfl, hrest_eq]
                          rw [percentDecodeBytesClean_cons_pct_no_hex _ (by simp [hnothex]), ← hrest_eq, hih]
      · have hrest_no : hasPercentEncodedByteList rest = false := by
          have hbeq : (c == '%') = false := by
            cases h : c == '%'
            · rfl
            · exact False.elim (hpct (eq_of_beq h))
          simpa [hasPercentEncodedByteList, Bikeshed2Lean.hasPairMatching, hbeq] using hno
        have hih := ih hrest_no
        have hc := utf8EncodeCharList_returns_valid_utf8_byte_ranges c
        by_cases hc7f : c.toNat ≤ 0x7F
        · have hbne : UInt8.ofNat c.toNat ≠ 0x25 := by
            intro hEq
            have h0 : (UInt8.ofNat c.toNat).toNat = 0x25 := congrArg UInt8.toNat hEq
            rw [uint8_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at h0
            exact hpct (Char.toNat_inj.mp (by rw [h0]; rfl))
          simp only [utf8EncodeList, List.flatMap_cons, hc.2.1 hc7f, List.singleton_append]
          rw [percentDecodeBytesClean_cons_nonpct hbne, show List.flatMap utf8EncodeCharList rest = utf8EncodeList rest from rfl, hih]
        · have hge := hc.2.2 (by omega)
          have hstep : ∀ (bs : List UInt8), (∀ b ∈ bs, b ≥ 0x80) →
              percentDecodeBytesClean (bs ++ utf8EncodeList rest) = bs ++ percentDecodeBytesClean (utf8EncodeList rest) := by
            intro bs hbs
            induction bs with
            | nil => rfl
            | cons b bs' ihb =>
                have hb80 : b ≥ 0x80 := hbs b (by simp)
                have hne : b ≠ 0x25 := ne_0x25_of_ge80 b hb80
                simp only [List.cons_append]
                rw [percentDecodeBytesClean_cons_nonpct hne, ihb (fun z hz => hbs z (by simp [hz]))]
          simp only [utf8EncodeList, List.flatMap_cons]
          rw [show List.flatMap utf8EncodeCharList rest = utf8EncodeList rest from rfl,
              hstep (utf8EncodeCharList c) hge, hih]

end

end URL.Proofs
