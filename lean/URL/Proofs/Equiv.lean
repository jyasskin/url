module

public import URL.Proofs.Invariants

/-!
# URL Grammar ↔ Basic URL Parser Equivalence (`url/url.bs:2074-3148`)

Proves:
1. `ValidURLDerivation.unambiguous`: canonical uniqueness of `ValidURLDerivation uts.toUTS46Oracle base`
   for any `renderURLGrammar` string (`d₁.render = d₂.render → d₁ = d₂`).
2. `phasedParser_patched_sound` & `phasedParser_patched_complete`: bidirectional soundness,
   completeness, and component alignment between `phasedParser_patched` and
   `ValidURLDerivation` + `evalURLGrammar` for any `base` satisfying `∀ b, base = some b → URLInvariant b`.
3. `basicURLParser_patched_sound`, `basicURLParser_patched_complete`,
   `basicURLParser_patched_zero_errors_iff`, and `basicURLParser_patched_unique_derivation`
   via `basicURLParserWith_eq_phasedParserWith`.
-/

namespace URL.Proofs

open URL

@[expose] public section

/-! ## Section 1: Character, URL-Unit, & Host Structural Helpers -/

private theorem beq_false_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false :=
  Bool.eq_false_iff.mpr (fun heq => h (eq_of_beq heq))

private theorem string_ext_list {a b : String} (h : a.toList = b.toList) : a = b :=
  String.ext h

private theorem list_take2_eq_cons_cons {α : Type} {xs : List α} {a b : α}
    (h : xs.take 2 = [a, b]) : ∃ rest, xs = a :: b :: rest := by
  cases xs with
  | nil => simp at h
  | cons x xs' =>
      cases xs' with
      | nil => simp at h
      | cons y ys =>
          simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at h
          rcases h with ⟨rfl, rfl, _⟩
          exact ⟨ys, rfl⟩

private theorem splitOnChar_none_local (sep : Char) (xs : List Char) (h : ∀ c ∈ xs, c ≠ sep) :
    splitOnChar sep xs = [xs] := by
  induction xs with
  | nil => simp [splitOnChar]
  | cons x xs ih =>
      have hx : x ≠ sep := h x (by simp)
      have hxs : ∀ c ∈ xs, c ≠ sep := fun c hc => h c (by simp [hc])
      simp [splitOnChar, beq_false_of_ne hx, ih hxs]

private theorem isASCIIHexDigit_not_c0OrSpace {c : Char} (h : isASCIIHexDigit c = true) :
    isC0OrSpace c = false := by
  have hb := isASCIIHexDigit_bounds h
  have hle : c.toNat ≤ 0x7F := by simpa [isASCII, Infra.isASCIICodePoint] using hb.1
  have hfin : ∀ n : Fin 128, isASCIIHexDigit (Char.ofNat n.val) = true →
      isC0OrSpace (Char.ofNat n.val) = false := by decide
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  simpa [hc] using hfin ⟨c.toNat, by omega⟩ (by simpa [hc] using h)

private theorem isASCIIHexDigit_isURLCodePoint {c : Char} (h : isASCIIHexDigit c = true) :
    isURLCodePoint c = true := by
  have hb := isASCIIHexDigit_bounds h
  have hle : c.toNat ≤ 0x7F := by simpa [isASCII, Infra.isASCIICodePoint] using hb.1
  have hfin : ∀ n : Fin 128, isASCIIHexDigit (Char.ofNat n.val) = true →
      isURLCodePoint (Char.ofNat n.val) = true := by decide
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  simpa [hc] using hfin ⟨c.toNat, by omega⟩ (by simpa [hc] using h)

private theorem isASCIIHexDigit_no_delim {c : Char} (h : isASCIIHexDigit c = true) :
    c ≠ '%' ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ ':' ∧ c ≠ '@' ∧
    c ≠ '[' ∧ c ≠ ']' ∧ c ≠ '|' := by
  have hb := isASCIIHexDigit_bounds h
  have hle : c.toNat ≤ 0x7F := by simpa [isASCII, Infra.isASCIICodePoint] using hb.1
  have hfin : ∀ n : Fin 128, isASCIIHexDigit (Char.ofNat n.val) = true →
      Char.ofNat n.val ≠ '/' ∧ Char.ofNat n.val ≠ '\\' ∧ Char.ofNat n.val ≠ '?' ∧
      Char.ofNat n.val ≠ '#' ∧ Char.ofNat n.val ≠ '@' ∧ Char.ofNat n.val ≠ '|' := by decide
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  have hp := hfin ⟨c.toNat, by omega⟩ (by simpa [hc] using h)
  rw [hc] at hp
  exact ⟨hb.2.2.2.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hb.2.1, hp.2.2.2.2.1,
    hb.2.2.2.1, hb.2.2.2.2.1, hp.2.2.2.2.2⟩

private theorem isURLCodePoint_props {c : Char} (h : isURLCodePoint c = true) :
    isC0OrSpace c = false ∧ c ≠ '%' ∧ c ≠ '\\' ∧ c ≠ '#' ∧ c ≠ '|' := by
  by_cases ha : c.toNat ≤ 0x7F
  · have hfin : ∀ n : Fin 128, isURLCodePoint (Char.ofNat n.val) = true →
        isC0OrSpace (Char.ofNat n.val) = false ∧ Char.ofNat n.val ≠ '%' ∧
        Char.ofNat n.val ≠ '\\' ∧ Char.ofNat n.val ≠ '#' ∧ Char.ofNat n.val ≠ '|' := by
      decide
    have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
    have hp := hfin ⟨c.toNat, by omega⟩ (by simpa [hc] using h)
    rwa [hc] at hp
  · have hnc0 : isC0OrSpace c = false := by
      simp only [isC0OrSpace, Infra.isC0ControlOrSpace, Infra.isC0Control,
        Bikeshed2Lean.CharLike.toNat_char, Bool.or_eq_false_iff,
        Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      exact ⟨Or.inr (by omega), by omega⟩
    have h1 : c ≠ '%' := fun he => by subst he; revert ha; decide
    have h2 : c ≠ '\\' := fun he => by subst he; revert ha; decide
    have h3 : c ≠ '#' := fun he => by subst he; revert ha; decide
    have h4 : c ≠ '|' := fun he => by subst he; revert ha; decide
    exact ⟨hnc0, h1, h2, h3, h4⟩

private theorem isASCIITabOrNewline_imp_c0OrSpace {c : Char}
    (h : isASCIITabOrNewline c = true) : isC0OrSpace c = true := by
  simp only [isASCIITabOrNewline, Infra.isASCIITabOrNewline, Bikeshed2Lean.CharLike.toNat_char,
    Bool.or_eq_true, beq_iff_eq] at h
  simp only [isC0OrSpace, Infra.isC0ControlOrSpace, Infra.isC0Control,
    Bikeshed2Lean.CharLike.toNat_char, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  left; omega

private theorem isURLSchemeString_chars {s : String} (h : isURLSchemeString s = true) :
    s ≠ "" ∧
    (∃ c0 rest, s.toList = c0 :: rest ∧ isASCIIAlpha c0 = true ∧ ∀ x ∈ rest, isSchemeContChar x = true) ∧
    (∀ c ∈ s.toList, isC0OrSpace c = false ∧ c ≠ ':' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '/' ∧ c ≠ '\\') := by
  cases hcs : s.toList with
  | nil => simp [isURLSchemeString, hcs] at h
  | cons c0 rest =>
      simp only [isURLSchemeString, hcs, Bool.and_eq_true, List.all_eq_true] at h
      have hne : s ≠ "" := fun he => by subst he; simp at hcs
      have hc0_p : isC0OrSpace c0 = false ∧ c0 ≠ ':' ∧ c0 ≠ '?' ∧ c0 ≠ '#' ∧ c0 ≠ '/' ∧ c0 ≠ '\\' := by
        have hfin : ∀ n : Fin 128, isASCIIAlpha (Char.ofNat n.val) = true →
            isC0OrSpace (Char.ofNat n.val) = false ∧ Char.ofNat n.val ≠ ':' ∧
            Char.ofNat n.val ≠ '?' ∧ Char.ofNat n.val ≠ '#' ∧
            Char.ofNat n.val ≠ '/' ∧ Char.ofNat n.val ≠ '\\' := by
          decide
        have ha : c0.toNat ≤ 0x7F := by
          have h1 := h.1
          simp only [Infra.isASCIIAlpha, Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha,
            Bikeshed2Lean.CharLike.toNat_char, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1; omega
        have hp := hfin ⟨c0.toNat, by omega⟩ (by simpa [Char.ofNat_toNat c0] using h.1)
        rwa [Char.ofNat_toNat c0] at hp
      have hrest_p : ∀ x ∈ rest, isSchemeContChar x = true ∧
          isC0OrSpace x = false ∧ x ≠ ':' ∧ x ≠ '?' ∧ x ≠ '#' ∧ x ≠ '/' ∧ x ≠ '\\' := by
        intro x hx
        have hsc : isSchemeContChar x = true := h.2 x hx
        have ha : x.toNat ≤ 0x7F := by
          simp only [isSchemeContChar, Infra.isASCIIAlphanumeric, Infra.isASCIIAlpha,
            Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha, Infra.isASCIIDigit,
            Bikeshed2Lean.CharLike.toNat_char,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsc
          rcases hsc with ((((h1 | (h1 | h1)) | rfl) | rfl) | rfl) <;> first | omega | decide
        have hfin : ∀ n : Fin 128, isSchemeContChar (Char.ofNat n.val) = true →
            isC0OrSpace (Char.ofNat n.val) = false ∧ Char.ofNat n.val ≠ ':' ∧
            Char.ofNat n.val ≠ '?' ∧ Char.ofNat n.val ≠ '#' ∧
            Char.ofNat n.val ≠ '/' ∧ Char.ofNat n.val ≠ '\\' := by
          decide
        have hp := hfin ⟨x.toNat, by omega⟩ (by simpa [Char.ofNat_toNat x] using hsc)
        rw [Char.ofNat_toNat x] at hp
        exact ⟨hsc, hp⟩
      refine ⟨hne, ⟨c0, rest, rfl, h.1, fun x hx => (hrest_p x hx).1⟩, fun c hc => ?_⟩
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hx
      · exact hc0_p
      · exact (hrest_p c hx).2

private theorem validURLScheme_chars_split (s : ValidURLScheme) (tail : List Char) :
    scanSchemePrefixList (s.raw.toList ++ ':' :: tail) = some (s.lower, tail) := by
  rcases (isURLSchemeString_chars s.valid).2.1 with ⟨c0, rest, hcs, hc0, hrest⟩
  have hsp : splitFirstChar (fun c => !isSchemeContChar c) (rest ++ ':' :: tail) =
      (rest, some (':', tail)) := by
    apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
    refine ⟨rfl, (fun x hx => by simp [hrest x hx]), rfl⟩
  rw [hcs, List.cons_append]
  simp [scanSchemePrefixList, hc0, hsp, ValidURLScheme.lower, asciiLowercase, Infra.asciiLowercase, hcs]

private theorem validURLPort_chars (p : ValidURLPort) :
    ∀ c ∈ p.raw.toList, isASCIIDigit c = true ∧
      isC0OrSpace c = false ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' := by
  have hv := p.valid
  simp only [isValidPortString, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.all_eq_true] at hv
  intro c hc
  rcases hv with hnil | ⟨hdig, _⟩
  · simp [hnil] at hc
  · have hdc := hdig c hc
    have ha : c.toNat ≤ 0x7F := by
      simp only [isASCIIDigit, Infra.isASCIIDigit, Bikeshed2Lean.CharLike.toNat_char,
        Bool.and_eq_true, decide_eq_true_eq] at hdc; omega
    have hfin : ∀ n : Fin 128, isASCIIDigit (Char.ofNat n.val) = true →
        isC0OrSpace (Char.ofNat n.val) = false ∧ Char.ofNat n.val ≠ '/' ∧
        Char.ofNat n.val ≠ '\\' ∧ Char.ofNat n.val ≠ '?' ∧ Char.ofNat n.val ≠ '#' := by
      decide
    have hp := hfin ⟨c.toNat, by omega⟩ (by simpa [Char.ofNat_toNat c] using hdc)
    rw [Char.ofNat_toNat c] at hp
    exact ⟨hdc, hp⟩

private theorem validURLUnits_chars {excluded : Char → Bool} (u : ValidURLUnits excluded) :
    ∀ c ∈ u.renderList,
      isC0OrSpace c = false ∧ c ≠ '\\' ∧ c ≠ '#' ∧ c ≠ '|' ∧ excluded c = false := by
  intro c hc
  simp only [ValidURLUnits.renderList, renderURLUnitsList, List.mem_flatMap] at hc
  rcases hc with ⟨unit, hmem, hcu⟩
  have hv := u.valid unit hmem
  cases unit with
  | cp x =>
      simp only [URLUnit.renderList, List.mem_singleton] at hcu
      subst hcu
      simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hv
      have hp := isURLCodePoint_props hv.1
      exact ⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hv.2⟩
  | pct h1 h2 =>
      simp only [URLUnit.renderList, List.mem_cons, List.not_mem_nil, or_false] at hcu
      simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hv
      have hc1 := isASCIIHexDigit_not_c0OrSpace hv.1.1.1.1
      rcases isASCIIHexDigit_no_delim hv.1.1.1.1 with ⟨_, _, h1bs, _, h1ha, _, _, _, _, h1pi⟩
      have hc2 := isASCIIHexDigit_not_c0OrSpace hv.1.1.1.2
      rcases isASCIIHexDigit_no_delim hv.1.1.1.2 with ⟨_, _, h2bs, _, h2ha, _, _, _, _, h2pi⟩
      rcases hcu with rfl | rfl | rfl
      · exact ⟨by decide, by decide, by decide, by decide, hv.1.1.2⟩
      · exact ⟨hc1, h1bs, h1ha, h1pi, hv.1.2⟩
      · exact ⟨hc2, h2bs, h2ha, h2pi, hv.2⟩

private theorem validURLUnits_chars_str {excluded : Char → Bool} (u : ValidURLUnits excluded) :
    ∀ c ∈ u.render.toList,
      isC0OrSpace c = false ∧ c ≠ '\\' ∧ c ≠ '#' ∧ c ≠ '|' ∧ excluded c = false := by
  intro c hc
  exact validURLUnits_chars u c (by simpa [ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits] using hc)

private theorem validURLPathSegment_chars (s : ValidURLPathSegment) :
    ∀ c ∈ s.renderList,
      isC0OrSpace c = false ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '|' := by
  intro c hc
  have h := validURLUnits_chars s c hc
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  exact ⟨h.1, h.2.2.2.2.1, h.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

private theorem validOpaquePath_chars (op : ValidOpaquePath) :
    (∀ c ∈ op.render.toList,
      isC0OrSpace c = false ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '|') ∧
    op.render.toList.head? ≠ some '/' := by
  constructor
  · intro c hc
    have h := validURLUnits_chars_str op.body c (by simpa [ValidOpaquePath.render] using hc)
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    exact ⟨h.1, h.2.1, h.2.2.2.2, h.2.2.1, h.2.2.2.1⟩
  · have hhead := op.headNotSlash
    cases hus : op.body.units with
    | nil => simp [ValidOpaquePath.render, ValidURLUnits.render, renderURLUnits, renderURLUnitsList, hus]
    | cons u rest =>
        cases u with
        | cp c =>
            simp only [ValidOpaquePath.render, ValidURLUnits.render, renderURLUnits,
              renderURLUnitsList, hus, List.flatMap_cons, URLUnit.renderList, List.cons_append,
              List.nil_append, String.toList_ofList, List.head?_cons, ne_eq, Option.some.injEq]
            intro he; subst he; exact hhead (by simp [hus])
        | pct h1 h2 =>
            simp [ValidOpaquePath.render, ValidURLUnits.render, renderURLUnits,
              renderURLUnitsList, hus, URLUnit.renderList]

private theorem mem_intercalate_elem {α : Type} (sep : α) (xs : List (List α)) (a : α) :
    a ∈ List.intercalate [sep] xs → (∃ seg ∈ xs, a ∈ seg) ∨ a = sep := by
  induction xs with
  | nil => simp [List.intercalate]
  | cons x rest ih =>
      cases rest with
      | nil =>
          simp only [List.intercalate_singleton]
          intro ha; exact Or.inl ⟨x, List.mem_cons_self, ha⟩
      | cons y ys =>
          rw [List.intercalate_cons_of_ne_nil (List.cons_ne_nil y ys)]
          simp only [List.mem_append, List.mem_singleton]
          rintro ((hx | rfl) | hr)
          · exact Or.inl ⟨x, List.mem_cons_self, hx⟩
          · exact Or.inr rfl
          · rcases ih hr with ⟨seg, hseg, ha⟩ | rfl
            · exact Or.inl ⟨seg, List.mem_cons_of_mem _ hseg, ha⟩
            · exact Or.inr rfl

private theorem validPathAbsolute_chars (p : ValidPathAbsolute) :
    p.render.toList.head? = some '/' ∧
    ∀ c ∈ p.render.toList, isC0OrSpace c = false ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' := by
  have hrl : p.render.toList = '/' :: List.intercalate ['/'] (p.segs.map (·.renderList)) := by
    simp [ValidPathAbsolute.render, ValidPathAbsolute.renderList]
  rw [hrl]
  refine ⟨rfl, fun c hc => ?_⟩
  rcases List.mem_cons.mp hc with rfl | hc'
  · decide
  · rcases mem_intercalate_elem '/' (p.segs.map (·.renderList)) c hc' with ⟨seg, hseg, hcs⟩ | rfl
    · rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      have hp := validURLPathSegment_chars s c hcs
      exact ⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
    · decide

private theorem validPathAbsoluteNonAuth_chars (pa : ValidPathAbsoluteNonAuthority) :
    (∃ rest, pa.render.toList = '/' :: rest ∧ rest.head? ≠ some '/') ∧
    ∀ c ∈ pa.render.toList, isC0OrSpace c = false ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' := by
  have hbase := validPathAbsolute_chars pa.path
  refine ⟨?_, hbase.2⟩
  have hrl : pa.render.toList = '/' :: List.intercalate ['/'] (pa.path.segs.map (·.renderList)) := by
    simp [ValidPathAbsoluteNonAuthority.render, ValidPathAbsolute.render, ValidPathAbsolute.renderList]
  refine ⟨List.intercalate ['/'] (pa.path.segs.map (·.renderList)), hrl, ?_⟩
  have hnds := pa.notDoubleSlash
  cases hsegs : pa.path.segs with
  | nil => exact False.elim (pa.path.nonEmpty hsegs)
  | cons s0 rest =>
      cases rest with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.intercalate_singleton]
          cases hs0 : s0.renderList with
          | nil => simp
          | cons c0 _ =>
              have hp := validURLPathSegment_chars s0 c0 (by rw [hs0]; simp)
              simp [hp.2.1]
      | cons s1 rs =>
          simp only [hsegs] at hnds
          rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp)]
          cases hs0 : s0.renderList with
          | nil =>
              exfalso
              cases hu : s0.units with
              | nil => exact hnds hu
              | cons u _ =>
                  cases u <;> simp [ValidURLUnits.renderList, renderURLUnitsList, hu, URLUnit.renderList] at hs0
          | cons c0 _ =>
              have hp := validURLPathSegment_chars s0 c0 (by rw [hs0]; simp)
              simp [hp.2.1]

private theorem validPathRelative_chars (pr : ValidPathRelative) :
    pr.render.toList.head? ≠ some '/' ∧
    ∀ c ∈ pr.render.toList, isC0OrSpace c = false ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '|' := by
  rcases pr with ⟨segs, hne, hns⟩
  have hrl : (ValidPathRelative.mk segs hne hns).render.toList =
      List.intercalate ['/'] (segs.map (·.renderList)) := by
    simp [ValidPathRelative.render, ValidPathRelative.renderList]
  constructor
  · rw [hrl]
    cases segs with
    | nil => exact False.elim (hne rfl)
    | cons s0 rest =>
        cases rest with
        | nil =>
            simp only [List.map_cons, List.map_nil, List.intercalate_singleton]
            cases hs0 : s0.renderList with
            | nil => simp
            | cons c0 _ =>
                have hp := validURLPathSegment_chars s0 c0 (by rw [hs0]; simp)
                simp [hp.2.1]
        | cons s1 rs =>
            dsimp only at hns
            rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp)]
            cases hs0 : s0.renderList with
            | nil =>
                exfalso
                cases hu : s0.units with
                | nil => exact hns hu
                | cons u _ =>
                    cases u <;> simp [ValidURLUnits.renderList, renderURLUnitsList, hu, URLUnit.renderList] at hs0
            | cons c0 _ =>
                have hp := validURLPathSegment_chars s0 c0 (by rw [hs0]; simp)
                simp [hp.2.1]
  · intro c hc
    rw [hrl] at hc
    rcases mem_intercalate_elem '/' (segs.map (·.renderList)) c hc with ⟨seg, hseg, hcs⟩ | rfl
    · rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      have hp := validURLPathSegment_chars s c hcs
      exact ⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
    · decide

private theorem validIPv6Derivation_chars (v6 : ValidIPv6Derivation) :
    ∀ c ∈ v6.render.toList,
      isC0OrSpace c = false ∧
      c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@' ∧ c ≠ '[' ∧ c ≠ ']' ∧ c ≠ '|' := by
  have piece_chars : ∀ (p : ValidIPv6Piece), ∀ c ∈ p.chars, isASCIIHexDigit c = true :=
    fun p c hc => List.all_eq_true.mp (isValidIPv6PieceList_props p.valid).2.2.1 c hc
  have pieces_chars : ∀ (ps : ValidIPv6PiecesDerivation), ∀ c ∈ ps.renderList,
      isASCIIHexDigit c = true ∨ c = ':' := by
    intro ps c hc
    unfold ValidIPv6PiecesDerivation.renderList at hc
    rcases mem_intercalate_elem ':' (ps.pieces.map (·.chars)) c hc with ⟨seg, hseg, hcs⟩ | rfl
    · rw [List.mem_map] at hseg
      rcases hseg with ⟨p, _, rfl⟩
      exact Or.inl (piece_chars p c hcs)
    · exact Or.inr rfl
  have ipv4_chars : ∀ (v4 : ValidIPv4Derivation), ∀ c ∈ v4.renderList,
      isASCIIDigit c = true ∨ c = '.' := by
    intro v4 c hc
    unfold ValidIPv4Derivation.renderList at hc
    rcases mem_intercalate_elem '.' [v4.p1.chars, v4.p2.chars, v4.p3.chars, v4.p4.chars] c hc with
      ⟨seg, hseg, hcs⟩ | rfl
    · have hv : isValidIPv4PartList seg = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
        rcases hseg with rfl | rfl | rfl | rfl
        · exact v4.p1.valid
        · exact v4.p2.valid
        · exact v4.p3.valid
        · exact v4.p4.valid
      exact Or.inl (List.all_eq_true.mp (isValidIPv4PartList_all_digits hv).2.1 c hcs)
    · exact Or.inr rfl
  have pv4_chars : ∀ (pv4 : ValidIPv6PiecesAndIPv4Derivation), ∀ c ∈ pv4.renderList,
      isASCIIHexDigit c = true ∨ c = ':' ∨ c = '.' := by
    intro pv4 c hc
    cases pv4 with
    | ipv4Only v4 =>
        rcases ipv4_chars v4 c hc with hd | rfl
        · left; simp [isASCIIHexDigit, Infra.isASCIIHexDigit, Infra.isASCIIUpperHexDigit, hd]
        · right; right; rfl
    | piecesAndIPv4 pre v4 =>
        simp only [ValidIPv6PiecesAndIPv4Derivation.renderList, List.mem_append, List.mem_cons] at hc
        rcases hc with hp | rfl | hv
        · rcases pieces_chars pre c hp with hx | rfl
          · left; exact hx
          · right; left; rfl
        · right; left; rfl
        · rcases ipv4_chars v4 c hv with hd | rfl
          · left; simp [isASCIIHexDigit, Infra.isASCIIHexDigit, Infra.isASCIIUpperHexDigit, hd]
          · right; right; rfl
  intro c hc
  have hc' : c ∈ v6.renderList := by simpa [ValidIPv6Derivation.render] using hc
  have hclass : isASCIIHexDigit c = true ∨ c = ':' ∨ c = '.' := by
    cases v6 with
    | fullPieces ps _ =>
        rcases pieces_chars ps c hc' with hx | rfl
        · left; exact hx
        · right; left; rfl
    | fullPiecesAndIPv4 pv4 _ => exact pv4_chars pv4 c hc'
    | compressed pre post _ =>
        simp only [ValidIPv6Derivation.renderList, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hc'
        rcases hc' with (hpre | (rfl | rfl)) | hpost
        · cases pre with
          | none => simp at hpre
          | some pr =>
              rcases pieces_chars pr c hpre with hx | rfl
              · left; exact hx
              · right; left; rfl
        · right; left; rfl
        · right; left; rfl
        · cases post with
          | none => simp [IPv6CompressedTail.renderList] at hpost
          | pieces ps =>
              rcases pieces_chars ps c hpost with hx | rfl
              · left; exact hx
              · right; left; rfl
          | piecesAndIPv4 pv4 => exact pv4_chars pv4 c hpost
  rcases hclass with hx | rfl | rfl
  · have hc0 := isASCIIHexDigit_not_c0OrSpace hx
    rcases isASCIIHexDigit_no_delim hx with ⟨_, hsl, hbs, hq, hha, _, hat, hlb, hrb, hpi⟩
    exact ⟨hc0, hsl, hbs, hq, hha, hat, hlb, hrb, hpi⟩
  · decide
  · decide

private theorem isURLHostDelimiter_false_props {c : Char} (hd : isURLHostDelimiter c = false) :
    isC0OrSpace c = false ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@' ∧
    c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']' := by
  simp only [isURLHostDelimiter, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hd
  rcases hd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsl, hbs⟩, hq⟩, hha⟩, hcol⟩, hat⟩, hlb⟩, hrb⟩, _⟩, hsp⟩, _⟩, _⟩, _⟩, hc0_ctrl⟩, _⟩
  have hc0 : isC0OrSpace c = false := by
    simp only [isC0OrSpace, Infra.isC0ControlOrSpace, Bikeshed2Lean.CharLike.toNat_char,
      Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨hc0_ctrl, fun he => hsp (Char.toNat_inj.mp he)⟩
  exact ⟨hc0, hsl, hbs, hq, hha, hat, hcol, hlb, hrb⟩

private theorem validHost_props {uts : UTS46} (h : ValidHostDerivation uts.toUTS46Oracle) :
    renderHost h ≠ "" ∧
    ¬ isWindowsDriveLetter (renderHost h) ∧
    (∀ c ∈ (renderHost h).toList,
      isC0OrSpace c = false ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@') ∧
    ((¬ ∃ ps, h = .ipv6 ps) → ∀ c ∈ (renderHost h).toList, c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']') := by
  cases h with
  | domain dom =>
      have hdelim := uts.strict_no_delimiters dom.raw dom.ascii dom.strictValid
      have hne : dom.raw ≠ "" := by
        intro he
        have hst := dom.strictValid
        rw [he] at hst
        have hlow := uts.strict_ascii_eq_lower "" dom.ascii (by decide) hst
        have hval := dom.ascii.nonEmpty
        simp [Infra.asciiLowercase] at hlow
        exact hval hlow
      have hnwd : ¬ isWindowsDriveLetter dom.raw := by
        intro hwd
        unfold isWindowsDriveLetter at hwd
        cases hcs : dom.raw.toList with
        | nil => simp [hcs] at hwd
        | cons c1 rest =>
            cases rest with
            | nil => simp [hcs] at hwd
            | cons c2 tail =>
                cases tail with
                | cons _ _ => simp [hcs] at hwd
                | nil =>
                    rw [hcs] at hwd
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwd
                    have hwd1 : Infra.isASCIIAlpha c1 = true := by simpa using hwd.2.1
                    have hwd2 : c2 = ':' ∨ c2 = '|' := by simpa using hwd.2.2
                    rcases hwd2 with rfl | rfl
                    · exact (isURLHostDelimiter_false_props (hdelim ':' (by rw [hcs]; simp))).2.2.2.2.2.2.1 rfl
                    · have hasc1 : isASCII c1 = true := by
                        simp only [Infra.isASCIIAlpha, Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha,
                          isASCII, Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
                          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hwd1 ⊢
                        omega
                      have hasc : isASCIIString dom.raw = true := by
                        simp [isASCIIString, Infra.isASCIIString, hcs, hasc1,
                          show Infra.isASCIICodePoint '|' = true from by decide]
                      have hlow := uts.strict_ascii_eq_lower dom.raw dom.ascii hasc dom.strictValid
                      have hfb := uts.strict_valid dom.raw dom.ascii dom.strictValid
                      have hmem : '|' ∈ dom.ascii.val.val.toList := by
                        rw [hlow, Infra.asciiLowercase,
                          Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.StringLike.ofChars_string, hcs]
                        simp [show Infra.asciiLowerChar '|' = '|' from by decide]
                      have := hfb '|' hmem
                      cases this
      refine ⟨hne, hnwd, fun c hc => ?_, fun _ c hc => ?_⟩
      · have hp := isURLHostDelimiter_false_props (hdelim c hc)
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
      · have hp := isURLHostDelimiter_false_props (hdelim c hc)
        exact ⟨hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
  | ipv4 v4 =>
      have hne : v4.render ≠ "" := by
        intro he
        have hs := v4.split_render
        have hlist : v4.renderList = [] := by simpa [ValidIPv4Derivation.render] using congrArg String.toList he
        rw [hlist] at hs
        simp [splitOnChar] at hs
      have hnwd : ¬ isWindowsDriveLetter v4.render := by
        intro hwd
        have hno_pipe : '|' ∉ v4.render.toList := by
          intro hm
          rcases uts.strict_ipv4 v4.render v4.isValidIPv4String with ⟨r4, hst, hr4⟩
          have hfb := uts.strict_valid _ _ hst '|' (by rw [hr4]; exact hm)
          cases hfb
        have hlen4 : (splitOnChar '.' v4.render.toList).length = 4 := by
          have hs := v4.split_render
          simpa [ValidIPv4Derivation.render] using congrArg List.length hs
        unfold isWindowsDriveLetter at hwd
        cases hcs : v4.render.toList with
        | nil => simp [hcs] at hwd
        | cons c1 rest =>
            cases rest with
            | nil => simp [hcs] at hwd
            | cons c2 tail =>
                cases tail with
                | cons _ _ => simp [hcs] at hwd
                | nil =>
                    rw [hcs] at hwd
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwd
                    have hwd1 : Infra.isASCIIAlpha c1 = true := by simpa using hwd.2.1
                    have hwd2 : c2 = ':' ∨ c2 = '|' := by simpa using hwd.2.2
                    rcases hwd2 with rfl | rfl
                    · have hnd : '.' ∉ [c1, ':'] := by
                        intro hm
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                        rcases hm with rfl | h
                        · have : Infra.isASCIIAlpha '.' = false := by decide
                          simp [this] at hwd1
                        · cases h
                      rw [hcs, splitOnChar_none_local '.' [c1, ':'] (fun x hx he => hnd (he ▸ hx))] at hlen4
                      cases hlen4
                    · exact hno_pipe (by rw [hcs]; simp)
      have hchars : ∀ c ∈ v4.render.toList,
          isC0OrSpace c = false ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@' ∧
          c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']' := by
        intro c hc
        rcases uts.strict_ipv4 v4.render v4.isValidIPv4String with ⟨r4, hst, _⟩
        exact isURLHostDelimiter_false_props (uts.strict_no_delimiters _ _ hst c hc)
      refine ⟨hne, hnwd, fun c hc => ⟨(hchars c hc).1, (hchars c hc).2.1, (hchars c hc).2.2.1,
        (hchars c hc).2.2.2.1, (hchars c hc).2.2.2.2.1, (hchars c hc).2.2.2.2.2.1⟩,
        fun _ c hc => ⟨(hchars c hc).2.2.2.2.2.2.1, (hchars c hc).2.2.2.2.2.2.2.1,
          (hchars c hc).2.2.2.2.2.2.2.2⟩⟩
  | ipv6 v6 =>
      have hne : renderHost (.ipv6 v6 : ValidHostDerivation uts.toUTS46Oracle) ≠ "" := by
        simp only [renderHost]
        intro he
        have := congrArg String.toList he
        simp [String.toList_append] at this
      have hnwd : ¬ isWindowsDriveLetter ("[" ++ v6.render ++ "]") := by
        intro hwd
        unfold isWindowsDriveLetter at hwd
        have hrl : ("[" ++ v6.render ++ "]").toList = '[' :: (v6.render.toList ++ [']']) := by
          simp [String.toList_append]
        rw [hrl] at hwd
        cases htail : v6.render.toList ++ [']'] with
        | nil => simp at htail
        | cons x xs =>
            cases xs with
            | nil =>
                have hbad : isASCIIAlpha '[' = false := rfl
                simp [htail, hbad] at hwd
            | cons _ _ => simp [htail] at hwd
      refine ⟨hne, hnwd, fun c hc => ?_, fun hno => False.elim (hno ⟨v6, rfl⟩)⟩
      simp only [renderHost, String.toList_append,
        show ("[" : String).toList = ['['] from rfl,
        show ("]" : String).toList = [']'] from rfl,
        List.mem_append, List.mem_singleton] at hc
      rcases hc with (rfl | hv) | rfl
      · decide
      · have hp := validIPv6Derivation_chars v6 c hv
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
      · decide

private theorem validOpaqueHost_props (oh : ValidOpaqueHostDerivation) :
    renderOpaqueHost oh ≠ "" ∧
    (∀ c ∈ (renderOpaqueHost oh).toList,
      isC0OrSpace c = false ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@') ∧
    ((¬ ∃ ps, oh = .ipv6 ps) → ∀ c ∈ (renderOpaqueHost oh).toList, c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']') := by
  cases oh with
  | units us hne hall =>
      have hne_str : renderOpaqueHost (.units us hne hall) ≠ "" := by
        intro he
        have hl : renderURLUnitsList us = [] := by
          simpa [renderOpaqueHost, renderURLUnits] using congrArg String.toList he
        cases us with
        | nil => exact hne rfl
        | cons u _ =>
            cases u <;> simp [renderURLUnitsList, URLUnit.renderList] at hl
      have hchars : ∀ c ∈ (renderOpaqueHost (.units us hne hall)).toList,
          isC0OrSpace c = false ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@' ∧
          c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']' := by
        intro c hc
        have hc' : c ∈ renderURLUnitsList us := by
          simpa [renderOpaqueHost, renderURLUnits] using hc
        simp only [renderURLUnitsList, List.mem_flatMap] at hc'
        rcases hc' with ⟨u, hu, hcu⟩
        have hv := hall u hu
        cases u with
        | cp x =>
            simp only [URLUnit.renderList, List.mem_singleton] at hcu
            subst hcu
            simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hv
            have hp := isURLCodePoint_props hv.1
            have hfb : isForbiddenHostCP c = false := hv.2
            have hne_slash : c ≠ '/' := fun he => by subst he; cases hfb
            have hne_q : c ≠ '?' := fun he => by subst he; cases hfb
            have hne_at : c ≠ '@' := fun he => by subst he; cases hfb
            have hne_col : c ≠ ':' := fun he => by subst he; cases hfb
            have hne_lb : c ≠ '[' := fun he => by subst he; cases hfb
            have hne_rb : c ≠ ']' := fun he => by subst he; cases hfb
            exact ⟨hp.1, hne_slash, hp.2.2.1, hne_q, hp.2.2.2.1, hne_at, hne_col, hne_lb, hne_rb⟩
        | pct h1 h2 =>
            simp only [URLUnit.renderList, List.mem_cons, List.not_mem_nil, or_false] at hcu
            simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hv
            have hc1 := isASCIIHexDigit_not_c0OrSpace hv.1.1.1.1
            rcases isASCIIHexDigit_no_delim hv.1.1.1.1 with ⟨_, h1sl, h1bs, h1q, h1ha, h1col, h1at, h1lb, h1rb, _⟩
            have hc2 := isASCIIHexDigit_not_c0OrSpace hv.1.1.1.2
            rcases isASCIIHexDigit_no_delim hv.1.1.1.2 with ⟨_, h2sl, h2bs, h2q, h2ha, h2col, h2at, h2lb, h2rb, _⟩
            rcases hcu with rfl | rfl | rfl
            · decide
            · exact ⟨hc1, h1sl, h1bs, h1q, h1ha, h1at, h1col, h1lb, h1rb⟩
            · exact ⟨hc2, h2sl, h2bs, h2q, h2ha, h2at, h2col, h2lb, h2rb⟩
      exact ⟨hne_str, fun c hc => ⟨(hchars c hc).1, (hchars c hc).2.1, (hchars c hc).2.2.1,
        (hchars c hc).2.2.2.1, (hchars c hc).2.2.2.2.1, (hchars c hc).2.2.2.2.2.1⟩,
        fun _ c hc => ⟨(hchars c hc).2.2.2.2.2.2.1, (hchars c hc).2.2.2.2.2.2.2.1,
          (hchars c hc).2.2.2.2.2.2.2.2⟩⟩
  | ipv6 v6 =>
      have hne_str : renderOpaqueHost (.ipv6 v6) ≠ "" := by
        simp only [renderOpaqueHost]
        intro he
        have := congrArg String.toList he
        simp [String.toList_append] at this
      refine ⟨hne_str, fun c hc => ?_, fun hno => False.elim (hno ⟨v6, rfl⟩)⟩
      simp only [renderOpaqueHost, String.toList_append,
        show ("[" : String).toList = ['['] from rfl,
        show ("]" : String).toList = [']'] from rfl,
        List.mem_append, List.mem_singleton] at hc
      rcases hc with (rfl | hv) | rfl
      · decide
      · have hp := validIPv6Derivation_chars v6 c hv
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
      · decide

private theorem splitHostPort_nil (b : Bool) : splitHostPort b [] = ([], none) := by
  cases b <;> rfl

private theorem splitHostPort_false_colon (rest : List Char) :
    splitHostPort false (':' :: rest) = ([], some rest) := rfl

private theorem splitHostPort_cons_noncolon {b : Bool} {c : Char} (rest : List Char)
    (h : b = true ∨ c ≠ ':') :
    splitHostPort b (c :: rest) =
      let inside' := if c == '[' then true else if c == ']' then false else b
      let (h, p?) := splitHostPort inside' rest
      (c :: h, p?) := by
  cases b with
  | true =>
      conv => lhs; unfold splitHostPort
      split
      · contradiction
      · contradiction
      · next _ _ _ _ heq _ => rcases List.cons.inj heq with ⟨rfl, rfl⟩; rfl
  | false =>
      have hc : c ≠ ':' := by rcases h with hb | hc; cases hb; exact hc
      conv => lhs; unfold splitHostPort
      split
      · contradiction
      · next _ _ heq => exact False.elim (hc (List.cons.inj heq).1)
      · next _ _ _ _ heq _ => rcases List.cons.inj heq with ⟨rfl, rfl⟩; rfl

private theorem splitHostPort_none_of_no_colon (b : Bool) (xs : List Char)
    (h : ∀ c ∈ xs, c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']') :
    splitHostPort b xs = (xs, none) := by
  induction xs generalizing b with
  | nil => exact splitHostPort_nil b
  | cons c rest ih =>
      have hc := h c (by simp)
      have hrest : ∀ x ∈ rest, x ≠ ':' ∧ x ≠ '[' ∧ x ≠ ']' := fun x hx => h x (by simp [hx])
      have hlb : (c == '[') = false := beq_false_of_ne hc.2.1
      have hrb : (c == ']') = false := beq_false_of_ne hc.2.2
      rw [splitHostPort_cons_noncolon rest (Or.inr hc.1)]
      simp only [hlb, hrb, Bool.false_eq_true, ↓reduceIte]
      rw [ih b hrest]

private theorem splitHostPort_colon_of_no_colon (xs post : List Char)
    (h : ∀ c ∈ xs, c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']') :
    splitHostPort false (xs ++ ':' :: post) = (xs, some post) := by
  induction xs with
  | nil => exact splitHostPort_false_colon post
  | cons c rest ih =>
      have hc := h c (by simp)
      have hrest : ∀ x ∈ rest, x ≠ ':' ∧ x ≠ '[' ∧ x ≠ ']' := fun x hx => h x (by simp [hx])
      have hlb : (c == '[') = false := beq_false_of_ne hc.2.1
      have hrb : (c == ']') = false := beq_false_of_ne hc.2.2
      rw [List.cons_append, splitHostPort_cons_noncolon _ (Or.inr hc.1)]
      simp only [hlb, hrb, Bool.false_eq_true, ↓reduceIte]
      rw [ih hrest]

private theorem splitHostPort_insideBrackets_true (xs : List Char) (post : List Char)
    (hno : ∀ c ∈ xs, c ≠ '[' ∧ c ≠ ']') :
    splitHostPort true (xs ++ ']' :: post) =
      let (h, p?) := splitHostPort false post
      (xs ++ ']' :: h, p?) := by
  induction xs with
  | nil =>
      rw [List.nil_append, splitHostPort_cons_noncolon post (Or.inl rfl)]
      simp
  | cons c rest ih =>
      have hc := hno c (by simp)
      have hrest : ∀ x ∈ rest, x ≠ '[' ∧ x ≠ ']' := fun x hx => hno x (by simp [hx])
      have hlb : (c == '[') = false := beq_false_of_ne hc.1
      have hrb : (c == ']') = false := beq_false_of_ne hc.2
      rw [List.cons_append, splitHostPort_cons_noncolon _ (Or.inl rfl)]
      simp only [hlb, hrb, Bool.false_eq_true, ↓reduceIte]
      rw [ih hrest]
      cases splitHostPort false post
      rfl

private theorem splitHostPort_ipv6 (v6 : ValidIPv6Derivation) (p? : Option ValidURLPort) :
    splitHostPort false (('[' :: v6.render.toList ++ [']']) ++ (p?.map (fun p => ':' :: p.raw.toList) |>.getD [])) =
      ('[' :: v6.render.toList ++ [']'], p?.map (·.raw.toList)) := by
  have hno : ∀ c ∈ v6.render.toList, c ≠ '[' ∧ c ≠ ']' := fun c hc =>
    let p := validIPv6Derivation_chars v6 c hc
    ⟨p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1⟩
  have hr : ('[' :: v6.render.toList ++ [']']) ++ (p?.map (fun p => ':' :: p.raw.toList) |>.getD []) =
      '[' :: (v6.render.toList ++ ']' :: (p?.map (fun p => ':' :: p.raw.toList) |>.getD [])) := by
    simp [List.append_assoc]
  rw [hr, splitHostPort_cons_noncolon _ (Or.inr (by decide))]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [splitHostPort_insideBrackets_true v6.render.toList _ hno]
  cases p? with
  | none => simp [splitHostPort_nil]
  | some p => simp [splitHostPort_false_colon]

private theorem splitHostPort_validHost {uts : UTS46} (h : ValidHostDerivation uts.toUTS46Oracle)
    (p? : Option ValidURLPort) :
    splitHostPort false ((renderHost h).toList ++ (p?.map (fun p => ':' :: p.raw.toList) |>.getD [])) =
      ((renderHost h).toList, p?.map (·.raw.toList)) := by
  cases h with
  | ipv6 v6 =>
      simpa [renderHost, String.toList_append, List.append_assoc] using splitHostPort_ipv6 v6 p?
  | domain dom =>
      have hno := (validHost_props (.domain dom)).2.2.2 (by rintro ⟨ps, he⟩; cases he)
      cases p? with
      | none => simpa using splitHostPort_none_of_no_colon false _ hno
      | some p => simpa using splitHostPort_colon_of_no_colon _ p.raw.toList hno
  | ipv4 v4 =>
      have hno := (validHost_props (.ipv4 v4 : ValidHostDerivation uts.toUTS46Oracle)).2.2.2 (by rintro ⟨ps, he⟩; cases he)
      cases p? with
      | none => simpa using splitHostPort_none_of_no_colon false _ hno
      | some p => simpa using splitHostPort_colon_of_no_colon _ p.raw.toList hno

private theorem splitHostPort_validOpaqueHost (oh : ValidOpaqueHostDerivation)
    (p? : Option ValidURLPort) :
    splitHostPort false ((renderOpaqueHost oh).toList ++ (p?.map (fun p => ':' :: p.raw.toList) |>.getD [])) =
      ((renderOpaqueHost oh).toList, p?.map (·.raw.toList)) := by
  cases oh with
  | ipv6 v6 =>
      simpa [renderOpaqueHost, String.toList_append, List.append_assoc] using splitHostPort_ipv6 v6 p?
  | units us hne hall =>
      have hno := (validOpaqueHost_props (.units us hne hall)).2.2 (by rintro ⟨ps, he⟩; cases he)
      cases p? with
      | none => simpa using splitHostPort_none_of_no_colon false _ hno
      | some p => simpa using splitHostPort_colon_of_no_colon _ p.raw.toList hno

private theorem validURLDerivation_no_c0OrSpace {uts : UTS46} {base : Option URLRecord}
    (d : ValidURLDerivation uts.toUTS46Oracle base) :
    ∀ c ∈ (renderURLGrammar d).toList, isC0OrSpace c = false := by
  have hq : ∀ (q? : Option ValidURLQuery) c,
      c ∈ (q?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "").toList → isC0OrSpace c = false := by
    intro q? c hc
    cases q? with
    | none => simp at hc
    | some q =>
        simp only [Option.map_some, Option.getD_some, String.toList_append, List.mem_append] at hc
        rcases hc with hq0 | hqr
        · have : c = '?' := by simpa using hq0
          subst this; decide
        · exact (validURLUnits_chars_str q c hqr).1
  have hf : ∀ (f? : Option ValidURLFragment) c,
      c ∈ (f?.map (fun f : ValidURLFragment => "#" ++ f.render) |>.getD "").toList → isC0OrSpace c = false := by
    intro f? c hc
    cases f? with
    | none => simp at hc
    | some f =>
        simp only [Option.map_some, Option.getD_some, String.toList_append, List.mem_append] at hc
        rcases hc with hf0 | hfr
        · have : c = '#' := by simpa using hf0
          subst this; decide
        · exact (validURLUnits_chars_str f c hfr).1
  have hp : ∀ (p? : Option ValidURLPort) c,
      c ∈ (p?.map (fun p : ValidURLPort => ":" ++ p.raw) |>.getD "").toList → isC0OrSpace c = false := by
    intro p? c hc
    cases p? with
    | none => simp at hc
    | some p =>
        simp only [Option.map_some, Option.getD_some, String.toList_append, List.mem_append] at hc
        rcases hc with hp0 | hpr
        · have : c = ':' := by simpa using hp0
          subst this; decide
        · exact (validURLPort_chars p c hpr).2.1
  have hpa : ∀ (pa? : Option ValidPathAbsolute) c,
      c ∈ (pa?.map (·.render) |>.getD "").toList → isC0OrSpace c = false := by
    intro pa? c hc
    cases pa? with
    | none => simp at hc
    | some pa => exact ((validPathAbsolute_chars pa).2 c hc).1
  have hsrs : ∀ (sr : ValidSchemeRelativeSpecial uts.toUTS46Oracle) c, c ∈ sr.render.toList → isC0OrSpace c = false := by
    intro sr c hc
    simp only [ValidSchemeRelativeSpecial.render, String.toList_append, List.mem_append] at hc
    rcases hc with ((hsl | hh) | hpo) | hpa_c
    · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
      subst this; decide
    · exact ((validHost_props sr.host).2.2.1 c hh).1
    · exact hp sr.port? c hpo
    · exact hpa sr.path? c hpa_c
  have hsrf : ∀ (sr : ValidSchemeRelativeFile uts.toUTS46Oracle) c, c ∈ sr.render.toList → isC0OrSpace c = false := by
    intro sr c hc
    simp only [ValidSchemeRelativeFile.render, String.toList_append, List.mem_append] at hc
    rcases hc with hsl | hbody
    · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
      subst this; decide
    · cases hb : sr.body with
      | empty => simp [hb] at hbody
      | pathOnly p =>
          rw [hb] at hbody
          exact ((validPathAbsolute_chars p).2 c hbody).1
      | hostAndPath h p? =>
          rw [hb] at hbody
          simp only [String.toList_append, List.mem_append] at hbody
          rcases hbody with hh | hpc
          · exact ((validHost_props h).2.2.1 c hh).1
          · exact hpa p? c hpc
  have hsr : ∀ (sr : ValidSchemeRelative) c, c ∈ sr.render.toList → isC0OrSpace c = false := by
    intro sr c hc
    simp only [ValidSchemeRelative.render, String.toList_append, List.mem_append] at hc
    rcases hc with (hsl | hau) | hpc
    · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
      subst this; decide
    · cases hau_b : sr.auth with
      | empty => simp [hau_b, ValidOpaqueHostAndPort.render] at hau
      | hostPort oh p? =>
          rw [hau_b] at hau
          simp only [ValidOpaqueHostAndPort.render, String.toList_append, List.mem_append] at hau
          rcases hau with hoh | hpc
          · exact ((validOpaqueHost_props oh).2.1 c hoh).1
          · exact hp p? c hpc
    · exact hpa sr.path? c hpc
  intro c hc
  cases d with
  | absolute abs f? =>
      simp only [renderURLGrammar, String.toList_append, List.mem_append] at hc
      rcases hc with habs | hfc
      · cases abs with
        | special s _ body q? =>
            simp only [ValidAbsoluteURL.render, String.toList_append, List.mem_append] at habs
            rcases habs with ((hs | hcol) | hbd) | hqc
            · exact ((isURLSchemeString_chars s.valid).2.2 c hs).1
            · have : c = ':' := by simpa using hcol
              subst this; decide
            · exact hsrs body c hbd
            · exact hq q? c hqc
        | file s _ body q? =>
            simp only [ValidAbsoluteURL.render, String.toList_append, List.mem_append] at habs
            rcases habs with ((hs | hcol) | hbd) | hqc
            · exact ((isURLSchemeString_chars s.valid).2.2 c hs).1
            · have : c = ':' := by simpa using hcol
              subst this; decide
            · exact hsrf body c hbd
            · exact hq q? c hqc
        | nonSpecial s _ body q? =>
            simp only [ValidAbsoluteURL.render, String.toList_append, List.mem_append] at habs
            rcases habs with ((hs | hcol) | hbd) | hqc
            · exact ((isURLSchemeString_chars s.valid).2.2 c hs).1
            · have : c = ':' := by simpa using hcol
              subst this; decide
            · cases body with
              | schemeRelative sr => exact hsr sr c hbd
              | pathAbsoluteNonAuth pa => exact ((validPathAbsoluteNonAuth_chars pa).2 c hbd).1
              | opaquePath op => exact ((validOpaquePath_chars op).1 c hbd).1
            · exact hq q? c hqc
      · exact hf f? c hfc
  | relative rel =>
      cases rel with
      | opaqueBaseFrag _ _ _ frag =>
          simp only [renderURLGrammar, ValidRelativeURLWithFragment.render, String.toList_append,
            List.mem_append] at hc
          rcases hc with hh | hfr
          · have : c = '#' := by simpa using hh
            subst this; decide
          · exact (validURLUnits_chars_str frag c hfr).1
      | nonOpaque _ body q? f? =>
          simp only [renderURLGrammar, ValidRelativeURLWithFragment.render, String.toList_append,
            List.mem_append] at hc
          rcases hc with (hbd | hqc) | hfc
          · cases body with
            | pathAbsoluteNonAuth pa => exact ((validPathAbsoluteNonAuth_chars pa).2 c hbd).1
            | pathRelativeSchemeLess pr => exact ((validPathRelative_chars pr.path).2 c hbd).1
            | schemeRelativeSpecial _ _ _ sr => exact hsrs sr c hbd
            | schemeRelativeFile _ _ _ sr => exact hsrf sr c hbd
            | schemeRelative _ _ _ sr => exact hsr sr c hbd
          · exact hq q? c hqc
          · exact hf f? c hfc

private theorem preprocessInputList_eq_self_of_valid {uts : UTS46} {base : Option URLRecord}
    (d : ValidURLDerivation uts.toUTS46Oracle base) :
    preprocessInputList (renderURLGrammar d).toList = ((renderURLGrammar d).toList, []) := by
  have herr : (preprocessInputList (renderURLGrammar d).toList).2 = [] := by
    rw [preprocessInputList_errors_nil_iff]
    have hno := validURLDerivation_no_c0OrSpace d
    refine ⟨fun h t hh ht => ?_, fun c hc => ?_⟩
    · exact ⟨hno h (List.mem_of_head? hh), hno t (List.mem_of_getLast? ht)⟩
    · cases htab : isASCIITabOrNewline c
      · rfl
      · have hc0 := isASCIITabOrNewline_imp_c0OrSpace htab
        rw [hno c hc] at hc0; cases hc0
  have heq := preprocessInputList_eq_of_errors_nil (renderURLGrammar d).toList herr
  exact Prod.ext heq herr

private theorem scanSchemePrefixList_append_noncont {xs suf : List Char}
    (hnone : scanSchemePrefixList xs = none)
    (hsuf : suf = [] ∨ ∃ d tail, suf = d :: tail ∧ isSchemeContChar d = false ∧ d ≠ ':') :
    scanSchemePrefixList (xs ++ suf) = none := by
  cases xs with
  | nil =>
      rcases hsuf with rfl | ⟨d, tail, rfl, hnc, _⟩
      · rfl
      · simp only [List.nil_append, scanSchemePrefixList]
        split
        · next ha =>
          exfalso
          have hfin : ∀ n : Fin 128, isASCIIAlpha (Char.ofNat n.val) = true →
              isSchemeContChar (Char.ofNat n.val) = true := by decide
          have h7f : d.toNat ≤ 0x7F := by
            simp only [isASCIIAlpha, Infra.isASCIIAlpha, Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha,
              Bikeshed2Lean.CharLike.toNat_char, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha; omega
          have := hfin ⟨d.toNat, by omega⟩ (by simpa [Char.ofNat_toNat d] using ha)
          rw [Char.ofNat_toNat d, hnc] at this
          cases this
        · rfl
  | cons c0 rest =>
      simp only [List.cons_append, scanSchemePrefixList]
      by_cases ha : isASCIIAlpha c0
      · simp only [ha, ↓reduceIte]
        cases hsp : splitFirstChar (fun c => !isSchemeContChar c) rest with
        | mk pre tail? =>
            cases tail? with
            | none =>
                have hnf := (splitFirstChar_eq_none_iff (fun c => !isSchemeContChar c) rest).mp (by rw [hsp])
                rw [hsp] at hnf
                rcases hsuf with rfl | ⟨d, tail, rfl, hnc, hne⟩
                · simp [hsp]
                · have hsp2 : splitFirstChar (fun c => !isSchemeContChar c) (rest ++ d :: tail) =
                      (rest, some (d, tail)) := by
                    apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
                    exact ⟨rfl, (fun x hx => hnf.2 x hx), by simp [hnc]⟩
                  rw [hsp2]
                  simp [hne]
            | some p =>
                rcases p with ⟨d, post⟩
                have hd : d ≠ ':' := by
                  intro he; subst he
                  simp [scanSchemePrefixList, ha, hsp] at hnone
                have hs := (splitFirstChar_eq_some_iff (fun c => !isSchemeContChar c) rest pre d post).mp hsp
                have hsp2 : splitFirstChar (fun c => !isSchemeContChar c) (rest ++ suf) =
                    (pre, some (d, post ++ suf)) := by
                  apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
                  exact ⟨by simp [hs.1], hs.2.1, hs.2.2⟩
                rw [hsp2]
                simp [hd]
      · simp [ha]

private theorem charToUTF16Units_len_pos (c : Char) :
    1 ≤ (Bikeshed2Lean.charToUTF16Units c).length := by
  unfold Bikeshed2Lean.charToUTF16Units
  dsimp only
  split <;> simp

private theorem charToUTF16Units_len_bmp {c : Char} (h : c.toNat < 0x10000) :
    (Bikeshed2Lean.charToUTF16Units c).length = 1 := by
  unfold Bikeshed2Lean.charToUTF16Units
  simp [h]

private theorem isWindowsDriveLetter_bmp {c1 c2 : Char}
    (h : isWindowsDriveLetter (String.ofList [c1, c2]) = true) :
    c1.toNat < 0x10000 ∧ c2.toNat < 0x10000 := by
  simp only [isWindowsDriveLetter, String.toList_ofList, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  have h1 : Infra.isASCIIAlpha c1 = true := by simpa using h.2.1
  have h2 : c2 = ':' ∨ c2 = '|' := by simpa using h.2.2
  constructor
  · simp only [Infra.isASCIIAlpha, Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha,
      Bikeshed2Lean.CharLike.toNat_char, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    omega
  · rcases h2 with rfl | rfl <;> decide

private theorem startsWithWindowsDriveLetterList_eq (cs : List Char) :
    startsWithWindowsDriveLetterList cs =
      match cs with
      | c1 :: c2 :: [] => isWindowsDriveLetter (String.ofList [c1, c2])
      | c1 :: c2 :: c3 :: _ =>
          isWindowsDriveLetter (String.ofList [c1, c2]) &&
            (c3 == '/' || c3 == '\\' || c3 == '?' || c3 == '#')
      | _ => false := by
  cases cs with
  | nil => decide
  | cons c1 rest1 =>
      cases rest1 with
      | nil =>
          have hfalse : isWindowsDriveLetter (String.ofList [c1]) = false := by
            simp [isWindowsDriveLetter]
          simp only [startsWithWindowsDriveLetterList, startsWithWindowsDriveLetter,
            String.toList_ofList, List.take_succ_cons, List.take_nil, hfalse, Bool.and_false,
            Bool.false_and]
      | cons c2 rest2 =>
          cases rest2 with
          | nil =>
              by_cases hwd : isWindowsDriveLetter (String.ofList [c1, c2]) = true
              · have ⟨h1, h2⟩ := isWindowsDriveLetter_bmp hwd
                have hlen : Infra.stringLength (String.ofList [c1, c2]) = 2 := by
                  simp only [Infra.stringLength, Infra.JSString.ofString, Bikeshed2Lean.utf16CodeUnits,
                    String.toList_ofList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    List.length_append, charToUTF16Units_len_bmp h1, charToUTF16Units_len_bmp h2]
                simp only [startsWithWindowsDriveLetterList, startsWithWindowsDriveLetter,
                  String.toList_ofList, List.take_succ_cons, List.take_zero, hlen, hwd,
                  show (2 ≥ 2) = True from propext ⟨fun _ => trivial, fun _ => Nat.le_refl 2⟩,
                  decide_true, beq_self_eq_true, Bool.true_or, Bool.and_true]
              · have hwdf : isWindowsDriveLetter (String.ofList [c1, c2]) = false := Bool.eq_false_iff.mpr hwd
                simp only [startsWithWindowsDriveLetterList, startsWithWindowsDriveLetter,
                  String.toList_ofList, List.take_succ_cons, List.take_zero, hwdf,
                  Bool.and_false, Bool.false_and]
          | cons c3 rest3 =>
              by_cases hwd : isWindowsDriveLetter (String.ofList [c1, c2]) = true
              · have ⟨h1, h2⟩ := isWindowsDriveLetter_bmp hwd
                have h3 := charToUTF16Units_len_pos c3
                have hlen : 3 ≤ Infra.stringLength (String.ofList (c1 :: c2 :: c3 :: rest3)) := by
                  simp only [Infra.stringLength, Infra.JSString.ofString, Bikeshed2Lean.utf16CodeUnits,
                    String.toList_ofList, List.flatMap_cons, List.length_append,
                    charToUTF16Units_len_bmp h1, charToUTF16Units_len_bmp h2]
                  omega
                have hge2 : decide (Infra.stringLength (String.ofList (c1 :: c2 :: c3 :: rest3)) ≥ 2) = true :=
                  decide_eq_true (by omega)
                have hne2 : (Infra.stringLength (String.ofList (c1 :: c2 :: c3 :: rest3)) == 2) = false :=
                  beq_false_of_ne (by omega)
                simp only [startsWithWindowsDriveLetterList, startsWithWindowsDriveLetter,
                  String.toList_ofList, List.take_succ_cons, List.take_zero,
                  List.getElem?_cons_succ, List.getElem?_cons_zero, hge2, hne2, hwd,
                  Bool.true_and, Bool.false_or, Option.some_beq_some]
              · have hwdf : isWindowsDriveLetter (String.ofList [c1, c2]) = false := Bool.eq_false_iff.mpr hwd
                simp only [startsWithWindowsDriveLetterList, startsWithWindowsDriveLetter,
                  String.toList_ofList, List.take_succ_cons, List.take_zero, hwdf,
                  Bool.and_false, Bool.false_and]

private theorem startsWithWindowsDriveLetter_false_of_pathRelativeSchemeLess
    (pr : ValidPathRelativeSchemeLess) :
    startsWithWindowsDriveLetterList pr.path.renderList = false := by
  by_cases hwd : startsWithWindowsDriveLetterList pr.path.renderList = true
  · exfalso
    have hno_pipe : '|' ∉ pr.path.renderList := fun hm =>
      (validPathRelative_chars pr.path).2 '|' (by simpa [ValidPathRelative.render] using hm) |>.2.2.2.2 rfl
    rw [startsWithWindowsDriveLetterList_eq] at hwd
    cases hrl : pr.path.renderList with
    | nil => simp [hrl] at hwd
    | cons c1 rest1 =>
        cases rest1 with
        | nil => simp [hrl] at hwd
        | cons c2 rest2 =>
            rw [hrl] at hwd
            cases rest2 with
            | nil =>
                simp only [isWindowsDriveLetter, String.toList_ofList, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwd
                have hwd1 : Infra.isASCIIAlpha c1 = true := by simpa using hwd.2.1
                have hwd2 : c2 = ':' ∨ c2 = '|' := by simpa using hwd.2.2
                rcases hwd2 with rfl | rfl
                · have hscan := pr.noSchemePrefix
                  rw [hrl] at hscan
                  simp [scanSchemePrefixList, hwd1, splitFirstChar, Bikeshed2Lean.splitFirst,
                    show isSchemeContChar ':' = false from by decide] at hscan
                · exact hno_pipe (by rw [hrl]; simp)
            | cons c3 rest3 =>
                simp only [isWindowsDriveLetter, String.toList_ofList, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwd
                have hwd1 : Infra.isASCIIAlpha c1 = true := by simpa using hwd.1.2.1
                have hwd2 : c2 = ':' ∨ c2 = '|' := by simpa using hwd.1.2.2
                rcases hwd2 with rfl | rfl
                · have hscan := pr.noSchemePrefix
                  rw [hrl] at hscan
                  simp [scanSchemePrefixList, hwd1, splitFirstChar, Bikeshed2Lean.splitFirst,
                    show isSchemeContChar ':' = false from by decide] at hscan
                · exact hno_pipe (by rw [hrl]; simp)
  · exact Bool.eq_false_iff.mpr hwd

/-! ## Section 2: Unambiguity (`ValidURLDerivation.unambiguous`) -/

private theorem validURLUnits_render_injective {excluded : Char → Bool}
    {u₁ u₂ : ValidURLUnits excluded} (h : u₁.render = u₂.render) : u₁ = u₂ := by
  have hlist : renderURLUnitsList u₁.units = renderURLUnitsList u₂.units := by
    simpa [ValidURLUnits.render, renderURLUnits] using congrArg String.toList h
  have hus := urlUnits_render_injective u₁.valid u₂.valid hlist
  cases u₁; cases u₂; simp only at hus; subst hus; rfl

private theorem validURLUnits_renderList_injective {excluded : Char → Bool}
    {u₁ u₂ : ValidURLUnits excluded} (h : u₁.renderList = u₂.renderList) : u₁ = u₂ :=
  validURLUnits_render_injective (string_ext_list (by simpa [ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits] using h))

private theorem list_map_renderList_injective {l₁ l₂ : List ValidURLPathSegment}
    (h : l₁.map (·.renderList) = l₂.map (·.renderList)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a₁ t₁ ih =>
      cases l₂ with
      | nil => simp at h
      | cons a₂ t₂ =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [validURLUnits_renderList_injective h.1, ih h.2]

private theorem validPathAbsolute_render_injective {p₁ p₂ : ValidPathAbsolute}
    (h : p₁.render = p₂.render) : p₁ = p₂ := by
  have hlist : List.intercalate ['/'] (p₁.segs.map (·.renderList)) =
      List.intercalate ['/'] (p₂.segs.map (·.renderList)) := by
    have hc := congrArg String.toList h
    simp only [ValidPathAbsolute.render, ValidPathAbsolute.renderList, String.toList_ofList,
      List.cons.injEq] at hc
    exact hc.2
  have hsegs_list : p₁.segs.map (·.renderList) = p₂.segs.map (·.renderList) := by
    apply intercalate_injective '/'
    · simp [p₁.nonEmpty]
    · simp [p₂.nonEmpty]
    · intro seg hseg hm
      rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      exact (validURLPathSegment_chars s '/' hm).2.1 rfl
    · intro seg hseg hm
      rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      exact (validURLPathSegment_chars s '/' hm).2.1 rfl
    · exact hlist
  have hsegs := list_map_renderList_injective hsegs_list
  cases p₁; cases p₂; simp only at hsegs; subst hsegs; rfl

private theorem validPathRelative_render_injective {p₁ p₂ : ValidPathRelative}
    (h : p₁.render = p₂.render) : p₁ = p₂ := by
  have hlist : List.intercalate ['/'] (p₁.segs.map (·.renderList)) =
      List.intercalate ['/'] (p₂.segs.map (·.renderList)) := by
    simpa [ValidPathRelative.render, ValidPathRelative.renderList] using congrArg String.toList h
  have hsegs_list : p₁.segs.map (·.renderList) = p₂.segs.map (·.renderList) := by
    apply intercalate_injective '/'
    · simp [p₁.nonEmpty]
    · simp [p₂.nonEmpty]
    · intro seg hseg hm
      rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      exact (validURLPathSegment_chars s '/' hm).2.1 rfl
    · intro seg hseg hm
      rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      exact (validURLPathSegment_chars s '/' hm).2.1 rfl
    · exact hlist
  have hsegs := list_map_renderList_injective hsegs_list
  cases p₁; cases p₂; simp only at hsegs; subst hsegs; rfl

private theorem validPathAbsolute_opt_injective {p₁ p₂ : Option ValidPathAbsolute}
    (h : (p₁.map (·.render) |>.getD "") = (p₂.map (·.render) |>.getD "")) :
    p₁ = p₂ := by
  cases p₁ with
  | none =>
      cases p₂ with
      | none => rfl
      | some p =>
          exfalso
          have hhead := (validPathAbsolute_chars p).1
          have hemp : p.render = "" := by simpa using h.symm
          rw [hemp] at hhead
          cases hhead
  | some p1 =>
      cases p₂ with
      | none =>
          exfalso
          have hhead := (validPathAbsolute_chars p1).1
          have hemp : p1.render = "" := by simpa using h
          rw [hemp] at hhead
          cases hhead
      | some p2 => exact congrArg some (validPathAbsolute_render_injective h)

private theorem splitFirstChar_opt_sep {α : Type} (sep : Char) (f : α → List Char)
    (pre : List Char) (opt : Option α)
    (hpre : ∀ c ∈ pre, c ≠ sep)
    (hf : ∀ a, (f a).head? = some sep) :
    splitFirstChar (· == sep) (pre ++ (opt.map f |>.getD [])) =
      (pre, opt.map (fun a => (sep, (f a).tail))) := by
  cases opt with
  | none =>
      simp only [Option.map_none, Option.getD_none, List.append_nil]
      have hpr := fun c hc => beq_false_of_ne (hpre c hc)
      cases hsp : splitFirstChar (· == sep) pre with
      | mk a b =>
          cases b with
          | none =>
              have h1 := ((splitFirstChar_eq_none_iff (· == sep) pre).mp (by rw [hsp])).1
              simp only [hsp] at h1
              rw [h1]
          | some p =>
              have hs := (splitFirstChar_eq_some_iff (· == sep) pre a p.1 p.2).mp hsp
              have hbad := hpr p.1 (by rw [hs.1]; simp)
              rw [hs.2.2] at hbad; cases hbad
  | some a =>
      have hhead := hf a
      cases hfa : f a with
      | nil => rw [hfa] at hhead; cases hhead
      | cons c0 rest =>
          rw [hfa] at hhead
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simp only [Option.map_some, Option.getD_some]
          rw [hfa, List.tail_cons, hhead]
          exact (splitFirstChar_eq_some_iff (· == sep) (pre ++ sep :: rest) pre sep rest).mpr
            ⟨rfl, (fun x hx => beq_false_of_ne (hpre x hx)), beq_self_eq_true sep⟩

private theorem split_slash_host_port_path {h₁ h₂ : List Char} {p₁? p₂? : Option ValidPathAbsolute}
    (hh₁ : ∀ c ∈ h₁, c ≠ '/') (hh₂ : ∀ c ∈ h₂, c ≠ '/')
    (hEq : h₁ ++ (p₁?.map (·.render.toList) |>.getD []) = h₂ ++ (p₂?.map (·.render.toList) |>.getD [])) :
    h₁ = h₂ ∧ p₁? = p₂? := by
  have hs1 := splitFirstChar_opt_sep '/' (fun p : ValidPathAbsolute => p.render.toList) h₁ p₁? hh₁ (fun p => (validPathAbsolute_chars p).1)
  have hs2 := splitFirstChar_opt_sep '/' (fun p : ValidPathAbsolute => p.render.toList) h₂ p₂? hh₂ (fun p => (validPathAbsolute_chars p).1)
  rw [hEq, hs2] at hs1
  have hh := (Prod.mk.inj hs1).1.symm
  have hpeq : (p₁?.map (·.render.toList) |>.getD []) = (p₂?.map (·.render.toList) |>.getD []) := by
    rw [hh] at hEq
    exact List.append_cancel_left hEq
  have hps : (p₁?.map (·.render) |>.getD "") = (p₂?.map (·.render) |>.getD "") := by
    apply string_ext_list
    cases p₁? <;> cases p₂? <;> simp at hpeq ⊢ <;> exact hpeq
  exact ⟨hh, validPathAbsolute_opt_injective hps⟩

private theorem validSchemeRelativeSpecial_render_injective {uts : UTS46}
    {d₁ d₂ : ValidSchemeRelativeSpecial uts.toUTS46Oracle} (h : d₁.render = d₂.render) : d₁ = d₂ := by
  have hlist : ((renderHost d₁.host).toList ++ (d₁.port?.map (fun p => ':' :: p.raw.toList) |>.getD [])) ++
      (d₁.path?.map (·.render.toList) |>.getD []) =
      ((renderHost d₂.host).toList ++ (d₂.port?.map (fun p => ':' :: p.raw.toList) |>.getD [])) ++
      (d₂.path?.map (·.render.toList) |>.getD []) := by
    have hc := congrArg String.toList h
    simp only [ValidSchemeRelativeSpecial.render, String.toList_append,
      show ("//" : String).toList = ['/', '/'] from rfl, List.cons_append, List.nil_append,
      List.cons.injEq, true_and] at hc
    have h1 : ∀ (x? : Option ValidURLPort),
        (x?.map (fun p => ":" ++ p.raw) |>.getD "").toList =
        (x?.map (fun p => ':' :: p.raw.toList) |>.getD []) := by
      intro x?; cases x? <;> simp [String.toList_append, show (":" : String).toList = [':'] from rfl]
    have h2 : ∀ (x? : Option ValidPathAbsolute),
        (x?.map (·.render) |>.getD "").toList = (x?.map (·.render.toList) |>.getD []) := by
      intro x?; cases x? <;> simp
    simpa [h1, h2, List.append_assoc] using hc
  have hnoslash : ∀ (sr : ValidSchemeRelativeSpecial uts.toUTS46Oracle) c,
      c ∈ (renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []) → c ≠ '/' := by
    intro sr c hc
    rcases List.mem_append.mp hc with hh | hp
    · exact ((validHost_props sr.host).2.2.1 c hh).2.1
    · cases hp? : sr.port? with
      | none => simp [hp?] at hp
      | some p =>
          simp only [hp?, Option.map_some, Option.getD_some, List.mem_cons] at hp
          rcases hp with rfl | hpm
          · decide
          · exact (validURLPort_chars p c hpm).2.2.1
  rcases split_slash_host_port_path (hnoslash d₁) (hnoslash d₂) hlist with ⟨hhp, hpath⟩
  have hsp1 := splitHostPort_validHost d₁.host d₁.port?
  have hsp2 := splitHostPort_validHost d₂.host d₂.port?
  rw [hhp, hsp2] at hsp1
  have hf := Prod.mk.inj hsp1
  have hhost := hostGrammar_unique uts (string_ext_list hf.1.symm)
  have hport : d₁.port? = d₂.port? := by
    have h2 := hf.2
    cases p1 : d₁.port? <;> cases p2 : d₂.port? <;> simp [p1, p2] at h2 ⊢
    rename_i u1 u2
    have hr := string_ext_list h2.symm
    cases u1; cases u2; simp at hr; subst hr; rfl
  cases d₁; cases d₂; simp only at hhost hport hpath; subst hhost; subst hport; subst hpath; rfl

private theorem validOpaqueHostAndPort_render_injective {a₁ a₂ : ValidOpaqueHostAndPort}
    (h : a₁.render = a₂.render) : a₁ = a₂ := by
  cases a₁ with
  | empty =>
      cases a₂ with
      | empty => rfl
      | hostPort oh p? =>
          exfalso
          have hne := (validOpaqueHost_props oh).1
          simp only [ValidOpaqueHostAndPort.render] at h
          have hl : (renderOpaqueHost oh).toList ++ (p?.map (fun p => ":" ++ p.raw) |>.getD "").toList = [] := by
            simpa [String.toList_append] using congrArg String.toList h.symm
          exact hne (string_ext_list (List.append_eq_nil_iff.mp hl).1)
  | hostPort oh1 p1? =>
      cases a₂ with
      | empty =>
          exfalso
          have hne := (validOpaqueHost_props oh1).1
          simp only [ValidOpaqueHostAndPort.render] at h
          have hl : (renderOpaqueHost oh1).toList ++ (p1?.map (fun p => ":" ++ p.raw) |>.getD "").toList = [] := by
            simpa [String.toList_append] using congrArg String.toList h
          exact hne (string_ext_list (List.append_eq_nil_iff.mp hl).1)
      | hostPort oh2 p2? =>
          have h1 : ∀ (oh : ValidOpaqueHostDerivation) (p? : Option ValidURLPort),
              (ValidOpaqueHostAndPort.hostPort oh p?).render.toList =
              (renderOpaqueHost oh).toList ++ (p?.map (fun p => ':' :: p.raw.toList) |>.getD []) := by
            intro oh p?
            cases p? <;> simp [ValidOpaqueHostAndPort.render, String.toList_append,
              show (":" : String).toList = [':'] from rfl]
          have hlist := congrArg String.toList h
          rw [h1, h1] at hlist
          have hsp1 := splitHostPort_validOpaqueHost oh1 p1?
          have hsp2 := splitHostPort_validOpaqueHost oh2 p2?
          rw [hlist, hsp2] at hsp1
          have hf := Prod.mk.inj hsp1
          have hoh := opaqueHostGrammar_unique (string_ext_list hf.1.symm)
          have hp : p1? = p2? := by
            have h2 := hf.2
            cases p1 : p1? <;> cases p2 : p2? <;> simp [p1, p2] at h2 ⊢
            rename_i u1 u2
            have hr := string_ext_list h2.symm
            cases u1; cases u2; simp at hr; subst hr; rfl
          subst hoh; subst hp; rfl

private theorem validSchemeRelative_render_injective {d₁ d₂ : ValidSchemeRelative}
    (h : d₁.render = d₂.render) : d₁ = d₂ := by
  have hc := congrArg String.toList h
  simp only [ValidSchemeRelative.render, String.toList_append,
    show ("//" : String).toList = ['/', '/'] from rfl, List.cons_append, List.nil_append,
    List.cons.injEq, true_and] at hc
  have ha_ns : ∀ (a : ValidOpaqueHostAndPort) c, c ∈ a.render.toList → c ≠ '/' := by
    intro a c hc
    cases a with
    | empty => simp [ValidOpaqueHostAndPort.render] at hc
    | hostPort oh p? =>
        simp only [ValidOpaqueHostAndPort.render, String.toList_append, List.mem_append] at hc
        rcases hc with hoh | hp
        · exact ((validOpaqueHost_props oh).2.1 c hoh).2.1
        · cases p? with
          | none => simp at hp
          | some p =>
              simp only [Option.map_some, Option.getD_some, String.toList_append, List.mem_append] at hp
              rcases hp with hcol | hpr
              · have : c = ':' := by simpa using hcol
                subst this; decide
              · exact (validURLPort_chars p c hpr).2.2.1
  have h2 : ∀ (x? : Option ValidPathAbsolute),
      (x?.map (·.render) |>.getD "").toList = (x?.map (·.render.toList) |>.getD []) := by
    intro x?; cases x? <;> simp
  rw [h2, h2] at hc
  rcases split_slash_host_port_path (ha_ns d₁.auth) (ha_ns d₂.auth) hc with ⟨hau, hpa⟩
  have hau' := validOpaqueHostAndPort_render_injective (string_ext_list hau)
  cases d₁; cases d₂; simp only at hau' hpa; subst hau'; subst hpa; rfl

private theorem validSchemeRelativeFile_render_injective {uts : UTS46}
    {d₁ d₂ : ValidSchemeRelativeFile uts.toUTS46Oracle} (h : d₁.render = d₂.render) : d₁ = d₂ := by
  have hc := congrArg String.toList h
  simp only [ValidSchemeRelativeFile.render, String.toList_append,
    show ("//" : String).toList = ['/', '/'] from rfl, List.cons_append, List.nil_append,
    List.cons.injEq, true_and] at hc
  have host_head_ne_slash : ∀ (hv : ValidHostDerivation uts.toUTS46Oracle),
      (renderHost hv).toList ≠ [] ∧ (renderHost hv).toList.head? ≠ some '/' := by
    intro hv
    have hp := validHost_props hv
    cases hcs : (renderHost hv).toList with
    | nil => exact False.elim (hp.1 (String.ext (by simp [hcs])))
    | cons c0 _ =>
        exact ⟨by simp, fun he => (hp.2.2.1 c0 (by rw [hcs]; simp)).2.1 (Option.some.inj he)⟩
  cases hb1 : d₁.body with
  | empty =>
      cases hb2 : d₂.body with
      | empty => cases d₁; cases d₂; simp_all
      | pathOnly p =>
          rw [hb1, hb2] at hc
          have := (validPathAbsolute_chars p).1
          rw [← hc] at this; cases this
      | hostAndPath hv p? =>
          rw [hb1, hb2] at hc
          have hne := (host_head_ne_slash hv).1
          simp only [String.toList_empty, String.toList_append] at hc
          exact False.elim (hne (List.append_eq_nil_iff.mp hc.symm).1)
  | pathOnly p1 =>
      cases hb2 : d₂.body with
      | empty =>
          rw [hb1, hb2] at hc
          have := (validPathAbsolute_chars p1).1
          rw [hc] at this; cases this
      | pathOnly p2 =>
          rw [hb1, hb2] at hc
          have hp := validPathAbsolute_render_injective (string_ext_list hc)
          cases d₁; cases d₂; simp_all
      | hostAndPath hv p? =>
          rw [hb1, hb2] at hc
          exfalso
          have hhead1 := (validPathAbsolute_chars p1).1
          have hhead2 := (host_head_ne_slash hv).2
          cases hl : (renderHost hv).toList with
          | nil => exact (host_head_ne_slash hv).1 hl
          | cons c0 rest =>
              dsimp only at hc
              rw [String.toList_append, hl, List.cons_append] at hc
              rw [hc] at hhead1
              exact hhead2 (by rw [hl]; exact hhead1)
  | hostAndPath hv1 p1? =>
      cases hb2 : d₂.body with
      | empty =>
          rw [hb1, hb2] at hc
          have hne := (host_head_ne_slash hv1).1
          simp only [String.toList_empty, String.toList_append] at hc
          exact False.elim (hne (List.append_eq_nil_iff.mp hc).1)
      | pathOnly p2 =>
          rw [hb1, hb2] at hc
          exfalso
          have hhead2 := (validPathAbsolute_chars p2).1
          have hhead1 := (host_head_ne_slash hv1).2
          cases hl : (renderHost hv1).toList with
          | nil => exact (host_head_ne_slash hv1).1 hl
          | cons c0 rest =>
              dsimp only at hc
              rw [String.toList_append, hl, List.cons_append] at hc
              rw [← hc] at hhead2
              exact hhead1 (by rw [hl]; exact hhead2)
      | hostAndPath hv2 p2? =>
          rw [hb1, hb2] at hc
          have h2 : ∀ (x? : Option ValidPathAbsolute),
              (x?.map (·.render) |>.getD "").toList = (x?.map (·.render.toList) |>.getD []) := by
            intro x?; cases x? <;> simp
          simp only [String.toList_append, h2] at hc
          rcases split_slash_host_port_path
            (fun c hm => ((validHost_props hv1).2.2.1 c hm).2.1)
            (fun c hm => ((validHost_props hv2).2.2.1 c hm).2.1) hc with ⟨hh, hp⟩
          have hh' := hostGrammar_unique uts (string_ext_list hh)
          cases d₁; cases d₂; simp_all

private theorem validNonSpecialBody_render_injective {b₁ b₂ : ValidNonSpecialBody}
    (h : b₁.render = b₂.render) : b₁ = b₂ := by
  have hc := congrArg String.toList h
  cases b₁ with
  | schemeRelative sr1 =>
      cases b₂ with
      | schemeRelative sr2 => exact congrArg ValidNonSpecialBody.schemeRelative (validSchemeRelative_render_injective h)
      | pathAbsoluteNonAuth pa2 =>
          exfalso
          rcases (validPathAbsoluteNonAuth_chars pa2).1 with ⟨rest, hpa, hns⟩
          simp only [ValidNonSpecialBody.render, ValidSchemeRelative.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl, List.cons_append, List.nil_append] at hc
          rw [hpa, List.cons.injEq] at hc
          exact hns (by rw [← hc.2]; simp)
      | opaquePath op2 =>
          exfalso
          have hns := (validOpaquePath_chars op2).2
          simp only [ValidNonSpecialBody.render, ValidSchemeRelative.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl, List.cons_append, List.nil_append] at hc
          exact hns (by rw [← hc]; simp)
  | pathAbsoluteNonAuth pa1 =>
      cases b₂ with
      | schemeRelative sr2 =>
          exfalso
          rcases (validPathAbsoluteNonAuth_chars pa1).1 with ⟨rest, hpa, hns⟩
          simp only [ValidNonSpecialBody.render, ValidSchemeRelative.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl, List.cons_append, List.nil_append] at hc
          rw [hpa, List.cons.injEq] at hc
          exact hns (by rw [hc.2]; simp)
      | pathAbsoluteNonAuth pa2 =>
          have hp := validPathAbsolute_render_injective h
          cases pa1; cases pa2; simp only at hp; subst hp; rfl
      | opaquePath op2 =>
          exfalso
          have h1 := (validPathAbsolute_chars pa1.path).1
          have h2 := (validOpaquePath_chars op2).2
          have hpa_eq : pa1.path.render.toList = op2.render.toList := hc
          rw [hpa_eq] at h1
          exact h2 h1
  | opaquePath op1 =>
      cases b₂ with
      | schemeRelative sr2 =>
          exfalso
          have hns := (validOpaquePath_chars op1).2
          simp only [ValidNonSpecialBody.render, ValidSchemeRelative.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl, List.cons_append, List.nil_append] at hc
          exact hns (by rw [hc]; simp)
      | pathAbsoluteNonAuth pa2 =>
          exfalso
          have h1 := (validPathAbsolute_chars pa2.path).1
          have h2 := (validOpaquePath_chars op1).2
          have hpa_eq : pa2.path.render.toList = op1.render.toList := hc.symm
          rw [hpa_eq] at h1
          exact h2 h1
      | opaquePath op2 =>
          have hb := validURLUnits_render_injective h
          cases op1; cases op2; simp only at hb; subst hb; rfl

private theorem split_query_body {b₁ b₂ : List Char} {q₁? q₂? : Option ValidURLQuery}
    (hb₁ : ∀ c ∈ b₁, c ≠ '?') (hb₂ : ∀ c ∈ b₂, c ≠ '?')
    (hEq : b₁ ++ (q₁?.map (fun q => '?' :: q.renderList) |>.getD []) =
           b₂ ++ (q₂?.map (fun q => '?' :: q.renderList) |>.getD [])) :
    b₁ = b₂ ∧ q₁? = q₂? := by
  have hs1 := splitFirstChar_opt_sep '?' (fun q : ValidURLQuery => '?' :: q.renderList) b₁ q₁? hb₁ (fun _ => rfl)
  have hs2 := splitFirstChar_opt_sep '?' (fun q : ValidURLQuery => '?' :: q.renderList) b₂ q₂? hb₂ (fun _ => rfl)
  rw [hEq, hs2] at hs1
  have hb := (Prod.mk.inj hs1).1.symm
  have hq : q₁? = q₂? := by
    have hrem : (q₁?.map (fun q => '?' :: q.renderList) |>.getD []) =
        (q₂?.map (fun q => '?' :: q.renderList) |>.getD []) := by
      rw [hb] at hEq
      exact List.append_cancel_left hEq
    cases q1 : q₁? <;> cases q2 : q₂? <;> simp [q1, q2] at hrem ⊢
    rename_i u1 u2
    exact validURLUnits_renderList_injective hrem
  exact ⟨hb, hq⟩

private theorem split_frag_body {b₁ b₂ : List Char} {f₁? f₂? : Option ValidURLFragment}
    (hb₁ : ∀ c ∈ b₁, c ≠ '#') (hb₂ : ∀ c ∈ b₂, c ≠ '#')
    (hEq : b₁ ++ (f₁?.map (fun f => '#' :: f.renderList) |>.getD []) =
           b₂ ++ (f₂?.map (fun f => '#' :: f.renderList) |>.getD [])) :
    b₁ = b₂ ∧ f₁? = f₂? := by
  have hs1 := splitFirstChar_opt_sep '#' (fun f : ValidURLFragment => '#' :: f.renderList) b₁ f₁? hb₁ (fun _ => rfl)
  have hs2 := splitFirstChar_opt_sep '#' (fun f : ValidURLFragment => '#' :: f.renderList) b₂ f₂? hb₂ (fun _ => rfl)
  rw [hEq, hs2] at hs1
  have hb := (Prod.mk.inj hs1).1.symm
  have hfr : f₁? = f₂? := by
    have hrem : (f₁?.map (fun f => '#' :: f.renderList) |>.getD []) =
        (f₂?.map (fun f => '#' :: f.renderList) |>.getD []) := by
      rw [hb] at hEq
      exact List.append_cancel_left hEq
    cases f1 : f₁? <;> cases f2 : f₂? <;> simp [f1, f2] at hrem ⊢
    rename_i u1 u2
    exact validURLUnits_renderList_injective hrem
  exact ⟨hb, hfr⟩

private theorem validAbsoluteURL_no_hash {uts : UTS46} (abs : ValidAbsoluteURL uts.toUTS46Oracle) :
    ∀ c ∈ abs.render.toList, c ≠ '#' := by
  intro c hc
  have hno_q : ∀ (q? : Option ValidURLQuery),
      c ∈ (q?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "").toList → c ≠ '#' := by
    intro q? hqm
    cases q? with
    | none => simp at hqm
    | some q =>
        simp only [Option.map_some, Option.getD_some, String.toList_append, List.mem_append] at hqm
        rcases hqm with hh | hr
        · have : c = '?' := by simpa using hh
          subst this; decide
        · exact (validURLUnits_chars_str q c hr).2.2.1
  have hno_p : ∀ (p? : Option ValidURLPort),
      c ∈ (p?.map (fun p : ValidURLPort => ":" ++ p.raw) |>.getD "").toList → c ≠ '#' := by
    intro p? hpm
    cases p? with
    | none => simp at hpm
    | some p =>
        simp only [Option.map_some, Option.getD_some, String.toList_append, List.mem_append] at hpm
        rcases hpm with hh | hr
        · have : c = ':' := by simpa using hh
          subst this; decide
        · exact (validURLPort_chars p c hr).2.2.2.2.2
  have hno_pa : ∀ (pa? : Option ValidPathAbsolute),
      c ∈ (pa?.map (·.render) |>.getD "").toList → c ≠ '#' := by
    intro pa? hpm
    cases pa? with
    | none => simp at hpm
    | some pa => exact ((validPathAbsolute_chars pa).2 c hpm).2.2.2
  cases abs with
  | special s _ body q? =>
      simp only [ValidAbsoluteURL.render, ValidSchemeRelativeSpecial.render, String.toList_append,
        List.append_assoc, List.mem_append] at hc
      rcases hc with hs | hcol | hsl | hh | hpo | hpa | hqc
      · exact ((isURLSchemeString_chars s.valid).2.2 c hs).2.2.2.1
      · have : c = ':' := by simpa using hcol
        subst this; decide
      · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
        subst this; decide
      · exact ((validHost_props body.host).2.2.1 c hh).2.2.2.2.1
      · exact hno_p body.port? hpo
      · exact hno_pa body.path? hpa
      · exact hno_q q? hqc
  | file s _ body q? =>
      simp only [ValidAbsoluteURL.render, ValidSchemeRelativeFile.render, String.toList_append,
        List.append_assoc, List.mem_append] at hc
      rcases hc with hs | hcol | hsl | hbd | hqc
      · exact ((isURLSchemeString_chars s.valid).2.2 c hs).2.2.2.1
      · have : c = ':' := by simpa using hcol
        subst this; decide
      · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
        subst this; decide
      · cases hb : body.body with
        | empty => simp [hb] at hbd
        | pathOnly p => rw [hb] at hbd; exact ((validPathAbsolute_chars p).2 c hbd).2.2.2
        | hostAndPath hv p? =>
            rw [hb] at hbd
            simp only [String.toList_append, List.mem_append] at hbd
            rcases hbd with hh | hpa
            · exact ((validHost_props hv).2.2.1 c hh).2.2.2.2.1
            · exact hno_pa p? hpa
      · exact hno_q q? hqc
  | nonSpecial s _ body q? =>
      simp only [ValidAbsoluteURL.render, String.toList_append, List.append_assoc, List.mem_append] at hc
      rcases hc with hs | hcol | hbd | hqc
      · exact ((isURLSchemeString_chars s.valid).2.2 c hs).2.2.2.1
      · have : c = ':' := by simpa using hcol
        subst this; decide
      · cases body with
        | schemeRelative sr =>
            simp only [ValidNonSpecialBody.render, ValidSchemeRelative.render, String.toList_append,
              List.mem_append] at hbd
            rcases hbd with (hsl | hau) | hpa
            · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
              subst this; decide
            · cases hau_b : sr.auth with
              | empty => simp [hau_b, ValidOpaqueHostAndPort.render] at hau
              | hostPort oh p? =>
                  rw [hau_b] at hau
                  simp only [ValidOpaqueHostAndPort.render, String.toList_append, List.mem_append] at hau
                  rcases hau with hoh | hpo
                  · exact ((validOpaqueHost_props oh).2.1 c hoh).2.2.2.2.1
                  · exact hno_p p? hpo
            · exact hno_pa sr.path? hpa
        | pathAbsoluteNonAuth pa => exact ((validPathAbsoluteNonAuth_chars pa).2 c hbd).2.2.2
        | opaquePath op => exact ((validOpaquePath_chars op).1 c hbd).2.2.2.1
      · exact hno_q q? hqc

private theorem validRelativeBody_no_hash_q {uts : UTS46} {base : Option URLRecord}
    (body : ValidRelativeBody uts.toUTS46Oracle base) :
    ∀ c ∈ body.render.toList, c ≠ '?' ∧ c ≠ '#' := by
  have hno_p : ∀ (p? : Option ValidURLPort) c,
      c ∈ (p?.map (fun p : ValidURLPort => ":" ++ p.raw) |>.getD "").toList → c ≠ '?' ∧ c ≠ '#' := by
    intro p? c hpm
    cases p? with
    | none => simp at hpm
    | some p =>
        simp only [Option.map_some, Option.getD_some, String.toList_append, List.mem_append] at hpm
        rcases hpm with hh | hr
        · have : c = ':' := by simpa using hh
          subst this; decide
        · have hp := validURLPort_chars p c hr
          exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hno_pa : ∀ (pa? : Option ValidPathAbsolute) c,
      c ∈ (pa?.map (·.render) |>.getD "").toList → c ≠ '?' ∧ c ≠ '#' := by
    intro pa? c hpm
    cases pa? with
    | none => simp at hpm
    | some pa =>
        have hp := (validPathAbsolute_chars pa).2 c hpm
        exact ⟨hp.2.2.1, hp.2.2.2⟩
  intro c hc
  cases body with
  | pathAbsoluteNonAuth pa =>
      have hp := (validPathAbsoluteNonAuth_chars pa).2 c hc
      exact ⟨hp.2.2.1, hp.2.2.2⟩
  | pathRelativeSchemeLess pr =>
      have hp := (validPathRelative_chars pr.path).2 c hc
      exact ⟨hp.2.2.1, hp.2.2.2.1⟩
  | schemeRelativeSpecial _ _ _ sr =>
      simp only [ValidRelativeBody.render, ValidSchemeRelativeSpecial.render, String.toList_append,
        List.mem_append] at hc
      rcases hc with ((hsl | hh) | hpo) | hpa
      · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
        subst this; decide
      · have hp := (validHost_props sr.host).2.2.1 c hh
        exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
      · exact hno_p sr.port? c hpo
      · exact hno_pa sr.path? c hpa
  | schemeRelativeFile _ _ _ sr =>
      simp only [ValidRelativeBody.render, ValidSchemeRelativeFile.render, String.toList_append,
        List.mem_append] at hc
      rcases hc with hsl | hbd
      · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
        subst this; decide
      · cases hb : sr.body with
        | empty => simp [hb] at hbd
        | pathOnly p =>
            rw [hb] at hbd
            have hp := (validPathAbsolute_chars p).2 c hbd
            exact ⟨hp.2.2.1, hp.2.2.2⟩
        | hostAndPath hv p? =>
            rw [hb] at hbd
            simp only [String.toList_append, List.mem_append] at hbd
            rcases hbd with hh | hpa
            · have hp := (validHost_props hv).2.2.1 c hh
              exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
            · exact hno_pa p? c hpa
  | schemeRelative _ _ _ sr =>
      simp only [ValidRelativeBody.render, ValidSchemeRelative.render, String.toList_append,
        List.mem_append] at hc
      rcases hc with (hsl | hau) | hpa
      · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
        subst this; decide
      · cases hau_b : sr.auth with
        | empty => simp [hau_b, ValidOpaqueHostAndPort.render] at hau
        | hostPort oh p? =>
            rw [hau_b] at hau
            simp only [ValidOpaqueHostAndPort.render, String.toList_append, List.mem_append] at hau
            rcases hau with hoh | hpo
            · have hp := (validOpaqueHost_props oh).2.1 c hoh
              exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
            · exact hno_p p? c hpo
      · exact hno_pa sr.path? c hpa

private def absScheme {uts : UTS46} : ValidAbsoluteURL uts.toUTS46Oracle → ValidURLScheme
  | .special s .. => s
  | .file s .. => s
  | .nonSpecial s .. => s

private def absBodyRender {uts : UTS46} : ValidAbsoluteURL uts.toUTS46Oracle → String
  | .special _ _ b _ => b.render
  | .file _ _ b _ => b.render
  | .nonSpecial _ _ b _ => b.render

private def absQuery? {uts : UTS46} : ValidAbsoluteURL uts.toUTS46Oracle → Option ValidURLQuery
  | .special _ _ _ q? => q?
  | .file _ _ _ q? => q?
  | .nonSpecial _ _ _ q? => q?

private theorem validAbsoluteURL_render_eq {uts : UTS46} (a : ValidAbsoluteURL uts.toUTS46Oracle) :
    a.render = (absScheme a).raw ++ ":" ++ absBodyRender a ++
      ((absQuery? a).map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "") := by
  cases a <;> rfl

private theorem validAbsoluteURL_render_injective {uts : UTS46}
    {a₁ a₂ : ValidAbsoluteURL uts.toUTS46Oracle} (h : a₁.render = a₂.render) : a₁ = a₂ := by
  have scheme_split : ∀ (a : ValidAbsoluteURL uts.toUTS46Oracle),
      splitFirstChar (· == ':') a.render.toList =
        ((absScheme a).raw.toList, some (':',
          (absBodyRender a ++ ((absQuery? a).map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "")).toList)) := by
    intro a
    rw [validAbsoluteURL_render_eq]
    have hns : ∀ c ∈ (absScheme a).raw.toList, c ≠ ':' :=
      fun c hc => ((isURLSchemeString_chars (absScheme a).valid).2.2 c hc).2.1
    apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
    refine ⟨?_, (fun x hx => beq_false_of_ne (hns x hx)), rfl⟩
    simp [String.toList_append, show (":" : String).toList = [':'] from rfl, List.append_assoc]
  have hs1 := scheme_split a₁
  have hs2 := scheme_split a₂
  rw [h, hs2] at hs1
  have hraw : (absScheme a₁).raw = (absScheme a₂).raw :=
    string_ext_list (Prod.mk.inj hs1).1.symm
  have htail : absBodyRender a₁ ++ ((absQuery? a₁).map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "") =
      absBodyRender a₂ ++ ((absQuery? a₂).map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "") :=
    string_ext_list (Prod.mk.inj (Option.some.inj (Prod.mk.inj hs1).2)).2.symm
  have hbody_no_q : ∀ (a : ValidAbsoluteURL uts.toUTS46Oracle) c, c ∈ (absBodyRender a).toList → c ≠ '?' := by
    intro a c hc
    cases a with
    | special _ _ b _ =>
        simp only [absBodyRender, ValidSchemeRelativeSpecial.render, String.toList_append,
          List.append_assoc, List.mem_append] at hc
        rcases hc with hsl | hh | hpo | hpa
        · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
          subst this; decide
        · exact ((validHost_props b.host).2.2.1 c hh).2.2.2.1
        · cases hbp : b.port? with
          | none => simp [hbp] at hpo
          | some p =>
              rw [hbp] at hpo
              simp only [Option.map_some, Option.getD_some, String.toList_append, List.mem_append] at hpo
              rcases hpo with hc0 | hpr
              · have : c = ':' := by simpa using hc0
                subst this; decide
              · exact (validURLPort_chars p c hpr).2.2.2.2.1
        · cases hbpa : b.path? with
          | none => simp [hbpa] at hpa
          | some p => rw [hbpa] at hpa; exact ((validPathAbsolute_chars p).2 c hpa).2.2.1
    | file _ _ b _ =>
        simp only [absBodyRender, ValidSchemeRelativeFile.render, String.toList_append,
          List.mem_append] at hc
        rcases hc with hsl | hbd
        · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
          subst this; decide
        · cases hb : b.body with
          | empty => simp [hb] at hbd
          | pathOnly p => rw [hb] at hbd; exact ((validPathAbsolute_chars p).2 c hbd).2.2.1
          | hostAndPath hv p? =>
              rw [hb] at hbd
              simp only [String.toList_append, List.mem_append] at hbd
              rcases hbd with hh | hpa
              · exact ((validHost_props hv).2.2.1 c hh).2.2.2.1
              · cases p? with
                | none => simp at hpa
                | some p => exact ((validPathAbsolute_chars p).2 c hpa).2.2.1
    | nonSpecial _ _ b _ =>
        cases b with
        | schemeRelative sr =>
            simp only [absBodyRender, ValidNonSpecialBody.render, ValidSchemeRelative.render, String.toList_append,
              List.append_assoc, List.mem_append] at hc
            rcases hc with hsl | hau | hpa
            · have : c = '/' := by simp at hsl; rcases hsl with rfl | rfl <;> rfl
              subst this; decide
            · cases hau_b : sr.auth with
              | empty => simp [hau_b, ValidOpaqueHostAndPort.render] at hau
              | hostPort oh p? =>
                  rw [hau_b] at hau
                  simp only [ValidOpaqueHostAndPort.render, String.toList_append, List.mem_append] at hau
                  rcases hau with hoh | hpo
                  · exact ((validOpaqueHost_props oh).2.1 c hoh).2.2.2.1
                  · cases p? with
                    | none => simp at hpo
                    | some p =>
                        simp only [Option.map_some, Option.getD_some, String.toList_append, List.mem_append] at hpo
                        rcases hpo with hc0 | hpr
                        · have : c = ':' := by simpa using hc0
                          subst this; decide
                        · exact (validURLPort_chars p c hpr).2.2.2.2.1
            · cases hspa : sr.path? with
              | none => simp [hspa] at hpa
              | some p => rw [hspa] at hpa; exact ((validPathAbsolute_chars p).2 c hpa).2.2.1
        | pathAbsoluteNonAuth pa => exact ((validPathAbsoluteNonAuth_chars pa).2 c hc).2.2.1
        | opaquePath op => exact ((validOpaquePath_chars op).1 c hc).2.2.1
  have hq_toList : ∀ (q? : Option ValidURLQuery),
      (q?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "").toList =
      (q?.map (fun q : ValidURLQuery => '?' :: q.renderList) |>.getD []) := by
    intro q?; cases q? <;> simp [String.toList_append, show ("?" : String).toList = ['?'] from rfl,
      ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits]
  have htail_list := congrArg String.toList htail
  simp only [String.toList_append, hq_toList] at htail_list
  rcases split_query_body (hbody_no_q a₁) (hbody_no_q a₂) htail_list with ⟨hbody_l, hq_eq⟩
  have hbody := string_ext_list hbody_l
  cases a₁ with
  | special s1 hk1 b1 q1? =>
      cases a₂ with
      | special s2 hk2 b2 q2? =>
          simp only [absScheme, absBodyRender, absQuery?] at hraw hbody hq_eq
          have hs : s1 = s2 := by cases s1; cases s2; simp at hraw; subst hraw; rfl
          have hb := validSchemeRelativeSpecial_render_injective hbody
          subst hs; subst hb; subst hq_eq; rfl
      | file s2 hk2 b2 q2? =>
          simp only [absScheme] at hraw
          have hs : s1 = s2 := by cases s1; cases s2; simp at hraw; subst hraw; rfl
          subst hs; rw [hk1] at hk2; cases hk2
      | nonSpecial s2 hk2 b2 q2? =>
          simp only [absScheme] at hraw
          have hs : s1 = s2 := by cases s1; cases s2; simp at hraw; subst hraw; rfl
          subst hs; rw [hk1] at hk2; cases hk2
  | file s1 hk1 b1 q1? =>
      cases a₂ with
      | special s2 hk2 b2 q2? =>
          simp only [absScheme] at hraw
          have hs : s1 = s2 := by cases s1; cases s2; simp at hraw; subst hraw; rfl
          subst hs; rw [hk1] at hk2; cases hk2
      | file s2 hk2 b2 q2? =>
          simp only [absScheme, absBodyRender, absQuery?] at hraw hbody hq_eq
          have hs : s1 = s2 := by cases s1; cases s2; simp at hraw; subst hraw; rfl
          have hb := validSchemeRelativeFile_render_injective hbody
          subst hs; subst hb; subst hq_eq; rfl
      | nonSpecial s2 hk2 b2 q2? =>
          simp only [absScheme] at hraw
          have hs : s1 = s2 := by cases s1; cases s2; simp at hraw; subst hraw; rfl
          subst hs; rw [hk1] at hk2; cases hk2
  | nonSpecial s1 hk1 b1 q1? =>
      cases a₂ with
      | special s2 hk2 b2 q2? =>
          simp only [absScheme] at hraw
          have hs : s1 = s2 := by cases s1; cases s2; simp at hraw; subst hraw; rfl
          subst hs; rw [hk1] at hk2; cases hk2
      | file s2 hk2 b2 q2? =>
          simp only [absScheme] at hraw
          have hs : s1 = s2 := by cases s1; cases s2; simp at hraw; subst hraw; rfl
          subst hs; rw [hk1] at hk2; cases hk2
      | nonSpecial s2 hk2 b2 q2? =>
          simp only [absScheme, absBodyRender, absQuery?] at hraw hbody hq_eq
          have hs : s1 = s2 := by cases s1; cases s2; simp at hraw; subst hraw; rfl
          have hb := validNonSpecialBody_render_injective hbody
          subst hs; subst hb; subst hq_eq; rfl

private theorem validRelativeBody_render_injective {uts : UTS46} {base : Option URLRecord}
    {b₁ b₂ : ValidRelativeBody uts.toUTS46Oracle base} (h : b₁.render = b₂.render) : b₁ = b₂ := by
  have hc := congrArg String.toList h
  have pa_not_ds : ∀ (pa : ValidPathAbsoluteNonAuthority), ¬ ∃ r, pa.render.toList = '/' :: '/' :: r := by
    rintro pa ⟨r, hr⟩
    rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, hns⟩
    rw [hpa, List.cons.injEq] at hr
    exact hns (by rw [hr.2]; simp)
  have pr_not_slash : ∀ (pr : ValidPathRelativeSchemeLess), pr.render.toList.head? ≠ some '/' :=
    fun pr => (validPathRelative_chars pr.path).1
  cases b₁ with
  | pathAbsoluteNonAuth pa1 =>
      have hpa1 := (validPathAbsoluteNonAuth_chars pa1).1
      cases b₂ with
      | pathAbsoluteNonAuth pa2 =>
          have hp := validPathAbsolute_render_injective h
          cases pa1; cases pa2; simp only at hp; subst hp; rfl
      | pathRelativeSchemeLess pr2 =>
          exfalso; rcases hpa1 with ⟨r, hr, _⟩
          have heq : pa1.render.toList = pr2.render.toList := hc
          apply pr_not_slash pr2
          rw [← heq, hr]; rfl
      | schemeRelativeSpecial _ _ _ sr2 =>
          exfalso; apply pa_not_ds pa1
          refine ⟨sr2.render.toList.drop 2, ?_⟩
          have heq : pa1.render.toList = sr2.render.toList := hc
          rw [heq]
          simp [ValidSchemeRelativeSpecial.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
      | schemeRelativeFile _ _ _ sr2 =>
          exfalso; apply pa_not_ds pa1
          refine ⟨sr2.render.toList.drop 2, ?_⟩
          have heq : pa1.render.toList = sr2.render.toList := hc
          rw [heq]
          simp [ValidSchemeRelativeFile.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
      | schemeRelative _ _ _ sr2 =>
          exfalso; apply pa_not_ds pa1
          refine ⟨sr2.render.toList.drop 2, ?_⟩
          have heq : pa1.render.toList = sr2.render.toList := hc
          rw [heq]
          simp [ValidSchemeRelative.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
  | pathRelativeSchemeLess pr1 =>
      cases b₂ with
      | pathAbsoluteNonAuth pa2 =>
          exfalso; rcases (validPathAbsoluteNonAuth_chars pa2).1 with ⟨r, hr, _⟩
          have heq : pr1.render.toList = pa2.render.toList := hc
          apply pr_not_slash pr1
          rw [heq, hr]; rfl
      | pathRelativeSchemeLess pr2 =>
          have hp := validPathRelative_render_injective h
          cases pr1; cases pr2; simp only at hp; subst hp; rfl
      | schemeRelativeSpecial _ _ _ sr2 =>
          exfalso; apply pr_not_slash pr1
          have heq : pr1.render.toList = sr2.render.toList := hc
          rw [heq]
          simp [ValidSchemeRelativeSpecial.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
      | schemeRelativeFile _ _ _ sr2 =>
          exfalso; apply pr_not_slash pr1
          have heq : pr1.render.toList = sr2.render.toList := hc
          rw [heq]
          simp [ValidSchemeRelativeFile.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
      | schemeRelative _ _ _ sr2 =>
          exfalso; apply pr_not_slash pr1
          have heq : pr1.render.toList = sr2.render.toList := hc
          rw [heq]
          simp [ValidSchemeRelative.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
  | schemeRelativeSpecial u1 hb1 hsp1 sr1 =>
      cases b₂ with
      | pathAbsoluteNonAuth pa2 =>
          exfalso; apply pa_not_ds pa2
          refine ⟨sr1.render.toList.drop 2, ?_⟩
          have heq : sr1.render.toList = pa2.render.toList := hc
          rw [← heq]
          simp [ValidSchemeRelativeSpecial.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
      | pathRelativeSchemeLess pr2 =>
          exfalso; apply pr_not_slash pr2
          have heq : sr1.render.toList = pr2.render.toList := hc
          rw [← heq]
          simp [ValidSchemeRelativeSpecial.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
      | schemeRelativeSpecial u2 hb2 hsp2 sr2 =>
          have hu : u1 = u2 := Option.some.inj (hb1.symm.trans hb2)
          subst hu
          have hsr := validSchemeRelativeSpecial_render_injective h
          subst hsr; rfl
      | schemeRelativeFile u2 hb2 hf2 sr2 =>
          exfalso
          have hu : u1 = u2 := Option.some.inj (hb1.symm.trans hb2)
          subst hu; exact hsp1.2 hf2
      | schemeRelative u2 hb2 hnsp2 sr2 =>
          exfalso
          have hu : u1 = u2 := Option.some.inj (hb1.symm.trans hb2)
          subst hu; rw [hsp1.1] at hnsp2; cases hnsp2
  | schemeRelativeFile u1 hb1 hf1 sr1 =>
      cases b₂ with
      | pathAbsoluteNonAuth pa2 =>
          exfalso; apply pa_not_ds pa2
          refine ⟨sr1.render.toList.drop 2, ?_⟩
          have heq : sr1.render.toList = pa2.render.toList := hc
          rw [← heq]
          simp [ValidSchemeRelativeFile.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
      | pathRelativeSchemeLess pr2 =>
          exfalso; apply pr_not_slash pr2
          have heq : sr1.render.toList = pr2.render.toList := hc
          rw [← heq]
          simp [ValidSchemeRelativeFile.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
      | schemeRelativeSpecial u2 hb2 hsp2 sr2 =>
          exfalso
          have hu : u1 = u2 := Option.some.inj (hb1.symm.trans hb2)
          subst hu; exact hsp2.2 hf1
      | schemeRelativeFile u2 hb2 hf2 sr2 =>
          have hu : u1 = u2 := Option.some.inj (hb1.symm.trans hb2)
          subst hu
          have hsr := validSchemeRelativeFile_render_injective h
          subst hsr; rfl
      | schemeRelative u2 hb2 hnsp2 sr2 =>
          exfalso
          have hu : u1 = u2 := Option.some.inj (hb1.symm.trans hb2)
          subst hu; simp [isSpecialScheme, hf1] at hnsp2
  | schemeRelative u1 hb1 hnsp1 sr1 =>
      cases b₂ with
      | pathAbsoluteNonAuth pa2 =>
          exfalso; apply pa_not_ds pa2
          refine ⟨sr1.render.toList.drop 2, ?_⟩
          have heq : sr1.render.toList = pa2.render.toList := hc
          rw [← heq]
          simp [ValidSchemeRelative.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
      | pathRelativeSchemeLess pr2 =>
          exfalso; apply pr_not_slash pr2
          have heq : sr1.render.toList = pr2.render.toList := hc
          rw [← heq]
          simp [ValidSchemeRelative.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl]
      | schemeRelativeSpecial u2 hb2 hsp2 sr2 =>
          exfalso
          have hu : u1 = u2 := Option.some.inj (hb1.symm.trans hb2)
          subst hu; rw [hsp2.1] at hnsp1; cases hnsp1
      | schemeRelativeFile u2 hb2 hf2 sr2 =>
          exfalso
          have hu : u1 = u2 := Option.some.inj (hb1.symm.trans hb2)
          subst hu; simp [isSpecialScheme, hf2] at hnsp1
      | schemeRelative u2 hb2 hnsp2 sr2 =>
          have hu : u1 = u2 := Option.some.inj (hb1.symm.trans hb2)
          subst hu
          have hsr := validSchemeRelative_render_injective h
          subst hsr; rfl

private theorem validRelativeURLWithFragment_render_injective {req : Bool} {uts : UTS46}
    {base : Option URLRecord} {r₁ r₂ : ValidRelativeURLWithFragment req uts.toUTS46Oracle base}
    (h : r₁.render = r₂.render) : r₁ = r₂ := by
  have hq_toList : ∀ (q? : Option ValidURLQuery),
      (q?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "").toList =
      (q?.map (fun q : ValidURLQuery => '?' :: q.renderList) |>.getD []) := by
    intro q?; cases q? <;> simp [String.toList_append, show ("?" : String).toList = ['?'] from rfl,
      ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits]
  have hf_toList : ∀ (f? : Option ValidURLFragment),
      (f?.map (fun f : ValidURLFragment => "#" ++ f.render) |>.getD "").toList =
      (f?.map (fun f : ValidURLFragment => '#' :: f.renderList) |>.getD []) := by
    intro f?; cases f? <;> simp [String.toList_append, show ("#" : String).toList = ['#'] from rfl,
      ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits]
  have bq_no_hash : ∀ (body : ValidRelativeBody uts.toUTS46Oracle base) (q? : Option ValidURLQuery) c,
      c ∈ (body.render ++ (q?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "")).toList → c ≠ '#' := by
    intro body q? c hc
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hbd | hqc
    · exact (validRelativeBody_no_hash_q body c hbd).2
    · cases q? with
      | none => simp at hqc
      | some q =>
          simp only [Option.map_some, Option.getD_some, String.toList_append, List.mem_append] at hqc
          rcases hqc with hh | hqr
          · have : c = '?' := by simpa using hh
            subst this; decide
          · exact (validURLUnits_chars_str q c hqr).2.2.1
  have hno_op : ∀ (hb : if req then base.isSome = true ∧ ∀ b, base = some b → ¬ b.opaquePath
                       else ∀ b, base = some b → ¬ b.opaquePath) b,
      base = some b → ¬ b.opaquePath := by
    intro hb
    cases req
    · exact hb
    · exact hb.2
  cases r₁ with
  | opaqueBaseFrag b1 hb1 hop1 f1 =>
      cases r₂ with
      | opaqueBaseFrag b2 hb2 hop2 f2 =>
          have hb : b1 = b2 := Option.some.inj (hb1.symm.trans hb2)
          subst hb
          have hc := congrArg String.toList h
          simp only [ValidRelativeURLWithFragment.render, String.toList_append,
            show ("#" : String).toList = ['#'] from rfl, List.singleton_append, List.cons.injEq,
            true_and] at hc
          have hf := validURLUnits_render_injective (string_ext_list hc)
          subst hf; rfl
      | nonOpaque hbase2 _ _ _ =>
          exact False.elim (hno_op hbase2 b1 hb1 hop1)
  | nonOpaque hbase1 b1 q1? f1? =>
      cases r₂ with
      | opaqueBaseFrag b2 hb2 hop2 _ =>
          exact False.elim (hno_op hbase1 b2 hb2 hop2)
      | nonOpaque hbase2 b2 q2? f2? =>
          have hc := congrArg String.toList h
          simp only [ValidRelativeURLWithFragment.render, String.toList_append, hf_toList,
            List.append_assoc] at hc
          have hc' : (b1.render ++ (q1?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "")).toList ++
              (f1?.map (fun f : ValidURLFragment => '#' :: f.renderList) |>.getD []) =
              (b2.render ++ (q2?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "")).toList ++
              (f2?.map (fun f : ValidURLFragment => '#' :: f.renderList) |>.getD []) := by
            simpa [String.toList_append] using hc
          rcases split_frag_body (bq_no_hash b1 q1?) (bq_no_hash b2 q2?) hc' with ⟨hbq, hf_eq⟩
          simp only [String.toList_append, hq_toList] at hbq
          rcases split_query_body (fun c hc => (validRelativeBody_no_hash_q b1 c hc).1)
            (fun c hc => (validRelativeBody_no_hash_q b2 c hc).1) hbq with ⟨hbd, hq_eq⟩
          have hb := validRelativeBody_render_injective (string_ext_list hbd)
          subst hb; subst hq_eq; subst hf_eq; rfl

private theorem validRelativeURLWithFragment_scanSchemePrefix_none {req : Bool} {uts : UTS46}
    {base : Option URLRecord} (rel : ValidRelativeURLWithFragment req uts.toUTS46Oracle base) :
    scanSchemePrefixList rel.render.toList = none := by
  have qf_suf : ∀ (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      ((q?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "") ++
        (f?.map (fun f : ValidURLFragment => "#" ++ f.render) |>.getD "")).toList = [] ∨
      ∃ d tail, ((q?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "") ++
        (f?.map (fun f : ValidURLFragment => "#" ++ f.render) |>.getD "")).toList = d :: tail ∧
        isSchemeContChar d = false ∧ d ≠ ':' := by
    intro q? f?
    cases q? with
    | some q =>
        right
        refine ⟨'?', (q.render ++ (f?.map (fun f : ValidURLFragment => "#" ++ f.render) |>.getD "")).toList, ?_,
          by decide, by decide⟩
        simp [String.toList_append, show ("?" : String).toList = ['?'] from rfl]
    | none =>
        cases f? with
        | none => left; simp
        | some f =>
            right
            refine ⟨'#', f.render.toList, ?_, by decide, by decide⟩
            simp [String.toList_append, show ("#" : String).toList = ['#'] from rfl]
  cases rel with
  | opaqueBaseFrag _ _ _ frag =>
      simp [ValidRelativeURLWithFragment.render, String.toList_append,
        show ("#" : String).toList = ['#'] from rfl, scanSchemePrefixList,
        show isASCIIAlpha '#' = false from by decide]
  | nonOpaque hbase body q? f? =>
      have hr : (ValidRelativeURLWithFragment.nonOpaque hbase body q? f?).render.toList =
          body.render.toList ++
            ((q?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "") ++
              (f?.map (fun f : ValidURLFragment => "#" ++ f.render) |>.getD "")).toList := by
        simp [ValidRelativeURLWithFragment.render, String.toList_append, List.append_assoc]
      rw [hr]
      cases body with
      | pathRelativeSchemeLess pr =>
          have hno : scanSchemePrefixList pr.render.toList = none := by
            simpa [ValidPathRelativeSchemeLess.render, ValidPathRelative.render] using pr.noSchemePrefix
          exact scanSchemePrefixList_append_noncont hno (qf_suf q? f?)
      | pathAbsoluteNonAuth pa =>
          rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, _⟩
          simp [ValidRelativeBody.render, hpa, scanSchemePrefixList,
            show isASCIIAlpha '/' = false from by decide]
      | schemeRelativeSpecial _ _ _ sr =>
          simp [ValidRelativeBody.render, ValidSchemeRelativeSpecial.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl, scanSchemePrefixList,
            show isASCIIAlpha '/' = false from by decide]
      | schemeRelativeFile _ _ _ sr =>
          simp [ValidRelativeBody.render, ValidSchemeRelativeFile.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl, scanSchemePrefixList,
            show isASCIIAlpha '/' = false from by decide]
      | schemeRelative _ _ _ sr =>
          simp [ValidRelativeBody.render, ValidSchemeRelative.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl, scanSchemePrefixList,
            show isASCIIAlpha '/' = false from by decide]

private theorem validAbsoluteURL_scanSchemePrefix_some {uts : UTS46}
    (abs : ValidAbsoluteURL uts.toUTS46Oracle) (f? : Option ValidURLFragment) :
    scanSchemePrefixList (renderURLGrammar (.absolute abs f? : ValidURLDerivation uts.toUTS46Oracle none)).toList =
      some ((absScheme abs).lower,
        (absBodyRender abs ++ ((absQuery? abs).map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "") ++
          (f?.map (fun f : ValidURLFragment => "#" ++ f.render) |>.getD "")).toList) := by
  cases abs with
  | special s _ body q? =>
      have h := validURLScheme_chars_split s (body.render ++ (q?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "") ++
        (f?.map (fun f : ValidURLFragment => "#" ++ f.render) |>.getD "")).toList
      simpa [renderURLGrammar, ValidAbsoluteURL.render, absScheme, absBodyRender, absQuery?,
        String.toList_append, show (":" : String).toList = [':'] from rfl, List.append_assoc] using h
  | file s _ body q? =>
      have h := validURLScheme_chars_split s (body.render ++ (q?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "") ++
        (f?.map (fun f : ValidURLFragment => "#" ++ f.render) |>.getD "")).toList
      simpa [renderURLGrammar, ValidAbsoluteURL.render, absScheme, absBodyRender, absQuery?,
        String.toList_append, show (":" : String).toList = [':'] from rfl, List.append_assoc] using h
  | nonSpecial s _ body q? =>
      have h := validURLScheme_chars_split s (body.render ++ (q?.map (fun q : ValidURLQuery => "?" ++ q.render) |>.getD "") ++
        (f?.map (fun f : ValidURLFragment => "#" ++ f.render) |>.getD "")).toList
      simpa [renderURLGrammar, ValidAbsoluteURL.render, absScheme, absBodyRender, absQuery?,
        String.toList_append, show (":" : String).toList = [':'] from rfl, List.append_assoc] using h

/-- **Unambiguity (`#url-writing`)**: Any two patched URL grammar derivations with equal
    rendered strings are identical. -/
theorem ValidURLDerivation.unambiguous {uts : UTS46} {base : Option URLRecord}
    {d₁ d₂ : ValidURLDerivation uts.toUTS46Oracle base}
    (h : renderURLGrammar d₁ = renderURLGrammar d₂) : d₁ = d₂ := by
  have hf_toList : ∀ (f? : Option ValidURLFragment),
      (f?.map (fun f : ValidURLFragment => "#" ++ f.render) |>.getD "").toList =
      (f?.map (fun f : ValidURLFragment => '#' :: f.renderList) |>.getD []) := by
    intro f?; cases f? <;> simp [String.toList_append, show ("#" : String).toList = ['#'] from rfl,
      ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits]
  cases d₁ with
  | absolute a1 f1? =>
      cases d₂ with
      | absolute a2 f2? =>
          have hc := congrArg String.toList h
          simp only [renderURLGrammar, String.toList_append, hf_toList] at hc
          rcases split_frag_body (validAbsoluteURL_no_hash a1) (validAbsoluteURL_no_hash a2) hc with ⟨ha, hf⟩
          have ha' := validAbsoluteURL_render_injective (string_ext_list ha)
          subst ha'; subst hf; rfl
      | relative rel2 =>
          exfalso
          have h1 := validAbsoluteURL_scanSchemePrefix_some a1 f1?
          have h2 := validRelativeURLWithFragment_scanSchemePrefix_none rel2
          have hrend : (renderURLGrammar (.absolute a1 f1? : ValidURLDerivation uts.toUTS46Oracle none)).toList =
              (renderURLGrammar (.relative rel2 : ValidURLDerivation uts.toUTS46Oracle base)).toList := by
            simpa [renderURLGrammar] using congrArg String.toList h
          rw [hrend, show (renderURLGrammar (.relative rel2 : ValidURLDerivation uts.toUTS46Oracle base)) = rel2.render from rfl,
            h2] at h1
          cases h1
  | relative rel1 =>
      cases d₂ with
      | absolute a2 f2? =>
          exfalso
          have h1 := validRelativeURLWithFragment_scanSchemePrefix_none rel1
          have h2 := validAbsoluteURL_scanSchemePrefix_some a2 f2?
          have hrend : (renderURLGrammar (.relative rel1 : ValidURLDerivation uts.toUTS46Oracle base)).toList =
              (renderURLGrammar (.absolute a2 f2? : ValidURLDerivation uts.toUTS46Oracle none)).toList := by
            simpa [renderURLGrammar] using congrArg String.toList h
          rw [← hrend, show (renderURLGrammar (.relative rel1 : ValidURLDerivation uts.toUTS46Oracle base)) = rel1.render from rfl,
            h1] at h2
          cases h2
      | relative rel2 =>
          exact congrArg ValidURLDerivation.relative (validRelativeURLWithFragment_render_injective h)

/-! ## Section 3: Error Monotonicity, URL Units, Ports, Schemes, & Path Algebra -/

private theorem eq_nil_of_append_eq_nil_prefix {α : Type} {a b : List α}
    (hpref : ∃ tail, b = a ++ tail) (hb : b = []) : a = [] := by
  rcases hpref with ⟨tail, rfl⟩
  exact (List.append_eq_nil_iff.mp hb).1

private theorem validateURLUnitHead_append_nonhex_local (x : Char) (pre : List Char) (d : Char)
    (post : List Char) (hnonhex : isASCIIHexDigit d = false) :
    validateURLUnitHead x (pre ++ d :: post) = validateURLUnitHead x pre := by
  unfold validateURLUnitHead
  cases pre with
  | nil => cases post <;> simp [hnonhex]
  | cons _ ys => cases ys <;> simp [hnonhex]

private theorem validateURLUnitsList_append_nonhex_local (pre : List Char) (d : Char)
    (post : List Char) (hnonhex : isASCIIHexDigit d = false) :
    validateURLUnitsList (pre ++ d :: post) =
      validateURLUnitsList pre ++ validateURLUnitsList (d :: post) := by
  induction pre with
  | nil => simp [validateURLUnitsList]
  | cons x xs ih =>
      simp only [List.cons_append]
      conv => lhs; unfold validateURLUnitsList
      conv => rhs; lhs; unfold validateURLUnitsList
      rw [validateURLUnitHead_append_nonhex_local x xs d post hnonhex, ih, List.append_assoc]

/-! ### Error-prefix lemmas for all phases -/

private theorem phaseFragment_errors_prefix' (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    ∃ tail, (phaseFragment url errs cs).errors = errs ++ tail :=
  ⟨validateURLUnitsList cs, rfl⟩

private theorem phaseQuery_errors_prefix (enc : QueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseQuery enc url errs cs).errors = errs ++ tail := by
  unfold phaseQuery
  cases hsp : splitFirstChar (· == '#') cs with
  | mk qChars tail? =>
      cases tail? with
      | none => exact ⟨validateURLUnitsList qChars, rfl⟩
      | some p =>
          rcases phaseFragment_errors_prefix'
            { url with query := some (url.query.getD Infra.ASCIIString.empty ++ encodeQueryForSchemeRaw enc url.scheme (String.ofList qChars)),
                       fragment := some Infra.ASCIIString.empty }
            (errs ++ validateURLUnitsList qChars) p.2 with ⟨t, ht⟩
          exact ⟨validateURLUnitsList qChars ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phaseOpaquePath_errors_prefix (enc : QueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseOpaquePath enc url errs cs).errors = errs ++ tail := by
  unfold phaseOpaquePath
  cases splitFirstChar (fun c => c == '?' || c == '#') cs with
  | mk opChars tail? =>
      cases tail? with
      | none => exact ⟨validateURLUnitsList opChars, rfl⟩
      | some p =>
          dsimp only
          split
          · rcases phaseQuery_errors_prefix enc
              { url with path := appendOpaquePath url.path ⟨encodeOpaquePathChars true opChars, encodeOpaquePathChars_isASCII true opChars⟩,
                         query := some Infra.ASCIIString.empty }
              (errs ++ validateURLUnitsList opChars) p.2 with ⟨t, ht⟩
            exact ⟨validateURLUnitsList opChars ++ t, by simpa [List.append_assoc] using ht⟩
          · rcases phaseFragment_errors_prefix'
              { url with path := appendOpaquePath url.path ⟨encodeOpaquePathChars true opChars, encodeOpaquePathChars_isASCII true opChars⟩,
                         fragment := some Infra.ASCIIString.empty }
              (errs ++ validateURLUnitsList opChars) p.2 with ⟨t, ht⟩
            exact ⟨validateURLUnitsList opChars ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phasePathBody_errors_prefix (url : URLRecord) (errs : List ValidationError)
    (buf : List Char) (endDelim : Option Char) (cs : List Char) :
    ∃ tail, (phasePathBody url errs buf endDelim cs).2 = errs ++ tail := by
  induction cs generalizing url errs buf with
  | nil => exact ⟨_, rfl⟩
  | cons ch rest ih =>
      unfold phasePathBody
      dsimp only
      split
      · rcases ih (applyPathSegment url buf (some ch)).1
          (errs ++ (applyPathSegment url buf (some ch)).2) [] with ⟨t, ht⟩
        exact ⟨(applyPathSegment url buf (some ch)).2 ++ t, by simpa [List.append_assoc] using ht⟩
      · rcases ih url (errs ++ validateURLUnitHead ch rest)
          (buf ++ utf8PercentEncodeCharList inPathEncodeSet ch) with ⟨t, ht⟩
        exact ⟨validateURLUnitHead ch rest ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phasePath_errors_prefix (enc : QueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (initBuf cs : List Char) :
    ∃ tail, (phasePath enc url errs initBuf cs).errors = errs ++ tail := by
  unfold phasePath
  dsimp only
  cases hsp : Bikeshed2Lean.splitFirst (fun c => c == '?' || c == '#') cs with
  | mk pChars tail? =>
      cases hpb : phasePathBody url errs initBuf (tail?.map (·.1)) pChars with
      | mk u1 errs1 =>
          have ht1 : ∃ t1, errs1 = errs ++ t1 := by
            simpa [hpb] using phasePathBody_errors_prefix url errs initBuf (tail?.map (·.1)) pChars
          rcases ht1 with ⟨t1, ht1⟩
          cases tail? with
          | none =>
              simp [ht1]
          | some p =>
              dsimp only
              split
              · rcases phaseQuery_errors_prefix enc { u1 with query := some Infra.ASCIIString.empty } errs1 p.2 with ⟨t2, ht2⟩
                exact ⟨t1 ++ t2, by simpa [ht1, List.append_assoc] using ht2⟩
              · rcases phaseFragment_errors_prefix' { u1 with fragment := some Infra.ASCIIString.empty } errs1 p.2 with ⟨t2, ht2⟩
                exact ⟨t1 ++ t2, by simpa [ht1, List.append_assoc] using ht2⟩

private theorem phasePathStart_errors_prefix (enc : QueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phasePathStart enc url errs cs).errors = errs ++ tail := by
  unfold phasePathStart
  split
  · split
    · exact phasePath_errors_prefix enc url errs [] _
    · rcases phasePath_errors_prefix enc url (errs ++ [.invalidReverseSolidus]) [] _ with ⟨t, ht⟩
      exact ⟨.invalidReverseSolidus :: t, by simpa [List.append_assoc] using ht⟩
    · exact phasePath_errors_prefix enc url errs [] _
  · split
    · exact phaseQuery_errors_prefix enc { url with query := some Infra.ASCIIString.empty } errs _
    · exact phaseFragment_errors_prefix' { url with fragment := some Infra.ASCIIString.empty } errs _
    · exact phasePath_errors_prefix enc url errs [] _
    · exact ⟨[], by simp⟩
    · exact phasePath_errors_prefix enc url errs [] _

private theorem phasePort_errors_prefix (enc : QueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (pChars afterAuth : List Char) :
    ∃ tail, (phasePort enc url errs pChars afterAuth).errors = errs ++ tail := by
  unfold phasePort
  split
  · split
    · exact phasePathStart_errors_prefix enc url errs afterAuth
    · split
      · exact ⟨[_], rfl⟩
      · exact phasePathStart_errors_prefix enc _ errs afterAuth
  · exact ⟨[.portInvalid], rfl⟩

private theorem phaseHostPort_errors_prefix (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (hostPort afterAuth : List Char) :
    ∃ tail, (phaseHostPort hostFn uts enc url errs hostPort afterAuth).errors = errs ++ tail := by
  unfold phaseHostPort
  split
  · split
    · exact ⟨[.hostMissing], rfl⟩
    · dsimp only
      split
      · exact ⟨_, rfl⟩
      · rcases phasePort_errors_prefix enc _ (errs ++ (hostFn uts _ (!url.isSpecial)).errors) _ afterAuth with ⟨t, ht⟩
        exact ⟨(hostFn uts _ (!url.isSpecial)).errors ++ t, by simpa [List.append_assoc] using ht⟩
  · split
    · exact ⟨[.hostMissing], rfl⟩
    · dsimp only
      split
      · exact ⟨_, rfl⟩
      · rcases phasePathStart_errors_prefix enc _ (errs ++ (hostFn uts _ (!url.isSpecial)).errors) afterAuth with ⟨t, ht⟩
        exact ⟨(hostFn uts _ (!url.isSpecial)).errors ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phaseAuthority_errors_prefix (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    ∃ tail, (phaseAuthority hostFn uts enc url errs cs).errors = errs ++ tail := by
  unfold phaseAuthority
  dsimp only
  split
  · exact phaseHostPort_errors_prefix hostFn uts enc url errs _ _
  · split
    · exact ⟨List.replicate (splitOnChar '@' _).length .invalidCredentials ++ [.hostMissing],
        List.append_assoc _ _ _⟩
    · rcases phaseHostPort_errors_prefix hostFn uts enc _
          (errs ++ List.replicate (splitOnChar '@' _).length .invalidCredentials) _ _ with ⟨t, ht⟩
      exact ⟨_ ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phaseIgnoreSlashesAuthority_errors_prefix
    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    ∃ tail, (phaseIgnoreSlashesAuthority hostFn uts enc url errs cs).errors = errs ++ tail := by
  unfold phaseIgnoreSlashesAuthority
  dsimp only
  rcases phaseAuthority_errors_prefix hostFn uts enc url (errs ++ (stripLeadingIgnoreSlashes cs).2)
    (stripLeadingIgnoreSlashes cs).1 with ⟨t, ht⟩
  exact ⟨(stripLeadingIgnoreSlashes cs).2 ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phaseFileHost_errors_prefix (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    ∃ tail, (phaseFileHost hostFn uts enc url errs cs).errors = errs ++ tail := by
  unfold phaseFileHost
  dsimp only
  split
  · rcases phasePath_errors_prefix enc url (errs ++ [.fileInvalidWindowsDriveLetterHost]) _ _ with ⟨t, ht⟩
    exact ⟨.fileInvalidWindowsDriveLetterHost :: t, by simpa [List.append_assoc] using ht⟩
  · split
    · exact phasePathStart_errors_prefix enc _ errs _
    · split
      · exact ⟨_, rfl⟩
      · rcases phasePathStart_errors_prefix enc _ (errs ++ (hostFn uts _ (!url.isSpecial)).errors) _ with ⟨t, ht⟩
        exact ⟨(hostFn uts _ (!url.isSpecial)).errors ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phaseFileSlash_errors_prefix (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (base : Option URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseFileSlash hostFn uts enc base url errs cs).errors = errs ++ tail := by
  unfold phaseFileSlash
  split
  · exact phaseFileHost_errors_prefix hostFn uts enc url errs _
  · rcases phaseFileHost_errors_prefix hostFn uts enc url (errs ++ [.invalidReverseSolidus]) _ with ⟨t, ht⟩
    exact ⟨.invalidReverseSolidus :: t, by simpa [List.append_assoc] using ht⟩
  · exact phasePath_errors_prefix enc _ errs [] cs

private theorem phaseFile_errors_prefix (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (base : Option URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseFile hostFn uts enc base url errs cs).errors = errs ++ tail := by
  unfold phaseFile
  dsimp only
  split
  · exact phaseFileSlash_errors_prefix hostFn uts enc base _ errs _
  · rcases phaseFileSlash_errors_prefix hostFn uts enc base _ (errs ++ [.invalidReverseSolidus]) _ with ⟨t, ht⟩
    exact ⟨.invalidReverseSolidus :: t, by simpa [List.append_assoc] using ht⟩
  · split
    · split
      · split
        · exact ⟨[], by simp⟩
        · exact phaseQuery_errors_prefix enc _ errs _
        · exact phaseFragment_errors_prefix' _ errs _
        · split
          · exact phasePath_errors_prefix enc _ errs [] _
          · rcases phasePath_errors_prefix enc _ (errs ++ [.fileInvalidWindowsDriveLetter]) [] _ with ⟨t, ht⟩
            exact ⟨.fileInvalidWindowsDriveLetter :: t, by simpa [List.append_assoc] using ht⟩
      · exact phasePath_errors_prefix enc _ errs [] _
    · exact phasePath_errors_prefix enc _ errs [] _

private theorem phaseRelativeSlash_errors_prefix (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (b url : URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseRelativeSlash hostFn uts enc b url errs cs).errors = errs ++ tail := by
  unfold phaseRelativeSlash
  split
  · split
    · exact phaseIgnoreSlashesAuthority_errors_prefix hostFn uts enc url errs _
    · exact phaseAuthority_errors_prefix hostFn uts enc url errs _
  · split
    · rcases phaseIgnoreSlashesAuthority_errors_prefix hostFn uts enc url (errs ++ [.invalidReverseSolidus]) _ with ⟨t, ht⟩
      exact ⟨.invalidReverseSolidus :: t, by simpa [List.append_assoc] using ht⟩
    · exact phasePath_errors_prefix enc _ errs [] _
  · exact phasePath_errors_prefix enc _ errs [] _

private theorem phaseRelative_errors_prefix (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (b url : URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseRelative hostFn uts enc b url errs cs).errors = errs ++ tail := by
  unfold phaseRelative
  dsimp only
  split
  · exact phaseRelativeSlash_errors_prefix hostFn uts enc b _ errs _
  · split
    · rcases phaseRelativeSlash_errors_prefix hostFn uts enc b _ (errs ++ [.invalidReverseSolidus]) _ with ⟨t, ht⟩
      exact ⟨.invalidReverseSolidus :: t, by simpa [List.append_assoc] using ht⟩
    · exact phasePath_errors_prefix enc _ errs [] _
  · exact phaseQuery_errors_prefix enc _ errs _
  · exact phaseFragment_errors_prefix' _ errs _
  · exact ⟨[], by simp⟩
  · exact phasePath_errors_prefix enc _ errs [] _

private theorem phaseNoScheme_errors_prefix (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (base : Option URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseNoScheme hostFn uts enc base errs cs).errors = errs ++ tail := by
  unfold phaseNoScheme
  split
  · exact ⟨[.missingSchemeNonRelativeURL], rfl⟩
  · split
    · split
      · exact phaseFragment_errors_prefix' _ errs _
      · exact ⟨[.missingSchemeNonRelativeURL], rfl⟩
    · split
      · exact phaseRelative_errors_prefix hostFn uts enc _ _ errs cs
      · exact phaseFile_errors_prefix hostFn uts enc _ _ errs cs

/-! ### `ValidURLUnits` ↔ `validateURLUnitsList` -/

private theorem validateURLUnitsList_eq_nil_of_valid {excluded : Char → Bool}
    (hexcl : excluded '%' = false ∧ ∀ h, isASCIIHexDigit h = true → excluded h = false)
    (u : ValidURLUnits excluded) :
    validateURLUnitsList u.renderList = [] ∧ ∀ c ∈ u.renderList, excluded c = false := by
  rcases u with ⟨us, hall⟩
  change validateURLUnitsList (renderURLUnitsList us) = [] ∧
    ∀ c ∈ renderURLUnitsList us, excluded c = false
  induction us with
  | nil => simp [renderURLUnitsList, validateURLUnitsList]
  | cons unit rest ih =>
      have hu := hall unit List.mem_cons_self
      have hrest := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      cases unit with
      | cp c =>
          simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hu
          have hne_pct : c ≠ '%' := (isURLCodePoint_props hu.1).2.1
          have hv : validateURLUnitHead c (List.flatMap URLUnit.renderList rest) = [] := by
            simp [validateURLUnitHead, hu.1, hne_pct]
          refine ⟨?_, ?_⟩
          · simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
              List.cons_append, List.nil_append]
            conv => lhs; unfold validateURLUnitsList
            rw [hv, List.nil_append]
            exact hrest.1
          · intro x hx
            simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
              List.cons_append, List.nil_append, List.mem_cons] at hx
            rcases hx with rfl | hrx
            · exact hu.2
            · exact hrest.2 x hrx
      | pct h1 h2 =>
          simp only [URLUnit.valid, Bool.and_eq_true] at hu
          have h1x : isASCIIHexDigit h1 = true := hu.1.1.1.1
          have h2x : isASCIIHexDigit h2 = true := hu.1.1.1.2
          have hv_pct : validateURLUnitHead '%' (h1 :: h2 :: List.flatMap URLUnit.renderList rest) = [] := by
            simp [validateURLUnitHead, h1x, h2x]
          have hv_h1 : validateURLUnitHead h1 (h2 :: List.flatMap URLUnit.renderList rest) = [] := by
            simp [validateURLUnitHead, isASCIIHexDigit_isURLCodePoint h1x,
              (isASCIIHexDigit_no_delim h1x).1]
          have hv_h2 : validateURLUnitHead h2 (List.flatMap URLUnit.renderList rest) = [] := by
            simp [validateURLUnitHead, isASCIIHexDigit_isURLCodePoint h2x,
              (isASCIIHexDigit_no_delim h2x).1]
          refine ⟨?_, ?_⟩
          · simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
              List.cons_append, List.nil_append]
            conv => lhs; unfold validateURLUnitsList
            rw [hv_pct, List.nil_append]
            conv => lhs; unfold validateURLUnitsList
            rw [hv_h1, List.nil_append]
            conv => lhs; unfold validateURLUnitsList
            rw [hv_h2, List.nil_append]
            exact hrest.1
          · intro x hx
            simp only [renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
              List.cons_append, List.nil_append, List.mem_cons] at hx
            rcases hx with rfl | h1eq | h2eq | hrx
            · exact hexcl.1
            · rw [h1eq]; exact hexcl.2 h1 h1x
            · rw [h2eq]; exact hexcl.2 h2 h2x
            · exact hrest.2 x hrx

private theorem validURLUnits_of_validateURLUnitsList_eq_nil {excluded : Char → Bool}
    (hexcl : excluded '%' = false ∧ ∀ h, isASCIIHexDigit h = true → excluded h = false)
    (cs : List Char) (herr : validateURLUnitsList cs = [])
    (hno : ∀ c ∈ cs, excluded c = false) :
    ∃ u : ValidURLUnits excluded, u.renderList = cs := by
  match cs with
  | [] => exact ⟨⟨[], fun _ h => by cases h⟩, rfl⟩
  | c :: rest =>
      unfold validateURLUnitsList at herr
      rcases List.append_eq_nil_iff.mp herr with ⟨hhead, htail⟩
      have hno_c : excluded c = false := hno c List.mem_cons_self
      by_cases hc : c = '%'
      · subst hc
        unfold validateURLUnitHead at hhead
        cases rest with
        | nil => simp at hhead
        | cons h1 rest1 =>
            cases rest1 with
            | nil => simp at hhead
            | cons h2 tail =>
                dsimp only at hhead
                by_cases hhex : isASCIIHexDigit h1 && isASCIIHexDigit h2
                · simp only [hhex, Bool.not_true, beq_self_eq_true,
                    urlUnit_pct_not_urlCodePoint, Bool.not_false] at hhead
                  unfold validateURLUnitsList at htail
                  have htail1 := (List.append_eq_nil_iff.mp htail).2
                  unfold validateURLUnitsList at htail1
                  have htail2 := (List.append_eq_nil_iff.mp htail1).2
                  have hhex' := Bool.and_eq_true _ _ |>.mp hhex
                  have hnot_tail : ∀ x ∈ tail, excluded x = false := fun x hx =>
                    hno x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                  rcases validURLUnits_of_validateURLUnitsList_eq_nil hexcl tail htail2 hnot_tail with
                    ⟨ut, hut⟩
                  have huvalid : URLUnit.valid excluded (.pct h1 h2) = true := by
                    simp [URLUnit.valid, hhex'.1, hhex'.2, hexcl.1,
                      hexcl.2 h1 hhex'.1, hexcl.2 h2 hhex'.2]
                  refine ⟨⟨.pct h1 h2 :: ut.units, fun u hu => ?_⟩, ?_⟩
                  · rcases List.mem_cons.mp hu with rfl | hut_m
                    · exact huvalid
                    · exact ut.valid u hut_m
                  · simpa [ValidURLUnits.renderList, renderURLUnitsList, URLUnit.renderList] using hut
                · simp [hhex] at hhead
      · have hcp : isURLCodePoint c = true := by
          unfold validateURLUnitHead at hhead
          have hb : (c != '%') = true := by simp [hc]
          cases huc : isURLCodePoint c <;> simp [huc, hb] at hhead
          rfl
        rcases validURLUnits_of_validateURLUnitsList_eq_nil hexcl rest htail
          (fun x hx => hno x (List.mem_cons_of_mem _ hx)) with ⟨ut, hut⟩
        have huvalid : URLUnit.valid excluded (.cp c) = true := by
          simp [URLUnit.valid, hcp, hno_c]
        refine ⟨⟨.cp c :: ut.units, fun u hu => ?_⟩, ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hut_m
          · exact huvalid
          · exact ut.valid u hut_m
        · simpa [ValidURLUnits.renderList, renderURLUnitsList, URLUnit.renderList] using hut
termination_by cs.length

private theorem excl_query_props :
    (fun _ : Char => false) '%' = false ∧
      ∀ h, isASCIIHexDigit h = true → (fun _ : Char => false) h = false :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem excl_pathSeg_props :
    (fun c => c == '/' || c == '?') '%' = false ∧
      ∀ h, isASCIIHexDigit h = true → (fun c => c == '/' || c == '?') h = false :=
  ⟨rfl, fun h hh => by
    have hp := isASCIIHexDigit_no_delim hh
    simp [beq_false_of_ne hp.2.1, beq_false_of_ne hp.2.2.2.1]⟩

private theorem excl_opaquePath_props :
    (fun c => c == '?') '%' = false ∧
      ∀ h, isASCIIHexDigit h = true → (fun c => c == '?') h = false :=
  ⟨rfl, fun _ hh => beq_false_of_ne (isASCIIHexDigit_no_delim hh).2.2.2.1⟩

private theorem validURLPathSegment_head_ne_nil {s : ValidURLPathSegment}
    (h : s.renderList ≠ []) : s.units ≠ [] := by
  intro he
  apply h
  simp [ValidURLUnits.renderList, renderURLUnitsList, he]

/-! ### Scheme & Port Helpers -/

private theorem scanSchemePrefixList_some_iff (cs : List Char) (schemeStr : String)
    (afterColon : List Char) :
    scanSchemePrefixList cs = some (schemeStr, afterColon) ↔
      ∃ s : ValidURLScheme, cs = s.raw.toList ++ ':' :: afterColon ∧ schemeStr = s.lower := by
  constructor
  · intro h
    cases cs with
    | nil => simp [scanSchemePrefixList] at h
    | cons c0 rest =>
        simp only [scanSchemePrefixList] at h
        by_cases ha : isASCIIAlpha c0
        · simp only [ha, ↓reduceIte] at h
          cases hsp : splitFirstChar (fun c => !isSchemeContChar c) rest with
          | mk tail tail? =>
              rw [hsp] at h
              cases tail? with
              | none => simp at h
              | some p =>
                  rcases p with ⟨d, ac⟩
                  by_cases hd : d = ':'
                  · subst hd
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨hsch, rfl⟩
                    have hfs := (splitFirstChar_eq_some_iff (fun c => !isSchemeContChar c) rest tail ':' ac).mp hsp
                    have hall : tail.all isSchemeContChar = true := by
                      rw [List.all_eq_true]
                      intro x hx
                      have := hfs.2.1 x hx
                      simpa using this
                    have hval : isURLSchemeString (String.ofList (c0 :: tail)) = true := by
                      simp only [isURLSchemeString, String.toList_ofList, ha, Bool.true_and]
                      exact hall
                    refine ⟨⟨String.ofList (c0 :: tail), hval⟩, ?_, ?_⟩
                    · simp [hfs.1]
                    · simp only [ValidURLScheme.lower, asciiLowercase, Infra.asciiLowercase,
                        Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.StringLike.ofChars_string,
                        String.toList_ofList]
                      exact hsch.symm
                  · exfalso
                    split at h
                    · next heq => exact hd (Prod.mk.inj (Option.some.inj (Prod.mk.inj heq).2)).1
                    · cases h
        · simp [ha] at h
  · rintro ⟨s, rfl, rfl⟩
    exact validURLScheme_chars_split s afterColon

private theorem validURLPort_of_digits {pChars : List Char} (hall : pChars.all isASCIIDigit = true)
    (hparse : pChars = [] ∨ parseDecNatList pChars ≤ 65535) :
    ∃ p : ValidURLPort, p.raw.toList = pChars := by
  have hval : isValidPortString (String.ofList pChars) = true := by
    rcases hparse with rfl | hle
    · decide
    · simp [isValidPortString, hall, hle]
  exact ⟨⟨String.ofList pChars, hval⟩, by simp⟩

private theorem validURLPort_parse_iff (scheme : Infra.ASCIIString) (p : ValidURLPort) :
    p.raw.toList.all isASCIIDigit = true ∧
      ((p.raw.toList = [] ∧ p.eval scheme = none) ∨
       (p.raw.toList ≠ [] ∧ parsePortBuffer scheme p.raw.toList = .ok (p.eval scheme))) := by
  have hv := p.valid
  simp only [isValidPortString, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with h0 | ⟨hall, hle⟩
  · refine ⟨by simp [h0], Or.inl ⟨by simp [h0], ?_⟩⟩
    simp [ValidURLPort.eval, h0]
  · by_cases hemp : p.raw = ""
    · refine ⟨hall, Or.inl ⟨by simp [hemp], by simp [ValidURLPort.eval, hemp]⟩⟩
    · have hne : p.raw.toList ≠ [] := fun h => hemp (string_ext_list (by simpa using h))
      refine ⟨hall, Or.inr ⟨hne, ?_⟩⟩
      unfold parsePortBuffer ValidURLPort.eval
      have hb : (p.raw == "") = false := beq_false_of_ne hemp
      have hlt : ¬ (parseDecNatList p.raw.toList ≥ 65536) := by omega
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hlt]
      by_cases hdef : defaultPort scheme = some (UInt16.ofNat (parseDecNatList p.raw.toList))
      · simp [hdef]
      · simp [hdef, Ne.symm hdef]

private theorem parsePortBuffer_ok_lt (scheme : Infra.ASCIIString) (pChars : List Char) (portVal : Option UInt16)
    (hok : parsePortBuffer scheme pChars = .ok portVal) :
    parseDecNatList pChars ≤ 65535 ∧
      ∀ (p : ValidURLPort), p.raw.toList = pChars → p.raw ≠ "" → p.eval scheme = portVal := by
  unfold parsePortBuffer at hok
  dsimp only at hok
  by_cases hge : parseDecNatList pChars ≥ 65536
  · simp [hge] at hok
  · have hle : parseDecNatList pChars ≤ 65535 := by omega
    simp only [hge, ↓reduceIte] at hok
    refine ⟨hle, fun p hp hne => ?_⟩
    unfold ValidURLPort.eval
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hp]
    by_cases hdef : defaultPort scheme = some (UInt16.ofNat (parseDecNatList p.raw.toList))
    · simp_all
    · have hdef' : some (UInt16.ofNat (parseDecNatList p.raw.toList)) ≠ defaultPort scheme := Ne.symm hdef
      simp_all

/-! ### Windows Drive Letter & `stripLeadingIgnoreSlashes` Helpers -/

private theorem startsWithWindowsDriveLetterList_append_qf (xs qf : List Char)
    (hqf : qf = [] ∨ qf.head? = some '?' ∨ qf.head? = some '#') :
    startsWithWindowsDriveLetterList (xs ++ qf) = startsWithWindowsDriveLetterList xs := by
  rw [startsWithWindowsDriveLetterList_eq, startsWithWindowsDriveLetterList_eq]
  cases xs with
  | nil =>
      rcases hqf with rfl | hq | hf
      · rfl
      · cases qf with
        | nil => cases hq
        | cons c1 r1 =>
            simp only [List.head?_cons, Option.some.injEq] at hq
            subst hq
            cases r1 with
            | nil => rfl
            | cons c2 r2 =>
                cases r2 <;> simp [isWindowsDriveLetter, show Infra.isASCIIAlpha '?' = false from by decide]
      · cases qf with
        | nil => cases hf
        | cons c1 r1 =>
            simp only [List.head?_cons, Option.some.injEq] at hf
            subst hf
            cases r1 with
            | nil => rfl
            | cons c2 r2 =>
                cases r2 <;> simp [isWindowsDriveLetter, show Infra.isASCIIAlpha '#' = false from by decide]
  | cons c1 rest1 =>
      cases rest1 with
      | nil =>
          rcases hqf with rfl | hq | hf
          · rfl
          · cases qf with
            | nil => cases hq
            | cons c2 r2 =>
                simp only [List.head?_cons, Option.some.injEq] at hq
                subst hq
                cases r2 <;> simp [isWindowsDriveLetter]
          · cases qf with
            | nil => cases hf
            | cons c2 r2 =>
                simp only [List.head?_cons, Option.some.injEq] at hf
                subst hf
                cases r2 <;> simp [isWindowsDriveLetter]
      | cons c2 rest2 =>
          cases rest2 with
          | nil =>
              rcases hqf with rfl | hq | hf
              · simp
              · cases qf with
                | nil => cases hq
                | cons c3 r3 =>
                    simp only [List.head?_cons, Option.some.injEq] at hq
                    subst hq
                    simp
              · cases qf with
                | nil => cases hf
                | cons c3 r3 =>
                    simp only [List.head?_cons, Option.some.injEq] at hf
                    subst hf
                    simp
          | cons c3 rest3 =>
              simp

private theorem stripLeadingIgnoreSlashes_eq_nil_iff (cs : List Char) :
    (stripLeadingIgnoreSlashes cs).2 = [] ↔
      cs.head? ≠ some '/' ∧ cs.head? ≠ some '\\' ∧ stripLeadingIgnoreSlashes cs = (cs, []) := by
  constructor
  · intro herr
    cases cs with
    | nil => simp [stripLeadingIgnoreSlashes]
    | cons c rest =>
        by_cases hs : c = '/'
        · subst hs; simp [stripLeadingIgnoreSlashes] at herr
        · by_cases hbs : c = '\\'
          · subst hbs; simp [stripLeadingIgnoreSlashes] at herr
          · refine ⟨by simp [hs], by simp [hbs], ?_⟩
            unfold stripLeadingIgnoreSlashes
            split <;> simp_all
  · rintro ⟨_, _, h⟩
    rw [h]

private theorem stripLeadingIgnoreSlashes_of_heads (cs : List Char)
    (hs : cs.head? ≠ some '/') (hbs : cs.head? ≠ some '\\') :
    stripLeadingIgnoreSlashes cs = (cs, []) := by
  cases cs with
  | nil => rfl
  | cons c rest =>
      have h1 : c ≠ '/' := fun h => hs (by simp [h])
      have h2 : c ≠ '\\' := fun h => hbs (by simp [h])
      unfold stripLeadingIgnoreSlashes
      split <;> simp_all

private theorem splitFirstChar_eq_pair_none (p : Char → Bool) (xs : List Char)
    (h : ∀ c ∈ xs, p c = false) : splitFirstChar p xs = (xs, none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      simp [splitFirstChar, Bikeshed2Lean.splitFirst, hx, ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

/-! ### Canonical Query+Fragment Tails, `phaseFragment`, `phaseQuery`, `phaseOpaquePath` -/

private def qfRenderList (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) : List Char :=
  (q?.map (fun q => '?' :: q.renderList) |>.getD []) ++
    (f?.map (fun f => '#' :: f.renderList) |>.getD [])

private theorem qfRenderList_head_props (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    qfRenderList q? f? = [] ∨
      (qfRenderList q? f?).head? = some '?' ∨
      (qfRenderList q? f?).head? = some '#' := by
  cases q? with
  | some q => right; left; simp [qfRenderList]
  | none =>
      cases f? with
      | some f => right; right; simp [qfRenderList]
      | none => left; simp [qfRenderList]

private theorem qfRenderList_none_of_none : qfRenderList none none = [] := rfl

@[simp] private theorem asciiString_empty_append (s : Infra.ASCIIString) :
    Infra.ASCIIString.empty ++ s = s :=
  Infra.ASCIIString.ext (by simp [Infra.ASCIIString.empty])

private theorem phaseFragment_complete (enc : QueryEncoder) (url : URLRecord)
    (hfr : url.fragment = none) (f : ValidURLFragment) :
    phaseFragment { url with fragment := some Infra.ASCIIString.empty } [] f.renderList =
      ⟨some (attachQueryFragment enc url none (some f)), []⟩ := by
  have herr := (validateURLUnitsList_eq_nil_of_valid excl_query_props f).1
  unfold ValidURLUnits.renderList at herr
  unfold phaseFragment attachQueryFragment
  simp only [hfr, Option.getD_none, Option.getD_some, asciiString_empty_append, List.nil_append,
    ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits, herr]

private theorem phaseFragment_sound (enc : QueryEncoder) (url : URLRecord)
    (hfr : url.fragment = none) (cs : List Char) {u : URLRecord}
    (hp : phaseFragment { url with fragment := some Infra.ASCIIString.empty } [] cs = ⟨some u, []⟩) :
    ∃ f : ValidURLFragment, f.renderList = cs ∧ u = attachQueryFragment enc url none (some f) := by
  unfold phaseFragment at hp
  simp only [List.nil_append, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
  rcases hp with ⟨hu, herr⟩
  rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_query_props cs herr (fun _ _ => rfl) with ⟨f, hf⟩
  refine ⟨f, hf, ?_⟩
  rw [← hu]
  have hf_eq : renderURLUnitsList f.units = cs := hf
  simp [attachQueryFragment, hfr, ValidURLUnits.render, renderURLUnits, hf_eq]

private theorem phaseQuery_complete (enc : QueryEncoder) (url : URLRecord)
    (hq : url.query = none) (hfr : url.fragment = none)
    (q : ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseQuery enc { url with query := some Infra.ASCIIString.empty } []
        (q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD [])) =
      ⟨some (attachQueryFragment enc url (some q) f?), []⟩ := by
  have hno : ∀ c ∈ q.renderList, c ≠ '#' := fun c hc =>
    (validURLUnits_chars q c hc).2.2.1
  have herr_q := (validateURLUnitsList_eq_nil_of_valid excl_query_props q).1
  unfold ValidURLUnits.renderList at herr_q
  have hs := splitFirstChar_opt_sep '#' (fun f : ValidURLFragment => '#' :: f.renderList)
    q.renderList f? hno (fun _ => rfl)
  unfold phaseQuery
  rw [hs]
  cases f? with
  | none =>
      simp [attachQueryFragment, hq, hfr, herr_q, ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits]
  | some f =>
      simp only [Option.map_some, List.tail_cons]
      have hpf := phaseFragment_complete enc
        { url with query := some (encodeQueryForSchemeRaw enc url.scheme (String.ofList q.renderList)) } hfr f
      simpa [attachQueryFragment, hq, herr_q, ValidURLUnits.render, ValidURLUnits.renderList,
        renderURLUnits] using hpf

private theorem phaseQuery_sound (enc : QueryEncoder) (url : URLRecord)
    (hq : url.query = none) (hfr : url.fragment = none)
    (cs : List Char) {u : URLRecord}
    (hp : phaseQuery enc { url with query := some Infra.ASCIIString.empty } [] cs = ⟨some u, []⟩) :
    ∃ (q : ValidURLQuery) (f? : Option ValidURLFragment),
      cs = q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD []) ∧
      u = attachQueryFragment enc url (some q) f? := by
  unfold phaseQuery at hp
  cases hsp : splitFirstChar (· == '#') cs with
  | mk qChars tail? =>
      rw [hsp] at hp
      cases tail? with
      | none =>
          simp only [List.nil_append, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
          rcases hp with ⟨hu, herr⟩
          rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_query_props qChars herr
            (fun _ _ => rfl) with ⟨q, hqr⟩
          have hcs : cs = qChars := by
            simpa [hsp] using ((splitFirstChar_eq_none_iff (· == '#') cs).mp (by rw [hsp])).1.symm
          refine ⟨q, none, ?_, ?_⟩
          · simp [hcs, hqr]
          · rw [← hu]
            have hqr' : renderURLUnitsList q.units = qChars := hqr
            simp [attachQueryFragment, hq, hfr, ValidURLUnits.render, renderURLUnits, hqr']
      | some p =>
          rcases p with ⟨d, fChars⟩
          have hfs := (splitFirstChar_eq_some_iff (· == '#') cs qChars d fChars).mp hsp
          have hd : d = '#' := beq_iff_eq.mp hfs.2.2
          subst hd
          have herr_q : validateURLUnitsList qChars = [] :=
            eq_nil_of_append_eq_nil_prefix
              (phaseFragment_errors_prefix' _ (validateURLUnitsList qChars) fChars)
              (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
          dsimp only at hp
          rw [herr_q, List.nil_append] at hp
          rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_query_props qChars herr_q
            (fun _ _ => rfl) with ⟨q, hqr⟩
          rcases phaseFragment_sound enc
            { url with query := some (encodeQueryForSchemeRaw enc url.scheme (String.ofList qChars)) }
            hfr fChars hp with ⟨f, hfr_eq, hu⟩
          refine ⟨q, some f, ?_, ?_⟩
          · simp [hfs.1, hqr, hfr_eq]
          · have hqr' : renderURLUnitsList q.units = qChars := hqr
            simpa [attachQueryFragment, hq, hfr, ValidURLUnits.render, renderURLUnits, hqr'] using hu

private theorem phaseOpaquePath_complete (enc : QueryEncoder) (url : URLRecord)
    (hq : url.query = none) (hfr : url.fragment = none) (hop_empty : url.path = .opaque Infra.ASCIIString.empty)
    (op : ValidOpaquePath) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseOpaquePath enc url [] (op.render.toList ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc { url with path := .opaque ⟨encodeOpaquePathChars (q?.isSome || f?.isSome) op.render.toList, encodeOpaquePathChars_isASCII _ _⟩ } q? f?), []⟩ := by
  have hno_qf : ∀ c ∈ op.render.toList, c ≠ '?' ∧ c ≠ '#' := fun c hc =>
    let p := (validOpaquePath_chars op).1 c hc
    ⟨p.2.2.1, p.2.2.2.1⟩
  have herr_op : validateURLUnitsList op.render.toList = [] := by
    simpa [ValidOpaquePath.render, ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits] using
      (validateURLUnitsList_eq_nil_of_valid excl_opaquePath_props op.body).1
  unfold phaseOpaquePath
  cases q? with
  | none =>
      cases f? with
      | none =>
          have hnone : splitFirstChar (fun c => c == '?' || c == '#') (op.render.toList ++ qfRenderList none none) =
              (op.render.toList, none) := by
            simp only [qfRenderList_none_of_none, List.append_nil]
            apply splitFirstChar_eq_pair_none
            intro c hc
            have h := hno_qf c hc
            simp [beq_false_of_ne h.1, beq_false_of_ne h.2]
          rw [hnone]
          simp [hop_empty, appendOpaquePath, herr_op, attachQueryFragment]
      | some f =>
          have hsome : splitFirstChar (fun c => c == '?' || c == '#') (op.render.toList ++ qfRenderList none (some f)) =
              (op.render.toList, some ('#', f.renderList)) := by
            apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
            refine ⟨by simp [qfRenderList], (fun c hc => ?_), rfl⟩
            have h := hno_qf c hc
            simp [beq_false_of_ne h.1, beq_false_of_ne h.2]
          rw [hsome]
          simp only [List.nil_append, herr_op, show ('#' == '?') = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          have hpf := phaseFragment_complete enc
            { url with path := .opaque ⟨encodeOpaquePathChars true op.render.toList, encodeOpaquePathChars_isASCII _ _⟩ } hfr f
          simpa [hop_empty, appendOpaquePath, attachQueryFragment, hq] using hpf
  | some q =>
      have hsome : splitFirstChar (fun c => c == '?' || c == '#') (op.render.toList ++ qfRenderList (some q) f?) =
          (op.render.toList, some ('?', q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD []))) := by
        apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
        refine ⟨by simp [qfRenderList], (fun c hc => ?_), rfl⟩
        have h := hno_qf c hc
        simp [beq_false_of_ne h.1, beq_false_of_ne h.2]
      rw [hsome]
      simp only [List.nil_append, herr_op, beq_self_eq_true, ↓reduceIte]
      have hpq := phaseQuery_complete enc
        { url with path := .opaque ⟨encodeOpaquePathChars true op.render.toList, encodeOpaquePathChars_isASCII _ _⟩ } hq hfr q f?
      simpa [hop_empty, appendOpaquePath, attachQueryFragment] using hpq

private theorem phaseOpaquePath_sound (enc : QueryEncoder) (url : URLRecord)
    (hq : url.query = none) (hfr : url.fragment = none) (hop_empty : url.path = .opaque Infra.ASCIIString.empty)
    (cs : List Char) (hns : cs.head? ≠ some '/') {u : URLRecord}
    (hp : phaseOpaquePath enc url [] cs = ⟨some u, []⟩) :
    ∃ (op : ValidOpaquePath) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      cs = op.render.toList ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc { url with path := .opaque ⟨encodeOpaquePathChars (q?.isSome || f?.isSome) op.render.toList, encodeOpaquePathChars_isASCII _ _⟩ } q? f? := by
  unfold phaseOpaquePath at hp
  cases hsp : splitFirstChar (fun c => c == '?' || c == '#') cs with
  | mk opChars tail? =>
      rw [hsp] at hp
      have mkOpaquePath (herr : validateURLUnitsList opChars = [])
          (hnoq : ∀ c ∈ opChars, c ≠ '?') (hop_ns : opChars.head? ≠ some '/') :
          ∃ op : ValidOpaquePath, op.render.toList = opChars := by
        rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_opaquePath_props opChars herr
          (fun c hc => beq_false_of_ne (hnoq c hc)) with ⟨body, hb⟩
        have hns' : body.units.head? ≠ some (.cp '/') := by
          intro he
          apply hop_ns
          rw [← hb]
          cases hub : body.units with
          | nil => rw [hub] at he; cases he
          | cons u0 rest0 =>
              rw [hub] at he
              simp only [List.head?_cons, Option.some.injEq] at he
              subst he
              simp [ValidURLUnits.renderList, renderURLUnitsList, URLUnit.renderList, hub]
        have hb' : renderURLUnitsList body.units = opChars := hb
        exact ⟨⟨body, hns'⟩, by simpa [ValidOpaquePath.render, ValidURLUnits.render, renderURLUnits] using hb'⟩
      cases tail? with
      | none =>
          simp only [List.nil_append, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
          rcases hp with ⟨hu, herr⟩
          have hfs := (splitFirstChar_eq_none_iff (fun c => c == '?' || c == '#') cs).mp (by rw [hsp])
          have hcs_op : cs = opChars := by simpa [hsp] using hfs.1.symm
          have hnoq : ∀ c ∈ opChars, c ≠ '?' := fun c hc => by
            have hb := hfs.2 c (by rw [hcs_op]; exact hc)
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
            exact hb.1
          have hop_ns : opChars.head? ≠ some '/' := by rwa [← hcs_op]
          rcases mkOpaquePath herr hnoq hop_ns with ⟨op, hop⟩
          refine ⟨op, none, none, ?_, ?_⟩
          · simp [hcs_op, hop, qfRenderList]
          · rw [← hu]
            simp [hop_empty, appendOpaquePath, attachQueryFragment, hop]
      | some p =>
          rcases p with ⟨d, tail⟩
          have hfs := (splitFirstChar_eq_some_iff (fun c => c == '?' || c == '#') cs opChars d tail).mp hsp
          have hnoq : ∀ c ∈ opChars, c ≠ '?' := fun c hc => by
            have hb := hfs.2.1 c hc
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
            exact hb.1
          have hop_ns : opChars.head? ≠ some '/' := by
            intro he
            apply hns
            cases opChars with
            | nil => cases he
            | cons c0 _ => simp [hfs.1] at *; exact he
          by_cases hd : d = '?'
          · subst hd
            simp only [List.nil_append, beq_self_eq_true, ↓reduceIte] at hp
            have herr : validateURLUnitsList opChars = [] :=
              eq_nil_of_append_eq_nil_prefix
                (phaseQuery_errors_prefix enc _ (validateURLUnitsList opChars) tail)
                (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
            rw [herr] at hp
            rcases mkOpaquePath herr hnoq hop_ns with ⟨op, hop⟩
            rcases phaseQuery_sound enc
              { url with path := appendOpaquePath url.path ⟨encodeOpaquePathChars true opChars, encodeOpaquePathChars_isASCII true opChars⟩ }
              hq hfr tail hp with ⟨q, f?, htail, hu⟩
            refine ⟨op, some q, f?, ?_, ?_⟩
            · simp [hfs.1, hop, qfRenderList, htail]
            · simpa [hop_empty, appendOpaquePath, hop] using hu
          · have hd_hash : d = '#' := by
              have hbd := hfs.2.2
              simp only [Bool.or_eq_true, beq_iff_eq] at hbd
              rcases hbd with hq' | hf'
              · exact False.elim (hd hq')
              · exact hf'
            subst hd_hash
            simp only [List.nil_append, show ('#' == '?') = false from rfl, Bool.false_eq_true,
              ↓reduceIte] at hp
            have herr : validateURLUnitsList opChars = [] :=
              eq_nil_of_append_eq_nil_prefix
                (phaseFragment_errors_prefix' _ (validateURLUnitsList opChars) tail)
                (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
            rw [herr] at hp
            rcases mkOpaquePath herr hnoq hop_ns with ⟨op, hop⟩
            rcases phaseFragment_sound enc
              { url with path := appendOpaquePath url.path ⟨encodeOpaquePathChars true opChars, encodeOpaquePathChars_isASCII true opChars⟩ }
              hfr tail hp with ⟨f, htail, hu⟩
            refine ⟨op, none, some f, ?_, ?_⟩
            · simp [hfs.1, hop, qfRenderList, htail]
            · simpa [hop_empty, appendOpaquePath, hop] using hu

/-! ### `phasePathBody` and `phasePath` Algebra -/

private theorem applyPathSegment_nonSlash_eq_none (url : URLRecord) (buf : List Char) (c : Option Char)
    (hc : c = none ∨ ∃ d, c = some d ∧ d ≠ '/' ∧ (!url.isSpecial ∨ d ≠ '\\')) :
    applyPathSegment url buf c = ((applyPathSegment url buf none).1, []) := by
  unfold applyPathSegment
  have hnot : (url.isSpecial && (c == some '\\')) = false := by
    rcases hc with rfl | ⟨d, rfl, _, hns⟩
    · simp
    · by_cases hsp : url.isSpecial
      · have hne : d ≠ '\\' := by simp [hsp] at hns; exact hns
        simp [hsp, beq_false_of_ne hne]
      · simp [hsp]
  have hnc : c ≠ some '/' := by
    rcases hc with rfl | ⟨d, rfl, hnsl, _⟩
    · simp
    · exact fun h => hnsl (Option.some.inj h)
  have hsb : (c == some '/' || (url.isSpecial && c == some '\\')) = false := by
    rcases hc with rfl | ⟨d, rfl, hnsl, hns⟩
    · simp
    · by_cases hsp : url.isSpecial <;> simp_all [beq_false_of_ne]
  simp [hnot, hnc]

private theorem applyPathSegment_scheme' (url : URLRecord) (buf : List Char) (c : Option Char) :
    (applyPathSegment url buf c).1.scheme = url.scheme := by
  dsimp only [applyPathSegment]
  have hsh : (shortenPathModel url).scheme = url.scheme := by
    unfold shortenPathModel
    cases url.path with
    | «opaque» _ => rfl
    | list segs =>
        dsimp only
        split <;> rfl
  by_cases h1 : isDoubleDotSegmentStr (String.ofList buf) <;>
    by_cases h2 : (c == some '/' || url.isSpecial && c == some '\\') <;>
    by_cases h3 : isSingleDotSegmentStr (String.ofList buf) <;>
    simp [h1, h2, h3, hsh]

private theorem applyPathSegment_isSpecial' (url : URLRecord) (buf : List Char) (c : Option Char) :
    (applyPathSegment url buf c).1.isSpecial = url.isSpecial := by
  simp [URLRecord.isSpecial, applyPathSegment_scheme']

private theorem applyPathSegment_query_fragment (url : URLRecord) (buf : List Char) (c : Option Char) :
    (applyPathSegment url buf c).1.query = url.query ∧
    (applyPathSegment url buf c).1.fragment = url.fragment := by
  dsimp only [applyPathSegment]
  have hsh : (shortenPathModel url).query = url.query ∧ (shortenPathModel url).fragment = url.fragment := by
    unfold shortenPathModel
    cases url.path with
    | «opaque» _ => exact ⟨rfl, rfl⟩
    | list segs =>
        dsimp only
        split <;> exact ⟨rfl, rfl⟩
  by_cases h1 : isDoubleDotSegmentStr (String.ofList buf) <;>
    by_cases h2 : (c == some '/' || url.isSpecial && c == some '\\') <;>
    by_cases h3 : isSingleDotSegmentStr (String.ofList buf) <;>
    simp [h1, h2, h3, hsh]

private theorem phasePathBody_no_slash_append (url : URLRecord) (errs : List ValidationError)
    (buf : List Char) (endDelim : Option Char) (seg rest : List Char)
    (hseg : ∀ c ∈ seg, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\')) :
    phasePathBody url errs buf endDelim (seg ++ '/' :: rest) =
      phasePathBody (applyPathSegment url (buf ++ utf8PercentEncodeList inPathEncodeSet seg) (some '/')).1
        (errs ++ validateURLUnitsList seg) [] endDelim rest := by
  induction seg generalizing errs buf with
  | nil =>
      simp only [List.nil_append, utf8PercentEncodeList, validateURLUnitsList, List.append_nil]
      conv => lhs; unfold phasePathBody
      have hseg0 : (applyPathSegment url buf (some '/')).2 = [] := by
        unfold applyPathSegment
        simp [show ('/' == '\\') = false from by decide]
      simp [hseg0, show utf8PercentEncodeBytes inPathEncodeSet (utf8EncodeList []) = [] from rfl]
  | cons ch xs ih =>
      have hc := hseg ch List.mem_cons_self
      have hxs : ∀ c ∈ xs, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\') := fun c h =>
        hseg c (List.mem_cons_of_mem _ h)
      have hcond : (ch == '/' || (url.isSpecial && ch == '\\')) = false := by
        have h1 : (ch == '/') = false := beq_false_of_ne hc.1
        have h2 : (url.isSpecial && ch == '\\') = false := by
          rcases hc.2 with hsp | hbs
          · simp [Bool.eq_false_iff.mpr (by simpa using hsp)]
          · simp [beq_false_of_ne hbs]
        simp [h1, h2]
      simp only [List.cons_append]
      conv => lhs; unfold phasePathBody
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [validateURLUnitHead_append_nonhex_local ch xs '/' rest (by decide)]
      rw [ih (errs ++ validateURLUnitHead ch xs) (buf ++ utf8PercentEncodeCharList inPathEncodeSet ch) hxs]
      simp only [List.append_assoc, utf8PercentEncodeList_cons]
      conv => rhs; arg 2; unfold validateURLUnitsList

private theorem phasePathBody_no_slash_end (url : URLRecord) (errs : List ValidationError)
    (buf : List Char) (endDelim : Option Char) (seg : List Char)
    (hseg : ∀ c ∈ seg, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\'))
    (hed : endDelim = none ∨ ∃ d, endDelim = some d ∧ d ≠ '/' ∧ (!url.isSpecial ∨ d ≠ '\\')) :
    phasePathBody url errs buf endDelim seg =
      ((applyPathSegment url (buf ++ utf8PercentEncodeList inPathEncodeSet seg) none).1,
       errs ++ validateURLUnitsList seg) := by
  induction seg generalizing errs buf with
  | nil =>
      simp only [utf8PercentEncodeList, List.append_nil, validateURLUnitsList]
      unfold phasePathBody
      rw [applyPathSegment_nonSlash_eq_none url buf endDelim hed]
      simp [show utf8PercentEncodeBytes inPathEncodeSet (utf8EncodeList []) = [] from rfl]
  | cons ch xs ih =>
      have hc := hseg ch List.mem_cons_self
      have hxs : ∀ c ∈ xs, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\') := fun c h =>
        hseg c (List.mem_cons_of_mem _ h)
      have hcond : (ch == '/' || (url.isSpecial && ch == '\\')) = false := by
        have h1 : (ch == '/') = false := beq_false_of_ne hc.1
        have h2 : (url.isSpecial && ch == '\\') = false := by
          rcases hc.2 with hsp | hbs
          · simp [Bool.eq_false_iff.mpr (by simpa using hsp)]
          · simp [beq_false_of_ne hbs]
        simp [h1, h2]
      conv => lhs; unfold phasePathBody
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [ih (errs ++ validateURLUnitHead ch xs) (buf ++ utf8PercentEncodeCharList inPathEncodeSet ch) hxs]
      simp only [List.append_assoc, utf8PercentEncodeList_cons]
      conv => rhs; arg 2; arg 2; unfold validateURLUnitsList

private theorem phasePathBody_complete (url : URLRecord) (errs : List ValidationError)
    (endDelim : Option Char)
    (hed : endDelim = none ∨ ∃ d, endDelim = some d ∧ d ≠ '/' ∧ (!url.isSpecial ∨ d ≠ '\\'))
    (segs : List ValidURLPathSegment) (hne : segs ≠ []) :
    phasePathBody url errs [] endDelim (List.intercalate ['/'] (segs.map (·.renderList))) =
      (evalSegmentsAux url segs, errs) := by
  induction segs generalizing url errs with
  | nil => exact False.elim (hne rfl)
  | cons s rest ih =>
      have hs_chars : ∀ c ∈ s.renderList, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\') := fun c hc =>
        let p := validURLPathSegment_chars s c hc
        ⟨p.2.1, Or.inr p.2.2.1⟩
      have herr_s : validateURLUnitsList s.renderList = [] :=
        (validateURLUnitsList_eq_nil_of_valid excl_pathSeg_props s).1
      cases rest with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.intercalate_singleton]
          rw [phasePathBody_no_slash_end url errs [] endDelim s.renderList hs_chars hed]
          simp [evalSegmentsAux, evalSegmentList, herr_s]
      | cons s2 rs =>
          rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp),
            List.append_assoc, List.singleton_append]
          rw [phasePathBody_no_slash_append url errs [] endDelim s.renderList _ hs_chars]
          simp only [List.nil_append, herr_s, List.append_nil]
          have hed' : endDelim = none ∨ ∃ d, endDelim = some d ∧ d ≠ '/' ∧
              (!(applyPathSegment url (evalSegmentList s) (some '/')).1.isSpecial ∨ d ≠ '\\') := by
            simpa [applyPathSegment_isSpecial'] using hed
          simpa [evalSegmentsAux, evalSegmentList] using ih _ errs hed' (by simp)

private theorem phasePathBody_sound (url : URLRecord) (endDelim : Option Char)
    (hed : endDelim = none ∨ ∃ d, endDelim = some d ∧ d ≠ '/' ∧ (!url.isSpecial ∨ d ≠ '\\'))
    (pChars : List Char) (hnqf : ∀ c ∈ pChars, c ≠ '?' ∧ c ≠ '#')
    {u' : URLRecord}
    (hp : phasePathBody url [] [] endDelim pChars = (u', [])) :
    ∃ segs : List ValidURLPathSegment,
      segs ≠ [] ∧ List.intercalate ['/'] (segs.map (·.renderList)) = pChars ∧
      evalSegmentsAux url segs = u' := by
  cases hsp : splitFirstChar (fun c => c == '/' || (url.isSpecial && c == '\\')) pChars with
  | mk seg tail? =>
      cases tail? with
      | none =>
          have hfs := (splitFirstChar_eq_none_iff _ pChars).mp (by rw [hsp])
          have hseg_chars : ∀ c ∈ pChars, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\') := fun c hc => by
            have hb := hfs.2 c hc
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
            exact ⟨hb.1, by cases hsp_u : url.isSpecial <;> simp_all⟩
          rw [phasePathBody_no_slash_end url [] [] endDelim pChars hseg_chars hed] at hp
          simp only [List.nil_append, Prod.mk.injEq] at hp
          rcases hp with ⟨hu, herr⟩
          have hno_excl : ∀ c ∈ pChars, (c == '/' || c == '?') = false := fun c hc => by
            simp [beq_false_of_ne (hseg_chars c hc).1, beq_false_of_ne (hnqf c hc).1]
          rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_pathSeg_props pChars herr hno_excl with ⟨s, hs⟩
          refine ⟨[s], by simp, ?_, ?_⟩
          · simpa using hs
          · simp [evalSegmentsAux, evalSegmentList, hs, hu]
      | some p =>
          rcases p with ⟨d, rest⟩
          have hfs := (splitFirstChar_eq_some_iff _ pChars seg d rest).mp hsp
          have hseg_chars : ∀ c ∈ seg, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\') := fun c hc => by
            have hb := hfs.2.1 c hc
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
            exact ⟨hb.1, by cases hsp_u : url.isSpecial <;> simp_all⟩
          have hlen_lt : rest.length < pChars.length := by
            have h := congrArg List.length hfs.1
            simp only [List.length_append, List.length_cons] at h
            omega
          -- Check what happens after processing `seg` inside `phasePathBody`
          have hd_spec : d = '/' ∨ (url.isSpecial = true ∧ d = '\\') := by
            have hb := hfs.2.2
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
            exact hb
          rcases hd_spec with rfl | ⟨hsp_u, rfl⟩
          · -- `d = '/'`: no backslash error
            rw [hfs.1] at hp
            rw [phasePathBody_no_slash_append url [] [] endDelim seg rest hseg_chars] at hp
            simp only [List.nil_append] at hp
            have herr_seg : validateURLUnitsList seg = [] :=
              eq_nil_of_append_eq_nil_prefix
                (phasePathBody_errors_prefix _ (validateURLUnitsList seg) [] endDelim rest)
                (by simpa using congrArg Prod.snd hp)
            rw [herr_seg] at hp
            have hed' : endDelim = none ∨ ∃ d, endDelim = some d ∧ d ≠ '/' ∧
                (!(applyPathSegment url (utf8PercentEncodeList inPathEncodeSet seg) (some '/')).1.isSpecial ∨ d ≠ '\\') := by
              simpa [applyPathSegment_isSpecial'] using hed
            have hnqf_rest : ∀ c ∈ rest, c ≠ '?' ∧ c ≠ '#' := fun c hc =>
              hnqf c (by rw [hfs.1]; simp [hc])
            rcases phasePathBody_sound _ endDelim hed' rest hnqf_rest hp with ⟨rsegs, hrne, hri, hru⟩
            have hno_excl : ∀ c ∈ seg, (c == '/' || c == '?') = false := fun c hc => by
              simp [beq_false_of_ne (hseg_chars c hc).1,
                beq_false_of_ne (hnqf c (by rw [hfs.1]; simp [hc])).1]
            rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_pathSeg_props seg herr_seg hno_excl with ⟨s0, hs0⟩
            refine ⟨s0 :: rsegs, by simp, ?_, ?_⟩
            · cases rsegs with
              | nil => exact False.elim (hrne rfl)
              | cons r0 rs =>
                  rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp),
                    List.append_assoc, List.singleton_append]
                  rw [← List.map_cons, hri, hs0, ← hfs.1]
            · cases rsegs with
              | nil => exact False.elim (hrne rfl)
              | cons r0 rs =>
                  simp only [evalSegmentsAux, evalSegmentList, hs0]
                  exact hru
          · -- `d = '\\'` with `url.isSpecial = true`: impossible when errors = []!
            exfalso
            have step_bs : phasePathBody url [] [] endDelim (seg ++ '\\' :: rest) =
                phasePathBody (applyPathSegment url (utf8PercentEncodeList inPathEncodeSet seg) (some '\\')).1
                  (validateURLUnitsList seg ++ [.invalidReverseSolidus]) [] endDelim rest := by
              have hsc := hseg_chars
              clear hsp hfs hlen_lt hnqf hp hseg_chars
              suffices ∀ (errs : List ValidationError) (buf : List Char),
                  phasePathBody url errs buf endDelim (seg ++ '\\' :: rest) =
                    phasePathBody (applyPathSegment url (buf ++ utf8PercentEncodeList inPathEncodeSet seg) (some '\\')).1
                      (errs ++ validateURLUnitsList seg ++ [.invalidReverseSolidus]) [] endDelim rest by
                simpa using this [] []
              intro errs buf
              induction seg generalizing errs buf with
              | nil =>
                  simp only [List.nil_append, utf8PercentEncodeList, List.append_nil, validateURLUnitsList]
                  conv => lhs; unfold phasePathBody
                  have hseg0 : (applyPathSegment url buf (some '\\')).2 = [.invalidReverseSolidus] := by
                    unfold applyPathSegment; simp [hsp_u]
                  simp [hsp_u, hseg0, show utf8PercentEncodeBytes inPathEncodeSet (utf8EncodeList []) = [] from rfl]
              | cons ch xs ih =>
                  have hc := hsc ch List.mem_cons_self
                  have hxs : ∀ c ∈ xs, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\') := fun c h =>
                    hsc c (List.mem_cons_of_mem _ h)
                  have hcond : (ch == '/' || (url.isSpecial && ch == '\\')) = false := by
                    have h1 : (ch == '/') = false := beq_false_of_ne hc.1
                    have h2 : ch ≠ '\\' := by rcases hc.2 with h | h; cases hsp_u ▸ h; exact h
                    simp [h1, beq_false_of_ne h2]
                  simp only [List.cons_append]
                  conv => lhs; unfold phasePathBody
                  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                  rw [validateURLUnitHead_append_nonhex_local ch xs '\\' rest (by decide)]
                  rw [ih hxs (errs ++ validateURLUnitHead ch xs) (buf ++ utf8PercentEncodeCharList inPathEncodeSet ch)]
                  have hv : validateURLUnitsList (ch :: xs) =
                      validateURLUnitHead ch xs ++ validateURLUnitsList xs := rfl
                  rw [hv]
                  simp [List.append_assoc, utf8PercentEncodeList_cons]
            rw [hfs.1, step_bs] at hp
            rcases phasePathBody_errors_prefix _ (validateURLUnitsList seg ++ [.invalidReverseSolidus])
              [] endDelim rest with ⟨t, ht⟩
            have herr_eq : (phasePathBody _ (validateURLUnitsList seg ++ [.invalidReverseSolidus]) [] endDelim rest).2 = [] :=
              congrArg Prod.snd hp
            rw [ht, List.append_assoc] at herr_eq
            have := (List.append_eq_nil_iff.mp herr_eq).2
            cases this
termination_by pChars.length
decreasing_by
  exact hlen_lt

private theorem evalSegmentsAux_query_fragment (url : URLRecord) (hq : url.query = none)
    (hfr : url.fragment = none) (segs : List ValidURLPathSegment) (hne : segs ≠ []) :
    (evalSegmentsAux url segs).query = none ∧ (evalSegmentsAux url segs).fragment = none := by
  induction segs generalizing url with
  | nil => exact False.elim (hne rfl)
  | cons s rs ih =>
      cases rs with
      | nil =>
          have hp' := applyPathSegment_query_fragment url (evalSegmentList s) none
          exact ⟨hp'.1.trans hq, hp'.2.trans hfr⟩
      | cons s2 rs2 =>
          have hp' := applyPathSegment_query_fragment url (evalSegmentList s) (some '/')
          exact ih _ (hp'.1.trans hq) (hp'.2.trans hfr) (by simp)

private theorem phasePath_complete (enc : QueryEncoder) (url : URLRecord)
    (hq : url.query = none) (hfr : url.fragment = none)
    (segs : List ValidURLPathSegment) (hne : segs ≠ [])
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phasePath enc url [] [] (List.intercalate ['/'] (segs.map (·.renderList)) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc (evalSegmentsAux url segs) q? f?), []⟩ := by
  have hno_qf : ∀ c ∈ List.intercalate ['/'] (segs.map (·.renderList)), c ≠ '?' ∧ c ≠ '#' := by
    intro c hc
    rcases mem_intercalate_elem '/' (segs.map (·.renderList)) c hc with ⟨seg, hseg, hcs⟩ | rfl
    · rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      have hp := validURLPathSegment_chars s c hcs
      exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
    · decide
  unfold phasePath
  cases q? with
  | none =>
      cases f? with
      | none =>
          have hnone : splitFirstChar (fun c => c == '?' || c == '#')
              (List.intercalate ['/'] (segs.map (·.renderList)) ++ qfRenderList none none) =
              (List.intercalate ['/'] (segs.map (·.renderList)), none) := by
            simp only [qfRenderList_none_of_none, List.append_nil]
            apply splitFirstChar_eq_pair_none
            intro c hc
            have h := hno_qf c hc
            simp [beq_false_of_ne h.1, beq_false_of_ne h.2]
          rw [hnone]
          simp only [Option.map_none]
          rw [phasePathBody_complete url [] none (Or.inl rfl) segs hne]
          simp [attachQueryFragment]
      | some f =>
          have hsome : splitFirstChar (fun c => c == '?' || c == '#')
              (List.intercalate ['/'] (segs.map (·.renderList)) ++ qfRenderList none (some f)) =
              (List.intercalate ['/'] (segs.map (·.renderList)), some ('#', f.renderList)) := by
            apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
            refine ⟨by simp [qfRenderList], (fun c hc => ?_), rfl⟩
            have h := hno_qf c hc
            simp [beq_false_of_ne h.1, beq_false_of_ne h.2]
          rw [hsome]
          simp only [Option.map_some, show ('#' == '?') = false from rfl, Bool.false_eq_true, ↓reduceIte]
          have hed : (some '#' : Option Char) = none ∨ ∃ d, (some '#' : Option Char) = some d ∧ d ≠ '/' ∧ (!url.isSpecial ∨ d ≠ '\\') :=
            Or.inr ⟨'#', rfl, by decide, Or.inr (by decide)⟩
          rw [phasePathBody_complete url [] (some '#') hed segs hne]
          have hfr_eval := (evalSegmentsAux_query_fragment url hq hfr segs hne).2
          exact phaseFragment_complete enc (evalSegmentsAux url segs) hfr_eval f
  | some q =>
      have hsome : splitFirstChar (fun c => c == '?' || c == '#')
          (List.intercalate ['/'] (segs.map (·.renderList)) ++ qfRenderList (some q) f?) =
          (List.intercalate ['/'] (segs.map (·.renderList)),
            some ('?', q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD []))) := by
        apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
        refine ⟨by simp [qfRenderList], (fun c hc => ?_), rfl⟩
        have h := hno_qf c hc
        simp [beq_false_of_ne h.1, beq_false_of_ne h.2]
      rw [hsome]
      simp only [Option.map_some, beq_self_eq_true, ↓reduceIte]
      have hed : (some '?' : Option Char) = none ∨ ∃ d, (some '?' : Option Char) = some d ∧ d ≠ '/' ∧ (!url.isSpecial ∨ d ≠ '\\') :=
        Or.inr ⟨'?', rfl, by decide, Or.inr (by decide)⟩
      rw [phasePathBody_complete url [] (some '?') hed segs hne]
      have hq_eval := evalSegmentsAux_query_fragment url hq hfr segs hne
      exact phaseQuery_complete enc (evalSegmentsAux url segs) hq_eval.1 hq_eval.2 q f?

private theorem phasePath_sound (enc : QueryEncoder) (url : URLRecord)
    (hq : url.query = none) (hfr : url.fragment = none)
    (cs : List Char) {u : URLRecord}
    (hp : phasePath enc url [] [] cs = ⟨some u, []⟩) :
    ∃ (segs : List ValidURLPathSegment) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      segs ≠ [] ∧ cs = List.intercalate ['/'] (segs.map (·.renderList)) ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc (evalSegmentsAux url segs) q? f? := by
  unfold phasePath at hp
  dsimp only at hp
  cases hsp : splitFirstChar (fun c => c == '?' || c == '#') cs with
  | mk pChars tail? =>
      have hnqf : ∀ c ∈ pChars, c ≠ '?' ∧ c ≠ '#' := by
        cases tail? with
        | none =>
            have hfs := (splitFirstChar_eq_none_iff _ cs).mp (by rw [hsp])
            have hcs_p : cs = pChars := by simpa [hsp] using hfs.1.symm
            intro c hc
            have hb := hfs.2 c (by rw [hcs_p]; exact hc)
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
            exact hb
        | some p =>
            have hfs := (splitFirstChar_eq_some_iff _ cs pChars p.1 p.2).mp hsp
            intro c hc
            have hb := hfs.2.1 c hc
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
            exact hb
      cases tail? with
      | none =>
          simp only [hsp] at hp
          simp only [Option.map_none, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
          have hfs := (splitFirstChar_eq_none_iff _ cs).mp (by rw [hsp])
          have hcs_p : cs = pChars := by simpa [hsp] using hfs.1.symm
          have hbody : phasePathBody url [] [] none pChars = (u, []) := by
            rcases hp with ⟨hu, herr⟩
            exact Prod.ext hu herr
          rcases phasePathBody_sound url none (Or.inl rfl) pChars hnqf hbody with ⟨segs, hne, hri, hru⟩
          refine ⟨segs, none, none, hne, ?_, ?_⟩
          · simp [hcs_p, hri, qfRenderList]
          · simp [attachQueryFragment, hru]
      | some p =>
          rcases p with ⟨d, rest⟩
          simp only [hsp] at hp
          dsimp only [Option.map_some] at hp
          have hfs := (splitFirstChar_eq_some_iff _ cs pChars d rest).mp hsp
          have hed : (some d : Option Char) = none ∨
              ∃ d', (some d : Option Char) = some d' ∧ d' ≠ '/' ∧ (!url.isSpecial ∨ d' ≠ '\\') := by
            have hb := hfs.2.2
            simp only [Bool.or_eq_true, beq_iff_eq] at hb
            rcases hb with rfl | rfl <;> exact Or.inr ⟨_, rfl, by decide, Or.inr (by decide)⟩
          cases hbody_eq : phasePathBody url [] [] (some d) pChars with
          | mk u1 errs1 =>
              rw [hbody_eq] at hp
              dsimp only at hp
              by_cases hd : d = '?'
              · subst hd
                simp only [beq_self_eq_true, ↓reduceIte] at hp
                have herr1 : errs1 = [] :=
                  eq_nil_of_append_eq_nil_prefix
                    (phaseQuery_errors_prefix enc { u1 with query := some Infra.ASCIIString.empty } errs1 rest)
                    (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                subst herr1
                rcases phasePathBody_sound url (some '?') hed pChars hnqf hbody_eq with ⟨segs, hne, hri, rfl⟩
                have heqf := evalSegmentsAux_query_fragment url hq hfr segs hne
                rcases phaseQuery_sound enc (evalSegmentsAux url segs) heqf.1 heqf.2 rest hp with
                  ⟨q, f?, hrest, hu⟩
                refine ⟨segs, some q, f?, hne, ?_, hu⟩
                simp [hfs.1, hri, qfRenderList, hrest]
              · have hdh : d = '#' := by
                  have hb := hfs.2.2
                  simp only [Bool.or_eq_true, beq_iff_eq] at hb
                  rcases hb with hq' | hf'
                  · exact False.elim (hd hq')
                  · exact hf'
                subst hdh
                simp only [show ('#' == '?') = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp
                have herr1 : errs1 = [] :=
                  eq_nil_of_append_eq_nil_prefix
                    (phaseFragment_errors_prefix' { u1 with fragment := some Infra.ASCIIString.empty } errs1 rest)
                    (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                subst herr1
                rcases phasePathBody_sound url (some '#') hed pChars hnqf hbody_eq with ⟨segs, hne, hri, rfl⟩
                have heqf := evalSegmentsAux_query_fragment url hq hfr segs hne
                rcases phaseFragment_sound enc (evalSegmentsAux url segs) heqf.2 rest hp with
                  ⟨f, hrest, hu⟩
                refine ⟨segs, none, some f, hne, ?_, hu⟩
                simp [hfs.1, hri, qfRenderList, hrest]

private theorem segs_head_ne_nil_of_head_ne_slash (segs : List ValidURLPathSegment) (hne : segs ≠ [])
    (cs : List Char) (hinter : List.intercalate ['/'] (segs.map (·.renderList)) = cs)
    (hhead : cs.head? ≠ some '/') :
    match segs with
    | s0 :: _ :: _ => s0.units ≠ []
    | _ => True := by
  cases segs with
  | nil => exact False.elim (hne rfl)
  | cons s0 rest =>
      cases rest with
      | nil => trivial
      | cons s1 rs =>
          dsimp only
          rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp)] at hinter
          cases hs0 : s0.renderList with
          | nil =>
              exfalso
              rw [hs0, List.nil_append] at hinter
              apply hhead
              rw [← hinter]
              simp
          | cons c0 _ => exact validURLPathSegment_head_ne_nil (by simp [hs0])

private theorem segs_single_unit_empty_of_nil (segs : List ValidURLPathSegment) (hne : segs ≠ [])
    (hinter : List.intercalate ['/'] (segs.map (·.renderList)) = []) :
    ∃ s0 : ValidURLPathSegment, segs = [s0] ∧ s0.units = [] := by
  cases segs with
  | nil => exact False.elim (hne rfl)
  | cons s0 rest =>
      cases rest with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.intercalate_singleton] at hinter
          have hu : s0.units = [] := by
            cases hu0 : s0.units with
            | nil => rfl
            | cons u _ =>
                cases u <;> simp [ValidURLUnits.renderList, renderURLUnitsList, hu0, URLUnit.renderList] at hinter
          exact ⟨s0, rfl, hu⟩
      | cons s1 rs =>
          rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp)] at hinter
          simp at hinter

/-! ### `phasePathStart` Equivalence -/

private theorem phasePathStart_special_complete (enc : QueryEncoder) (url : URLRecord)
    (hsp : url.isSpecial = true) (hq : url.query = none) (hfr : url.fragment = none)
    (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phasePathStart enc url [] ((path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc
        (match path? with | none => (applyPathSegment url [] none).1 | some p => evalSegmentsAux url p.segs)
        q? f?), []⟩ := by
  unfold phasePathStart
  simp only [hsp, ↓reduceIte]
  cases path? with
  | none =>
      simp only [Option.map_none, Option.getD_none, List.nil_append]
      let hempSeg : ValidURLPathSegment := ⟨[], fun _ h => by cases h⟩
      have heval_emp : evalSegmentsAux url [hempSeg] = (applyPathSegment url [] none).1 := rfl
      have hcall : phasePath enc url [] [] (qfRenderList q? f?) =
          ⟨some (attachQueryFragment enc (applyPathSegment url [] none).1 q? f?), []⟩ := by
        simpa [heval_emp, hempSeg, ValidURLUnits.renderList, renderURLUnitsList] using
          phasePath_complete enc url hq hfr [hempSeg] (by simp) q? f?
      cases q? with
      | some q => simpa [qfRenderList] using hcall
      | none =>
          cases f? with
          | some f => simpa [qfRenderList] using hcall
          | none => simpa [qfRenderList] using hcall
  | some p =>
      simp only [Option.map_some, Option.getD_some, ValidPathAbsolute.render,
        ValidPathAbsolute.renderList, String.toList_ofList, List.cons_append]
      exact phasePath_complete enc url hq hfr p.segs p.nonEmpty q? f?

private theorem phasePathStart_special_sound (enc : QueryEncoder) (url : URLRecord)
    (hsp : url.isSpecial = true) (hq : url.query = none) (hfr : url.fragment = none)
    (cs : List Char) (hcs : cs = [] ∨ ∃ d rest, cs = d :: rest ∧ isAuthDelim true d = true)
    {u : URLRecord}
    (hp : phasePathStart enc url [] cs = ⟨some u, []⟩) :
    ∃ (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      cs = (path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc
        (match path? with | none => (applyPathSegment url [] none).1 | some p => evalSegmentsAux url p.segs)
        q? f? := by
  unfold phasePathStart at hp
  simp only [hsp, ↓reduceIte] at hp
  rcases hcs with rfl | ⟨d, rest, rfl, hd⟩
  · rcases phasePath_sound enc url hq hfr [] hp with ⟨segs, q?, f?, hne, hcs_eq, hu⟩
    have hqf_nil : q? = none ∧ f? = none := by
      cases q? with
      | some q => simp [qfRenderList] at hcs_eq
      | none =>
          cases f? with
          | some f => simp [qfRenderList] at hcs_eq
          | none => exact ⟨rfl, rfl⟩
    rcases hqf_nil with ⟨rfl, rfl⟩
    have hinter : List.intercalate ['/'] (segs.map (·.renderList)) = [] := by
      simpa [qfRenderList] using hcs_eq.symm
    rcases segs_single_unit_empty_of_nil segs hne hinter with ⟨s0, rfl, hs0⟩
    refine ⟨none, none, none, rfl, ?_⟩
    simpa [evalSegmentsAux, evalSegmentList, ValidURLUnits.renderList, renderURLUnitsList, hs0,
      utf8PercentEncodeList, show utf8PercentEncodeBytes inPathEncodeSet (utf8EncodeList []) = [] from rfl,
      attachQueryFragment] using hu
  · by_cases hd1 : d = '/'
    · subst hd1
      rcases phasePath_sound enc url hq hfr rest hp with ⟨segs, q?, f?, hne, hrest, hu⟩
      let p : ValidPathAbsolute := ⟨segs, hne⟩
      refine ⟨some p, q?, f?, ?_, hu⟩
      simp [p, ValidPathAbsolute.render, ValidPathAbsolute.renderList, hrest]
    · by_cases hd2 : d = '\\'
      · subst hd2
        exfalso
        have herr := eq_nil_of_append_eq_nil_prefix
          (phasePath_errors_prefix enc url [.invalidReverseSolidus] [] rest)
          (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
        cases herr
      · have hd3 : d = '?' ∨ d = '#' := by
          simp only [isAuthDelim, Bool.true_and, Bool.or_eq_true, beq_iff_eq] at hd
          rcases hd with ((h1 | h2) | h3) | h4
          · exact False.elim (hd1 h1)
          · exact Or.inl h2
          · exact Or.inr h3
          · exact False.elim (hd2 h4)
        have hp' : phasePath enc url [] [] (d :: rest) = ⟨some u, []⟩ := by
          rcases hd3 with rfl | rfl <;> exact hp
        rcases phasePath_sound enc url hq hfr (d :: rest) hp' with ⟨segs, q?, f?, hne, hcs_eq, hu⟩
        have hnil_segs : List.intercalate ['/'] (segs.map (·.renderList)) = [] := by
          cases h_int : List.intercalate ['/'] (segs.map (·.renderList)) with
          | nil => rfl
          | cons c0 cs0 =>
              exfalso
              have hc0 : c0 ∈ List.intercalate ['/'] (segs.map (·.renderList)) := by rw [h_int]; simp
              have hno_qf : c0 ≠ '?' ∧ c0 ≠ '#' := by
                rcases mem_intercalate_elem '/' (segs.map (·.renderList)) c0 hc0 with ⟨seg, hseg, hm⟩ | rfl
                · rw [List.mem_map] at hseg; rcases hseg with ⟨s, _, rfl⟩
                  have hp0 := validURLPathSegment_chars s c0 hm
                  exact ⟨hp0.2.2.2.1, hp0.2.2.2.2.1⟩
                · decide
              rw [h_int, List.cons_append, List.cons.injEq] at hcs_eq
              rcases hd3 with rfl | rfl
              · exact hno_qf.1 hcs_eq.1.symm
              · exact hno_qf.2 hcs_eq.1.symm
        rcases segs_single_unit_empty_of_nil segs hne hnil_segs with ⟨s0, rfl, hs0⟩
        rw [hnil_segs, List.nil_append] at hcs_eq
        refine ⟨none, q?, f?, ?_, ?_⟩
        · simpa using hcs_eq
        · simpa [evalSegmentsAux, evalSegmentList, ValidURLUnits.renderList, renderURLUnitsList, hs0,
            utf8PercentEncodeList, show utf8PercentEncodeBytes inPathEncodeSet (utf8EncodeList []) = [] from rfl] using hu

private theorem phasePathStart_nonSpecial_complete (enc : QueryEncoder) (url : URLRecord)
    (hns : url.isSpecial = false) (hq : url.query = none) (hfr : url.fragment = none)
    (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phasePathStart enc url [] ((path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc
        (match path? with | none => url | some p => evalSegmentsAux url p.segs)
        q? f?), []⟩ := by
  unfold phasePathStart
  simp only [hns, Bool.false_eq_true, ↓reduceIte]
  cases path? with
  | none =>
      simp only [Option.map_none, Option.getD_none, List.nil_append]
      cases q? with
      | some q =>
          simp only [qfRenderList, Option.map_some, Option.getD_some, List.cons_append]
          exact phaseQuery_complete enc url hq hfr q f?
      | none =>
          cases f? with
          | some f =>
              simp only [qfRenderList, Option.map_none, Option.getD_none, Option.map_some,
                Option.getD_some, List.nil_append]
              exact phaseFragment_complete enc url hfr f
          | none =>
              simp [qfRenderList, attachQueryFragment]
  | some p =>
      simp only [Option.map_some, Option.getD_some, ValidPathAbsolute.render,
        ValidPathAbsolute.renderList, String.toList_ofList, List.cons_append]
      exact phasePath_complete enc url hq hfr p.segs p.nonEmpty q? f?

private theorem phasePathStart_nonSpecial_sound (enc : QueryEncoder) (url : URLRecord)
    (hns : url.isSpecial = false) (hq : url.query = none) (hfr : url.fragment = none)
    (cs : List Char) (hcs : cs = [] ∨ ∃ d rest, cs = d :: rest ∧ isAuthDelim false d = true)
    {u : URLRecord}
    (hp : phasePathStart enc url [] cs = ⟨some u, []⟩) :
    ∃ (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      cs = (path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc
        (match path? with | none => url | some p => evalSegmentsAux url p.segs)
        q? f? := by
  unfold phasePathStart at hp
  simp only [hns, Bool.false_eq_true, ↓reduceIte] at hp
  rcases hcs with rfl | ⟨d, rest, rfl, hd⟩
  · simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
    exact ⟨none, none, none, rfl, by simp [attachQueryFragment, hp.1]⟩
  · by_cases hd1 : d = '?'
    · subst hd1
      rcases phaseQuery_sound enc url hq hfr rest hp with ⟨q, f?, hrest, hu⟩
      refine ⟨none, some q, f?, ?_, hu⟩
      simp [qfRenderList, hrest]
    · by_cases hd2 : d = '#'
      · subst hd2
        rcases phaseFragment_sound enc url hfr rest hp with ⟨f, hrest, hu⟩
        refine ⟨none, none, some f, ?_, hu⟩
        simp [qfRenderList, hrest]
      · have hd3 : d = '/' := by
          simp only [isAuthDelim, Bool.false_and, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hd
          rcases hd with (h1 | h2) | h3
          · exact h1
          · exact False.elim (hd1 h2)
          · exact False.elim (hd2 h3)
        subst hd3
        rcases phasePath_sound enc url hq hfr rest hp with ⟨segs, q?, f?, hne, hrest, hu⟩
        let p : ValidPathAbsolute := ⟨segs, hne⟩
        refine ⟨some p, q?, f?, ?_, hu⟩
        simp [p, ValidPathAbsolute.render, ValidPathAbsolute.renderList, hrest]

/-! ## Section 4: Per-Phase & Top-Level `phasedParser_patched` Equivalence -/

private theorem scanSchemePrefixList_none_of_append_none (xs suf : List Char)
    (h : scanSchemePrefixList (xs ++ suf) = none) :
    scanSchemePrefixList xs = none := by
  cases hx : scanSchemePrefixList xs with
  | none => rfl
  | some p =>
      exfalso
      rcases (scanSchemePrefixList_some_iff xs p.1 p.2).mp hx with ⟨s, hxs, _⟩
      have hbad : scanSchemePrefixList (xs ++ suf) = some (s.lower, p.2 ++ suf) := by
        rw [hxs, List.append_assoc]
        exact validURLScheme_chars_split s (p.2 ++ suf)
      rw [h] at hbad
      cases hbad

private theorem evalSegmentsAux_scheme (url : URLRecord) (segs : List ValidURLPathSegment) :
    (evalSegmentsAux url segs).scheme = url.scheme := by
  induction segs generalizing url with
  | nil => rfl
  | cons s rest ih =>
      cases rest with
      | nil => exact applyPathSegment_scheme' url (evalSegmentList s) none
      | cons s2 rs =>
          exact (ih _).trans (applyPathSegment_scheme' url (evalSegmentList s) (some '/'))

private theorem attachQueryFragment_split (enc : QueryEncoder) (u : URLRecord)
    (hfr : u.fragment = none) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    attachQueryFragment enc (attachQueryFragment enc u q? none) none f? =
      attachQueryFragment enc u q? f? := by
  cases q? <;> cases f? <;> simp [attachQueryFragment, hfr]

private theorem attachQueryFragment_scheme (enc : QueryEncoder) (u : URLRecord)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    (attachQueryFragment enc u q? f?).scheme = u.scheme := by
  cases q? <;> cases f? <;> simp [attachQueryFragment]

/-! ### `phasePort` -/

private theorem phasePort_special_complete (enc : QueryEncoder) (url : URLRecord)
    (hsp : url.isSpecial = true) (hpo : url.port = none) (hq : url.query = none)
    (hfr : url.fragment = none) (p : ValidURLPort) (path? : Option ValidPathAbsolute)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phasePort enc url [] p.raw.toList ((path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc
        (let u' := { url with port := p.eval url.scheme }
         match path? with | none => (applyPathSegment u' [] none).1 | some pa => evalSegmentsAux u' pa.segs)
        q? f?), []⟩ := by
  rcases validURLPort_parse_iff url.scheme p with ⟨hall, ⟨hemp, hev⟩ | ⟨hne, hok⟩⟩
  · unfold phasePort
    simp only [hemp, List.isEmpty_nil, ↓reduceIte]
    have hp_eq : { url with port := p.eval url.scheme } = url := by cases url; simp_all
    rw [hp_eq]
    exact phasePathStart_special_complete enc url hsp hq hfr path? q? f?
  · unfold phasePort
    have hne_b : p.raw.toList.isEmpty = false := by
      cases hr : p.raw.toList with
      | nil => exact False.elim (hne hr)
      | cons _ _ => rfl
    simp only [hall, hne_b, Bool.false_eq_true, ↓reduceIte, hok]
    exact phasePathStart_special_complete enc { url with port := p.eval url.scheme }
      hsp hq hfr path? q? f?

private theorem phasePort_special_sound (enc : QueryEncoder) (url : URLRecord)
    (hsp : url.isSpecial = true) (hpo : url.port = none) (hq : url.query = none)
    (hfr : url.fragment = none) (pChars afterAuth : List Char)
    (ha : afterAuth = [] ∨ ∃ d rest, afterAuth = d :: rest ∧ isAuthDelim true d = true)
    {u : URLRecord}
    (hp : phasePort enc url [] pChars afterAuth = ⟨some u, []⟩) :
    ∃ (p : ValidURLPort) (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      p.raw.toList = pChars ∧
      afterAuth = (path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc
        (let u' := { url with port := p.eval url.scheme }
         match path? with | none => (applyPathSegment u' [] none).1 | some pa => evalSegmentsAux u' pa.segs)
        q? f? := by
  unfold phasePort at hp
  by_cases hall : pChars.all isASCIIDigit = true
  · simp only [hall, ↓reduceIte] at hp
    by_cases hemp : pChars.isEmpty = true
    · have hp_nil : pChars = [] := by cases pChars <;> simp_all
      subst hp_nil
      simp only [List.isEmpty_nil, ↓reduceIte] at hp
      rcases validURLPort_of_digits hall (Or.inl rfl) with ⟨p, hpr⟩
      have hev : p.eval url.scheme = none := (validURLPort_parse_iff url.scheme p).2.resolve_right
        (fun h => h.1 hpr) |>.2
      rcases phasePathStart_special_sound enc url hsp hq hfr afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
      refine ⟨p, path?, q?, f?, hpr, haa, ?_⟩
      rcases url with ⟨sc_, us_, pw_, ho_, po_, pa_, qu_, fr_⟩
      dsimp only at hpo hev ⊢
      subst hpo
      cases path? <;> simpa [hev] using hu
    · have hemp_f : pChars.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hemp_f, Bool.false_eq_true, ↓reduceIte] at hp
      cases hpb : parsePortBuffer url.scheme pChars with
      | error e => simp [hpb] at hp
      | ok portVal =>
          simp only [hpb] at hp
          rcases parsePortBuffer_ok_lt url.scheme pChars portVal hpb with ⟨hle, hev⟩
          rcases validURLPort_of_digits hall (Or.inr hle) with ⟨p, hpr⟩
          have hp_ne : p.raw ≠ "" := fun he => by
            have : pChars = [] := by simpa [he] using hpr.symm
            subst this; simp at hemp
          have hp_eval : p.eval url.scheme = portVal := hev p hpr hp_ne
          rcases phasePathStart_special_sound enc { url with port := portVal }
            hsp hq hfr afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
          refine ⟨p, path?, q?, f?, hpr, haa, ?_⟩
          cases path? <;> simpa [hp_eval] using hu
  · simp [hall] at hp

private theorem phasePort_nonSpecial_complete (enc : QueryEncoder) (url : URLRecord)
    (hns : url.isSpecial = false) (hpo : url.port = none) (hq : url.query = none)
    (hfr : url.fragment = none) (p : ValidURLPort) (path? : Option ValidPathAbsolute)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phasePort enc url [] p.raw.toList ((path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc
        (let u' := { url with port := p.eval url.scheme }
         match path? with | none => u' | some pa => evalSegmentsAux u' pa.segs)
        q? f?), []⟩ := by
  rcases validURLPort_parse_iff url.scheme p with ⟨hall, ⟨hemp, hev⟩ | ⟨hne, hok⟩⟩
  · unfold phasePort
    simp only [hemp, List.isEmpty_nil, ↓reduceIte]
    have hp_eq : { url with port := p.eval url.scheme } = url := by cases url; simp_all
    rw [hp_eq]
    exact phasePathStart_nonSpecial_complete enc url hns hq hfr path? q? f?
  · unfold phasePort
    have hne_b : p.raw.toList.isEmpty = false := by
      cases hr : p.raw.toList with
      | nil => exact False.elim (hne hr)
      | cons _ _ => rfl
    simp only [hall, hne_b, Bool.false_eq_true, ↓reduceIte, hok]
    exact phasePathStart_nonSpecial_complete enc { url with port := p.eval url.scheme }
      hns hq hfr path? q? f?

private theorem phasePort_nonSpecial_sound (enc : QueryEncoder) (url : URLRecord)
    (hns : url.isSpecial = false) (hpo : url.port = none) (hq : url.query = none)
    (hfr : url.fragment = none) (pChars afterAuth : List Char)
    (ha : afterAuth = [] ∨ ∃ d rest, afterAuth = d :: rest ∧ isAuthDelim false d = true)
    {u : URLRecord}
    (hp : phasePort enc url [] pChars afterAuth = ⟨some u, []⟩) :
    ∃ (p : ValidURLPort) (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      p.raw.toList = pChars ∧
      afterAuth = (path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc
        (let u' := { url with port := p.eval url.scheme }
         match path? with | none => u' | some pa => evalSegmentsAux u' pa.segs)
        q? f? := by
  unfold phasePort at hp
  by_cases hall : pChars.all isASCIIDigit = true
  · simp only [hall, ↓reduceIte] at hp
    by_cases hemp : pChars.isEmpty = true
    · have hp_nil : pChars = [] := by cases pChars <;> simp_all
      subst hp_nil
      simp only [List.isEmpty_nil, ↓reduceIte] at hp
      rcases validURLPort_of_digits hall (Or.inl rfl) with ⟨p, hpr⟩
      have hev : p.eval url.scheme = none := (validURLPort_parse_iff url.scheme p).2.resolve_right
        (fun h => h.1 hpr) |>.2
      rcases phasePathStart_nonSpecial_sound enc url hns hq hfr afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
      refine ⟨p, path?, q?, f?, hpr, haa, ?_⟩
      rcases url with ⟨sc_, us_, pw_, ho_, po_, pa_, qu_, fr_⟩
      dsimp only at hpo hev ⊢
      subst hpo
      cases path? <;> simpa [hev] using hu
    · have hemp_f : pChars.isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hemp_f, Bool.false_eq_true, ↓reduceIte] at hp
      cases hpb : parsePortBuffer url.scheme pChars with
      | error e => simp [hpb] at hp
      | ok portVal =>
          simp only [hpb] at hp
          rcases parsePortBuffer_ok_lt url.scheme pChars portVal hpb with ⟨hle, hev⟩
          rcases validURLPort_of_digits hall (Or.inr hle) with ⟨p, hpr⟩
          have hp_ne : p.raw ≠ "" := fun he => by
            have : pChars = [] := by simpa [he] using hpr.symm
            subst this; simp at hemp
          have hp_eval : p.eval url.scheme = portVal := hev p hpr hp_ne
          rcases phasePathStart_nonSpecial_sound enc { url with port := portVal }
            hns hq hfr afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
          refine ⟨p, path?, q?, f?, hpr, haa, ?_⟩
          cases path? <;> simpa [hp_eval] using hu
  · simp [hall] at hp

/-! ### `phaseHostPort`, `phaseAuthority`, `phaseIgnoreSlashesAuthority` (Special & Non-Special) -/

private theorem phaseHostPort_special_complete (uts : UTS46) (enc : QueryEncoder)
    (scheme : Infra.ASCIIString) (hsp : isSpecialScheme scheme = true)
    (sr : ValidSchemeRelativeSpecial uts.toUTS46Oracle) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseHostPort hostParser_patched uts.toUTS46Oracle enc { scheme := scheme } []
      ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []))
      ((sr.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc (evalSchemeRelativeSpecial scheme sr) q? f?), []⟩ := by
  have hsp_u : ({ scheme := scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
  have hhost := hostGrammar_sound uts sr.host
  have hne : (renderHost sr.host).toList.isEmpty = false := by
    cases hl : (renderHost sr.host).toList with
    | nil => exact False.elim ((validHost_props sr.host).1 (string_ext_list (by simpa using hl)))
    | cons _ _ => rfl
  unfold phaseHostPort
  rw [splitHostPort_validHost sr.host sr.port?]
  cases hpo : sr.port? with
  | none =>
      simp only [Option.map_none, hsp_u, Bool.true_and, hne, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true, String.ofList_toList, hhost, List.nil_append]
      cases hpth : sr.path? with
      | none =>
          simpa [evalSchemeRelativeSpecial, hpo, hpth] using
            phasePathStart_special_complete enc
              { scheme := scheme, host := some (evalHostGrammar sr.host), port := none }
              hsp_u rfl rfl none q? f?
      | some pa =>
          simpa [evalSchemeRelativeSpecial, hpo, hpth] using
            phasePathStart_special_complete enc
              { scheme := scheme, host := some (evalHostGrammar sr.host), port := none }
              hsp_u rfl rfl (some pa) q? f?
  | some p =>
      simp only [Option.map_some, hne, Bool.false_eq_true, ↓reduceIte, hsp_u, Bool.not_true,
        String.ofList_toList, hhost, List.nil_append]
      cases hpth : sr.path? with
      | none =>
          simpa [evalSchemeRelativeSpecial, hpo, hpth] using
            phasePort_special_complete enc
              { scheme := scheme, host := some (evalHostGrammar sr.host), port := none }
              hsp_u rfl rfl rfl p none q? f?
      | some pa =>
          simpa [evalSchemeRelativeSpecial, hpo, hpth] using
            phasePort_special_complete enc
              { scheme := scheme, host := some (evalHostGrammar sr.host), port := none }
              hsp_u rfl rfl rfl p (some pa) q? f?

private theorem splitHostPort_ok_join (cs : List Char) :
    match splitHostPort false cs with
    | (h, none) => cs = h
    | (h, some p) => cs = h ++ ':' :: p := by
  suffices ∀ (b : Bool) (cs : List Char),
      match splitHostPort b cs with
      | (h, none) => cs = h
      | (h, some p) => cs = h ++ ':' :: p from this false cs
  intro b cs
  induction cs generalizing b with
  | nil => simp [splitHostPort]
  | cons c rest ih =>
      by_cases hcol : b = false ∧ c = ':'
      · rcases hcol with ⟨rfl, rfl⟩
        rw [splitHostPort_false_colon]
        rfl
      · have hor : b = true ∨ c ≠ ':' := by cases b <;> simp_all
        rw [splitHostPort_cons_noncolon rest hor]
        have ih' := ih (if c == '[' then true else if c == ']' then false else b)
        change match (match splitHostPort (if c == '[' then true else if c == ']' then false else b) rest with
          | (h, p?) => (c :: h, p?)) with
          | (h, none) => c :: rest = h
          | (h, some p) => c :: rest = h ++ ':' :: p
        cases hsp : splitHostPort (if c == '[' then true else if c == ']' then false else b) rest with
        | mk h p? =>
            rw [hsp] at ih'
            dsimp only at ih' ⊢
            cases p? with
            | none => exact congrArg (c :: ·) ih'
            | some p => exact congrArg (c :: ·) ih'

private theorem phaseHostPort_special_sound (uts : UTS46) (enc : QueryEncoder)
    (scheme : Infra.ASCIIString) (hsp : isSpecialScheme scheme = true)
    (hostPort afterAuth : List Char)
    (ha : afterAuth = [] ∨ ∃ d rest, afterAuth = d :: rest ∧ isAuthDelim true d = true)
    {u : URLRecord}
    (hp : phaseHostPort hostParser_patched uts.toUTS46Oracle enc { scheme := scheme } [] hostPort afterAuth = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelativeSpecial uts.toUTS46Oracle) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      hostPort ++ afterAuth =
        ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD [])) ++
          ((sr.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) ∧
      u = attachQueryFragment enc (evalSchemeRelativeSpecial scheme sr) q? f? := by
  have hsp_u : ({ scheme := scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
  unfold phaseHostPort at hp
  dsimp only at hp
  have hsplit := splitHostPort_ok_join hostPort
  cases hsh : splitHostPort false hostPort with
  | mk hChars p? =>
      cases p? with
      | some pChars =>
          simp only [hsh] at hp
          by_cases hemp : hChars.isEmpty = true
          · simp [hemp] at hp
          · have hemp_f : hChars.isEmpty = false := Bool.eq_false_iff.mpr hemp
            simp only [hemp_f, Bool.false_eq_true, ↓reduceIte, hsp_u, Bool.not_true] at hp
            cases hres : (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) false).1 with
            | none => simp [hres] at hp
            | some h =>
                have herr_h : (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) false).2 = [] := by
                  rw [hres] at hp
                  exact eq_nil_of_append_eq_nil_prefix
                    (phasePort_errors_prefix enc _ ([] ++ (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) false).2) pChars afterAuth)
                    (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                have hparse_h : hostParser_patched uts.toUTS46Oracle (String.ofList hChars) false = ⟨some h, []⟩ := by
                  cases hr : hostParser_patched uts.toUTS46Oracle (String.ofList hChars) false with
                  | mk v e => simp only [hr] at hres herr_h; rw [hres, herr_h]
                rcases hostGrammar_complete uts hparse_h with ⟨hv, hrend, rfl⟩
                rw [hres, herr_h, List.nil_append] at hp
                dsimp only at hp
                rcases phasePort_special_sound enc
                  { scheme := scheme, host := some (evalHostGrammar hv) }
                  hsp_u rfl rfl rfl pChars afterAuth ha hp with ⟨p, path?, q?, f?, hpr, haa, hu⟩
                have hsplit' := splitHostPort_validHost hv (some p)
                have hjoin : hostPort = hChars ++ ':' :: pChars := by
                  have := hsplit
                  rw [hsh] at this
                  exact this
                refine ⟨⟨hv, some p, path?⟩, q?, f?, ?_, ?_⟩
                · simp [hjoin, hrend, hpr, haa]
                · cases path? <;> simpa [evalSchemeRelativeSpecial] using hu
      | none =>
          simp only [hsh, hsp_u, Bool.true_and] at hp
          by_cases hemp : hChars.isEmpty = true
          · simp [hemp] at hp
          · have hemp_f : hChars.isEmpty = false := Bool.eq_false_iff.mpr hemp
            simp only [hemp_f, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hp
            cases hres : (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) false).1 with
            | none => simp [hres] at hp
            | some h =>
                have herr_h : (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) false).2 = [] := by
                  rw [hres] at hp
                  exact eq_nil_of_append_eq_nil_prefix
                    (phasePathStart_errors_prefix enc _ ([] ++ (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) false).2) afterAuth)
                    (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                have hparse_h : hostParser_patched uts.toUTS46Oracle (String.ofList hChars) false = ⟨some h, []⟩ := by
                  cases hr : hostParser_patched uts.toUTS46Oracle (String.ofList hChars) false with
                  | mk v e => simp only [hr] at hres herr_h; rw [hres, herr_h]
                rcases hostGrammar_complete uts hparse_h with ⟨hv, hrend, rfl⟩
                rw [hres, herr_h, List.nil_append] at hp
                dsimp only at hp
                rcases phasePathStart_special_sound enc
                  { scheme := scheme, host := some (evalHostGrammar hv) }
                  hsp_u rfl rfl afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
                have hjoin : hostPort = hChars := by
                  have := hsplit
                  rw [hsh] at this
                  exact this
                refine ⟨⟨hv, none, path?⟩, q?, f?, ?_, ?_⟩
                · simp [hjoin, hrend, haa]
                · cases path? <;> simpa [evalSchemeRelativeSpecial] using hu

private theorem phaseHostPort_nonSpecial_complete (uts : UTS46) (enc : QueryEncoder)
    (scheme : Infra.ASCIIString) (hns : isSpecialScheme scheme = false)
    (sr : ValidSchemeRelative) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseHostPort hostParser_patched uts.toUTS46Oracle enc { scheme := scheme } []
      (match sr.auth with
       | .empty => []
       | .hostPort oh p? => (renderOpaqueHost oh).toList ++ (p?.map (fun p => ':' :: p.raw.toList) |>.getD []))
      ((sr.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc (evalSchemeRelative scheme sr) q? f?), []⟩ := by
  have hns_u : ({ scheme := scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hns]
  cases hau : sr.auth with
  | empty =>
      have hemp_host : hostParser_patched uts.toUTS46Oracle "" true = ⟨some .empty, []⟩ :=
        (opaqueHostParser_valid_iff uts "" .empty).mpr (Or.inl ⟨rfl, rfl⟩)
      unfold phaseHostPort
      simp only [splitHostPort_nil, hns_u, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, String.ofList_nil, hemp_host, List.nil_append]
      cases hpth : sr.path? with
      | none =>
          simpa [evalSchemeRelative, hau, hpth] using
            phasePathStart_nonSpecial_complete enc { scheme := scheme, host := some .empty }
              hns_u rfl rfl none q? f?
      | some pa =>
          simpa [evalSchemeRelative, hau, hpth] using
            phasePathStart_nonSpecial_complete enc { scheme := scheme, host := some .empty }
              hns_u rfl rfl (some pa) q? f?
  | hostPort oh p? =>
      have hhost := opaqueHostGrammar_sound uts oh
      have hne : (renderOpaqueHost oh).toList.isEmpty = false := by
        cases hl : (renderOpaqueHost oh).toList with
        | nil => exact False.elim ((validOpaqueHost_props oh).1 (string_ext_list (by simpa using hl)))
        | cons _ _ => rfl
      unfold phaseHostPort
      rw [splitHostPort_validOpaqueHost oh p?]
      cases hpo : p? with
      | none =>
          simp only [Option.map_none, hns_u, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Bool.not_false, String.ofList_toList, hhost, List.nil_append]
          cases hpth : sr.path? with
          | none =>
              simpa [evalSchemeRelative, hau, hpo, hpth] using
                phasePathStart_nonSpecial_complete enc
                  { scheme := scheme, host := some (evalOpaqueHostGrammar oh), port := none }
                  hns_u rfl rfl none q? f?
          | some pa =>
              simpa [evalSchemeRelative, hau, hpo, hpth] using
                phasePathStart_nonSpecial_complete enc
                  { scheme := scheme, host := some (evalOpaqueHostGrammar oh), port := none }
                  hns_u rfl rfl (some pa) q? f?
      | some p =>
          simp only [Option.map_some, hne, Bool.false_eq_true, ↓reduceIte, hns_u, Bool.not_false,
            String.ofList_toList, hhost, List.nil_append]
          cases hpth : sr.path? with
          | none =>
              simpa [evalSchemeRelative, hau, hpo, hpth] using
                phasePort_nonSpecial_complete enc
                  { scheme := scheme, host := some (evalOpaqueHostGrammar oh), port := none }
                  hns_u rfl rfl rfl p none q? f?
          | some pa =>
              simpa [evalSchemeRelative, hau, hpo, hpth] using
                phasePort_nonSpecial_complete enc
                  { scheme := scheme, host := some (evalOpaqueHostGrammar oh), port := none }
                  hns_u rfl rfl rfl p (some pa) q? f?

private theorem phaseHostPort_nonSpecial_sound (uts : UTS46) (enc : QueryEncoder)
    (scheme : Infra.ASCIIString) (hns : isSpecialScheme scheme = false)
    (hostPort afterAuth : List Char)
    (ha : afterAuth = [] ∨ ∃ d rest, afterAuth = d :: rest ∧ isAuthDelim false d = true)
    {u : URLRecord}
    (hp : phaseHostPort hostParser_patched uts.toUTS46Oracle enc { scheme := scheme } [] hostPort afterAuth = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelative) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      hostPort ++ afterAuth =
        ((match sr.auth with
          | .empty => []
          | .hostPort oh p? => (renderOpaqueHost oh).toList ++ (p?.map (fun p => ':' :: p.raw.toList) |>.getD [])) ++
         ((sr.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?)) ∧
      u = attachQueryFragment enc (evalSchemeRelative scheme sr) q? f? := by
  have hns_u : ({ scheme := scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hns]
  have hsplit := splitHostPort_ok_join hostPort
  unfold phaseHostPort at hp
  dsimp only at hp
  cases hsh : splitHostPort false hostPort with
  | mk hChars p? =>
      cases p? with
      | some pChars =>
          simp only [hsh] at hp
          by_cases hemp : hChars.isEmpty = true
          · simp [hemp] at hp
          · have hemp_f : hChars.isEmpty = false := Bool.eq_false_iff.mpr hemp
            simp only [hemp_f, Bool.false_eq_true, ↓reduceIte, hns_u, Bool.not_false] at hp
            cases hres : (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) true).1 with
            | none => simp [hres] at hp
            | some h =>
                have herr_h : (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) true).2 = [] := by
                  rw [hres] at hp
                  exact eq_nil_of_append_eq_nil_prefix
                    (phasePort_errors_prefix enc _ ([] ++ (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) true).2) pChars afterAuth)
                    (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                have hparse_h : hostParser_patched uts.toUTS46Oracle (String.ofList hChars) true = ⟨some h, []⟩ := by
                  cases hr : hostParser_patched uts.toUTS46Oracle (String.ofList hChars) true with
                  | mk v e => simp only [hr] at hres herr_h; rw [hres, herr_h]
                rcases opaqueHostGrammar_complete uts hparse_h with ⟨heq0, _⟩ | ⟨oh, hrend, rfl⟩
                · exfalso
                  have hnil : hChars = [] := by simpa using congrArg String.toList heq0
                  subst hnil; simp at hemp
                · rw [hres, herr_h, List.nil_append] at hp
                  dsimp only at hp
                  rcases phasePort_nonSpecial_sound enc
                    { scheme := scheme, host := some (evalOpaqueHostGrammar oh) }
                    hns_u rfl rfl rfl pChars afterAuth ha hp with ⟨p, path?, q?, f?, hpr, haa, hu⟩
                  have hjoin : hostPort = hChars ++ ':' :: pChars := by rw [hsh] at hsplit; exact hsplit
                  have hr : (renderOpaqueHost oh).toList = hChars := by simpa using congrArg String.toList hrend
                  refine ⟨⟨.hostPort oh (some p), path?⟩, q?, f?, ?_, ?_⟩
                  · simp [hjoin, ← hr, hpr, haa]
                  · cases path? <;> simpa [evalSchemeRelative] using hu
      | none =>
          simp only [hsh, hns_u, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hp
          cases hres : (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) true).1 with
          | none => simp [hres] at hp
          | some h =>
              have herr_h : (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) true).2 = [] := by
                rw [hres] at hp
                exact eq_nil_of_append_eq_nil_prefix
                  (phasePathStart_errors_prefix enc _ ([] ++ (hostParser_patched uts.toUTS46Oracle (String.ofList hChars) true).2) afterAuth)
                  (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
              have hparse_h : hostParser_patched uts.toUTS46Oracle (String.ofList hChars) true = ⟨some h, []⟩ := by
                cases hr : hostParser_patched uts.toUTS46Oracle (String.ofList hChars) true with
                | mk v e => simp only [hr] at hres herr_h; rw [hres, herr_h]
              have hjoin : hostPort = hChars := by rw [hsh] at hsplit; exact hsplit
              rcases opaqueHostGrammar_complete uts hparse_h with ⟨heq0, rfl⟩ | ⟨oh, hrend, rfl⟩
              · have hnil : hChars = [] := by simpa using congrArg String.toList heq0
                subst hnil
                rw [hres, herr_h, List.nil_append] at hp
                dsimp only at hp
                rcases phasePathStart_nonSpecial_sound enc { scheme := scheme, host := some .empty }
                  hns_u rfl rfl afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
                refine ⟨⟨.empty, path?⟩, q?, f?, ?_, ?_⟩
                · simp [hjoin, haa]
                · cases path? <;> simpa [evalSchemeRelative] using hu
              · rw [hres, herr_h, List.nil_append] at hp
                dsimp only at hp
                rcases phasePathStart_nonSpecial_sound enc
                  { scheme := scheme, host := some (evalOpaqueHostGrammar oh) }
                  hns_u rfl rfl afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
                have hr : (renderOpaqueHost oh).toList = hChars := by simpa using congrArg String.toList hrend
                refine ⟨⟨.hostPort oh none, path?⟩, q?, f?, ?_, ?_⟩
                · simp [hjoin, ← hr, haa]
                · cases path? <;> simpa [evalSchemeRelative] using hu

private theorem phaseAuthority_special_complete (uts : UTS46) (enc : QueryEncoder)
    (scheme : Infra.ASCIIString) (hsp : isSpecialScheme scheme = true)
    (sr : ValidSchemeRelativeSpecial uts.toUTS46Oracle) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseAuthority hostParser_patched uts.toUTS46Oracle enc { scheme := scheme } []
      ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []) ++
        ((sr.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?)) =
      ⟨some (attachQueryFragment enc (evalSchemeRelativeSpecial scheme sr) q? f?), []⟩ := by
  have hsp_u : ({ scheme := scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
  have hauth_no : ∀ c ∈ (renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []),
      isAuthDelim true c = false ∧ c ≠ '@' := by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with hh | hp
    · have hp := (validHost_props sr.host).2.2.1 c hh
      simp [isAuthDelim, beq_false_of_ne hp.2.1, beq_false_of_ne hp.2.2.1,
        beq_false_of_ne hp.2.2.2.1, beq_false_of_ne hp.2.2.2.2.1, hp.2.2.2.2.2]
    · cases hpo : sr.port? with
      | none => simp [hpo] at hp
      | some p =>
          rw [hpo] at hp
          simp only [Option.map_some, Option.getD_some, List.mem_cons] at hp
          rcases hp with rfl | hpr
          · decide
          · have hv := validURLPort_chars p c hpr
            have hnat : c ≠ '@' := fun h => by subst h; cases hv.1
            exact ⟨by simp [isAuthDelim, beq_false_of_ne hv.2.2.1,
              beq_false_of_ne hv.2.2.2.1, beq_false_of_ne hv.2.2.2.2.1, hv.2.2.2.2.2], hnat⟩
  have hafter_head : ∀ (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      ((path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) = [] ∨
      ∃ d rest, ((path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) = d :: rest ∧
        isAuthDelim true d = true := by
    intro pa? q1? f1?
    cases pa? with
    | some pa =>
        rcases validPathAbsolute_chars pa with ⟨hh, _⟩
        cases hl : pa.render.toList with
        | nil => rw [hl] at hh; cases hh
        | cons c0 rest0 =>
            rw [hl] at hh; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
            exact Or.inr ⟨'/', rest0 ++ qfRenderList q1? f1?, by simp [hl], rfl⟩
    | none =>
        rcases qfRenderList_head_props q1? f1? with hemp | hq | hf
        · left; simp [hemp]
        · cases hq_l : qfRenderList q1? f1? with
          | nil => rw [hq_l] at hq; cases hq
          | cons d r => rw [hq_l] at hq; simp at hq; subst hq; exact Or.inr ⟨'?', r, by simp, rfl⟩
        · cases hq_l : qfRenderList q1? f1? with
          | nil => rw [hq_l] at hf; cases hf
          | cons d r => rw [hq_l] at hf; simp at hf; subst hf; exact Or.inr ⟨'#', r, by simp, rfl⟩
  unfold phaseAuthority
  simp only [hsp_u]
  rcases hafter_head sr.path? q? f? with hemp | ⟨d, rest, heq, hd⟩
  · have hnone : splitFirstChar (isAuthDelim true)
        ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []) ++
          ((sr.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?)) =
        ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []), none) := by
      rw [hemp, List.append_nil]
      exact splitFirstChar_eq_pair_none (isAuthDelim true) _ (fun c hc => (hauth_no c hc).1)
    simp only [hnone]
    have hlast : splitLastChar (· == '@')
        ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD [])) = none :=
      (splitLastChar_eq_none_iff _ _).mpr (fun c hc => beq_false_of_ne (hauth_no c hc).2)
    simp only [hlast]
    have hcall := phaseHostPort_special_complete uts enc scheme hsp sr q? f?
    rw [hemp] at hcall
    exact hcall
  · have hsome : splitFirstChar (isAuthDelim true)
        ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []) ++
          ((sr.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?)) =
        ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []), some (d, rest)) := by
      apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
      exact ⟨by rw [heq], (fun c hc => (hauth_no c hc).1), hd⟩
    simp only [hsome]
    have hlast : splitLastChar (· == '@')
        ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD [])) = none :=
      (splitLastChar_eq_none_iff _ _).mpr (fun c hc => beq_false_of_ne (hauth_no c hc).2)
    simp only [hlast]
    have hcall := phaseHostPort_special_complete uts enc scheme hsp sr q? f?
    rw [heq] at hcall
    exact hcall

private theorem phaseAuthority_special_sound (uts : UTS46) (enc : QueryEncoder)
    (scheme : Infra.ASCIIString) (hsp : isSpecialScheme scheme = true) (cs : List Char) {u : URLRecord}
    (hp : phaseAuthority hostParser_patched uts.toUTS46Oracle enc { scheme := scheme } [] cs = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelativeSpecial uts.toUTS46Oracle) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: '/' :: cs = sr.render.toList ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc (evalSchemeRelativeSpecial scheme sr) q? f? := by
  have hsp_u : ({ scheme := scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
  unfold phaseAuthority at hp
  simp only [hsp_u] at hp
  cases hsp1 : splitFirstChar (isAuthDelim true) cs with
  | mk authChars tail? =>
      have hjoin : cs = authChars ++ (match tail? with | none => [] | some (d, rest) => d :: rest) := by
        cases tail? with
        | none =>
            have := (splitFirstChar_eq_none_iff (isAuthDelim true) cs).mp (by rw [hsp1])
            simpa [hsp1] using this.1.symm
        | some p =>
            exact ((splitFirstChar_eq_some_iff (isAuthDelim true) cs authChars p.1 p.2).mp hsp1).1
      have hafter : (match tail? with | none => ([] : List Char) | some (d, rest) => d :: rest) = [] ∨
          ∃ d rest, (match tail? with | none => ([] : List Char) | some (d, rest) => d :: rest) = d :: rest ∧
            isAuthDelim true d = true := by
        cases tail? with
        | none => left; rfl
        | some p =>
            have hd := ((splitFirstChar_eq_some_iff (isAuthDelim true) cs authChars p.1 p.2).mp hsp1).2.2
            exact Or.inr ⟨p.1, p.2, rfl, hd⟩
      simp only [hsp1] at hp
      cases hlast : splitLastChar (· == '@') authChars with
      | some tr =>
          exfalso
          rcases tr with ⟨pre, ch, hostPort⟩
          simp only [hlast] at hp
          by_cases hemp : hostPort.isEmpty
          · simp [hemp] at hp
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hp
            have herr := eq_nil_of_append_eq_nil_prefix
              (phaseHostPort_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ _ hostPort _)
              (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
            have hne := splitOnChar_ne_nil '@' pre
            cases hlen : (splitOnChar '@' pre).length with
            | zero => exact hne (List.eq_nil_of_length_eq_zero hlen)
            | succ n => simp [hlen] at herr
      | none =>
          simp only [hlast] at hp
          rcases phaseHostPort_special_sound uts enc scheme hsp authChars _ hafter hp with ⟨sr, q?, f?, hc, hu⟩
          refine ⟨sr, q?, f?, ?_, hu⟩
          have hpo_tl : ((sr.port?.map (fun p => ":" ++ p.raw)).getD "").toList =
              ((sr.port?.map (fun p => ':' :: p.raw.toList)).getD []) := by cases sr.port? <;> simp
          have hpa_tl : ((sr.path?.map (·.render)).getD "").toList =
              ((sr.path?.map (·.render.toList)).getD []) := by cases sr.path? <;> simp
          simp only [ValidSchemeRelativeSpecial.render, String.toList_append,
            show ("//" : String).toList = ['/', '/'] from rfl, List.cons_append, List.nil_append,
            List.append_assoc, hpo_tl, hpa_tl]
          cases tail? <;> rw [hjoin] <;> simpa [List.append_assoc] using congrArg ('/' :: '/' :: ·) hc

private theorem phaseAuthority_nonSpecial_complete (uts : UTS46) (enc : QueryEncoder)
    (scheme : Infra.ASCIIString) (hns : isSpecialScheme scheme = false)
    (sr : ValidSchemeRelative) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseAuthority hostParser_patched uts.toUTS46Oracle enc { scheme := scheme } []
      ((match sr.auth with
        | .empty => []
        | .hostPort oh p? => (renderOpaqueHost oh).toList ++ (p?.map (fun p => ':' :: p.raw.toList) |>.getD [])) ++
        ((sr.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?)) =
      ⟨some (attachQueryFragment enc (evalSchemeRelative scheme sr) q? f?), []⟩ := by
  have hns_u : ({ scheme := scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hns]
  have hauth_no : ∀ c ∈ (match sr.auth with
      | .empty => ([] : List Char)
      | .hostPort oh p? => (renderOpaqueHost oh).toList ++ (p?.map (fun (p : ValidURLPort) => ':' :: p.raw.toList) |>.getD [])),
      isAuthDelim false c = false ∧ c ≠ '@' := by
    intro c hc
    cases hau : sr.auth with
    | empty => simp [hau] at hc
    | hostPort oh p? =>
        rw [hau] at hc
        simp only [List.mem_append] at hc
        rcases hc with hh | hp
        · have hp := (validOpaqueHost_props oh).2.1 c hh
          simp [isAuthDelim, beq_false_of_ne hp.2.1, beq_false_of_ne hp.2.2.2.1,
            beq_false_of_ne hp.2.2.2.2.1, hp.2.2.2.2.2]
        · cases hpo : p? with
          | none => simp [hpo] at hp
          | some p =>
              rw [hpo] at hp
              simp only [Option.map_some, Option.getD_some, List.mem_cons] at hp
              rcases hp with rfl | hpr
              · decide
              · have hv := validURLPort_chars p c hpr
                have hnat : c ≠ '@' := fun h => by subst h; cases hv.1
                exact ⟨by simp [isAuthDelim, beq_false_of_ne hv.2.2.1,
                  beq_false_of_ne hv.2.2.2.1, beq_false_of_ne hv.2.2.2.2.1, hv.2.2.2.2.2], hnat⟩
  have hafter_head : ∀ (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      ((path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) = [] ∨
      ∃ d rest, ((path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) = d :: rest ∧
        isAuthDelim false d = true := by
    intro pa? q1? f1?
    cases pa? with
    | some pa =>
        rcases validPathAbsolute_chars pa with ⟨hh, _⟩
        cases hl : pa.render.toList with
        | nil => rw [hl] at hh; cases hh
        | cons c0 rest0 =>
            rw [hl] at hh; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
            exact Or.inr ⟨'/', rest0 ++ qfRenderList q1? f1?, by simp [hl], rfl⟩
    | none =>
        rcases qfRenderList_head_props q1? f1? with hemp | hq | hf
        · left; simp [hemp]
        · cases hq_l : qfRenderList q1? f1? with
          | nil => rw [hq_l] at hq; cases hq
          | cons d r => rw [hq_l] at hq; simp at hq; subst hq; exact Or.inr ⟨'?', r, by simp, rfl⟩
        · cases hq_l : qfRenderList q1? f1? with
          | nil => rw [hq_l] at hf; cases hf
          | cons d r => rw [hq_l] at hf; simp at hf; subst hf; exact Or.inr ⟨'#', r, by simp, rfl⟩
  unfold phaseAuthority
  simp only [hns_u]
  rcases hafter_head sr.path? q? f? with hemp | ⟨d, rest, heq, hd⟩
  · have hnone : splitFirstChar (isAuthDelim false)
        ((match sr.auth with
          | .empty => ([] : List Char)
          | .hostPort oh p? =>
              (renderOpaqueHost oh).toList ++ ((p?.map (fun (p : ValidURLPort) => ':' :: p.raw.toList)).getD [])) ++
          (((sr.path?.map (·.render.toList)).getD []) ++ qfRenderList q? f?)) =
        ((match sr.auth with
          | .empty => ([] : List Char)
          | .hostPort oh p? =>
              (renderOpaqueHost oh).toList ++ ((p?.map (fun (p : ValidURLPort) => ':' :: p.raw.toList)).getD [])),
         none) := by
      rw [hemp, List.append_nil]
      exact splitFirstChar_eq_pair_none (isAuthDelim false) _ (fun c hc => (hauth_no c hc).1)
    simp only [hnone]
    have hlast : splitLastChar (· == '@')
        (match sr.auth with
         | .empty => ([] : List Char)
         | .hostPort oh p? =>
             (renderOpaqueHost oh).toList ++ ((p?.map (fun (p : ValidURLPort) => ':' :: p.raw.toList)).getD [])) = none :=
      (splitLastChar_eq_none_iff _ _).mpr (fun c hc => beq_false_of_ne (hauth_no c hc).2)
    simp only [hlast]
    have hcall := phaseHostPort_nonSpecial_complete uts enc scheme hns sr q? f?
    rw [hemp] at hcall
    exact hcall
  · have hsome : splitFirstChar (isAuthDelim false)
        ((match sr.auth with
          | .empty => ([] : List Char)
          | .hostPort oh p? =>
              (renderOpaqueHost oh).toList ++ ((p?.map (fun (p : ValidURLPort) => ':' :: p.raw.toList)).getD [])) ++
          (((sr.path?.map (·.render.toList)).getD []) ++ qfRenderList q? f?)) =
        ((match sr.auth with
          | .empty => ([] : List Char)
          | .hostPort oh p? =>
              (renderOpaqueHost oh).toList ++ ((p?.map (fun (p : ValidURLPort) => ':' :: p.raw.toList)).getD [])),
         some (d, rest)) := by
      apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
      exact ⟨by rw [heq], (fun c hc => (hauth_no c hc).1), hd⟩
    simp only [hsome]
    have hlast : splitLastChar (· == '@')
        (match sr.auth with
         | .empty => ([] : List Char)
         | .hostPort oh p? =>
             (renderOpaqueHost oh).toList ++ ((p?.map (fun (p : ValidURLPort) => ':' :: p.raw.toList)).getD [])) = none :=
      (splitLastChar_eq_none_iff _ _).mpr (fun c hc => beq_false_of_ne (hauth_no c hc).2)
    simp only [hlast]
    have hcall := phaseHostPort_nonSpecial_complete uts enc scheme hns sr q? f?
    rw [heq] at hcall
    exact hcall

private theorem phaseAuthority_nonSpecial_sound (uts : UTS46) (enc : QueryEncoder)
    (scheme : Infra.ASCIIString) (hns : isSpecialScheme scheme = false) (cs : List Char) {u : URLRecord}
    (hp : phaseAuthority hostParser_patched uts.toUTS46Oracle enc { scheme := scheme } [] cs = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelative) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: '/' :: cs = sr.render.toList ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc (evalSchemeRelative scheme sr) q? f? := by
  have hns_u : ({ scheme := scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hns]
  unfold phaseAuthority at hp
  simp only [hns_u] at hp
  cases hsp1 : splitFirstChar (isAuthDelim false) cs with
  | mk authChars tail? =>
      have hjoin : cs = authChars ++ (match tail? with | none => [] | some (d, rest) => d :: rest) := by
        cases tail? with
        | none =>
            have := (splitFirstChar_eq_none_iff (isAuthDelim false) cs).mp (by rw [hsp1])
            simpa [hsp1] using this.1.symm
        | some p =>
            exact ((splitFirstChar_eq_some_iff (isAuthDelim false) cs authChars p.1 p.2).mp hsp1).1
      have hafter : (match tail? with | none => ([] : List Char) | some (d, rest) => d :: rest) = [] ∨
          ∃ d rest, (match tail? with | none => ([] : List Char) | some (d, rest) => d :: rest) = d :: rest ∧
            isAuthDelim false d = true := by
        cases tail? with
        | none => left; rfl
        | some p =>
            have hd := ((splitFirstChar_eq_some_iff (isAuthDelim false) cs authChars p.1 p.2).mp hsp1).2.2
            exact Or.inr ⟨p.1, p.2, rfl, hd⟩
      simp only [hsp1] at hp
      cases hlast : splitLastChar (· == '@') authChars with
      | some tr =>
          exfalso
          rcases tr with ⟨pre, ch, hostPort⟩
          simp only [hlast] at hp
          by_cases hemp : hostPort.isEmpty
          · simp [hemp] at hp
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hp
            have herr := eq_nil_of_append_eq_nil_prefix
              (phaseHostPort_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ _ hostPort _)
              (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
            have hne := splitOnChar_ne_nil '@' pre
            cases hlen : (splitOnChar '@' pre).length with
            | zero => exact hne (List.eq_nil_of_length_eq_zero hlen)
            | succ n => simp [hlen] at herr
      | none =>
          simp only [hlast] at hp
          rcases phaseHostPort_nonSpecial_sound uts enc scheme hns authChars _ hafter hp with ⟨sr, q?, f?, hc, hu⟩
          refine ⟨sr, q?, f?, ?_, hu⟩
          have hpa_tl : ((sr.path?.map (·.render)).getD "").toList =
              ((sr.path?.map (·.render.toList)).getD []) := by cases sr.path? <;> simp
          have hsr_r : sr.render.toList = '/' :: '/' ::
              (match sr.auth with
               | .empty => []
               | .hostPort oh p? =>
                   (renderOpaqueHost oh).toList ++
                     ((p?.map (fun (p : ValidURLPort) => ':' :: p.raw.toList)).getD [])) ++
              ((sr.path?.map (·.render.toList)).getD []) := by
            cases hau : sr.auth with
            | empty =>
                simp [ValidSchemeRelative.render, ValidOpaqueHostAndPort.render, hau, String.toList_append,
                  show ("//" : String).toList = ['/', '/'] from rfl, hpa_tl]
            | hostPort oh p? =>
                have hpo_tl : ((p?.map (fun p => ":" ++ p.raw)).getD "").toList =
                    ((p?.map (fun (p : ValidURLPort) => ':' :: p.raw.toList)).getD []) := by
                  cases p? <;> simp
                simp [ValidSchemeRelative.render, ValidOpaqueHostAndPort.render, hau, String.toList_append,
                  show ("//" : String).toList = ['/', '/'] from rfl, List.append_assoc, hpo_tl, hpa_tl]
          rw [hsr_r]
          cases tail? <;> rw [hjoin] <;> simpa [List.append_assoc] using congrArg ('/' :: '/' :: ·) hc

private theorem phaseIgnoreSlashesAuthority_complete (uts : UTS46) (enc : QueryEncoder)
    (scheme : Infra.ASCIIString) (hsp : isSpecialScheme scheme = true)
    (sr : ValidSchemeRelativeSpecial uts.toUTS46Oracle) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseIgnoreSlashesAuthority hostParser_patched uts.toUTS46Oracle enc { scheme := scheme } []
      ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []) ++
        ((sr.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?)) =
      ⟨some (attachQueryFragment enc (evalSchemeRelativeSpecial scheme sr) q? f?), []⟩ := by
  have hhead : ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []) ++
      ((sr.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?)).head? ≠ some '/' ∧
      ((renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []) ++
      ((sr.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?)).head? ≠ some '\\' := by
    cases hrl : (renderHost sr.host).toList with
    | nil => exact False.elim ((validHost_props sr.host).1 (string_ext_list (by simpa using hrl)))
    | cons c0 _ =>
        have hc0 : c0 ∈ (renderHost sr.host).toList := by rw [hrl]; simp
        have hp := (validHost_props sr.host).2.2.1 c0 hc0
        simp [hp.2.1, hp.2.2.1]
  unfold phaseIgnoreSlashesAuthority
  rw [stripLeadingIgnoreSlashes_of_heads _ hhead.1 hhead.2]
  dsimp only
  rw [List.nil_append]
  exact phaseAuthority_special_complete uts enc scheme hsp sr q? f?

private theorem phaseIgnoreSlashesAuthority_sound (uts : UTS46) (enc : QueryEncoder)
    (scheme : Infra.ASCIIString) (hsp : isSpecialScheme scheme = true) (cs : List Char) {u : URLRecord}
    (hp : phaseIgnoreSlashesAuthority hostParser_patched uts.toUTS46Oracle enc { scheme := scheme } [] cs = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelativeSpecial uts.toUTS46Oracle) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: '/' :: cs = sr.render.toList ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc (evalSchemeRelativeSpecial scheme sr) q? f? := by
  unfold phaseIgnoreSlashesAuthority at hp
  dsimp only at hp
  have herr_sl : (stripLeadingIgnoreSlashes cs).2 = [] :=
    eq_nil_of_append_eq_nil_prefix
      (phaseAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc { scheme := scheme }
        ([] ++ (stripLeadingIgnoreSlashes cs).2) (stripLeadingIgnoreSlashes cs).1)
      (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
  have hst := ((stripLeadingIgnoreSlashes_eq_nil_iff cs).mp herr_sl).2.2
  rw [hst] at hp
  simp only [List.nil_append] at hp
  exact phaseAuthority_special_sound uts enc scheme hsp cs hp

/-! ### `phaseFileHost`, `phaseFileSlash`, & `phaseFile` -/

private theorem phaseFileHost_complete (uts : UTS46) (enc : QueryEncoder)
    (sr : ValidSchemeRelativeFile uts.toUTS46Oracle) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseFileHost hostParser_patched uts.toUTS46Oracle enc { scheme := asciiFile, host := some .empty } []
      ((sr.render.toList.drop 2) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc (evalSchemeRelativeFile sr) q? f?), []⟩ := by
  have hsp_u : ({ scheme := asciiFile, host := some .empty } : URLRecord).isSpecial = true := by decide
  have hfile_chars : ∀ (pa? : Option ValidPathAbsolute) (q1? : Option ValidURLQuery) (f1? : Option ValidURLFragment),
      ((pa?.map (·.render.toList) |>.getD []) ++ qfRenderList q1? f1?) = [] ∨
      ∃ d rest, ((pa?.map (·.render.toList) |>.getD []) ++ qfRenderList q1? f1?) = d :: rest ∧
        isFileHostDelim d = true := by
    intro pa? q1? f1?
    cases pa? with
    | some pa =>
        rcases validPathAbsolute_chars pa with ⟨hh, _⟩
        cases hl : pa.render.toList with
        | nil => rw [hl] at hh; cases hh
        | cons c0 rest0 =>
            rw [hl] at hh; simp at hh; subst hh
            exact Or.inr ⟨'/', rest0 ++ qfRenderList q1? f1?, by simp [hl], rfl⟩
    | none =>
        rcases qfRenderList_head_props q1? f1? with hemp | hq | hf
        · left; simp [hemp]
        · cases hql : qfRenderList q1? f1? with
          | nil => rw [hql] at hq; cases hq
          | cons d r => rw [hql] at hq; simp at hq; subst hq; exact Or.inr ⟨'?', r, by simp, rfl⟩
        · cases hql : qfRenderList q1? f1? with
          | nil => rw [hql] at hf; cases hf
          | cons d r => rw [hql] at hf; simp at hf; subst hf; exact Or.inr ⟨'#', r, by simp, rfl⟩
  unfold phaseFileHost
  simp only [hsp_u, Bool.not_true]
  cases hbd : sr.body with
  | empty =>
      have hrs : sr.render.toList.drop 2 = [] := by
        simp [ValidSchemeRelativeFile.render, hbd]
      rw [hrs, List.nil_append]
      rcases hfile_chars none q? f? with hemp | ⟨d, rest, heq, hd⟩
      · have hemp' : qfRenderList q? f? = [] := by simpa using hemp
        have hwd_nil : isWindowsDriveLetter (String.ofList []) = false := rfl
        rw [hemp']
        simp only [Bikeshed2Lean.splitFirst, hwd_nil, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
        rw [← hemp']
        simpa [evalSchemeRelativeFile, hbd] using
          phasePathStart_special_complete enc { scheme := asciiFile, host := some .empty }
            hsp_u rfl rfl none q? f?
      · have heq' : qfRenderList q? f? = d :: rest := by simpa using heq
        have hsp_eq : splitFirstChar isFileHostDelim (d :: rest) = ([], some (d, rest)) := by
          simp [splitFirstChar, Bikeshed2Lean.splitFirst, hd]
        have hwd_nil : isWindowsDriveLetter (String.ofList []) = false := rfl
        rw [heq']; simp only [hsp_eq]
        simp only [hwd_nil, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
        rw [← heq']
        simpa [evalSchemeRelativeFile, hbd] using
          phasePathStart_special_complete enc { scheme := asciiFile, host := some .empty }
            hsp_u rfl rfl none q? f?
  | pathOnly p =>
      have hrs : sr.render.toList.drop 2 = p.render.toList := by
        simp [ValidSchemeRelativeFile.render, hbd, String.toList_append]
      rw [hrs]
      rcases validPathAbsolute_chars p with ⟨hphead, _⟩
      cases hpl : p.render.toList with
      | nil => rw [hpl] at hphead; cases hphead
      | cons c0 rest0 =>
          rw [hpl] at hphead; simp at hphead; subst hphead
          have hsp_eq : splitFirstChar isFileHostDelim ('/' :: (rest0 ++ qfRenderList q? f?)) =
              ([], some ('/', rest0 ++ qfRenderList q? f?)) := by
            simp [splitFirstChar, Bikeshed2Lean.splitFirst, isFileHostDelim]
          have hwd_nil : isWindowsDriveLetter (String.ofList []) = false := rfl
          rw [List.cons_append]; simp only [hsp_eq]
          simp only [hwd_nil, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
          rw [← List.cons_append, ← hpl]
          simpa [evalSchemeRelativeFile, hbd] using
            phasePathStart_special_complete enc { scheme := asciiFile, host := some .empty }
              hsp_u rfl rfl (some p) q? f?
  | hostAndPath h p? =>
      have hp_toList : ((p?.map (·.render)).getD "").toList = ((p?.map (·.render.toList)).getD []) := by
        cases p? <;> simp
      have hrs : sr.render.toList.drop 2 =
          (renderHost h).toList ++ (p?.map (·.render.toList) |>.getD []) := by
        simp [ValidSchemeRelativeFile.render, hbd, String.toList_append, hp_toList]
      rw [hrs, List.append_assoc]
      have hprop := validHost_props h
      have hno_del : ∀ c ∈ (renderHost h).toList, isFileHostDelim c = false := fun c hc => by
        have hp := hprop.2.2.1 c hc
        simp [isFileHostDelim, beq_false_of_ne hp.2.1, beq_false_of_ne hp.2.2.1,
          beq_false_of_ne hp.2.2.2.1, beq_false_of_ne hp.2.2.2.2.1]
      have hne_b : (renderHost h).toList.isEmpty = false := by
        cases hl : (renderHost h).toList with
        | nil => exact False.elim (hprop.1 (string_ext_list (by simpa using hl)))
        | cons _ _ => rfl
      have hnowd : isWindowsDriveLetter (renderHost h) = false :=
        Bool.eq_false_iff.mpr hprop.2.1
      have hhost := hostGrammar_sound uts h
      have hsp_pair : ∃ tail?,
          splitFirstChar isFileHostDelim
            ((renderHost h).toList ++ ((p?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?)) =
            ((renderHost h).toList, tail?) ∧
          (match tail? with | none => [] | some (d, rest) => d :: rest) =
            (p?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f? := by
        rcases hfile_chars p? q? f? with hemp | ⟨d, rest, heq, hd⟩
        · refine ⟨none, ?_, hemp.symm⟩
          rw [hemp, List.append_nil]
          exact splitFirstChar_eq_pair_none isFileHostDelim _ hno_del
        · refine ⟨some (d, rest), ?_, heq.symm⟩
          exact (splitFirstChar_eq_some_iff _ _ _ _ _).mpr ⟨by rw [heq], hno_del, hd⟩
      rcases hsp_pair with ⟨tail?, hsp, htail_eq⟩
      simp only [hsp]
      clear hsp
      revert htail_eq
      cases tail? <;>
        ( intro htail_eq; dsimp only at htail_eq ⊢; rw [htail_eq]
          simp only [String.ofList_toList, hnowd, Bool.false_eq_true, ↓reduceIte, hne_b, hhost,
            List.nil_append]
          clear hhost htail_eq
          have hsp_any : ∀ ho, ({ scheme := asciiFile, host := ho } : URLRecord).isSpecial = true :=
            fun _ => hsp_u
          cases p? with
          | none =>
              simp only [evalSchemeRelativeFile, hbd]
              generalize evalHostGrammar h = gv
              cases gv <;> exact phasePathStart_special_complete enc _ (hsp_any _) rfl rfl none q? f?
          | some pa =>
              simp only [evalSchemeRelativeFile, hbd]
              generalize evalHostGrammar h = gv
              cases gv <;> exact phasePathStart_special_complete enc _ (hsp_any _) rfl rfl (some pa) q? f? )

private theorem splitFirstChar_join (p : Char → Bool) (cs fhChars : List Char)
    (tail? : Option (Char × List Char))
    (h : splitFirstChar p cs = (fhChars, tail?)) :
    cs = fhChars ++ (tail?.map (fun q => q.1 :: q.2) |>.getD []) := by
  cases tail? with
  | none =>
      have h1 := ((splitFirstChar_eq_none_iff p cs).mp (by rw [h])).1
      rw [h] at h1
      simpa using h1.symm
  | some q =>
      exact ((splitFirstChar_eq_some_iff p cs fhChars q.1 q.2).mp h).1

private theorem phaseFileHost_sound (uts : UTS46) (enc : QueryEncoder) (cs : List Char)
    {u : URLRecord}
    (hp : phaseFileHost hostParser_patched uts.toUTS46Oracle enc { scheme := asciiFile, host := some .empty } [] cs = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelativeFile uts.toUTS46Oracle) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: '/' :: cs = sr.render.toList ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc (evalSchemeRelativeFile sr) q? f? := by
  have hsp_u : ({ scheme := asciiFile, host := some .empty } : URLRecord).isSpecial = true := by decide
  unfold phaseFileHost at hp
  simp only [hsp_u, Bool.not_true] at hp
  cases hsp : splitFirstChar isFileHostDelim cs with
  | mk fhChars tail? =>
      have hjoin := splitFirstChar_join isFileHostDelim cs fhChars tail? hsp
      have hafter : (match tail? with | none => ([] : List Char) | some (d, rest) => d :: rest) = [] ∨
          ∃ d rest, (match tail? with | none => ([] : List Char) | some (d, rest) => d :: rest) = d :: rest ∧
            isAuthDelim true d = true := by
        cases tail? with
        | none => left; rfl
        | some p =>
            rcases p with ⟨d, r⟩
            have hd := ((splitFirstChar_eq_some_iff isFileHostDelim cs fhChars d r).mp hsp).2.2
            have ha : isAuthDelim true d = true := by
              simp only [isFileHostDelim, isAuthDelim, Bool.true_and, Bool.or_eq_true, beq_iff_eq] at hd ⊢
              rcases hd with ((rfl | rfl) | rfl) | rfl <;> simp
            exact Or.inr ⟨d, r, rfl, ha⟩
      simp only [hsp] at hp
      by_cases hwd : isWindowsDriveLetter (String.ofList fhChars) = true
      · exfalso
        simp only [hwd, ↓reduceIte] at hp
        have herr := eq_nil_of_append_eq_nil_prefix
          (phasePath_errors_prefix enc _ [.fileInvalidWindowsDriveLetterHost] fhChars _)
          (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
        cases herr
      · have hwd_f : isWindowsDriveLetter (String.ofList fhChars) = false := Bool.eq_false_iff.mpr hwd
        simp only [hwd_f, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hemp : fhChars.isEmpty = true
        · have hnil : fhChars = [] := by cases fhChars <;> simp_all
          subst hnil
          simp only [List.isEmpty_nil, ↓reduceIte] at hp
          rcases phasePathStart_special_sound enc { scheme := asciiFile, host := some .empty }
            hsp_u rfl rfl _ hafter hp with ⟨path?, q?, f?, haa, hu⟩
          have hcs_rhs : cs = (path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f? := by
            rw [hjoin, List.nil_append]
            cases tail?
            · exact haa
            · exact haa
          cases path? with
          | none =>
              refine ⟨⟨.empty⟩, q?, f?, ?_, ?_⟩
              · simp [ValidSchemeRelativeFile.render, hcs_rhs]
              · simpa [evalSchemeRelativeFile] using hu
          | some p =>
              refine ⟨⟨.pathOnly p⟩, q?, f?, ?_, ?_⟩
              · simp [ValidSchemeRelativeFile.render, String.toList_append, hcs_rhs]
              · simpa [evalSchemeRelativeFile] using hu
        · have hemp_f : fhChars.isEmpty = false := Bool.eq_false_iff.mpr hemp
          simp only [hemp_f, Bool.false_eq_true, ↓reduceIte] at hp
          cases hres : (hostParser_patched uts.toUTS46Oracle (String.ofList fhChars) false).1 with
          | none => simp [hres] at hp
          | some h =>
              have herr_h : (hostParser_patched uts.toUTS46Oracle (String.ofList fhChars) false).2 = [] := by
                rw [hres] at hp
                exact eq_nil_of_append_eq_nil_prefix
                  (phasePathStart_errors_prefix enc _ ([] ++ (hostParser_patched uts.toUTS46Oracle (String.ofList fhChars) false).2) _)
                  (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
              have hparse_h : hostParser_patched uts.toUTS46Oracle (String.ofList fhChars) false = ⟨some h, []⟩ := by
                cases hr : hostParser_patched uts.toUTS46Oracle (String.ofList fhChars) false with
                | mk v e => simp only [hr] at hres herr_h; rw [hres, herr_h]
              rcases hostGrammar_complete uts hparse_h with ⟨hv, hrend, rfl⟩
              rw [hres, herr_h, List.nil_append] at hp
              dsimp only at hp
              rcases phasePathStart_special_sound enc
                { scheme := asciiFile, host := some (match evalHostGrammar hv with | .domain d => if d.val.val == "localhost" then .empty else .domain d | _ => evalHostGrammar hv) }
                hsp_u rfl rfl _ hafter hp with ⟨path?, q?, f?, haa, hu⟩
              have hr_fh : (renderHost hv).toList = fhChars := by simpa using congrArg String.toList hrend
              have hcs_rhs : cs = fhChars ++ ((path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) := by
                rw [hjoin]
                cases tail?
                · exact congrArg (fhChars ++ ·) haa
                · exact congrArg (fhChars ++ ·) haa
              refine ⟨⟨.hostAndPath hv path?⟩, q?, f?, ?_, ?_⟩
              · rw [hcs_rhs, ← hr_fh]
                cases path? <;> simp [ValidSchemeRelativeFile.render, String.toList_append, List.append_assoc]
              · simp only [evalSchemeRelativeFile]
                clear hres herr_h hparse_h hrend hr_fh
                generalize evalHostGrammar hv = gh at hu ⊢
                cases gh <;> cases path? <;> exact hu

private theorem phaseFileSlash_schemeRelative_complete (uts : UTS46) (enc : QueryEncoder)
    (base : Option URLRecord)
    (sr : ValidSchemeRelativeFile uts.toUTS46Oracle) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseFileSlash hostParser_patched uts.toUTS46Oracle enc base { scheme := asciiFile, host := some .empty } []
      (sr.render.toList.drop 1 ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc (evalSchemeRelativeFile sr) q? f?), []⟩ := by
  have hdrop : sr.render.toList.drop 1 = '/' :: (sr.render.toList.drop 2) := by
    simp [ValidSchemeRelativeFile.render, String.toList_append]
  rw [hdrop, List.cons_append]
  unfold phaseFileSlash
  exact phaseFileHost_complete uts enc sr q? f?

private theorem fileSlashBase_query_fragment (b : URLRecord) (cond : Bool) :
    let uBase : URLRecord := { ({ scheme := asciiFile, host := some .empty } : URLRecord) with host := b.host }
    let r := if cond then
        match b.path with
        | .list (p0 :: _) =>
            if isNormalizedWindowsDriveLetter p0.val then { uBase with path := appendPathSegment uBase.path p0 }
            else uBase
        | _ => uBase
      else uBase
    r.query = none ∧ r.fragment = none := by
  intro uBase r
  dsimp only [r]
  split
  · cases b.path with
    | «opaque» _ => exact ⟨rfl, rfl⟩
    | list ps =>
        cases ps with
        | nil => exact ⟨rfl, rfl⟩
        | cons p0 _ => by_cases h : isNormalizedWindowsDriveLetter p0.val = true <;> simp [h, uBase]
  · exact ⟨rfl, rfl⟩

private theorem phaseFileSlash_pathAbsolute_complete (uts : UTS46) (enc : QueryEncoder)
    (b : URLRecord) (hfile : b.scheme.val = "file")
    (pa : ValidPathAbsoluteNonAuthority) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseFileSlash hostParser_patched uts.toUTS46Oracle enc (some b) { scheme := asciiFile, host := some .empty } []
      (pa.render.toList.drop 1 ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc (evalPathAbsoluteNonAuth b pa) q? f?), []⟩ := by
  rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, hns⟩
  have hdrop : pa.render.toList.drop 1 = rest := by rw [hpa]; rfl
  have hns_bs : rest.head? ≠ some '\\' := by
    cases hrl : rest with
    | nil => simp
    | cons c0 _ =>
        have hc0 : c0 ∈ pa.render.toList := by rw [hpa, hrl]; simp
        have hp := (validPathAbsoluteNonAuth_chars pa).2 c0 hc0
        simp [hp.2.1]
  rw [hdrop]
  unfold phaseFileSlash
  have hhead_ns : (rest ++ qfRenderList q? f?).head? ≠ some '/' := by
    cases hrl : rest with
    | nil =>
        rcases qfRenderList_head_props q? f? with he | hq | hf
        · simp [he]
        · cases hql : qfRenderList q? f? with
          | nil => rw [hql] at hq; cases hq
          | cons c _ => rw [hql] at hq; simp at hq; subst hq; simp
        · cases hql : qfRenderList q? f? with
          | nil => rw [hql] at hf; cases hf
          | cons c _ => rw [hql] at hf; simp at hf; subst hf; simp
    | cons c _ => simp_all
  have hhead_nbs : (rest ++ qfRenderList q? f?).head? ≠ some '\\' := by
    cases hrl : rest with
    | nil =>
        rcases qfRenderList_head_props q? f? with he | hq | hf
        · simp [he]
        · cases hql : qfRenderList q? f? with
          | nil => rw [hql] at hq; cases hq
          | cons c _ => rw [hql] at hq; simp at hq; subst hq; simp
        · cases hql : qfRenderList q? f? with
          | nil => rw [hql] at hf; cases hf
          | cons c _ => rw [hql] at hf; simp at hf; subst hf; simp
    | cons c _ => simp_all
  dsimp only
  split
  · next _ heq => exfalso; apply hhead_ns; rw [heq]; rfl
  · next _ heq => exfalso; apply hhead_nbs; rw [heq]; rfl
  · have hrest_inter : rest = List.intercalate ['/'] (pa.path.segs.map (·.renderList)) := by
      have hr := congrArg List.tail hpa
      simpa [ValidPathAbsoluteNonAuthority.render, ValidPathAbsolute.render, ValidPathAbsolute.renderList] using hr.symm
    have hwd_eq : startsWithWindowsDriveLetterList (rest ++ qfRenderList q? f?) =
        startsWithWindowsDriveLetterList (List.intercalate ['/'] (pa.path.segs.map (·.renderList))) := by
      rw [← hrest_inter]
      exact startsWithWindowsDriveLetterList_append_qf rest (qfRenderList q? f?) (qfRenderList_head_props q? f?)
    have hqf_u :
        (if b.scheme.val == "file" then
           let uBase : URLRecord := { ({ scheme := asciiFile, host := some .empty } : URLRecord) with host := b.host }
           if !startsWithWindowsDriveLetterList (rest ++ qfRenderList q? f?) then
             match b.path with
             | .list (p0 :: _) =>
                 if isNormalizedWindowsDriveLetter p0.val then { uBase with path := appendPathSegment uBase.path p0 }
                 else uBase
             | _ => uBase
           else uBase
         else { scheme := asciiFile, host := some .empty }).query = none ∧
        (if b.scheme.val == "file" then
           let uBase : URLRecord := { ({ scheme := asciiFile, host := some .empty } : URLRecord) with host := b.host }
           if !startsWithWindowsDriveLetterList (rest ++ qfRenderList q? f?) then
             match b.path with
             | .list (p0 :: _) =>
                 if isNormalizedWindowsDriveLetter p0.val then { uBase with path := appendPathSegment uBase.path p0 }
                 else uBase
             | _ => uBase
           else uBase
         else { scheme := asciiFile, host := some .empty }).fragment = none := by
      simp only [hfile, beq_self_eq_true, ↓reduceIte]
      exact fileSlashBase_query_fragment b (!startsWithWindowsDriveLetterList (rest ++ qfRenderList q? f?))
    rw [hrest_inter]
    cases hbp : b.path with
    | «opaque» _ =>
        simpa [evalPathAbsoluteNonAuth, hfile, hwd_eq, ← hrest_inter, hbp] using
          phasePath_complete enc _ hqf_u.1 hqf_u.2 pa.path.segs pa.path.nonEmpty q? f?
    | list ps =>
        cases ps with
        | nil =>
            simpa [evalPathAbsoluteNonAuth, hfile, hwd_eq, ← hrest_inter, hbp] using
              phasePath_complete enc _ hqf_u.1 hqf_u.2 pa.path.segs pa.path.nonEmpty q? f?
        | cons p0 tail =>
            by_cases hp0 : isNormalizedWindowsDriveLetter p0.val = true <;>
              simpa [evalPathAbsoluteNonAuth, hfile, hwd_eq, ← hrest_inter, hbp, hp0] using
                phasePath_complete enc _ hqf_u.1 hqf_u.2 pa.path.segs pa.path.nonEmpty q? f?

private theorem phaseFileSlash_sound (uts : UTS46) (enc : QueryEncoder) (base : Option URLRecord)
    (cs : List Char)
    (hcan : cs.head? = some '/' ∨ ∃ b, base = some b ∧ b.scheme.val = "file")
    {u : URLRecord}
    (hp : phaseFileSlash hostParser_patched uts.toUTS46Oracle enc base { scheme := asciiFile, host := some .empty } [] cs = ⟨some u, []⟩) :
    (∃ (sr : ValidSchemeRelativeFile uts.toUTS46Oracle) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: cs = sr.render.toList ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc (evalSchemeRelativeFile sr) q? f?) ∨
    (∃ (b : URLRecord) (pa : ValidPathAbsoluteNonAuthority) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      base = some b ∧ b.scheme.val = "file" ∧ cs.head? ≠ some '/' ∧
      '/' :: cs = pa.render.toList ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc (evalPathAbsoluteNonAuth b pa) q? f?) := by
  have path_case : ∀ (b : URLRecord), base = some b → b.scheme.val = "file" → cs.head? ≠ some '/' →
      (phasePath enc
        (let uBase : URLRecord := { ({ scheme := asciiFile, host := some .empty } : URLRecord) with host := b.host }
         if !(startsWithWindowsDriveLetterList cs) then
           match b.path with
           | .list (p0 :: _) =>
               if isNormalizedWindowsDriveLetter p0.val then { uBase with path := appendPathSegment uBase.path p0 }
               else uBase
           | _ => uBase
         else uBase) [] [] cs = ⟨some u, []⟩) →
      ∃ (b : URLRecord) (pa : ValidPathAbsoluteNonAuthority) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
        base = some b ∧ b.scheme.val = "file" ∧ cs.head? ≠ some '/' ∧
        '/' :: cs = pa.render.toList ++ qfRenderList q? f? ∧
        u = attachQueryFragment enc (evalPathAbsoluteNonAuth b pa) q? f? := by
    intro b hb hbfile hns1 hp_path
    subst hb
    have hsub_qf := fileSlashBase_query_fragment b (!startsWithWindowsDriveLetterList cs)
    rcases phasePath_sound enc _ hsub_qf.1 hsub_qf.2 cs hp_path with ⟨segs, q?, f?, hne, hcs_eq, hu⟩
    have hp_head : (List.intercalate ['/'] (segs.map (·.renderList))).head? ≠ some '/' := by
      cases hpi : List.intercalate ['/'] (segs.map (·.renderList)) with
      | nil => simp
      | cons c0 _ =>
          intro he; simp at he; subst he
          apply hns1
          rw [hcs_eq, hpi]; simp
    have hnds := segs_head_ne_nil_of_head_ne_slash segs hne _ rfl hp_head
    let pa : ValidPathAbsoluteNonAuthority := ⟨⟨segs, hne⟩, hnds⟩
    have hwd_eq : startsWithWindowsDriveLetterList cs =
        startsWithWindowsDriveLetterList (List.intercalate ['/'] (segs.map (·.renderList))) := by
      rw [hcs_eq]
      exact startsWithWindowsDriveLetterList_append_qf _ (qfRenderList q? f?) (qfRenderList_head_props q? f?)
    refine ⟨b, pa, q?, f?, rfl, hbfile, hns1, ?_, ?_⟩
    · simp [pa, ValidPathAbsoluteNonAuthority.render, ValidPathAbsolute.render,
        ValidPathAbsolute.renderList, hcs_eq]
    · cases hbp : b.path with
      | «opaque» _ =>
          simpa [pa, evalPathAbsoluteNonAuth, hbfile, hwd_eq, hbp] using hu
      | list ps =>
          cases ps with
          | nil =>
              simpa [pa, evalPathAbsoluteNonAuth, hbfile, hwd_eq, hbp] using hu
          | cons p0 tail =>
              by_cases hp0 : isNormalizedWindowsDriveLetter p0.val = true <;>
                simpa [pa, evalPathAbsoluteNonAuth, hbfile, hwd_eq, hbp, hp0] using hu
  unfold phaseFileSlash at hp
  cases hcs : cs with
  | nil =>
      subst hcs
      rcases hcan with hc1 | ⟨b, hb, hbfile⟩
      · simp at hc1
      · exact Or.inr (path_case b hb hbfile (by simp) (by
          dsimp only at hp
          rw [hb] at hp
          simp only [hbfile, beq_self_eq_true, ↓reduceIte] at hp
          exact hp))
  | cons c rest =>
      subst hcs
      by_cases hc1 : c = '/'
      · subst hc1
        exact Or.inl (phaseFileHost_sound uts enc rest hp)
      · by_cases hc2 : c = '\\'
        · subst hc2
          exfalso
          have herr := eq_nil_of_append_eq_nil_prefix
            (phaseFileHost_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ [.invalidReverseSolidus] rest)
            (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
          cases herr
        · rcases hcan with hc1' | ⟨b, hb, hbfile⟩
          · exfalso; apply hc1; simp at hc1'; exact hc1'
          · exact Or.inr (path_case b hb hbfile (by simp [hc1]) (by
              dsimp only at hp
              split at hp
              · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
              · next _ heq => exact False.elim (hc2 (List.cons.inj heq).1)
              · rw [hb] at hp
                simp only [hbfile, beq_self_eq_true, ↓reduceIte] at hp
                exact hp))

private theorem shortenPath_query_none (u : URLRecord) (hq : u.query = none) :
    (shortenPathModel u).query = none := by
  unfold shortenPathModel
  cases u.path with
  | «opaque» _ => exact hq
  | list _ => dsimp only; split <;> exact hq

private theorem shortenPath_fragment_none (u : URLRecord) (hfr : u.fragment = none) :
    (shortenPathModel u).fragment = none := by
  unfold shortenPathModel
  cases u.path with
  | «opaque» _ => exact hfr
  | list _ => dsimp only; split <;> exact hfr

private theorem attachQueryFragment_evalPathRelative_nonempty (enc : QueryEncoder)
    (b : URLRecord) (pr : ValidPathRelativeSchemeLess)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment)
    (hne : pr.path.renderList ≠ []) :
    attachQueryFragment enc (evalPathRelative b pr q?.isSome) q? f? =
      attachQueryFragment enc
        (evalSegmentsAux
          (shortenPathModel
            { scheme := b.scheme, username := b.username, password := b.password,
              host := b.host, port := b.port, path := b.path })
          pr.path.segs)
        q? f? := by
  have hnot_emp : ¬ ∃ s0, pr.path.segs = [s0] ∧ s0.units.isEmpty = true := by
    rintro ⟨s0, hs, he⟩
    apply hne
    have hnil : s0.units = [] := by cases hu : s0.units <;> simp_all
    simp [ValidPathRelative.renderList, hs, ValidURLUnits.renderList, renderURLUnitsList, hnil]
  unfold evalPathRelative
  cases hsegs : pr.path.segs with
  | nil => exact False.elim (pr.path.nonEmpty hsegs)
  | cons s0 rest =>
      cases rest with
      | nil =>
          have hne_s0 : s0.units.isEmpty = false := by
            cases hb : s0.units.isEmpty
            · rfl
            · exact False.elim (hnot_emp ⟨s0, hsegs, hb⟩)
          cases q? with
          | none => simp [hne_s0]
          | some q =>
              simp only [Option.isSome_some, hne_s0, Bool.false_eq_true, ↓reduceIte]
              have hsc := evalSegmentsAux_scheme
                (shortenPathModel
                  { scheme := b.scheme, username := b.username, password := b.password,
                    host := b.host, port := b.port, path := b.path }) [s0]
              have hq' := (evalSegmentsAux_query_fragment
                (shortenPathModel
                  { scheme := b.scheme, username := b.username, password := b.password,
                    host := b.host, port := b.port, path := b.path })
                (shortenPath_query_none _ rfl) (shortenPath_fragment_none _ rfl) [s0] (by simp)).1
              cases f? <;> simp [attachQueryFragment, hsc, hq']
      | cons s1 rs =>
          cases q? with
          | none => simp
          | some q =>
              simp only [Option.isSome_some]
              have hsc := evalSegmentsAux_scheme
                (shortenPathModel
                  { scheme := b.scheme, username := b.username, password := b.password,
                    host := b.host, port := b.port, path := b.path }) (s0 :: s1 :: rs)
              have hq' := (evalSegmentsAux_query_fragment
                (shortenPathModel
                  { scheme := b.scheme, username := b.username, password := b.password,
                    host := b.host, port := b.port, path := b.path })
                (shortenPath_query_none _ rfl) (shortenPath_fragment_none _ rfl) (s0 :: s1 :: rs) (by simp)).1
              cases f? <;> simp [attachQueryFragment, hsc, hq']

private theorem evalPathRelative_empty_segs (enc : QueryEncoder) (b : URLRecord)
    (pr : ValidPathRelativeSchemeLess) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment)
    (hemp : pr.path.renderList = []) :
    ∃ s0, pr.path.segs = [s0] ∧ s0.units = [] ∧
      attachQueryFragment enc (evalPathRelative b pr q?.isSome) q? f? =
        attachQueryFragment enc
          { scheme := b.scheme, username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path,
            query := match q? with | none => b.query | some _ => some Infra.ASCIIString.empty }
          (match q? with | none => none | some q => some q) f? := by
  have hinter : List.intercalate ['/'] (pr.path.segs.map (·.renderList)) = [] := by
    simpa [ValidPathRelative.renderList] using hemp
  rcases segs_single_unit_empty_of_nil pr.path.segs pr.path.nonEmpty hinter with ⟨s0, hs, hu⟩
  refine ⟨s0, hs, hu, ?_⟩
  cases q? with
  | none => simp [evalPathRelative, hs, hu]
  | some q =>
      simp only [evalPathRelative, hs, hu, List.isEmpty_nil, Option.isSome_some, ↓reduceIte]

private theorem phaseFile_rel_complete (uts : UTS46) (enc : QueryEncoder)
    (b : URLRecord) (hb_inv : URLInvariant b) (hbfile : b.scheme = "file")
    (body : ValidRelativeBody uts.toUTS46Oracle (some b)) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment)
    (hmatch : (∃ sr, body = .schemeRelativeFile b rfl hbfile sr) ∨
              (∃ pa, body = .pathAbsoluteNonAuth pa) ∨
              (∃ pr, body = .pathRelativeSchemeLess pr)) :
    phaseFile hostParser_patched uts.toUTS46Oracle enc (some b) {} [] (body.render.toList ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc
        (match body with
         | .schemeRelativeSpecial _ _ _ sr => evalSchemeRelativeSpecial b.scheme sr
         | .schemeRelativeFile _ _ _ sr => evalSchemeRelativeFile sr
         | .schemeRelative _ _ _ sr => evalSchemeRelative b.scheme sr
         | .pathAbsoluteNonAuth pa => evalPathAbsoluteNonAuth b pa
         | .pathRelativeSchemeLess pr => evalPathRelative b pr q?.isSome)
        q? f?), []⟩ := by
  have hcred := hb_inv.credentials_guard (Or.inr (Or.inr hbfile))
  have hport : b.port = none := by
    cases hbp : b.port with
    | none => rfl
    | some p => exact False.elim ((hb_inv.port_guard p hbp).2.2.1 hbfile)
  rcases hmatch with ⟨sr, rfl⟩ | ⟨pa, rfl⟩ | ⟨pr, rfl⟩
  · have hdrop : sr.render.toList = '/' :: (sr.render.toList.drop 1) := by
      simp [ValidSchemeRelativeFile.render, String.toList_append]
    dsimp only [ValidRelativeBody.render]
    rw [hdrop, List.cons_append]
    unfold phaseFile
    exact phaseFileSlash_schemeRelative_complete uts enc (some b) sr q? f?
  · rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, _⟩
    have hdrop : pa.render.toList.drop 1 = rest := by rw [hpa]; rfl
    dsimp only [ValidRelativeBody.render]
    rw [hpa, List.cons_append]
    unfold phaseFile
    simpa [hdrop] using phaseFileSlash_pathAbsolute_complete uts enc b hbfile pa q? f?
  · have hns_slash : pr.render.toList.head? ≠ some '/' := (validPathRelative_chars pr.path).1
    have hns_bs : pr.render.toList.head? ≠ some '\\' := by
      cases hrl : pr.render.toList with
      | nil => simp
      | cons c0 _ =>
          have hc0 : c0 ∈ pr.render.toList := by rw [hrl]; simp
          simp [(validPathRelative_chars pr.path).2 c0 hc0 |>.2.1]
    have hwd_false : startsWithWindowsDriveLetterList (pr.render.toList ++ qfRenderList q? f?) = false := by
      rw [startsWithWindowsDriveLetterList_append_qf _ (qfRenderList q? f?) (qfRenderList_head_props q? f?)]
      simpa [ValidPathRelativeSchemeLess.render, ValidPathRelative.render, ValidPathRelative.renderList] using
        startsWithWindowsDriveLetter_false_of_pathRelativeSchemeLess pr
    by_cases hemp : pr.path.renderList = []
    · rcases evalPathRelative_empty_segs enc b pr q? f? hemp with ⟨s0, hs, hu, hev⟩
      have hpr_nil : pr.render.toList = [] := by
        simpa [ValidPathRelativeSchemeLess.render, ValidPathRelative.render, ValidPathRelative.renderList] using hemp
      rw [hev]
      simp only [ValidRelativeBody.render, hpr_nil, List.nil_append]
      unfold phaseFile
      simp only [hbfile, beq_self_eq_true, ↓reduceIte]
      cases q? with
      | some q =>
          simp only [qfRenderList, Option.map_some, Option.getD_some, List.cons_append]
          have hres := phaseQuery_complete enc
            { scheme := asciiFile, host := b.host, path := b.path, query := none } rfl rfl q f?
          have hb_sch : b.scheme = asciiFile := Infra.ASCIIString.ext hbfile
          have hb_u : b.username = Infra.ASCIIString.empty := Infra.ASCIIString.ext hcred.1
          have hb_p : b.password = Infra.ASCIIString.empty := Infra.ASCIIString.ext hcred.2
          cases f? <;> simpa [hb_sch, hb_u, hb_p, hport, attachQueryFragment] using hres
      | none =>
          cases f? with
          | some f =>
              simp only [qfRenderList, Option.map_none, Option.getD_none, Option.map_some,
                Option.getD_some, List.nil_append]
              have hres := phaseFragment_complete enc
                { scheme := asciiFile, host := b.host, path := b.path, query := b.query } rfl f
              have hb_sch : b.scheme = asciiFile := Infra.ASCIIString.ext hbfile
              have hb_u : b.username = Infra.ASCIIString.empty := Infra.ASCIIString.ext hcred.1
              have hb_p : b.password = Infra.ASCIIString.empty := Infra.ASCIIString.ext hcred.2
              simpa [hb_sch, hb_u, hb_p, hport, attachQueryFragment] using hres
          | none =>
              have hb_sch : b.scheme = asciiFile := Infra.ASCIIString.ext hbfile
              have hb_u : b.username = Infra.ASCIIString.empty := Infra.ASCIIString.ext hcred.1
              have hb_p : b.password = Infra.ASCIIString.empty := Infra.ASCIIString.ext hcred.2
              simp [qfRenderList, attachQueryFragment, hb_sch, hb_u, hb_p, hport]
    · have hev := attachQueryFragment_evalPathRelative_nonempty enc b pr q? f? hemp
      rw [hev]
      have hcs_ne : pr.render.toList ≠ [] := by
        simpa [ValidPathRelativeSchemeLess.render, ValidPathRelative.render, ValidPathRelative.renderList] using hemp
      cases hprl : pr.render.toList with
      | nil => exact False.elim (hcs_ne hprl)
      | cons c0 rest0 =>
          have hne1 : c0 ≠ '/' := fun h => hns_slash (by simp [hprl, h])
          have hne2 : c0 ≠ '\\' := fun h => hns_bs (by simp [hprl, h])
          have hc0_m : c0 ∈ pr.render.toList := by rw [hprl]; simp
          have hc0_p := (validPathRelative_chars pr.path).2 c0 hc0_m
          have hne3 : c0 ≠ '?' := hc0_p.2.2.1
          have hne4 : c0 ≠ '#' := hc0_p.2.2.2.1
          have hmatch_pf :
              phaseFile hostParser_patched uts.toUTS46Oracle enc (some b) {} [] (c0 :: (rest0 ++ qfRenderList q? f?)) =
                phasePath enc
                  (shortenPathModel { ({ scheme := asciiFile, host := b.host, path := b.path, query := b.query } : URLRecord) with
                      query := none }) [] [] (c0 :: (rest0 ++ qfRenderList q? f?)) := by
            unfold phaseFile
            dsimp only
            simp only [hbfile, beq_self_eq_true, ↓reduceIte]
            split
            · next heq => exact False.elim (hne1 (List.cons.inj heq).1)
            · next heq => exact False.elim (hne2 (List.cons.inj heq).1)
            · split
              · next heq => cases heq
              · next heq => exact False.elim (hne3 (List.cons.inj heq).1)
              · next heq => exact False.elim (hne4 (List.cons.inj heq).1)
              · have hwd' : startsWithWindowsDriveLetterList (c0 :: (rest0 ++ qfRenderList q? f?)) = false := by
                  simpa [hprl] using hwd_false
                simp [hwd']
          simp only [ValidRelativeBody.render, hprl, List.cons_append]
          rw [hmatch_pf, ← List.cons_append, ← hprl]
          have hpr_inter : pr.render.toList = List.intercalate ['/'] (pr.path.segs.map (·.renderList)) := by
            simp [ValidPathRelativeSchemeLess.render, ValidPathRelative.render, ValidPathRelative.renderList]
          rw [hpr_inter]
          have hb_sch : b.scheme = asciiFile := Infra.ASCIIString.ext hbfile
          have hb_u : b.username = Infra.ASCIIString.empty := Infra.ASCIIString.ext hcred.1
          have hb_p : b.password = Infra.ASCIIString.empty := Infra.ASCIIString.ext hcred.2
          simpa [hb_sch, hb_u, hb_p, hport] using
            phasePath_complete enc
              (shortenPathModel { scheme := asciiFile, host := b.host, path := b.path, query := none })
              (shortenPath_query_none _ rfl) (shortenPath_fragment_none _ rfl)
              pr.path.segs pr.path.nonEmpty q? f?

private theorem phaseFile_rel_sound (uts : UTS46) (enc : QueryEncoder)
    (b : URLRecord) (hb_inv : URLInvariant b) (hbfile : b.scheme.val = "file")
    (cs : List Char) (hnosch : scanSchemePrefixList cs = none) {u : URLRecord}
    (hp : phaseFile hostParser_patched uts.toUTS46Oracle enc (some b) {} [] cs = ⟨some u, []⟩) :
    ∃ (body : ValidRelativeBody uts.toUTS46Oracle (some b)) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      cs = body.render.toList ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc
        (match body with
         | .schemeRelativeSpecial _ _ _ sr => evalSchemeRelativeSpecial b.scheme sr
         | .schemeRelativeFile _ _ _ sr => evalSchemeRelativeFile sr
         | .schemeRelative _ _ _ sr => evalSchemeRelative b.scheme sr
         | .pathAbsoluteNonAuth pa => evalPathAbsoluteNonAuth b pa
         | .pathRelativeSchemeLess pr => evalPathRelative b pr q?.isSome)
        q? f? := by
  have hcred := hb_inv.credentials_guard (Or.inr (Or.inr hbfile))
  have hb_sch : b.scheme = asciiFile := Infra.ASCIIString.ext hbfile
  have hb_u : b.username = Infra.ASCIIString.empty := Infra.ASCIIString.ext hcred.1
  have hb_p : b.password = Infra.ASCIIString.empty := Infra.ASCIIString.ext hcred.2
  have hport : b.port = none := by
    cases hbp : b.port with
    | none => rfl
    | some p => exact False.elim ((hb_inv.port_guard p hbp).2.2.1 hbfile)
  unfold phaseFile at hp
  dsimp only at hp
  cases hcs : cs with
  | nil =>
      subst hcs
      simp only [hbfile, beq_self_eq_true, ↓reduceIte, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
      let s0 : ValidURLPathSegment := ⟨[], fun _ h => by cases h⟩
      let pr0 : ValidPathRelative := ⟨[s0], by simp, trivial⟩
      let pr : ValidPathRelativeSchemeLess := ⟨pr0, by
        simp [pr0, s0, ValidPathRelative.renderList, ValidURLUnits.renderList, renderURLUnitsList, scanSchemePrefixList]⟩
      refine ⟨.pathRelativeSchemeLess pr, none, none, rfl, ?_⟩
      rcases hp with ⟨rfl, _⟩
      simp [pr, pr0, s0, evalPathRelative, attachQueryFragment, hb_sch, hb_u, hb_p, hport]
  | cons c rest =>
      subst hcs
      by_cases hc1 : c = '/'
      · subst hc1
        have hp' : phaseFileSlash hostParser_patched uts.toUTS46Oracle enc (some b) { scheme := asciiFile, host := some .empty } [] rest = ⟨some u, []⟩ := hp
        rcases phaseFileSlash_sound uts enc (some b) rest (Or.inr ⟨b, rfl, hbfile⟩) hp' with
          ⟨sr, q?, f?, hrs, hu⟩ | ⟨b', pa, q?, f?, hb', _, _, hpa, hu⟩
        · exact ⟨.schemeRelativeFile b rfl hbfile sr, q?, f?, hrs, hu⟩
        · cases hb'
          exact ⟨.pathAbsoluteNonAuth pa, q?, f?, hpa, hu⟩
      · by_cases hc2 : c = '\\'
        · subst hc2
          exfalso
          have herr := eq_nil_of_append_eq_nil_prefix
            (phaseFileSlash_errors_prefix hostParser_patched uts.toUTS46Oracle enc (some b) _ [.invalidReverseSolidus] rest)
            (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
          cases herr
        · simp only [hbfile, beq_self_eq_true, ↓reduceIte] at hp
          -- Split on `?`, `#`, or regular character
          by_cases hc3 : c = '?'
          · subst hc3
            have hp' : phaseQuery enc { scheme := asciiFile, host := b.host, path := b.path, query := some Infra.ASCIIString.empty } [] rest = ⟨some u, []⟩ := by
              split at hp
              · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
              · next _ heq => exact False.elim (hc2 (List.cons.inj heq).1)
              · exact hp
            rcases phaseQuery_sound enc { scheme := asciiFile, host := b.host, path := b.path, query := none } rfl rfl rest hp' with
              ⟨q, f?, hrest, hu⟩
            let s0 : ValidURLPathSegment := ⟨[], fun _ h => by cases h⟩
            let pr0 : ValidPathRelative := ⟨[s0], by simp, trivial⟩
            let pr : ValidPathRelativeSchemeLess := ⟨pr0, by
              simp [pr0, s0, ValidPathRelative.renderList, ValidURLUnits.renderList, renderURLUnitsList, scanSchemePrefixList]⟩
            refine ⟨.pathRelativeSchemeLess pr, some q, f?, ?_, ?_⟩
            · rw [hrest]; simp [ValidRelativeBody.render, pr, pr0, s0, ValidPathRelativeSchemeLess.render, ValidPathRelative.render,
                ValidPathRelative.renderList, ValidURLUnits.renderList, renderURLUnitsList, qfRenderList]
            · cases f? <;> simpa [pr, pr0, s0, evalPathRelative, hb_sch, hb_u, hb_p, hport, attachQueryFragment] using hu
          · by_cases hc4 : c = '#'
            · subst hc4
              have hp' : phaseFragment { scheme := asciiFile, host := b.host, path := b.path, query := b.query, fragment := some Infra.ASCIIString.empty } [] rest = ⟨some u, []⟩ := by
                split at hp
                · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
                · next _ heq => exact False.elim (hc2 (List.cons.inj heq).1)
                · exact hp
              rcases phaseFragment_sound enc { scheme := asciiFile, host := b.host, path := b.path, query := b.query } rfl rest hp' with
                ⟨f, hrest, hu⟩
              let s0 : ValidURLPathSegment := ⟨[], fun _ h => by cases h⟩
              let pr0 : ValidPathRelative := ⟨[s0], by simp, trivial⟩
              let pr : ValidPathRelativeSchemeLess := ⟨pr0, by
                simp [pr0, s0, ValidPathRelative.renderList, ValidURLUnits.renderList, renderURLUnitsList, scanSchemePrefixList]⟩
              refine ⟨.pathRelativeSchemeLess pr, none, some f, ?_, ?_⟩
              · rw [← hrest]; simp [ValidRelativeBody.render, pr, pr0, s0, ValidPathRelativeSchemeLess.render, ValidPathRelative.render,
                  ValidPathRelative.renderList, ValidURLUnits.renderList, renderURLUnitsList, qfRenderList]
              · simpa [pr, pr0, s0, evalPathRelative, hb_sch, hb_u, hb_p, hport, attachQueryFragment] using hu
            · have hp' : (if !(startsWithWindowsDriveLetterList (c :: rest)) then
                  phasePath enc (shortenPathModel { scheme := asciiFile, host := b.host, path := b.path, query := none }) [] [] (c :: rest)
                else
                  phasePath enc { scheme := asciiFile, host := b.host, path := .list [], query := none } [.fileInvalidWindowsDriveLetter] [] (c :: rest)) = ⟨some u, []⟩ := by
                split at hp
                · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
                · next _ heq => exact False.elim (hc2 (List.cons.inj heq).1)
                · split at hp
                  · next heq => exact False.elim (List.cons_ne_nil c rest heq)
                  · next _ heq => exact False.elim (hc3 (List.cons.inj heq).1)
                  · next _ heq => exact False.elim (hc4 (List.cons.inj heq).1)
                  · simpa only [List.nil_append] using hp
              by_cases hwd : startsWithWindowsDriveLetterList (c :: rest) = true
              · exfalso
                simp only [hwd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp'
                have herr := eq_nil_of_append_eq_nil_prefix
                  (phasePath_errors_prefix enc _ [.fileInvalidWindowsDriveLetter] [] (c :: rest))
                  (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp')
                cases herr
              · have hwd_f : startsWithWindowsDriveLetterList (c :: rest) = false := Bool.eq_false_iff.mpr hwd
                simp only [hwd_f, Bool.not_false, ↓reduceIte] at hp'
                rcases phasePath_sound enc _
                  (shortenPath_query_none _ rfl) (shortenPath_fragment_none _ rfl)
                  (c :: rest) hp' with ⟨segs, q?, f?, hne, hcs_eq, hu⟩
                have hno_emp : List.intercalate ['/'] (segs.map (·.renderList)) ≠ [] := by
                  intro he
                  rw [he, List.nil_append] at hcs_eq
                  rcases qfRenderList_head_props q? f? with hn | hqh | hfh
                  · rw [hn] at hcs_eq; cases hcs_eq
                  · rw [← hcs_eq] at hqh; simp only [List.head?_cons, Option.some.injEq] at hqh; exact hc3 hqh
                  · rw [← hcs_eq] at hfh; simp only [List.head?_cons, Option.some.injEq] at hfh; exact hc4 hfh
                have hhead_ns : (List.intercalate ['/'] (segs.map (·.renderList))).head? ≠ some '/' := by
                  cases hi : List.intercalate ['/'] (segs.map (·.renderList)) with
                  | nil => exact False.elim (hno_emp hi)
                  | cons d _ =>
                      rw [hi, List.cons_append, List.cons.injEq] at hcs_eq
                      intro hs; simp at hs; rw [hcs_eq.1, hs] at hc1; exact hc1 rfl
                have hns_segs0 := segs_head_ne_nil_of_head_ne_slash segs hne _ rfl hhead_ns
                have hns_segs : match segs, hne with | s0 :: _ :: _, _ => s0.units ≠ [] | _, _ => True := by
                  cases segs with
                  | nil => exact False.elim (hne rfl)
                  | cons s0 r =>
                      cases r with
                      | nil => exact trivial
                      | cons s1 rs => exact hns_segs0
                let pr0 : ValidPathRelative := ⟨segs, hne, hns_segs⟩
                have hnosch_pr : scanSchemePrefixList pr0.renderList = none :=
                  scanSchemePrefixList_none_of_append_none pr0.renderList (qfRenderList q? f?)
                    (by simpa [pr0, ValidPathRelative.renderList, ← hcs_eq] using hnosch)
                let pr : ValidPathRelativeSchemeLess := ⟨pr0, hnosch_pr⟩
                have hne_pr : pr.path.renderList ≠ [] := hno_emp
                have hev := attachQueryFragment_evalPathRelative_nonempty enc b pr q? f? hne_pr
                refine ⟨.pathRelativeSchemeLess pr, q?, f?, ?_, ?_⟩
                · simpa [ValidRelativeBody.render, pr, pr0, ValidPathRelativeSchemeLess.render, ValidPathRelative.render, ValidPathRelative.renderList, String.toList_ofList] using hcs_eq
                · rw [hev]
                  simpa [hb_sch, hb_u, hb_p, hport] using hu

/-! ### `phaseRelativeSlash`, `phaseRelative`, & `phaseNoScheme` -/

private theorem phaseRelativeSlash_complete (uts : UTS46) (enc : QueryEncoder)
    (b : URLRecord) (hnf : b.scheme ≠ "file")
    (body : ValidRelativeBody uts.toUTS46Oracle (some b)) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment)
    (hslash : (∃ hsp, ∃ sr, body = .schemeRelativeSpecial b rfl hsp sr) ∨
              (∃ hnsp, ∃ sr, body = .schemeRelative b rfl hnsp sr) ∨
              (∃ pa, body = .pathAbsoluteNonAuth pa)) :
    phaseRelativeSlash hostParser_patched uts.toUTS46Oracle enc b { scheme := b.scheme } [] (body.render.toList.drop 1 ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc
        (match body with
         | .schemeRelativeSpecial _ _ _ sr => evalSchemeRelativeSpecial b.scheme sr
         | .schemeRelativeFile _ _ _ sr => evalSchemeRelativeFile sr
         | .schemeRelative _ _ _ sr => evalSchemeRelative b.scheme sr
         | .pathAbsoluteNonAuth pa => evalPathAbsoluteNonAuth b pa
         | .pathRelativeSchemeLess pr => evalPathRelative b pr q?.isSome)
        q? f?), []⟩ := by
  unfold phaseRelativeSlash
  rcases hslash with ⟨hsp, sr, rfl⟩ | ⟨hnsp, sr, rfl⟩ | ⟨pa, rfl⟩
  · have hsp_u : ({ scheme := b.scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp.1]
    have hdrop : sr.render.toList.drop 1 = '/' :: (sr.render.toList.drop 2) := by
      simp [ValidSchemeRelativeSpecial.render, String.toList_append]
    have hdrop2 : sr.render.toList.drop 2 =
        (renderHost sr.host).toList ++ (sr.port?.map (fun p => ':' :: p.raw.toList) |>.getD []) ++
          (sr.path?.map (·.render.toList) |>.getD []) := by
      have hpo_tl : ((sr.port?.map (fun p => ":" ++ p.raw)).getD "").toList =
          ((sr.port?.map (fun p => ':' :: p.raw.toList)).getD []) := by
        cases sr.port? <;> simp
      have hpa_tl : ((sr.path?.map (·.render)).getD "").toList =
          ((sr.path?.map (·.render.toList)).getD []) := by
        cases sr.path? <;> simp
      simp [ValidSchemeRelativeSpecial.render, String.toList_append, List.append_assoc, hpo_tl, hpa_tl]
    simp only [ValidRelativeBody.render]
    rw [hdrop, List.cons_append]
    simp only [hsp_u, ↓reduceIte]
    rw [hdrop2, List.append_assoc]
    exact phaseIgnoreSlashesAuthority_complete uts enc b.scheme hsp.1 sr q? f?
  · have hns_u : ({ scheme := b.scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hnsp]
    have hdrop : sr.render.toList.drop 1 = '/' :: (sr.render.toList.drop 2) := by
      simp [ValidSchemeRelative.render, String.toList_append]
    have hdrop2 : sr.render.toList.drop 2 =
        (match sr.auth with
         | .empty => []
         | .hostPort oh p? => (renderOpaqueHost oh).toList ++ (p?.map (fun p => ':' :: p.raw.toList) |>.getD [])) ++
          (sr.path?.map (·.render.toList) |>.getD []) := by
      have hpa_tl : ((sr.path?.map (·.render)).getD "").toList =
          ((sr.path?.map (·.render.toList)).getD []) := by
        cases sr.path? <;> simp
      cases hau : sr.auth with
      | empty =>
          simp [ValidSchemeRelative.render, ValidOpaqueHostAndPort.render, hau, String.toList_append, hpa_tl]
      | hostPort oh p? =>
          have hpo_tl : ((p?.map (fun p => ":" ++ p.raw)).getD "").toList =
              ((p?.map (fun (p : ValidURLPort) => ':' :: p.raw.toList)).getD []) := by
            cases p? <;> simp
          simp [ValidSchemeRelative.render, ValidOpaqueHostAndPort.render, hau, String.toList_append,
            List.append_assoc, hpo_tl, hpa_tl]
    simp only [ValidRelativeBody.render]
    rw [hdrop, List.cons_append]
    simp only [hns_u, Bool.false_eq_true, ↓reduceIte]
    rw [hdrop2, List.append_assoc]
    exact phaseAuthority_nonSpecial_complete uts enc b.scheme hnsp sr q? f?
  · rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, hns⟩
    have hdrop : pa.render.toList.drop 1 = rest := by rw [hpa]; rfl
    have hns_bs : rest.head? ≠ some '\\' := by
      cases hrl : rest with
      | nil => simp
      | cons c0 _ =>
          have hc0 : c0 ∈ pa.render.toList := by rw [hpa, hrl]; simp
          simp [(validPathAbsoluteNonAuth_chars pa).2 c0 hc0 |>.2.1]
    simp only [ValidRelativeBody.render]
    rw [hdrop]
    have hhead_ns : (rest ++ qfRenderList q? f?).head? ≠ some '/' := by
      cases hrl : rest with
      | nil =>
          rcases qfRenderList_head_props q? f? with he | hq | hf
          · simp [he]
          · cases hql : qfRenderList q? f? with
            | nil => rw [hql] at hq; cases hq
            | cons c _ => rw [hql] at hq; simp at hq; subst hq; simp
          · cases hql : qfRenderList q? f? with
            | nil => rw [hql] at hf; cases hf
            | cons c _ => rw [hql] at hf; simp at hf; subst hf; simp
      | cons c _ => simp_all
    have hhead_nbs : (rest ++ qfRenderList q? f?).head? ≠ some '\\' := by
      cases hrl : rest with
      | nil =>
          rcases qfRenderList_head_props q? f? with he | hq | hf
          · simp [he]
          · cases hql : qfRenderList q? f? with
            | nil => rw [hql] at hq; cases hq
            | cons c _ => rw [hql] at hq; simp at hq; subst hq; simp
          · cases hql : qfRenderList q? f? with
            | nil => rw [hql] at hf; cases hf
            | cons c _ => rw [hql] at hf; simp at hf; subst hf; simp
      | cons c _ => simp_all
    split
    · next _ heq => exfalso; apply hhead_ns; rw [heq]; rfl
    · next _ heq => exfalso; apply hhead_nbs; rw [heq]; rfl
    · have hrest_inter : rest = List.intercalate ['/'] (pa.path.segs.map (·.renderList)) := by
        have hr := congrArg List.tail hpa
        simpa [ValidPathAbsoluteNonAuthority.render, ValidPathAbsolute.render, ValidPathAbsolute.renderList] using hr.symm
      rw [hrest_inter]
      simpa [evalPathAbsoluteNonAuth, beq_false_of_ne hnf] using
        phasePath_complete enc _ rfl rfl pa.path.segs pa.path.nonEmpty q? f?

private theorem phaseRelativeSlash_sound (uts : UTS46) (enc : QueryEncoder)
    (b : URLRecord) (hnf : b.scheme ≠ "file") (cs : List Char) {u : URLRecord}
    (hp : phaseRelativeSlash hostParser_patched uts.toUTS46Oracle enc b { scheme := b.scheme } [] cs = ⟨some u, []⟩) :
    ∃ (body : ValidRelativeBody uts.toUTS46Oracle (some b)) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: cs = body.render.toList ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc
        (match body with
         | .schemeRelativeSpecial _ _ _ sr => evalSchemeRelativeSpecial b.scheme sr
         | .schemeRelativeFile _ _ _ sr => evalSchemeRelativeFile sr
         | .schemeRelative _ _ _ sr => evalSchemeRelative b.scheme sr
         | .pathAbsoluteNonAuth pa => evalPathAbsoluteNonAuth b pa
         | .pathRelativeSchemeLess pr => evalPathRelative b pr q?.isSome)
        q? f? := by
  have path_branch : cs.head? ≠ some '/' →
      phasePath enc { scheme := b.scheme, username := b.username, password := b.password,
                      host := b.host, port := b.port } [] [] cs = ⟨some u, []⟩ →
      ∃ (pa : ValidPathAbsoluteNonAuthority) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
        '/' :: cs = pa.render.toList ++ qfRenderList q? f? ∧
        u = attachQueryFragment enc (evalPathAbsoluteNonAuth b pa) q? f? := by
    intro hns1 hp_path
    rcases phasePath_sound enc _ rfl rfl cs hp_path with ⟨segs, q?, f?, hne, hcs_eq, hu⟩
    have hp_head : (List.intercalate ['/'] (segs.map (·.renderList))).head? ≠ some '/' := by
      cases hpi : List.intercalate ['/'] (segs.map (·.renderList)) with
      | nil => simp
      | cons c0 _ =>
          intro he; simp at he; subst he
          apply hns1
          rw [hcs_eq, hpi]; simp
    have hnds := segs_head_ne_nil_of_head_ne_slash segs hne _ rfl hp_head
    let pa : ValidPathAbsoluteNonAuthority := ⟨⟨segs, hne⟩, hnds⟩
    refine ⟨pa, q?, f?, ?_, ?_⟩
    · simp [pa, ValidPathAbsoluteNonAuthority.render, ValidPathAbsolute.render,
        ValidPathAbsolute.renderList, hcs_eq]
    · simpa [evalPathAbsoluteNonAuth, beq_false_of_ne hnf] using hu
  unfold phaseRelativeSlash at hp
  cases hcs : cs with
  | nil =>
      subst hcs
      rcases path_branch (by simp) hp with ⟨pa, q?, f?, hpa, hu⟩
      exact ⟨.pathAbsoluteNonAuth pa, q?, f?, hpa, hu⟩
  | cons c rest =>
      subst hcs
      by_cases hc1 : c = '/'
      · subst hc1
        by_cases hsp : isSpecialScheme b.scheme = true
        · have hsp_u : ({ scheme := b.scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
          simp only [hsp_u, ↓reduceIte] at hp
          rcases phaseIgnoreSlashesAuthority_sound uts enc b.scheme hsp rest hp with ⟨sr, q?, f?, hsr, hu⟩
          exact ⟨.schemeRelativeSpecial b rfl ⟨hsp, hnf⟩ sr, q?, f?, hsr, hu⟩
        · have hspf : isSpecialScheme b.scheme = false := Bool.eq_false_iff.mpr hsp
          have hns_u : ({ scheme := b.scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hspf]
          simp only [hns_u, Bool.false_eq_true, ↓reduceIte] at hp
          rcases phaseAuthority_nonSpecial_sound uts enc b.scheme hspf rest hp with ⟨sr, q?, f?, hsr, hu⟩
          exact ⟨.schemeRelative b rfl hspf sr, q?, f?, hsr, hu⟩
      · by_cases hc2 : c = '\\'
        · subst hc2
          by_cases hsp : isSpecialScheme b.scheme = true
          · exfalso
            have hsp_u : ({ scheme := b.scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
            simp only [hsp_u, ↓reduceIte] at hp
            have herr := eq_nil_of_append_eq_nil_prefix
              (phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ [.invalidReverseSolidus] rest)
              (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
            cases herr
          · have hspf : isSpecialScheme b.scheme = false := Bool.eq_false_iff.mpr hsp
            have hns_u : ({ scheme := b.scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hspf]
            simp only [hns_u, Bool.false_eq_true, ↓reduceIte] at hp
            rcases path_branch (by simp [hc1]) hp with ⟨pa, q?, f?, hpa, hu⟩
            exact ⟨.pathAbsoluteNonAuth pa, q?, f?, hpa, hu⟩
        · have hp' : phasePath enc { scheme := b.scheme, username := b.username, password := b.password,
                                     host := b.host, port := b.port } [] [] (c :: rest) = ⟨some u, []⟩ := by
            dsimp only at hp
            split at hp
            · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
            · next _ heq => exact False.elim (hc2 (List.cons.inj heq).1)
            · exact hp
          rcases path_branch (by simp [hc1]) hp' with ⟨pa, q?, f?, hpa, hu⟩
          exact ⟨.pathAbsoluteNonAuth pa, q?, f?, hpa, hu⟩

private theorem phaseRelative_complete (uts : UTS46) (enc : QueryEncoder)
    (b : URLRecord) (hnf : b.scheme ≠ "file")
    (body : ValidRelativeBody uts.toUTS46Oracle (some b)) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment)
    (hnot_file : ¬ ∃ hfile sr, body = .schemeRelativeFile b rfl hfile sr) :
    phaseRelative hostParser_patched uts.toUTS46Oracle enc b {} [] (body.render.toList ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment enc
        (match body with
         | .schemeRelativeSpecial _ _ _ sr => evalSchemeRelativeSpecial b.scheme sr
         | .schemeRelativeFile _ _ _ sr => evalSchemeRelativeFile sr
         | .schemeRelative _ _ _ sr => evalSchemeRelative b.scheme sr
         | .pathAbsoluteNonAuth pa => evalPathAbsoluteNonAuth b pa
         | .pathRelativeSchemeLess pr => evalPathRelative b pr q?.isSome)
        q? f?), []⟩ := by
  cases body with
  | schemeRelativeFile _ hb1 hfile _ =>
      cases hb1
      exact False.elim (hnf hfile)
  | schemeRelativeSpecial b1 hb1 hsp sr =>
      cases hb1
      have hdrop : sr.render.toList = '/' :: (sr.render.toList.drop 1) := by
        simp [ValidSchemeRelativeSpecial.render, String.toList_append]
      unfold phaseRelative
      simp only [ValidRelativeBody.render]
      rw [hdrop, List.cons_append]
      exact phaseRelativeSlash_complete uts enc b hnf (.schemeRelativeSpecial b rfl hsp sr) q? f?
        (Or.inl ⟨hsp, sr, rfl⟩)
  | schemeRelative b1 hb1 hnsp sr =>
      cases hb1
      have hdrop : sr.render.toList = '/' :: (sr.render.toList.drop 1) := by
        simp [ValidSchemeRelative.render, String.toList_append]
      unfold phaseRelative
      simp only [ValidRelativeBody.render]
      rw [hdrop, List.cons_append]
      exact phaseRelativeSlash_complete uts enc b hnf (.schemeRelative b rfl hnsp sr) q? f?
        (Or.inr (Or.inl ⟨hnsp, sr, rfl⟩))
  | pathAbsoluteNonAuth pa =>
      rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, _⟩
      have hdrop : (ValidRelativeBody.pathAbsoluteNonAuth pa : ValidRelativeBody uts.toUTS46Oracle (some b)).render.toList.drop 1 = rest := by
        simp [ValidRelativeBody.render, hpa]
      unfold phaseRelative
      simp only [ValidRelativeBody.render]
      rw [hpa, List.cons_append]
      have hcall := phaseRelativeSlash_complete uts enc b hnf (.pathAbsoluteNonAuth pa) q? f?
        (Or.inr (Or.inr ⟨pa, rfl⟩))
      rw [hdrop] at hcall
      exact hcall
  | pathRelativeSchemeLess pr =>
      have hns_slash : pr.render.toList.head? ≠ some '/' := (validPathRelative_chars pr.path).1
      have hns_bs : pr.render.toList.head? ≠ some '\\' := by
        cases hrl : pr.render.toList with
        | nil => simp
        | cons c0 _ =>
            have hc0 : c0 ∈ pr.render.toList := by rw [hrl]; simp
            simp [(validPathRelative_chars pr.path).2 c0 hc0 |>.2.1]
      by_cases hemp : pr.path.renderList = []
      · rcases evalPathRelative_empty_segs enc b pr q? f? hemp with ⟨s0, hs, hu, hev⟩
        have hpr_nil : pr.render.toList = [] := by
          simpa [ValidPathRelativeSchemeLess.render, ValidPathRelative.render, ValidPathRelative.renderList] using hemp
        rw [hev]
        simp only [ValidRelativeBody.render, hpr_nil, List.nil_append]
        unfold phaseRelative
        cases q? with
        | some q =>
            simp only [qfRenderList, Option.map_some, Option.getD_some, List.cons_append]
            exact phaseQuery_complete enc
              { scheme := b.scheme, username := b.username, password := b.password,
                host := b.host, port := b.port, path := b.path, query := none } rfl rfl q f?
        | none =>
            cases f? with
            | some f =>
                simp only [qfRenderList, Option.map_none, Option.getD_none, Option.map_some,
                  Option.getD_some, List.nil_append]
                exact phaseFragment_complete enc
                  { scheme := b.scheme, username := b.username, password := b.password,
                    host := b.host, port := b.port, path := b.path, query := b.query } rfl f
            | none =>
                simp [qfRenderList, attachQueryFragment]
      · have hev := attachQueryFragment_evalPathRelative_nonempty enc b pr q? f? hemp
        rw [hev]
        have hcs_ne : pr.render.toList ≠ [] := by
          simpa [ValidPathRelativeSchemeLess.render, ValidPathRelative.render, ValidPathRelative.renderList] using hemp
        cases hprl : pr.render.toList with
        | nil => exact False.elim (hcs_ne hprl)
        | cons c0 rest0 =>
            have hne1 : c0 ≠ '/' := fun h => hns_slash (by simp [hprl, h])
            have hne2 : c0 ≠ '\\' := fun h => hns_bs (by simp [hprl, h])
            have hc0_m : c0 ∈ pr.render.toList := by rw [hprl]; simp
            have hc0_p := (validPathRelative_chars pr.path).2 c0 hc0_m
            have hne3 : c0 ≠ '?' := hc0_p.2.2.1
            have hne4 : c0 ≠ '#' := hc0_p.2.2.2.1
            have hmatch_pr :
                phaseRelative hostParser_patched uts.toUTS46Oracle enc b {} [] (c0 :: (rest0 ++ qfRenderList q? f?)) =
                  phasePath enc
                    (shortenPathModel
                      { scheme := b.scheme, username := b.username, password := b.password,
                        host := b.host, port := b.port, path := b.path, query := none })
                    [] [] (c0 :: (rest0 ++ qfRenderList q? f?)) := by
              unfold phaseRelative
              dsimp only
              split
              · next heq => exact False.elim (hne1 (List.cons.inj heq).1)
              · next heq => exact False.elim (hne2 (List.cons.inj heq).1)
              · next heq => exact False.elim (hne3 (List.cons.inj heq).1)
              · next heq => exact False.elim (hne4 (List.cons.inj heq).1)
              · contradiction
              · next heq => rw [heq]
            simp only [ValidRelativeBody.render, hprl, List.cons_append]
            rw [hmatch_pr, ← List.cons_append, ← hprl]
            have hpr_inter : pr.render.toList = List.intercalate ['/'] (pr.path.segs.map (·.renderList)) := by
              simp [ValidPathRelativeSchemeLess.render, ValidPathRelative.render, ValidPathRelative.renderList]
            rw [hpr_inter]
            exact phasePath_complete enc
              (shortenPathModel
                { scheme := b.scheme, username := b.username, password := b.password,
                  host := b.host, port := b.port, path := b.path, query := none })
              (shortenPath_query_none _ rfl) (shortenPath_fragment_none _ rfl)
              pr.path.segs pr.path.nonEmpty q? f?

private theorem phaseRelative_sound (uts : UTS46) (enc : QueryEncoder)
    (b : URLRecord) (hnf : b.scheme ≠ "file")
    (cs : List Char) (hnosch : scanSchemePrefixList cs = none) {u : URLRecord}
    (hp : phaseRelative hostParser_patched uts.toUTS46Oracle enc b {} [] cs = ⟨some u, []⟩) :
    ∃ (body : ValidRelativeBody uts.toUTS46Oracle (some b)) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      cs = body.render.toList ++ qfRenderList q? f? ∧
      u = attachQueryFragment enc
        (match body with
         | .schemeRelativeSpecial _ _ _ sr => evalSchemeRelativeSpecial b.scheme sr
         | .schemeRelativeFile _ _ _ sr => evalSchemeRelativeFile sr
         | .schemeRelative _ _ _ sr => evalSchemeRelative b.scheme sr
         | .pathAbsoluteNonAuth pa => evalPathAbsoluteNonAuth b pa
         | .pathRelativeSchemeLess pr => evalPathRelative b pr q?.isSome)
        q? f? := by
  unfold phaseRelative at hp
  dsimp only at hp
  cases hcs : cs with
  | nil =>
      subst hcs
      simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
      let s0 : ValidURLPathSegment := ⟨[], fun _ h => by cases h⟩
      let pr0 : ValidPathRelative := ⟨[s0], by simp, trivial⟩
      let pr : ValidPathRelativeSchemeLess := ⟨pr0, by
        simp [pr0, s0, ValidPathRelative.renderList, ValidURLUnits.renderList, renderURLUnitsList, scanSchemePrefixList]⟩
      refine ⟨.pathRelativeSchemeLess pr, none, none, rfl, ?_⟩
      rcases hp with ⟨rfl, _⟩
      simp [pr, pr0, s0, evalPathRelative, attachQueryFragment]
  | cons c rest =>
      subst hcs
      by_cases hc1 : c = '/'
      · subst hc1
        exact phaseRelativeSlash_sound uts enc b hnf rest hp
      · by_cases hc2 : c = '\\'
        · subst hc2
          by_cases hsp : isSpecialScheme b.scheme = true
          · exfalso
            have hsp_u : ({ scheme := b.scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
            simp only [hsp_u, ↓reduceIte] at hp
            have herr := eq_nil_of_append_eq_nil_prefix
              (phaseRelativeSlash_errors_prefix hostParser_patched uts.toUTS46Oracle enc b _ [.invalidReverseSolidus] rest)
              (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
            cases herr
          · exfalso
            -- Non-special relative `\rest` enters `phasePath`, which emits `invalidURLUnit` on `\`
            have hspf : isSpecialScheme b.scheme = false := Bool.eq_false_iff.mpr hsp
            have hns_u : ({ scheme := b.scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hspf]
            simp only [hns_u, Bool.false_eq_true, ↓reduceIte] at hp
            rcases phasePath_sound enc _
              (shortenPath_query_none _ rfl) (shortenPath_fragment_none _ rfl)
              ('\\' :: rest) hp with ⟨segs, q?, f?, hne, hcs_eq, _⟩
            cases hi : List.intercalate ['/'] (segs.map (·.renderList)) with
            | nil =>
                rw [hi, List.nil_append] at hcs_eq
                rcases qfRenderList_head_props q? f? with hn | hq | hf
                · rw [hn] at hcs_eq; cases hcs_eq
                · rw [← hcs_eq] at hq; cases hq
                · rw [← hcs_eq] at hf; cases hf
            | cons d _ =>
                rw [hi, List.cons_append, List.cons.injEq] at hcs_eq
                have hm : '\\' ∈ List.intercalate ['/'] (segs.map (·.renderList)) := by
                  rw [hi, hcs_eq.1]; simp
                rcases mem_intercalate_elem '/' (segs.map (·.renderList)) '\\' hm with ⟨seg, hseg, hm'⟩ | hbad
                · rw [List.mem_map] at hseg; rcases hseg with ⟨s, _, rfl⟩
                  exact (validURLPathSegment_chars s '\\' hm').2.2.1 rfl
                · cases hbad
        · by_cases hc3 : c = '?'
          · subst hc3
            rcases phaseQuery_sound enc
              { scheme := b.scheme, username := b.username, password := b.password,
                host := b.host, port := b.port, path := b.path } rfl rfl rest hp with ⟨q, f?, hrest, hu⟩
            let s0 : ValidURLPathSegment := ⟨[], fun _ h => by cases h⟩
            let pr0 : ValidPathRelative := ⟨[s0], by simp, trivial⟩
            let pr : ValidPathRelativeSchemeLess := ⟨pr0, by
              simp [pr0, s0, ValidPathRelative.renderList, ValidURLUnits.renderList, renderURLUnitsList, scanSchemePrefixList]⟩
            refine ⟨.pathRelativeSchemeLess pr, some q, f?, ?_, ?_⟩
            · rw [hrest]; simp [ValidRelativeBody.render, pr, pr0, s0, ValidPathRelativeSchemeLess.render, ValidPathRelative.render,
                ValidPathRelative.renderList, ValidURLUnits.renderList, renderURLUnitsList, qfRenderList]
            · cases f? <;> simpa [pr, pr0, s0, evalPathRelative, attachQueryFragment] using hu
          · by_cases hc4 : c = '#'
            · subst hc4
              rcases phaseFragment_sound enc
                { scheme := b.scheme, username := b.username, password := b.password,
                  host := b.host, port := b.port, path := b.path, query := b.query } rfl rest hp with ⟨f, hrest, hu⟩
              let s0 : ValidURLPathSegment := ⟨[], fun _ h => by cases h⟩
              let pr0 : ValidPathRelative := ⟨[s0], by simp, trivial⟩
              let pr : ValidPathRelativeSchemeLess := ⟨pr0, by
                simp [pr0, s0, ValidPathRelative.renderList, ValidURLUnits.renderList, renderURLUnitsList, scanSchemePrefixList]⟩
              refine ⟨.pathRelativeSchemeLess pr, none, some f, ?_, ?_⟩
              · rw [← hrest]; simp [ValidRelativeBody.render, pr, pr0, s0, ValidPathRelativeSchemeLess.render, ValidPathRelative.render,
                  ValidPathRelative.renderList, ValidURLUnits.renderList, renderURLUnitsList, qfRenderList]
              · simpa [pr, pr0, s0, evalPathRelative, attachQueryFragment] using hu
            · have hp' : phasePath enc
                  (shortenPathModel
                    { scheme := b.scheme, username := b.username, password := b.password,
                      host := b.host, port := b.port, path := b.path, query := none })
                  [] [] (c :: rest) = ⟨some u, []⟩ := by
                split at hp
                · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
                · next _ heq => exact False.elim (hc2 (List.cons.inj heq).1)
                · next _ heq => exact False.elim (hc3 (List.cons.inj heq).1)
                · next _ heq => exact False.elim (hc4 (List.cons.inj heq).1)
                · next heq => exact False.elim (List.cons_ne_nil c rest heq)
                · next ch' rest' heq =>
                    rw [← (List.cons.inj heq).1, ← (List.cons.inj heq).2] at hp
                    exact hp
              rcases phasePath_sound enc _
                (shortenPath_query_none _ rfl) (shortenPath_fragment_none _ rfl)
                (c :: rest) hp' with ⟨segs, q?, f?, hne, hcs_eq, hu⟩
              have hno_emp : List.intercalate ['/'] (segs.map (·.renderList)) ≠ [] := by
                intro he
                rw [he, List.nil_append] at hcs_eq
                rcases qfRenderList_head_props q? f? with hn | hqh | hfh
                · rw [hn] at hcs_eq; cases hcs_eq
                · rw [← hcs_eq] at hqh; simp only [List.head?_cons, Option.some.injEq] at hqh; exact hc3 hqh
                · rw [← hcs_eq] at hfh; simp only [List.head?_cons, Option.some.injEq] at hfh; exact hc4 hfh
              have hhead_ns : (List.intercalate ['/'] (segs.map (·.renderList))).head? ≠ some '/' := by
                cases hi : List.intercalate ['/'] (segs.map (·.renderList)) with
                | nil => exact False.elim (hno_emp hi)
                | cons d _ =>
                    rw [hi, List.cons_append, List.cons.injEq] at hcs_eq
                    intro hs; simp at hs; rw [hcs_eq.1, hs] at hc1; exact hc1 rfl
              have hns_segs0 := segs_head_ne_nil_of_head_ne_slash segs hne _ rfl hhead_ns
              have hns_segs : match segs, hne with | s0 :: _ :: _, _ => s0.units ≠ [] | _, _ => True := by
                cases segs with
                | nil => exact False.elim (hne rfl)
                | cons s0 r =>
                    cases r with
                    | nil => exact trivial
                    | cons s1 rs => exact hns_segs0
              let pr0 : ValidPathRelative := ⟨segs, hne, hns_segs⟩
              have hnosch_pr : scanSchemePrefixList pr0.renderList = none :=
                scanSchemePrefixList_none_of_append_none pr0.renderList (qfRenderList q? f?)
                  (by simpa [pr0, ValidPathRelative.renderList, ← hcs_eq] using hnosch)
              let pr : ValidPathRelativeSchemeLess := ⟨pr0, hnosch_pr⟩
              have hev := attachQueryFragment_evalPathRelative_nonempty enc b pr q? f? hno_emp
              refine ⟨.pathRelativeSchemeLess pr, q?, f?, ?_, ?_⟩
              · simpa [ValidRelativeBody.render, pr, pr0, ValidPathRelativeSchemeLess.render, ValidPathRelative.render, ValidPathRelative.renderList, String.toList_ofList] using hcs_eq
              · rw [hev]; exact hu

private theorem phaseNoScheme_complete (uts : UTS46) (enc : QueryEncoder)
    {base : Option URLRecord} (hbase : ∀ b, base = some b → URLInvariant b)
    (rel : ValidRelativeURLWithFragment true uts.toUTS46Oracle base) :
    phaseNoScheme hostParser_patched uts.toUTS46Oracle enc base [] rel.render.toList =
      ⟨some (evalURLGrammar (.relative rel) enc), []⟩ := by
  unfold phaseNoScheme
  cases rel with
  | opaqueBaseFrag b hb hop frag =>
      cases hb
      have hfrag_tl : frag.render.toList = frag.renderList := by
        simp [ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits]
      have hres := phaseFragment_complete enc { scheme := b.scheme, path := b.path, query := b.query } rfl frag
      simp only [hop, ↓reduceIte, ValidRelativeURLWithFragment.render, String.toList_append,
        show ("#" : String).toList = ['#'] from rfl, List.singleton_append, hfrag_tl]
      simpa [evalURLGrammar, attachQueryFragment, ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits] using hres
  | nonOpaque hrel body q? f? =>
      have ⟨b, hbase_eq⟩ : ∃ b, base = some b := by
        cases base with
        | none => cases hrel.1
        | some b => exact ⟨b, rfl⟩
      subst hbase_eq
      have hno_op : b.opaquePath = false := Bool.eq_false_iff.mpr (hrel.2 b rfl)
      have hb_inv : URLInvariant b := hbase b rfl
      simp only [hno_op, Bool.false_eq_true, ↓reduceIte]
      by_cases hbfile : b.scheme.val = "file"
      · have hbf : (b.scheme.val != "file") = false := by simp [hbfile]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hmatch : (∃ sr, body = .schemeRelativeFile b rfl hbfile sr) ∨
            (∃ pa, body = .pathAbsoluteNonAuth pa) ∨ (∃ pr, body = .pathRelativeSchemeLess pr) := by
          cases body with
          | schemeRelativeSpecial _ hb2 hsp _ => cases hb2; exact False.elim (hsp.2 hbfile)
          | schemeRelativeFile b2 hb2 hf2 sr => cases hb2; exact Or.inl ⟨sr, rfl⟩
          | schemeRelative _ hb2 hnsp _ =>
              cases hb2
              exfalso
              have hspf : isSpecialScheme asciiFile = true := by decide
              have hb_sch : b.scheme = asciiFile := Infra.ASCIIString.ext hbfile
              rw [hb_sch, hspf] at hnsp; cases hnsp
          | pathAbsoluteNonAuth pa => exact Or.inr (Or.inl ⟨pa, rfl⟩)
          | pathRelativeSchemeLess pr => exact Or.inr (Or.inr ⟨pr, rfl⟩)
        have hrend : (ValidRelativeURLWithFragment.nonOpaque hrel body q? f? :
            ValidRelativeURLWithFragment true uts.toUTS46Oracle (some b)).render.toList =
            body.render.toList ++ qfRenderList q? f? := by
          cases q? <;> cases f? <;>
            simp [ValidRelativeURLWithFragment.render, qfRenderList, String.toList_append,
              ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits, List.append_assoc]
        rw [hrend]
        simp only [evalURLGrammar]
        cases body with
        | schemeRelativeSpecial _ hb2 hsp _ => cases hb2; exact False.elim (hsp.2 hbfile)
        | schemeRelativeFile b2 hb2 hf2 sr =>
            cases hb2
            exact phaseFile_rel_complete uts enc b hb_inv hbfile (.schemeRelativeFile b rfl hf2 sr) q? f? (Or.inl ⟨sr, rfl⟩)
        | schemeRelative _ hb2 hnsp _ =>
            cases hb2
            exfalso
            have hspf : isSpecialScheme asciiFile = true := by decide
            have hb_sch : b.scheme = asciiFile := Infra.ASCIIString.ext hbfile
            rw [hb_sch, hspf] at hnsp; cases hnsp
        | pathAbsoluteNonAuth pa =>
            exact phaseFile_rel_complete uts enc b hb_inv hbfile (.pathAbsoluteNonAuth pa) q? f? (Or.inr (Or.inl ⟨pa, rfl⟩))
        | pathRelativeSchemeLess pr =>
            exact phaseFile_rel_complete uts enc b hb_inv hbfile (.pathRelativeSchemeLess pr) q? f? (Or.inr (Or.inr ⟨pr, rfl⟩))
      · have hbf : (b.scheme.val != "file") = true := by simp [hbfile]
        simp only [hbf, ↓reduceIte]
        have hnot_file : ¬ ∃ hfile sr, body = .schemeRelativeFile b rfl hfile sr := by
          rintro ⟨hf, _, _⟩; exact hbfile hf
        have hrend : (ValidRelativeURLWithFragment.nonOpaque hrel body q? f? :
            ValidRelativeURLWithFragment true uts.toUTS46Oracle (some b)).render.toList =
            body.render.toList ++ qfRenderList q? f? := by
          cases q? <;> cases f? <;>
            simp [ValidRelativeURLWithFragment.render, qfRenderList, String.toList_append,
              ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits, List.append_assoc]
        rw [hrend]
        simp only [evalURLGrammar]
        cases body with
        | schemeRelativeSpecial b2 hb2 hsp sr =>
            cases hb2
            exact phaseRelative_complete uts enc b hbfile (.schemeRelativeSpecial b rfl hsp sr) q? f? hnot_file
        | schemeRelativeFile b2 hb2 hf2 sr => cases hb2; exact False.elim (hbfile hf2)
        | schemeRelative b2 hb2 hnsp sr =>
            cases hb2
            exact phaseRelative_complete uts enc b hbfile (.schemeRelative b rfl hnsp sr) q? f? hnot_file
        | pathAbsoluteNonAuth pa =>
            exact phaseRelative_complete uts enc b hbfile (.pathAbsoluteNonAuth pa) q? f? hnot_file
        | pathRelativeSchemeLess pr =>
            exact phaseRelative_complete uts enc b hbfile (.pathRelativeSchemeLess pr) q? f? hnot_file

private theorem phaseNoScheme_sound (uts : UTS46) (enc : QueryEncoder)
    (base : Option URLRecord) (hbase : ∀ b, base = some b → URLInvariant b)
    (cs : List Char) (hnosch : scanSchemePrefixList cs = none) {u : URLRecord}
    (hp : phaseNoScheme hostParser_patched uts.toUTS46Oracle enc base [] cs = ⟨some u, []⟩) :
    ∃ rel : ValidRelativeURLWithFragment true uts.toUTS46Oracle base,
      rel.render.toList = cs ∧ evalURLGrammar (.relative rel) enc = u := by
  unfold phaseNoScheme at hp
  cases hbase_eq : base with
  | none =>
      rw [hbase_eq] at hp
      cases hp
  | some b =>
      rw [hbase_eq] at hp
      dsimp only at hp
      by_cases hop : b.opaquePath = true
      · simp only [hop, ↓reduceIte] at hp
        cases hcs : cs with
        | nil => rw [hcs] at hp; cases hp
        | cons c rest =>
            rw [hcs] at hp
            by_cases hhash : c = '#'
            · subst hhash
              rcases phaseFragment_sound enc { scheme := b.scheme, path := b.path, query := b.query } rfl rest hp with
                ⟨f, hfr_eq, hu⟩
              refine ⟨.opaqueBaseFrag b rfl hop f, ?_, ?_⟩
              · simp only [ValidRelativeURLWithFragment.render, ValidURLUnits.render, renderURLUnits,
                  String.toList_append, String.toList_ofList, show ("#" : String).toList = ['#'] from rfl,
                  List.singleton_append]
                rw [show renderURLUnitsList f.units = f.renderList from rfl, hfr_eq]
              · simp [evalURLGrammar, hu, attachQueryFragment]
            · exfalso
              have hnot : ∀ t, c :: rest = '#' :: t → False := fun _ h => hhash (List.cons.inj h).1
              split at hp
              · next _ heq => exact hnot _ heq
              · cases hp
      · have hop_f : b.opaquePath = false := Bool.eq_false_iff.mpr hop
        have hrel_inv : (if true then (some b).isSome = true ∧ ∀ b', some b = some b' → ¬ b'.opaquePath
                              else ∀ b', some b = some b' → ¬ b'.opaquePath) := by
          refine ⟨rfl, fun b' h => ?_⟩
          cases h; simp [hop]
        simp only [hop_f, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hbfile : b.scheme.val = "file"
        · have hbf : (b.scheme.val != "file") = false := by simp [hbfile]
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hp
          rcases phaseFile_rel_sound uts enc b (hbase b hbase_eq) hbfile cs hnosch hp with
            ⟨body, q?, f?, hcs_eq, hu⟩
          refine ⟨.nonOpaque hrel_inv body q? f?, ?_, ?_⟩
          · have h1 : (ValidRelativeURLWithFragment.nonOpaque hrel_inv body q? f?).render.toList =
                body.render.toList ++ qfRenderList q? f? := by
              cases q? <;> cases f? <;>
                simp [ValidRelativeURLWithFragment.render, qfRenderList, String.toList_append,
                  ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits, List.append_assoc]
            exact h1.trans hcs_eq.symm
          · simp only [evalURLGrammar]
            cases body <;> exact hu.symm
        · have hbf : (b.scheme.val != "file") = true := by simp [hbfile]
          simp only [hbf, ↓reduceIte] at hp
          rcases phaseRelative_sound uts enc b hbfile cs hnosch hp with ⟨body, q?, f?, hcs_eq, hu⟩
          refine ⟨.nonOpaque hrel_inv body q? f?, ?_, ?_⟩
          · have h1 : (ValidRelativeURLWithFragment.nonOpaque hrel_inv body q? f?).render.toList =
                body.render.toList ++ qfRenderList q? f? := by
              cases q? <;> cases f? <;>
                simp [ValidRelativeURLWithFragment.render, qfRenderList, String.toList_append,
                  ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits, List.append_assoc]
            exact h1.trans hcs_eq.symm
          · simp only [evalURLGrammar]
            cases body <;> exact hu.symm

/-! ### Full `phasedParser_patched` Soundness & Completeness -/

/-- Completeness of `phasedParser_patched` with respect to `ValidURLDerivation` and `evalURLGrammar`
    for any `base` satisfying `URLInvariant`. -/
theorem phasedParser_patched_complete (uts : UTS46) (enc : QueryEncoder)
    {base : Option URLRecord} (hbase : ∀ b, base = some b → URLInvariant b)
    (d : ValidURLDerivation uts.toUTS46Oracle base) :
    phasedParser_patched uts.toUTS46Oracle enc (renderURLGrammar d) base = ⟨some (evalURLGrammar d enc), []⟩ := by
  have hpre := preprocessInputList_eq_self_of_valid d
  unfold phasedParser_patched phasedParserWith
  rw [hpre]
  dsimp only
  cases d with
  | absolute abs f? =>
      have hsc := validAbsoluteURL_scanSchemePrefix_some abs f?
      change scanSchemePrefixList (renderURLGrammar (.absolute abs f? : ValidURLDerivation uts.toUTS46Oracle none)).toList =
        some ((absScheme abs).lower, _) at hsc
      simp only [renderURLGrammar] at hsc
      cases abs with
      | special s hsp body q? =>
          have hsch_rend : (s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
              (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList =
              s.raw.toList ++ ':' :: ('/' :: '/' :: (renderHost body.host).toList ++
                (body.port?.map (fun p => ':' :: p.raw.toList) |>.getD []) ++
                (body.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) := by
            simp only [ValidSchemeRelativeSpecial.render, qfRenderList, String.toList_append,
              show (":" : String).toList = [':'] from rfl,
              show ("//" : String).toList = ['/', '/'] from rfl,
              ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits]
            cases q? <;> cases f? <;> cases body.port? <;> cases body.path? <;> simp [List.append_assoc]
          have hsc' : scanSchemePrefixList
              (renderURLGrammar (.absolute (.special s hsp body q?) f? : ValidURLDerivation uts.toUTS46Oracle base)).toList =
              some (s.lower, '/' :: '/' :: ((renderHost body.host).toList ++
                (body.port?.map (fun p => ':' :: p.raw.toList) |>.getD []) ++
                ((body.path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?))) := by
            simpa [renderURLGrammar, ValidAbsoluteURL.render, hsch_rend, List.append_assoc] using
              validURLScheme_chars_split s _
          rw [hsc']
          dsimp only
          have hsl : toASCIIStringOrEmpty s.lower = s.lowerASCII := toASCIIStringOrEmpty_of_isASCII s.lower_isASCII
          have hkind : s.lower ≠ "file" ∧ isSpecialScheme s.lowerASCII = true := by
            unfold ValidURLScheme.kind at hsp
            by_cases hf : s.lower = "file"
            · simp [hf] at hsp
            · by_cases hs : isSpecialScheme s.lowerASCII = true
              · exact ⟨hf, hs⟩
              · simp [beq_false_of_ne hf, isSpecialSchemeStr, s.lower_isASCII] at hsp
                exact False.elim (hs hsp)
          have hnf : (s.lowerASCII.val == "file") = false := beq_false_of_ne hkind.1
          have hsp_u : ({ scheme := s.lowerASCII } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hkind.2]
          simp only [hsl, hnf, Bool.false_eq_true, ↓reduceIte, hsp_u]
          have heval_eq : evalURLGrammar (.absolute (.special s hsp body q?) f? : ValidURLDerivation uts.toUTS46Oracle base) enc =
              attachQueryFragment enc (evalSchemeRelativeSpecial s.lowerASCII body) q? f? := by
            simp only [evalURLGrammar, evalAbsoluteURL]
            exact attachQueryFragment_split enc _ (by
              simp only [evalSchemeRelativeSpecial]
              cases body.path? with
              | none => exact (applyPathSegment_query_fragment _ [] none).2
              | some pa => exact (evalSegmentsAux_query_fragment _ rfl rfl pa.segs pa.nonEmpty).2) q? f?
          rw [heval_eq]
          cases base with
          | none => exact phaseIgnoreSlashesAuthority_complete uts enc s.lowerASCII hkind.2 body q? f?
          | some b =>
              by_cases hb : b.scheme == s.lowerASCII <;> simp only [hb]
              · exact phaseIgnoreSlashesAuthority_complete uts enc s.lowerASCII hkind.2 body q? f?
              · exact phaseIgnoreSlashesAuthority_complete uts enc s.lowerASCII hkind.2 body q? f?
      | file s hf body q? =>
          have hkind : s.lower = "file" := by
            unfold ValidURLScheme.kind at hf
            dsimp only at hf
            split at hf
            · next h => exact eq_of_beq h
            · split at hf <;> cases hf
          have hsc' := validURLScheme_chars_split s (body.render.toList ++ qfRenderList q? f?)
          have hrend : (ValidAbsoluteURL.file s hf body q?).render ++
              (f?.map (fun f => "#" ++ f.render) |>.getD "") =
              String.ofList (s.raw.toList ++ ':' :: (body.render.toList ++ qfRenderList q? f?)) := by
            apply String.ext
            simp only [ValidAbsoluteURL.render, qfRenderList, String.toList_append,
              show (":" : String).toList = [':'] from rfl,
              ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits]
            cases q? <;> cases f? <;> simp [List.append_assoc]
          have hsc_e : scanSchemePrefixList ((ValidAbsoluteURL.file s hf body q?).render ++
              (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList =
              some ("file", body.render.toList ++ qfRenderList q? f?) := by
            rw [hrend, String.toList_ofList, ← hkind]; exact hsc'
          simp only [renderURLGrammar]
          rw [hsc_e]
          dsimp only
          have hfile_asc : toASCIIStringOrEmpty "file" = asciiFile := Infra.ASCIIString.ext (by decide)
          have htake2 : (body.render.toList ++ qfRenderList q? f?).take 2 = ['/', '/'] := by
            simp [ValidSchemeRelativeFile.render, String.toList_append]
          simp only [hfile_asc, asciiFile_val, beq_self_eq_true, ↓reduceIte, htake2]
          have hdrop : body.render.toList = '/' :: (body.render.toList.drop 1) := by
            simp [ValidSchemeRelativeFile.render, String.toList_append]
          have heval_eq : evalURLGrammar (.absolute (.file s hf body q?) f? : ValidURLDerivation uts.toUTS46Oracle base) enc =
              attachQueryFragment enc (evalSchemeRelativeFile body) q? f? := by
            simp only [evalURLGrammar, evalAbsoluteURL]
            refine attachQueryFragment_split enc _ ?_ q? f?
            cases hbd : body.body with
            | empty => simp [evalSchemeRelativeFile, hbd, applyPathSegment_query_fragment]
            | pathOnly pa =>
                simp only [evalSchemeRelativeFile, hbd]
                exact (evalSegmentsAux_query_fragment _ rfl rfl pa.segs pa.nonEmpty).2
            | hostAndPath hv pa? =>
                simp only [evalSchemeRelativeFile, hbd]
                cases pa? with
                | none => exact (applyPathSegment_query_fragment _ [] none).2
                | some pa => exact (evalSegmentsAux_query_fragment _ rfl rfl pa.segs pa.nonEmpty).2
          rw [heval_eq, hdrop, List.cons_append]
          unfold phaseFile
          exact phaseFileSlash_schemeRelative_complete uts enc base body q? f?
      | nonSpecial s hnsp body q? =>
          have hsl : toASCIIStringOrEmpty s.lower = s.lowerASCII := toASCIIStringOrEmpty_of_isASCII s.lower_isASCII
          have hkind : isSpecialScheme s.lowerASCII = false := by
            unfold ValidURLScheme.kind at hnsp
            dsimp only at hnsp
            split at hnsp
            · cases hnsp
            · split at hnsp
              · cases hnsp
              · next hns =>
                have hns' : isSpecialSchemeStr s.lower = false := Bool.eq_false_iff.mpr hns
                simpa [isSpecialSchemeStr, s.lower_isASCII, ValidURLScheme.lowerASCII] using hns'
          have hnf : (s.lowerASCII.val == "file") = false :=
            beq_false_of_ne (fun heq => by
              have hfa : s.lowerASCII = asciiFile := Infra.ASCIIString.ext heq
              rw [hfa] at hkind; cases hkind)
          have hns_u : ({ scheme := s.lowerASCII } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hkind]
          have hsc' := validURLScheme_chars_split s (body.render.toList ++ qfRenderList q? f?)
          have hrend : (ValidAbsoluteURL.nonSpecial s hnsp body q? : ValidAbsoluteURL uts.toUTS46Oracle).render ++
              (f?.map (fun f => "#" ++ f.render) |>.getD "") =
              String.ofList (s.raw.toList ++ ':' :: (body.render.toList ++ qfRenderList q? f?)) := by
            apply String.ext
            simp [ValidAbsoluteURL.render, qfRenderList, String.toList_append,
              show (":" : String).toList = [':'] from rfl,
              ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits]
            cases q? <;> cases f? <;> simp
          have hsc_e : scanSchemePrefixList ((ValidAbsoluteURL.nonSpecial s hnsp body q? : ValidAbsoluteURL uts.toUTS46Oracle).render ++
              (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList =
              some (s.lower, body.render.toList ++ qfRenderList q? f?) := by
            rw [hrend, String.toList_ofList]; exact hsc'
          simp only [renderURLGrammar]
          rw [hsc_e]
          dsimp only
          simp only [hsl, hnf, Bool.false_eq_true, ↓reduceIte, hns_u]
          cases body with
          | schemeRelative sr =>
              have hdrop : sr.render.toList = '/' :: '/' :: (sr.render.toList.drop 2) := by
                simp [ValidSchemeRelative.render, String.toList_append]
              have hdrop2 : sr.render.toList.drop 2 =
                  (match sr.auth with
                   | .empty => []
                   | .hostPort oh p? => (renderOpaqueHost oh).toList ++ (p?.map (fun p => ':' :: p.raw.toList) |>.getD [])) ++
                    (sr.path?.map (·.render.toList) |>.getD []) := by
                cases hau : sr.auth with
                | empty =>
                    cases hpa? : sr.path? <;>
                      simp [ValidSchemeRelative.render, ValidOpaqueHostAndPort.render, hau, hpa?]
                | hostPort oh p? =>
                    cases p? <;> cases hpa? : sr.path? <;>
                      simp [ValidSchemeRelative.render, ValidOpaqueHostAndPort.render, hau, hpa?, String.toList_append, List.append_assoc]
              have heval_eq : evalURLGrammar
                  (.absolute (.nonSpecial s hnsp (.schemeRelative sr) q?) f? : ValidURLDerivation uts.toUTS46Oracle base) enc =
                  attachQueryFragment enc (evalSchemeRelative s.lowerASCII sr) q? f? := by
                simp only [evalURLGrammar, evalAbsoluteURL]
                exact attachQueryFragment_split enc _ (by
                  cases hsp_p : sr.path? with
                  | none => cases hsp_a : sr.auth <;> simp [evalSchemeRelative, hsp_p, hsp_a]
                  | some pa =>
                      simp only [evalSchemeRelative, hsp_p]
                      exact (evalSegmentsAux_query_fragment _ rfl rfl pa.segs pa.nonEmpty).2) q? f?
              rw [heval_eq]
              simp only [ValidNonSpecialBody.render]
              rw [hdrop, List.cons_append, List.cons_append, hdrop2, List.append_assoc]
              exact phaseAuthority_nonSpecial_complete uts enc s.lowerASCII hkind sr q? f?
          | pathAbsoluteNonAuth pa =>
              rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, hns_slash⟩
              have hne1 : rest.head? ≠ some '/' := hns_slash
              have heval_eq : evalURLGrammar
                  (.absolute (.nonSpecial s hnsp (.pathAbsoluteNonAuth pa) q?) f? : ValidURLDerivation uts.toUTS46Oracle base) enc =
                  attachQueryFragment enc (evalSegmentsAux { scheme := s.lowerASCII } pa.path.segs) q? f? := by
                simp only [evalURLGrammar, evalAbsoluteURL]
                exact attachQueryFragment_split enc _
                  (evalSegmentsAux_query_fragment _ rfl rfl pa.path.segs pa.path.nonEmpty).2 q? f?
              rw [heval_eq]
              simp only [ValidNonSpecialBody.render, hpa, List.cons_append]
              have hnot_slash_hd : (rest ++ qfRenderList q? f?).head? ≠ some '/' := by
                cases hrl : rest with
                | nil =>
                    rcases qfRenderList_head_props q? f? with he | hqh | hfh
                    · simp [he]
                    · cases hql : qfRenderList q? f? with | nil => rw [hql] at hqh; cases hqh | cons c _ => rw [hql] at hqh; simp at hqh; subst hqh; simp
                    · cases hql : qfRenderList q? f? with | nil => rw [hql] at hfh; cases hfh | cons c _ => rw [hql] at hfh; simp at hfh; subst hfh; simp
                | cons c _ => simp_all
              have hrest_inter : rest = List.intercalate ['/'] (pa.path.segs.map (·.renderList)) := by
                have hr := congrArg List.tail hpa
                simpa [ValidPathAbsoluteNonAuthority.render, ValidPathAbsolute.render, ValidPathAbsolute.renderList] using hr.symm
              split
              · next _ heq => exact False.elim (hnot_slash_hd (by rw [(List.cons.inj heq).2]; rfl))
              · next _ heq =>
                  rw [← (List.cons.inj heq).2, hrest_inter]
                  exact phasePath_complete enc { scheme := s.lowerASCII } rfl rfl pa.path.segs pa.path.nonEmpty q? f?
              · next _ h => exact False.elim (h _ rfl)
          | opaquePath op =>
              have hns_op := (validOpaquePath_chars op).2
              have hnot_slash_hd : (op.render.toList ++ qfRenderList q? f?).head? ≠ some '/' := by
                cases hol : op.render.toList with
                | nil =>
                    rcases qfRenderList_head_props q? f? with he | hqh | hfh
                    · simp [he]
                    · cases hql : qfRenderList q? f? with | nil => rw [hql] at hqh; cases hqh | cons c _ => rw [hql] at hqh; simp at hqh; subst hqh; simp
                    · cases hql : qfRenderList q? f? with | nil => rw [hql] at hfh; cases hfh | cons c _ => rw [hql] at hfh; simp at hfh; subst hfh; simp
                | cons c _ => simp_all
              have heval_eq : evalURLGrammar
                  (.absolute (.nonSpecial s hnsp (.opaquePath op) q?) f? : ValidURLDerivation uts.toUTS46Oracle base) enc =
                  attachQueryFragment enc
                    { scheme := s.lowerASCII, path := .opaque ⟨encodeOpaquePathChars (q?.isSome || f?.isSome) op.render.toList, encodeOpaquePathChars_isASCII _ _⟩ } q? f? := by
                simp only [evalURLGrammar, evalAbsoluteURL]
                exact attachQueryFragment_split enc _ rfl q? f?
              rw [heval_eq]
              simp only [ValidNonSpecialBody.render]
              split
              · next _ heq => exact False.elim (hnot_slash_hd (by rw [heq]; rfl))
              · next _ heq => exact False.elim (hnot_slash_hd (by rw [heq]; rfl))
              · exact phaseOpaquePath_complete enc { scheme := s.lowerASCII, path := .opaque Infra.ASCIIString.empty } rfl rfl rfl op q? f?
  | relative rel =>
      have hnosch := validRelativeURLWithFragment_scanSchemePrefix_none rel
      simpa [renderURLGrammar] using
        (by
          rw [show scanSchemePrefixList rel.render.toList = none from hnosch]
          exact phaseNoScheme_complete uts enc hbase rel)

/-- Soundness and component alignment of `phasedParser_patched` with respect to
    `ValidURLDerivation` and `evalURLGrammar` for any `base` satisfying `URLInvariant`. -/
theorem phasedParser_patched_sound (uts : UTS46) (enc : QueryEncoder)
    (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b)
    {u : URLRecord} (hp : phasedParser_patched uts.toUTS46Oracle enc input base = ⟨some u, []⟩) :
    ∃ d : ValidURLDerivation uts.toUTS46Oracle base, renderURLGrammar d = input ∧ evalURLGrammar d enc = u := by
  unfold phasedParser_patched phasedParserWith at hp
  cases hpre : preprocessInputList input.toList with
  | mk cs preErrs =>
      rw [hpre] at hp
      dsimp only at hp
      have hpre_nil : preErrs = [] := by
        cases hsc : scanSchemePrefixList cs with
        | none =>
            rw [hsc] at hp
            exact eq_nil_of_append_eq_nil_prefix
              (phaseNoScheme_errors_prefix hostParser_patched uts.toUTS46Oracle enc base preErrs cs)
              (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
        | some sc =>
            rcases sc with ⟨schemeStr, afterColon⟩
            rw [hsc] at hp
            dsimp only at hp
            let schemeASCII := toASCIIStringOrEmpty schemeStr
            by_cases hf : schemeASCII.val == "file"
            · simp only [schemeASCII, hf, ↓reduceIte] at hp
              have hpref : ∃ tail, preErrs ++ tail = [] := by
                by_cases ht2 : afterColon.take 2 == ['/', '/']
                · simp only [ht2, ↓reduceIte] at hp
                  rcases phaseFile_errors_prefix hostParser_patched uts.toUTS46Oracle enc base { scheme := schemeASCII } preErrs afterColon with ⟨t, ht⟩
                  have he := congrArg Bikeshed2Lean.ParseOutcome.errors hp
                  rw [ht] at he
                  exact ⟨t, he⟩
                · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hp
                  rcases phaseFile_errors_prefix hostParser_patched uts.toUTS46Oracle enc base { scheme := schemeASCII }
                    (preErrs ++ [.specialSchemeMissingFollowingSolidus]) afterColon with ⟨t, ht⟩
                  have he := congrArg Bikeshed2Lean.ParseOutcome.errors hp
                  rw [ht, List.append_assoc] at he
                  exact ⟨.specialSchemeMissingFollowingSolidus :: t, he⟩
              rcases hpref with ⟨t, ht⟩
              exact (List.append_eq_nil_iff.mp ht).1
            · simp only [schemeASCII, hf, Bool.false_eq_true, ↓reduceIte] at hp
              by_cases hsp : ({ scheme := schemeASCII } : URLRecord).isSpecial = true
              · simp only [schemeASCII, hsp, ↓reduceIte] at hp
                have hpref : ∃ tail, preErrs ++ tail = [] := by
                  cases hbase_eq : base with
                  | none =>
                      rw [hbase_eq] at hp; dsimp only at hp
                      split at hp
                      · rcases phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ preErrs _ with ⟨t, ht⟩
                        have he := congrArg Bikeshed2Lean.ParseOutcome.errors hp; rw [ht] at he; exact ⟨t, he⟩
                      · rcases phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _
                          (preErrs ++ [.specialSchemeMissingFollowingSolidus]) _ with ⟨t, ht⟩
                        have he := congrArg Bikeshed2Lean.ParseOutcome.errors hp; rw [ht, List.append_assoc] at he
                        exact ⟨.specialSchemeMissingFollowingSolidus :: t, he⟩
                  | some b =>
                      rw [hbase_eq] at hp; dsimp only at hp
                      by_cases hb : b.scheme == schemeASCII
                      · simp only [schemeASCII, hb, ↓reduceIte] at hp
                        split at hp
                        · rcases phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ preErrs _ with ⟨t, ht⟩
                          have he := congrArg Bikeshed2Lean.ParseOutcome.errors hp; rw [ht] at he; exact ⟨t, he⟩
                        · rcases phaseRelative_errors_prefix hostParser_patched uts.toUTS46Oracle enc b _
                            (preErrs ++ [.specialSchemeMissingFollowingSolidus]) afterColon with ⟨t, ht⟩
                          have he := congrArg Bikeshed2Lean.ParseOutcome.errors hp; rw [ht, List.append_assoc] at he
                          exact ⟨.specialSchemeMissingFollowingSolidus :: t, he⟩
                      · simp only [schemeASCII, hb, Bool.false_eq_true, ↓reduceIte] at hp
                        split at hp
                        · rcases phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ preErrs _ with ⟨t, ht⟩
                          have he := congrArg Bikeshed2Lean.ParseOutcome.errors hp; rw [ht] at he; exact ⟨t, he⟩
                        · rcases phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _
                            (preErrs ++ [.specialSchemeMissingFollowingSolidus]) _ with ⟨t, ht⟩
                          have he := congrArg Bikeshed2Lean.ParseOutcome.errors hp; rw [ht, List.append_assoc] at he
                          exact ⟨.specialSchemeMissingFollowingSolidus :: t, he⟩
                rcases hpref with ⟨t, ht⟩
                exact (List.append_eq_nil_iff.mp ht).1
              · have hspf : ({ scheme := schemeASCII } : URLRecord).isSpecial = false := Bool.eq_false_iff.mpr hsp
                simp only [schemeASCII, hspf, Bool.false_eq_true, ↓reduceIte] at hp
                split at hp
                · rcases phaseAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ preErrs _ with ⟨t, ht⟩
                  have he := congrArg Bikeshed2Lean.ParseOutcome.errors hp; rw [ht] at he
                  exact (List.append_eq_nil_iff.mp he).1
                · rcases phasePath_errors_prefix enc _ preErrs [] _ with ⟨t, ht⟩
                  have he := congrArg Bikeshed2Lean.ParseOutcome.errors hp; rw [ht] at he
                  exact (List.append_eq_nil_iff.mp he).1
                · rcases phaseOpaquePath_errors_prefix enc _ preErrs _ with ⟨t, ht⟩
                  have he := congrArg Bikeshed2Lean.ParseOutcome.errors hp; rw [ht] at he
                  exact (List.append_eq_nil_iff.mp he).1
      subst hpre_nil
      have hcs_input : cs = input.toList := by
        have hp_eq := preprocessInputList_eq_of_errors_nil input.toList (by rw [hpre])
        rw [hpre] at hp_eq
        exact hp_eq
      rw [hcs_input] at hp
      clear hpre hcs_input
      cases hsc : scanSchemePrefixList input.toList with
      | none =>
          rw [hsc] at hp
          rcases phaseNoScheme_sound uts enc base hbase input.toList hsc hp with ⟨rel, hrl, hev⟩
          exact ⟨.relative rel, string_ext_list (by simpa [renderURLGrammar] using hrl), hev⟩
      | some sc =>
          rcases sc with ⟨schemeStr, afterColon⟩
          rw [hsc] at hp
          dsimp only at hp
          rcases (scanSchemePrefixList_some_iff input.toList schemeStr afterColon).mp hsc with ⟨s, hinput, hs_low⟩
          subst hs_low
          have hsl : toASCIIStringOrEmpty s.lower = s.lowerASCII := toASCIIStringOrEmpty_of_isASCII s.lower_isASCII
          simp only [hsl] at hp
          by_cases hfile : s.lowerASCII.val == "file"
          · have hsfile : s.lower = "file" := eq_of_beq hfile
            have hs_ascii : s.lowerASCII = asciiFile := Infra.ASCIIString.ext hsfile
            have hkind : s.kind = .file := by simp [ValidURLScheme.kind, hsfile]
            simp only [hfile, ↓reduceIte] at hp
            by_cases ht2 : (afterColon.take 2 == ['/', '/']) = true
            · simp only [ht2, ↓reduceIte] at hp
              have ht2' : afterColon.take 2 = ['/', '/'] := eq_of_beq ht2
              rcases list_take2_eq_cons_cons ht2' with ⟨rest, rfl⟩
              have hps : phaseFileSlash hostParser_patched uts.toUTS46Oracle enc base { scheme := asciiFile, host := some .empty } [] ('/' :: rest) = ⟨some u, []⟩ := by
                unfold phaseFile at hp
                rw [hs_ascii] at hp
                exact hp
              rcases phaseFileSlash_sound uts enc base ('/' :: rest) (Or.inl rfl) hps with
                ⟨sr, q?, f?, hsr, hu⟩ | ⟨_, _, _, _, _, _, hbad, _⟩
              · refine ⟨.absolute (.file s hkind sr q?) f?, ?_, ?_⟩
                · apply string_ext_list
                  simp only [renderURLGrammar, ValidAbsoluteURL.render, String.toList_append,
                    show (":" : String).toList = [':'] from rfl,
                    ValidURLUnits.render, renderURLUnits]
                  rw [hinput, hsr]
                  simp only [qfRenderList, ValidURLUnits.renderList]
                  cases q? <;> cases f? <;> simp [List.append_assoc]
                · simp only [evalURLGrammar, evalAbsoluteURL]
                  rw [attachQueryFragment_split enc _ (by
                    cases hbd : sr.body with
                    | empty => simp [evalSchemeRelativeFile, hbd, applyPathSegment_query_fragment]
                    | pathOnly pa =>
                        simp only [evalSchemeRelativeFile, hbd]
                        exact (evalSegmentsAux_query_fragment _ rfl rfl pa.segs pa.nonEmpty).2
                    | hostAndPath hv pa? =>
                        simp only [evalSchemeRelativeFile, hbd]
                        cases pa? with
                        | none => exact (applyPathSegment_query_fragment _ [] none).2
                        | some pa => exact (evalSegmentsAux_query_fragment _ rfl rfl pa.segs pa.nonEmpty).2) q? f?]
                  exact hu.symm
              · exact False.elim (hbad rfl)
            · exfalso
              have ht2f : (afterColon.take 2 == ['/', '/']) = false := Bool.eq_false_iff.mpr ht2
              simp only [ht2f, Bool.false_eq_true, ↓reduceIte] at hp
              have herr := eq_nil_of_append_eq_nil_prefix
                (phaseFile_errors_prefix hostParser_patched uts.toUTS46Oracle enc base _ [.specialSchemeMissingFollowingSolidus] afterColon)
                (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
              cases herr
          · have hnf : s.lower ≠ "file" := fun h => hfile (beq_iff_eq.mpr h)
            simp only [hfile, Bool.false_eq_true, ↓reduceIte] at hp
            by_cases hsp : isSpecialScheme s.lowerASCII = true
            · have hsp_u : ({ scheme := s.lowerASCII } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
              have hkind : s.kind = .special := by
                simp only [ValidURLScheme.kind, beq_false_of_ne hnf, Bool.false_eq_true, ↓reduceIte,
                  isSpecialSchemeStr, s.lower_isASCII, ↓reduceDIte]
                have hsp' : isSpecialScheme ⟨s.lower, s.lower_isASCII⟩ = true := hsp
                simp [hsp']
              simp only [hsp_u, ↓reduceIte] at hp
              have extract_slashes : ∀ (base' : Option URLRecord) (rest_case : List Char),
                  (phaseIgnoreSlashesAuthority hostParser_patched uts.toUTS46Oracle enc { scheme := s.lowerASCII } [] rest_case = ⟨some u, []⟩) →
                  '/' :: '/' :: rest_case = afterColon →
                  ∃ d : ValidURLDerivation uts.toUTS46Oracle base', renderURLGrammar d = input ∧ evalURLGrammar d enc = u := by
                intro base' rest_case hp_auth hac
                rcases phaseIgnoreSlashesAuthority_sound uts enc s.lowerASCII hsp rest_case hp_auth with
                  ⟨sr, q?, f?, hsr, hu⟩
                refine ⟨.absolute (.special s hkind sr q?) f?, ?_, ?_⟩
                · apply string_ext_list
                  simp only [renderURLGrammar, ValidAbsoluteURL.render, String.toList_append,
                    show (":" : String).toList = [':'] from rfl, ValidURLUnits.render, renderURLUnits]
                  rw [hinput, ← hac]
                  simp only [qfRenderList, ValidURLUnits.renderList] at hsr
                  cases q? <;> cases f? <;> simp [hsr, List.append_assoc]
                · simp only [evalURLGrammar, evalAbsoluteURL]
                  rw [attachQueryFragment_split enc _ (by
                    simp only [evalSchemeRelativeSpecial]
                    cases sr.path? with
                    | none => exact (applyPathSegment_query_fragment _ [] none).2
                    | some pa => exact (evalSegmentsAux_query_fragment _ rfl rfl pa.segs pa.nonEmpty).2) q? f?]
                  exact hu.symm
              cases hbase_eq : base with
              | none =>
                  rw [hbase_eq] at hp; dsimp only at hp
                  cases hac : afterColon with
                  | nil =>
                      exfalso
                      rw [hac] at hp
                      have herr := eq_nil_of_append_eq_nil_prefix
                        (phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ [.specialSchemeMissingFollowingSolidus] [])
                        (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                      cases herr
                  | cons c1 r1 =>
                      cases r1 with
                      | nil =>
                          exfalso
                          rw [hac] at hp
                          have herr := eq_nil_of_append_eq_nil_prefix
                            (phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ [.specialSchemeMissingFollowingSolidus] [c1])
                            (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                          cases herr
                      | cons c2 r2 =>
                          by_cases hss : c1 = '/' ∧ c2 = '/'
                          · rcases hss with ⟨rfl, rfl⟩
                            rw [hac] at hp
                            exact extract_slashes none r2 hp hac.symm
                          · exfalso
                            have hnot : ¬ (c1 = '/' ∧ c2 = '/') := hss
                            rw [hac] at hp
                            split at hp
                            · next _ h => exact hnot ⟨(List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩
                            · have herr := eq_nil_of_append_eq_nil_prefix
                                (phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ [.specialSchemeMissingFollowingSolidus] (c1 :: c2 :: r2))
                                (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                              cases herr
              | some b =>
                  rw [hbase_eq] at hp; dsimp only at hp
                  by_cases hbeq : b.scheme == s.lowerASCII
                  · simp only [hbeq, ↓reduceIte] at hp
                    cases hac : afterColon with
                    | nil =>
                        exfalso
                        rw [hac] at hp
                        have herr := eq_nil_of_append_eq_nil_prefix
                          (phaseRelative_errors_prefix hostParser_patched uts.toUTS46Oracle enc b _ [.specialSchemeMissingFollowingSolidus] [])
                          (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                        cases herr
                    | cons c1 r1 =>
                        cases r1 with
                        | nil =>
                            exfalso
                            rw [hac] at hp
                            have herr := eq_nil_of_append_eq_nil_prefix
                              (phaseRelative_errors_prefix hostParser_patched uts.toUTS46Oracle enc b _ [.specialSchemeMissingFollowingSolidus] [c1])
                              (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                            cases herr
                        | cons c2 r2 =>
                            by_cases hss : c1 = '/' ∧ c2 = '/'
                            · rcases hss with ⟨rfl, rfl⟩
                              rw [hac] at hp
                              exact extract_slashes (some b) r2 hp hac.symm
                            · exfalso
                              rw [hac] at hp
                              split at hp
                              · next _ h => exact hss ⟨(List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩
                              · have herr := eq_nil_of_append_eq_nil_prefix
                                  (phaseRelative_errors_prefix hostParser_patched uts.toUTS46Oracle enc b _ [.specialSchemeMissingFollowingSolidus] (c1 :: c2 :: r2))
                                  (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                                cases herr
                  · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hp
                    cases hac : afterColon with
                    | nil =>
                        exfalso
                        rw [hac] at hp
                        have herr := eq_nil_of_append_eq_nil_prefix
                          (phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ [.specialSchemeMissingFollowingSolidus] [])
                          (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                        cases herr
                    | cons c1 r1 =>
                        cases r1 with
                        | nil =>
                            exfalso
                            rw [hac] at hp
                            have herr := eq_nil_of_append_eq_nil_prefix
                              (phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ [.specialSchemeMissingFollowingSolidus] [c1])
                              (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                            cases herr
                        | cons c2 r2 =>
                            by_cases hss : c1 = '/' ∧ c2 = '/'
                            · rcases hss with ⟨rfl, rfl⟩
                              rw [hac] at hp
                              exact extract_slashes (some b) r2 hp hac.symm
                            · exfalso
                              rw [hac] at hp
                              split at hp
                              · next _ h => exact hss ⟨(List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩
                              · have herr := eq_nil_of_append_eq_nil_prefix
                                  (phaseIgnoreSlashesAuthority_errors_prefix hostParser_patched uts.toUTS46Oracle enc _ [.specialSchemeMissingFollowingSolidus] (c1 :: c2 :: r2))
                                  (by simpa using congrArg Bikeshed2Lean.ParseOutcome.errors hp)
                                cases herr
            · have hspf : isSpecialScheme s.lowerASCII = false := Bool.eq_false_iff.mpr hsp
              have hns_u : ({ scheme := s.lowerASCII } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hspf]
              have hkind : s.kind = .nonSpecial := by
                simp only [ValidURLScheme.kind, beq_false_of_ne hnf, Bool.false_eq_true, ↓reduceIte,
                  isSpecialSchemeStr, s.lower_isASCII, ↓reduceDIte]
                have hspf' : isSpecialScheme ⟨s.lower, s.lower_isASCII⟩ = false := hspf
                simp [hspf']
              simp only [hns_u, Bool.false_eq_true, ↓reduceIte] at hp
              cases hac : afterColon with
              | nil =>
                  rw [hac] at hp
                  rcases phaseOpaquePath_sound enc { scheme := s.lowerASCII, path := .opaque Infra.ASCIIString.empty } rfl rfl rfl [] (by simp) hp with
                    ⟨op, q?, f?, hop_eq, hu⟩
                  refine ⟨.absolute (.nonSpecial s hkind (.opaquePath op) q?) f?, ?_, ?_⟩
                  · apply string_ext_list
                    simp only [renderURLGrammar, ValidAbsoluteURL.render, ValidNonSpecialBody.render,
                      String.toList_append, show (":" : String).toList = [':'] from rfl,
                      ValidURLUnits.render, renderURLUnits]
                    rw [hinput, hac]
                    have hnil_op := hop_eq
                    simp only [qfRenderList, ValidURLUnits.renderList] at hnil_op
                    cases q? <;> cases f?
                    · simp only [Option.map_none, Option.getD_none, List.append_nil] at hnil_op
                      simp [← hnil_op]
                    · simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
                        List.nil_append] at hnil_op
                      have hlen := congrArg List.length hnil_op; simp at hlen
                    · simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
                        List.append_nil] at hnil_op
                      have hlen := congrArg List.length hnil_op; simp at hlen
                    · simp only [Option.map_some, Option.getD_some] at hnil_op
                      have hlen := congrArg List.length hnil_op; simp at hlen
                  · simp only [evalURLGrammar, evalAbsoluteURL]
                    rw [attachQueryFragment_split enc _ rfl q? f?]
                    exact hu.symm
              | cons c1 r1 =>
                  by_cases hc1 : c1 = '/'
                  · subst hc1
                    by_cases hr1 : ∃ r2, r1 = '/' :: r2
                    · rcases hr1 with ⟨r2, rfl⟩
                      rw [hac] at hp
                      rcases phaseAuthority_nonSpecial_sound uts enc s.lowerASCII hspf r2 hp with ⟨sr, q?, f?, hsr, hu⟩
                      refine ⟨.absolute (.nonSpecial s hkind (.schemeRelative sr) q?) f?, ?_, ?_⟩
                      · apply string_ext_list
                        have htail : afterColon = sr.render.toList ++ qfRenderList q? f? := hac.trans hsr
                        simp only [renderURLGrammar, ValidAbsoluteURL.render, ValidNonSpecialBody.render,
                          String.toList_append, show (":" : String).toList = [':'] from rfl,
                          ValidURLUnits.render, renderURLUnits]
                        rw [hinput, htail]
                        simp only [qfRenderList, ValidURLUnits.renderList]
                        cases q? <;> cases f? <;> simp [List.append_assoc]
                      · simp only [evalURLGrammar, evalAbsoluteURL]
                        rw [attachQueryFragment_split enc _ (by
                          cases hsp_p : sr.path? with
                          | none => cases hsp_a : sr.auth <;> simp [evalSchemeRelative, hsp_p, hsp_a]
                          | some pa =>
                              simp only [evalSchemeRelative, hsp_p]
                              exact (evalSegmentsAux_query_fragment _ rfl rfl pa.segs pa.nonEmpty).2) q? f?]
                        exact hu.symm
                    · have hr1_ns : r1.head? ≠ some '/' := by
                        cases r1 with
                        | nil => simp
                        | cons c2 r2 => intro h; simp at h; subst h; exact hr1 ⟨r2, rfl⟩
                      have hp' : phasePath enc { scheme := s.lowerASCII } [] [] r1 = ⟨some u, []⟩ := by
                        rw [hac] at hp
                        split at hp
                        · next r2 heq =>
                          exfalso; exact hr1 ⟨r2, (List.cons.inj heq).2⟩
                        · next rest heq =>
                          rw [(List.cons.inj heq).2]
                          exact hp
                        · next _ h => exact False.elim (h r1 rfl)
                      rcases phasePath_sound enc { scheme := s.lowerASCII } rfl rfl r1 hp' with ⟨segs, q?, f?, hne, hr1_eq, hu⟩
                      have hp_head : (List.intercalate ['/'] (segs.map (·.renderList))).head? ≠ some '/' := by
                        cases hpi : List.intercalate ['/'] (segs.map (·.renderList)) with
                        | nil => simp
                        | cons c0 _ => intro he; simp at he; subst he; apply hr1_ns; rw [hr1_eq, hpi]; simp
                      have hnds0 := segs_head_ne_nil_of_head_ne_slash segs hne _ rfl hp_head
                      have hnds : match segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True := by
                        cases segs with
                        | nil => exact False.elim (hne rfl)
                        | cons s0 r =>
                            cases r with
                            | nil => exact trivial
                            | cons s1 rs => exact hnds0
                      let pa : ValidPathAbsoluteNonAuthority := ⟨⟨segs, hne⟩, hnds⟩
                      refine ⟨.absolute (.nonSpecial s hkind (.pathAbsoluteNonAuth pa) q?) f?, ?_, ?_⟩
                      · apply string_ext_list
                        have htail : afterColon = pa.render.toList ++ qfRenderList q? f? := by
                          simp only [pa, ValidPathAbsoluteNonAuthority.render, ValidPathAbsolute.render,
                            ValidPathAbsolute.renderList, String.toList_ofList, hac, hr1_eq, List.cons_append]
                        simp only [renderURLGrammar, ValidAbsoluteURL.render, ValidNonSpecialBody.render,
                          String.toList_append, show (":" : String).toList = [':'] from rfl,
                          ValidURLUnits.render, renderURLUnits]
                        rw [hinput, htail]
                        simp only [qfRenderList, ValidURLUnits.renderList]
                        cases q? <;> cases f? <;> simp [List.append_assoc]
                      · simp only [evalURLGrammar, evalAbsoluteURL]
                        rw [attachQueryFragment_split enc _
                          (evalSegmentsAux_query_fragment _ rfl rfl pa.path.segs pa.path.nonEmpty).2 q? f?]
                        exact hu.symm
                  · have hp' : phaseOpaquePath enc { scheme := s.lowerASCII, path := .opaque Infra.ASCIIString.empty } [] (c1 :: r1) = ⟨some u, []⟩ := by
                      rw [hac] at hp
                      split at hp
                      · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
                      · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
                      · exact hp
                    rcases phaseOpaquePath_sound enc { scheme := s.lowerASCII, path := .opaque Infra.ASCIIString.empty } rfl rfl rfl
                      (c1 :: r1) (by simp [hc1]) hp' with ⟨op, q?, f?, hop_eq, hu⟩
                    refine ⟨.absolute (.nonSpecial s hkind (.opaquePath op) q?) f?, ?_, ?_⟩
                    · apply string_ext_list
                      have htail : afterColon = op.render.toList ++ qfRenderList q? f? := hac.trans hop_eq
                      simp only [renderURLGrammar, ValidAbsoluteURL.render, ValidNonSpecialBody.render,
                        String.toList_append, show (":" : String).toList = [':'] from rfl,
                        ValidURLUnits.render, renderURLUnits]
                      rw [hinput, htail]
                      simp only [qfRenderList, ValidURLUnits.renderList]
                      cases q? <;> cases f? <;> simp [List.append_assoc]
                    · simp only [evalURLGrammar, evalAbsoluteURL]
                      rw [attachQueryFragment_split enc _ rfl q? f?]
                      exact hu.symm

/-! ## Section 5: Top-Level URL Grammar ↔ Parser Equivalence & Uniqueness -/

/-- **Soundness & Component Alignment**: Any zero-error parse of `basicURLParser_patched`
    against any `base` satisfying `URLInvariant` witnesses a `ValidURLDerivation` rendering
    verbatim to `input` and evaluating to the exact `URLRecord`.

    Note: `URLInvariant` (without requiring `BaseURLInvariant`'s non-empty `file:` path)
    suffices here because Lean's `phaseFileSlash` and `evalPathAbsoluteNonAuth` both safely
    handle empty `file:` paths, while `URLInvariant.credentials_guard` and
    `URLInvariant.port_guard` ensure empty credentials and `port = none` for `file:` bases. -/
theorem basicURLParser_patched_sound
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b)
    {u : URLRecord} (hp : basicURLParser_patched uts.toUTS46Oracle enc input base = ⟨some u, []⟩) :
    ∃ d : ValidURLDerivation uts.toUTS46Oracle base, renderURLGrammar d = input ∧ evalURLGrammar d enc = u := by
  rw [basicURLParser_patched_eq_phasedParser uts.toUTS46Oracle enc input base] at hp
  exact phasedParser_patched_sound uts enc input base hbase hp

/-- **Completeness & Component Alignment**: Rendering any `ValidURLDerivation` and parsing it
    with `basicURLParser_patched` against any `base` satisfying `URLInvariant` succeeds with
    zero validation errors and produces the exact evaluated `URLRecord`. -/
theorem basicURLParser_patched_complete
    (uts : UTS46) (enc : QueryEncoder) {base : Option URLRecord}
    (hbase : ∀ b, base = some b → URLInvariant b)
    (d : ValidURLDerivation uts.toUTS46Oracle base) :
    basicURLParser_patched uts.toUTS46Oracle enc (renderURLGrammar d) base = ⟨some (evalURLGrammar d enc), []⟩ := by
  rw [basicURLParser_patched_eq_phasedParser uts.toUTS46Oracle enc (renderURLGrammar d) base]
  exact phasedParser_patched_complete uts enc hbase d

/-- **Exact Zero-Error Acceptance (`#url-writing`)**: `basicURLParser_patched` accepts
    `input` with zero validation errors iff `input` is in the language of `ValidURLDerivation`. -/
theorem basicURLParser_patched_zero_errors_iff
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b) :
    (∃ u, basicURLParser_patched uts.toUTS46Oracle enc input base = ⟨some u, []⟩) ↔
      ∃ d : ValidURLDerivation uts.toUTS46Oracle base, renderURLGrammar d = input := by
  constructor
  · rintro ⟨u, hp⟩
    rcases basicURLParser_patched_sound uts enc input base hbase hp with ⟨d, hd, _⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, rfl⟩
    exact ⟨evalURLGrammar d enc, basicURLParser_patched_complete uts enc hbase d⟩

/-- **Unique Derivation**: Every zero-error parse of `basicURLParser_patched` determines a
    unique `ValidURLDerivation uts.toUTS46Oracle base` rendering to `input` and evaluating to `u`. -/
theorem basicURLParser_patched_unique_derivation
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b)
    {u : URLRecord} (hp : basicURLParser_patched uts.toUTS46Oracle enc input base = ⟨some u, []⟩) :
    ∃ d : ValidURLDerivation uts.toUTS46Oracle base,
      (renderURLGrammar d = input ∧ evalURLGrammar d enc = u) ∧
      ∀ d' : ValidURLDerivation uts.toUTS46Oracle base, renderURLGrammar d' = input → d' = d := by
  rcases basicURLParser_patched_sound uts enc input base hbase hp with ⟨d, hrend, heval⟩
  refine ⟨d, ⟨hrend, heval⟩, fun d' hrend' => ?_⟩
  exact ValidURLDerivation.unambiguous (hrend'.trans hrend.symm)

/-- **Soundness & Component Alignment (`basicURLParserFull` with `url = none`, `stateOverride = none`)**:
    any zero-error parse of the full 20-state parser (including all `state override` branches left `none`)
    against any `base` satisfying `URLInvariant` witnesses a `ValidURLDerivation` rendering verbatim to
    `input` and evaluating to the exact `URLRecord`. -/
theorem basicURLParserFull_sound
    (uts : UTS46) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b)
    {u : URLRecord}
    (h_base_inv : Option.elim base True URLRecord.Invariant :=
      base_invariant_of_non_opaque (fun b hb hsp => urlInvariant_non_opaque_of_special (hbase b hb) hsp))
    (hp : URLStepResult.toParseOutcome (basicURLParserFull uts.toUTS46Oracle input base encoding none none
        (by simp) (by simp) h_base_inv (by trivial) (by trivial)) = ⟨some u, []⟩) :
    ∃ d : ValidURLDerivation uts.toUTS46Oracle base,
      renderURLGrammar d = input ∧ evalURLGrammar d (Encoding.getOutputEncoding encoding).toQueryEncoder = u := by
  have hno := basicURLParserFull_no_override hostParser_patched uts.toUTS46Oracle
    (urlMachineInvWitness hostParser_patched uts.toUTS46Oracle) encoding input base
    (fun b hb hsp => urlInvariant_non_opaque_of_special (hbase b hb) hsp) h_base_inv
  change URLStepResult.toParseOutcome (basicURLParserFull uts.toUTS46Oracle input base encoding none none
      (by simp) (by simp) h_base_inv (by trivial) (by trivial)) =
      basicURLParser_patched uts.toUTS46Oracle (Encoding.getOutputEncoding encoding).toQueryEncoder input base at hno
  rw [hp] at hno
  exact basicURLParser_patched_sound uts (Encoding.getOutputEncoding encoding).toQueryEncoder input base hbase hno.symm

/-- **Completeness & Component Alignment (`basicURLParserFull` with `url = none`, `stateOverride = none`)**. -/
theorem basicURLParserFull_complete
    (uts : UTS46) (encoding : Encoding.Encoding) {base : Option URLRecord}
    (hbase : ∀ b, base = some b → URLInvariant b)
    (d : ValidURLDerivation uts.toUTS46Oracle base)
    (h_base_inv : Option.elim base True URLRecord.Invariant :=
      base_invariant_of_non_opaque (fun b hb hsp => urlInvariant_non_opaque_of_special (hbase b hb) hsp)) :
    URLStepResult.toParseOutcome (basicURLParserFull uts.toUTS46Oracle (renderURLGrammar d) base encoding none none
        (by simp) (by simp) h_base_inv (by trivial) (by trivial)) =
      ⟨some (evalURLGrammar d (Encoding.getOutputEncoding encoding).toQueryEncoder), []⟩ := by
  have hno := basicURLParserFull_no_override hostParser_patched uts.toUTS46Oracle
    (urlMachineInvWitness hostParser_patched uts.toUTS46Oracle) encoding (renderURLGrammar d) base
    (fun b hb hsp => urlInvariant_non_opaque_of_special (hbase b hb) hsp) h_base_inv
  change URLStepResult.toParseOutcome (basicURLParserFull uts.toUTS46Oracle (renderURLGrammar d) base encoding none none
      (by simp) (by simp) h_base_inv (by trivial) (by trivial)) =
      basicURLParser_patched uts.toUTS46Oracle (Encoding.getOutputEncoding encoding).toQueryEncoder (renderURLGrammar d) base at hno
  rw [basicURLParser_patched_complete uts (Encoding.getOutputEncoding encoding).toQueryEncoder hbase d] at hno
  exact hno

/-- **Exact Zero-Error Acceptance (`basicURLParserFull` ↔ `#url-writing`)**. -/
theorem basicURLParserFull_zero_errors_iff
    (uts : UTS46) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (h_base_inv : Option.elim base True URLRecord.Invariant :=
      base_invariant_of_non_opaque (fun b hb hsp => urlInvariant_non_opaque_of_special (hbase b hb) hsp)) :
    (∃ u, URLStepResult.toParseOutcome (basicURLParserFull uts.toUTS46Oracle input base encoding none none
        (by simp) (by simp) h_base_inv (by trivial) (by trivial)) = ⟨some u, []⟩) ↔
      ∃ d : ValidURLDerivation uts.toUTS46Oracle base, renderURLGrammar d = input := by
  constructor
  · rintro ⟨u, hp⟩
    rcases basicURLParserFull_sound uts encoding input base hbase h_base_inv hp with ⟨d, hd, _⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, rfl⟩
    exact ⟨evalURLGrammar d (Encoding.getOutputEncoding encoding).toQueryEncoder,
      basicURLParserFull_complete uts encoding hbase d h_base_inv⟩

/-- **Unique Derivation (`basicURLParserFull`)**. -/
theorem basicURLParserFull_unique_derivation
    (uts : UTS46) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b)
    {u : URLRecord}
    (h_base_inv : Option.elim base True URLRecord.Invariant :=
      base_invariant_of_non_opaque (fun b hb hsp => urlInvariant_non_opaque_of_special (hbase b hb) hsp))
    (hp : URLStepResult.toParseOutcome (basicURLParserFull uts.toUTS46Oracle input base encoding none none
        (by simp) (by simp) h_base_inv (by trivial) (by trivial)) = ⟨some u, []⟩) :
    ∃ d : ValidURLDerivation uts.toUTS46Oracle base,
      (renderURLGrammar d = input ∧ evalURLGrammar d (Encoding.getOutputEncoding encoding).toQueryEncoder = u) ∧
      ∀ d' : ValidURLDerivation uts.toUTS46Oracle base, renderURLGrammar d' = input → d' = d := by
  rcases basicURLParserFull_sound uts encoding input base hbase h_base_inv hp with ⟨d, hrend, heval⟩
  refine ⟨d, ⟨hrend, heval⟩, fun d' hrend' => ?_⟩
  exact ValidURLDerivation.unambiguous (hrend'.trans hrend.symm)

/-- **Exact Zero-Error Acceptance directly against Bikeshed-compiled `ValidURLString` (`basicURLParser_patched`)**. -/
theorem basicURLParser_patched_zero_errors_iff_validURLString
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b) :
    (∃ u, basicURLParser_patched uts.toUTS46Oracle enc input base = ⟨some u, []⟩) ↔
      ValidURLString uts.toUTS46Oracle base input := by
  rw [validURLString_iff]
  exact basicURLParser_patched_zero_errors_iff uts enc input base hbase

/-- **Exact Zero-Error Acceptance directly against Bikeshed-compiled `ValidURLString` (`basicURLParserFull`)**. -/
theorem basicURLParserFull_zero_errors_iff_validURLString
    (uts : UTS46) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (h_base_inv : Option.elim base True URLRecord.Invariant :=
      base_invariant_of_non_opaque (fun b hb hsp => urlInvariant_non_opaque_of_special (hbase b hb) hsp)) :
    (∃ u, URLStepResult.toParseOutcome (basicURLParserFull uts.toUTS46Oracle input base encoding none none
        (by simp) (by simp) h_base_inv (by trivial) (by trivial)) = ⟨some u, []⟩) ↔
      ValidURLString uts.toUTS46Oracle base input := by
  rw [validURLString_iff]
  exact basicURLParserFull_zero_errors_iff uts encoding input base hbase h_base_inv

end

end URL.Proofs
