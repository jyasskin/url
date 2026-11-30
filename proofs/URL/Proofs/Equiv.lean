import URL.Proofs.HostEquiv
import URL.Proofs.Invariants

/-!
# URL Grammar ↔ Basic URL Parser Equivalence (`#host-writing`, `#url-writing`, `#url-parsing`)

Proves:
1. `ValidURLDerivation.unambiguous`: canonical uniqueness of `ValidURLDerivation uts.toASCII base`
   for any `renderURLGrammar` string (`renderURLGrammar d₁ = renderURLGrammar d₂ → d₁ = d₂`).
2. `phasedParser_sound` & `phasedParser_complete`: bidirectional soundness, completeness,
   and component alignment between `phasedParser` and `ValidURLDerivation` + `evalURLGrammar`
   for any `base` satisfying `∀ b, base = some b → URLInvariant b`.
3. `basicURLParserFull_sound`, `basicURLParserFull_complete`,
   `basicURLParserFull_zero_errors_iff`, and `basicURLParserFull_unique_derivation`
   via `basicURLParserFull_eq_phasedParser`.
-/

namespace URL

/-! ## Section 1: Character, URL-Unit, & Host Structural Helpers -/

private theorem splitOnChar_none_local (sep : Char) (xs : List Char) (h : ∀ c ∈ xs, c ≠ sep) :
    splitOnChar sep xs = [xs] := by
  induction xs with
  | nil => simp [splitOnChar]
  | cons x xs ih =>
      have hx : x ≠ sep := h x (by simp)
      have hxs : ∀ c ∈ xs, c ≠ sep := fun c hc => h c (by simp [hc])
      simp [splitOnChar, beq_false_of_ne hx, ih hxs]

private theorem isASCIIHexDigit_bounds_local {c : Char} (h : isASCIIHexDigit c = true) :
    isASCII c = true ∧ c ≠ '%' ∧ c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']' := by
  simp only [isASCIIHexDigit, isASCIIDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha : isASCII c = true := by
    simp only [isASCII, decide_eq_true_eq]
    rcases h with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> omega
  refine ⟨ha, ?_, ?_, ?_, ?_⟩ <;> (intro he; subst he; revert h; decide)

private theorem isASCIIHexDigit_not_c0OrSpace {c : Char} (h : isASCIIHexDigit c = true) :
    isC0OrSpace c = false := by
  have hb := isASCIIHexDigit_bounds_local h
  have hle : c.toNat ≤ 0x7F := by simpa [isASCII] using hb.1
  have hfin : ∀ n : Fin 128, isASCIIHexDigit (Char.ofNat n.val) = true →
      isC0OrSpace (Char.ofNat n.val) = false := by decide
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  simpa [hc] using hfin ⟨c.toNat, by omega⟩ (by simpa [hc] using h)

private theorem isASCIIHexDigit_no_delim {c : Char} (h : isASCIIHexDigit c = true) :
    c ≠ '%' ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ ':' ∧ c ≠ '@' ∧
    c ≠ '[' ∧ c ≠ ']' ∧ c ≠ '|' := by
  have hb := isASCIIHexDigit_bounds_local h
  have hle : c.toNat ≤ 0x7F := by simpa [isASCII] using hb.1
  have hfin : ∀ n : Fin 128, isASCIIHexDigit (Char.ofNat n.val) = true →
      Char.ofNat n.val ≠ '/' ∧ Char.ofNat n.val ≠ '\\' ∧ Char.ofNat n.val ≠ '?' ∧
      Char.ofNat n.val ≠ '#' ∧ Char.ofNat n.val ≠ '@' ∧ Char.ofNat n.val ≠ '|' := by decide
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  have hp := hfin ⟨c.toNat, by omega⟩ (by simpa [hc] using h)
  rw [hc] at hp
  exact ⟨hb.2.1, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hb.2.2.1, hp.2.2.2.2.1,
    hb.2.2.2.1, hb.2.2.2.2, hp.2.2.2.2.2⟩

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
      simp only [isC0OrSpace, decide_eq_false_iff_not]; omega
    have h1 : c ≠ '%' := fun he => by subst he; revert ha; decide
    have h2 : c ≠ '\\' := fun he => by subst he; revert ha; decide
    have h3 : c ≠ '#' := fun he => by subst he; revert ha; decide
    have h4 : c ≠ '|' := fun he => by subst he; revert ha; decide
    exact ⟨hnc0, h1, h2, h3, h4⟩

private theorem isASCIITabOrNewline_imp_c0OrSpace {c : Char}
    (h : isASCIITabOrNewline c = true) : isC0OrSpace c = true := by
  simp only [isASCIITabOrNewline, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

private theorem validURLScheme_chars_split (s : ValidURLScheme) (tail : List Char) :
    scanSchemePrefixList (s.scheme.toList ++ ':' :: tail) = some (s.lower, tail) := by
  have hc := isURLSchemeString_chars s.valid
  cases hcs : s.scheme.toList with
  | nil => exact False.elim (hc.1 hcs)
  | cons c0 rest =>
      have hc0 : isASCIIAlpha c0 = true := by simpa [hcs] using hc.2.1
      have hrest : ∀ x ∈ rest, isSchemeContChar x = true := fun x hx =>
        (hc.2.2 x (by rw [hcs]; exact List.mem_cons_of_mem _ hx)).1
      have hsp : splitFirstChar (fun c => !isSchemeContChar c) (rest ++ ':' :: tail) =
          (rest, some (':', tail)) := by
        apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
        exact ⟨rfl, rfl, fun x hx => by simp [hrest x hx]⟩
      rw [List.cons_append]
      unfold scanSchemePrefixList
      dsimp only
      rw [hc0]
      simp [hsp, ValidURLScheme.lower, asciiLowercase, hcs]

private theorem validURLPort_chars (p : ValidURLPort) :
    ∀ c ∈ p.renderList, isASCIIDigit c = true ∧
      isC0OrSpace c = false ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' := by
  intro c hc
  have hd := (ValidURLPort.renderList_chars p c hc).1
  have ha : c.toNat ≤ 0x7F := by
    simp only [isASCIIDigit, Bool.and_eq_true, decide_eq_true_eq] at hd; omega
  have hfin : ∀ n : Fin 128, isASCIIDigit (Char.ofNat n.val) = true →
      isC0OrSpace (Char.ofNat n.val) = false ∧ Char.ofNat n.val ≠ '/' ∧
      Char.ofNat n.val ≠ '\\' ∧ Char.ofNat n.val ≠ '?' ∧ Char.ofNat n.val ≠ '#' := by
    decide
  have hp := hfin ⟨c.toNat, by omega⟩ (by simpa [Char.ofNat_toNat c] using hd)
  rw [Char.ofNat_toNat c] at hp
  exact ⟨hd, hp⟩

private theorem validURLUnits_list_chars {excluded : Char → Bool} (u : ValidURLUnits excluded) :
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

private theorem validURLUnits_str_chars {excluded : Char → Bool} (u : ValidURLUnits excluded) :
    ∀ c ∈ u.render.toList,
      isC0OrSpace c = false ∧ c ≠ '\\' ∧ c ≠ '#' ∧ c ≠ '|' ∧ excluded c = false := by
  intro c hc
  exact validURLUnits_list_chars u c (by simpa [ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits] using hc)

private theorem validURLPathSegment_list_chars (s : ValidURLPathSegment) :
    ∀ c ∈ s.renderList,
      isC0OrSpace c = false ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '|' := by
  intro c hc
  rw [← s.toUnits_renderList] at hc
  have h := validURLUnits_list_chars s.toUnits c hc
  simp only [isURLPathSegmentExcluded, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  exact ⟨h.1, h.2.2.2.2.1, h.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

private theorem validOpaquePath_chars (op : ValidOpaquePath) :
    (∀ c ∈ op.renderList,
      isC0OrSpace c = false ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '|') ∧
    op.renderList.head? ≠ some '/' := by
  constructor
  · intro c hc
    have h := validURLUnits_list_chars op.u c hc
    simp only [isOpaquePathExcluded, beq_eq_false_iff_ne, ne_eq] at h
    exact ⟨h.1, h.2.1, h.2.2.2.2, h.2.2.1, h.2.2.2.1⟩
  · exact op.headNot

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

private theorem validPathAbsolute_renderList_eq (p : ValidPathAbsolute) :
    p.renderList = '/' :: List.intercalate ['/'] (p.segs.map (·.renderList)) := by
  have go : ∀ xs : List ValidURLPathSegment, xs ≠ [] →
      xs.flatMap (fun s => ['/'] ++ s.renderList) = '/' :: List.intercalate ['/'] (xs.map (·.renderList)) := by
    intro xs hne
    induction xs with
    | nil => exact False.elim (hne rfl)
    | cons x rest ih =>
        cases rest with
        | nil => simp [List.intercalate]
        | cons y ys =>
            rw [List.flatMap_cons, ih (List.cons_ne_nil y ys)]
            simp [List.intercalate]
  exact go p.segs p.nonempty

private theorem validPathAbsolute_chars (p : ValidPathAbsolute) :
    p.renderList.head? = some '/' ∧
    ∀ c ∈ p.renderList, isC0OrSpace c = false ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' := by
  rw [validPathAbsolute_renderList_eq p]
  refine ⟨rfl, fun c hc => ?_⟩
  rcases List.mem_cons.mp hc with rfl | hc'
  · decide
  · rcases mem_intercalate_elem '/' (p.segs.map (·.renderList)) c hc' with ⟨seg, hseg, hcs⟩ | rfl
    · rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      have hp := validURLPathSegment_list_chars s c hcs
      exact ⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
    · decide

private theorem startsWith_double_slash_of_cons {rest : List Char} :
    (String.ofList ('/' :: '/' :: rest)).startsWith "//" = true := by
  rw [String.startsWith_string_iff]
  exact ⟨rest, by simp⟩

private theorem validPathAbsoluteNonAuth_chars (pa : ValidPathAbsoluteNonAuthority) :
    (∃ rest, pa.renderList = '/' :: rest ∧ rest.head? ≠ some '/') ∧
    ∀ c ∈ pa.renderList, isC0OrSpace c = false ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' := by
  have hbase := validPathAbsolute_chars pa.path
  refine ⟨?_, hbase.2⟩
  cases hrl : pa.path.renderList with
  | nil =>
      exfalso
      have := hbase.1
      rw [hrl] at this
      cases this
  | cons c0 rest =>
      have hc0 : c0 = '/' := by
        have := hbase.1
        rw [hrl] at this
        exact Option.some.inj this
      subst hc0
      refine ⟨rest, hrl, fun hhead => ?_⟩
      cases rest with
      | nil => cases hhead
      | cons c1 rest1 =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          have hst : pa.path.render.startsWith "//" = true := by
            have hr : pa.path.render = String.ofList ('/' :: '/' :: rest1) := by
              simpa [ValidPathAbsolute.render] using congrArg String.ofList hrl
            rw [hr]
            exact startsWith_double_slash_of_cons
          have hnds := pa.notDoubleSlash
          rw [hst] at hnds
          cases hnds

private theorem validPathRelative_chars (pr : ValidPathRelative) :
    pr.renderList.head? ≠ some '/' ∧
    ∀ c ∈ pr.renderList, isC0OrSpace c = false ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '|' := by
  refine ⟨pr.notStartSlash, fun c hc => ?_⟩
  unfold ValidPathRelative.renderList at hc
  rcases mem_intercalate_elem '/' (pr.segs.map (·.renderList)) c hc with ⟨seg, hseg, hcs⟩ | rfl
  · rw [List.mem_map] at hseg
    rcases hseg with ⟨s, _, rfl⟩
    have hp := validURLPathSegment_list_chars s c hcs
    exact ⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · decide

private theorem validIPv6Derivation_chars (v6 : ValidIPv6Derivation) :
    ∀ c ∈ v6.render.toList,
      isC0OrSpace c = false ∧
      c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@' ∧ c ≠ '[' ∧ c ≠ ']' ∧ c ≠ '|' := by
  have piece_chars : ∀ (p : ValidIPv6Piece), ∀ c ∈ p.renderList, isASCIIHexDigit c = true :=
    fun p c hc => List.all_eq_true.mp p.renderList_props.2.1 c hc
  have pieces_chars : ∀ (ps : ValidIPv6PiecesDerivation), ∀ c ∈ ps.renderList,
      isASCIIHexDigit c = true ∨ c = ':' := by
    intro ps c hc
    unfold ValidIPv6PiecesDerivation.renderList at hc
    rcases mem_intercalate_elem ':' (ps.pieces.map ValidIPv6Piece.renderList) c hc with ⟨seg, hseg, hcs⟩ | rfl
    · rw [List.mem_map] at hseg
      rcases hseg with ⟨p, _, rfl⟩
      exact Or.inl (piece_chars p c hcs)
    · exact Or.inr rfl
  have ipv4_chars : ∀ (v4 : ValidIPv4Derivation), ∀ c ∈ v4.renderList,
      isASCIIDigit c = true ∨ c = '.' := by
    intro v4 c hc
    rw [v4.renderList_eq_intercalate] at hc
    rcases mem_intercalate_elem '.' [v4.p0.renderList, v4.p1.renderList, v4.p2.renderList, v4.p3.renderList] c hc with
      ⟨seg, hseg, hcs⟩ | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
      rcases hseg with rfl | rfl | rfl | rfl
      · exact Or.inl (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits v4.p0) c hcs)
      · exact Or.inl (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits v4.p1) c hcs)
      · exact Or.inl (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits v4.p2) c hcs)
      · exact Or.inl (List.all_eq_true.mp (ValidIPv4Part.renderList_all_digits v4.p3) c hcs)
    · exact Or.inr rfl
  have pv4_chars : ∀ (pv4 : ValidIPv6PiecesAndIPv4Derivation), ∀ c ∈ pv4.renderList,
      isASCIIHexDigit c = true ∨ c = ':' ∨ c = '.' := by
    intro pv4 c hc
    cases pv4 with
    | ipv4Only v4 =>
        rcases ipv4_chars v4 c hc with hd | rfl
        · left; simp [isASCIIHexDigit, hd]
        · right; right; rfl
    | withPieces pre v4 =>
        simp only [ValidIPv6PiecesAndIPv4Derivation.renderList, List.mem_append, List.mem_singleton] at hc
        rcases hc with (hp | rfl) | hv
        · rcases pieces_chars pre c hp with hx | rfl
          · left; exact hx
          · right; left; rfl
        · right; left; rfl
        · rcases ipv4_chars v4 c hv with hd | rfl
          · left; simp [isASCIIHexDigit, hd]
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

private theorem validHost_props {uts : UTS46} (h : ValidHostDerivation uts.toASCII) :
    renderHost h ≠ "" ∧
    ¬ isWindowsDriveLetter (renderHost h) ∧
    (∀ c ∈ (renderHost h).toList,
      isC0OrSpace c = false ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@') ∧
    ((¬ ∃ ps, h = .ipv6 ps) → ∀ c ∈ (renderHost h).toList, c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']') := by
  cases h with
  | domain dom =>
      rcases dom.props with ⟨asc, hst, _, _, hne_asc, _, _, hdelim, _⟩
      have hne : dom.domain ≠ "" := by
        intro he
        rw [he] at hst
        have hlow := uts.strict_ascii_eq_lower "" asc (by decide) hst
        simp [asciiLowercase] at hlow
        exact hne_asc hlow
      have hnwd : ¬ isWindowsDriveLetter dom.domain := by
        intro hwd
        unfold isWindowsDriveLetter isWindowsDriveLetterList at hwd
        cases hcs : dom.domain.toList with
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
                    rcases hwd.2 with rfl | rfl
                    · exact (isStrictDomainDelimiter_false_props (hdelim ':' (by rw [hcs]; simp))).2.2.2.2.2.2.2.1 rfl
                    · have hasc1 : isASCII c1 = true := by
                        have := hwd.1
                        simp only [isASCIIAlpha, isASCIIUpperAlpha, isASCIILowerAlpha, isASCII,
                          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
                        omega
                      have hasc : isASCIIString dom.domain = true := by
                        simp [isASCIIString, hcs, hasc1, show isASCII '|' = true from by decide]
                      have hlow := uts.strict_ascii_eq_lower dom.domain asc hasc hst
                      have hfb := (uts.strict_valid dom.domain asc hst).2.2
                      have hmem : '|' ∈ asc.toList := by
                        rw [hlow, asciiLowercase, hcs]
                        simp [show asciiLowerChar '|' = '|' from by decide]
                      have := hfb '|' hmem
                      cases this
      refine ⟨hne, hnwd, fun c hc => ?_, fun _ c hc => ?_⟩
      · have hp := isStrictDomainDelimiter_false_props (hdelim c hc)
        exact ⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
      · have hp := isStrictDomainDelimiter_false_props (hdelim c hc)
        exact ⟨hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2⟩
  | ipv4 v4 =>
      have hne : v4.render ≠ "" := by
        intro he
        have hlist : v4.renderList = [] := by simpa [ValidIPv4Derivation.render] using congrArg String.toList he
        cases hp0 : v4.p0.renderList with
        | nil => exact v4.p0.renderList_ne_nil hp0
        | cons _ _ => simp [ValidIPv4Derivation.renderList, List.append_assoc, hp0] at hlist
      have hnwd : ¬ isWindowsDriveLetter v4.render := by
        intro hwd
        have hno_pipe : '|' ∉ v4.render.toList := by
          intro hm
          have hst := uts.strict_ipv4 v4.render v4.isValidIPv4String
          have hfb := (uts.strict_valid _ _ hst).2.2 '|' hm
          cases hfb
        have hlen4 : (splitOnChar '.' v4.render.toList).length = 4 := by
          have hs : v4.render.toList = List.intercalate ['.'] [v4.p0.renderList, v4.p1.renderList, v4.p2.renderList, v4.p3.renderList] := by
            simpa [ValidIPv4Derivation.render] using v4.renderList_eq_intercalate
          rw [hs, splitOnChar_of_intercalate '.' _ (by simp) (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> exact ValidIPv4Part.no_dot _)]
          rfl
        unfold isWindowsDriveLetter isWindowsDriveLetterList at hwd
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
                    rcases hwd.2 with rfl | rfl
                    · have hnd : '.' ∉ [c1, ':'] := by
                        intro hm
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                        rcases hm with rfl | h
                        · have : isASCIIAlpha '.' = false := by decide
                          simp [this] at hwd
                        · cases h
                      rw [hcs, splitOnChar_none_local '.' [c1, ':'] (fun x hx he => hnd (he ▸ hx))] at hlen4
                      cases hlen4
                    · exact hno_pipe (by rw [hcs]; simp)
      have hchars : ∀ c ∈ v4.render.toList,
          isC0OrSpace c = false ∧ c ≠ '%' ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@' ∧
          c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']' := by
        intro c hc
        have hst := uts.strict_ipv4 v4.render v4.isValidIPv4String
        exact isStrictDomainDelimiter_false_props (uts.strict_no_delimiters _ _ hst c hc)
      refine ⟨hne, hnwd, fun c hc => ⟨(hchars c hc).1, (hchars c hc).2.2.1, (hchars c hc).2.2.2.1,
        (hchars c hc).2.2.2.2.1, (hchars c hc).2.2.2.2.2.1, (hchars c hc).2.2.2.2.2.2.1⟩,
        fun _ c hc => ⟨(hchars c hc).2.2.2.2.2.2.2.1, (hchars c hc).2.2.2.2.2.2.2.2.1,
          (hchars c hc).2.2.2.2.2.2.2.2.2⟩⟩
  | ipv6 v6 =>
      have hne : renderHost (.ipv6 v6 : ValidHostDerivation uts.toASCII) ≠ "" := by
        simp only [renderHost, ValidHostDerivation.render]
        intro he
        have := congrArg String.toList he
        simp [String.toList_append] at this
      have hnwd : ¬ isWindowsDriveLetter ("[" ++ v6.render ++ "]") := by
        intro hwd
        unfold isWindowsDriveLetter isWindowsDriveLetterList at hwd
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
      simp only [renderHost, ValidHostDerivation.render, String.toList_append,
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
          simpa [renderOpaqueHost, ValidOpaqueHostDerivation.render, renderURLUnits] using congrArg String.toList he
        cases us with
        | nil => exact hne rfl
        | cons u _ =>
            cases u <;> simp [renderURLUnitsList, URLUnit.renderList] at hl
      have hchars : ∀ c ∈ (renderOpaqueHost (.units us hne hall)).toList,
          isC0OrSpace c = false ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '@' ∧
          c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']' := by
        intro c hc
        have hc' : c ∈ renderURLUnitsList us := by
          simpa [renderOpaqueHost, ValidOpaqueHostDerivation.render, renderURLUnits] using hc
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
      exact ⟨hne_str,
        fun c hc => ⟨(hchars c hc).1, (hchars c hc).2.1, (hchars c hc).2.2.1, (hchars c hc).2.2.2.1,
          (hchars c hc).2.2.2.2.1, (hchars c hc).2.2.2.2.2.1⟩,
        fun _ c hc => ⟨(hchars c hc).2.2.2.2.2.2.1, (hchars c hc).2.2.2.2.2.2.2.1,
          (hchars c hc).2.2.2.2.2.2.2.2⟩⟩
  | ipv6 v6 =>
      have hne_str : renderOpaqueHost (.ipv6 v6) ≠ "" := by
        simp only [renderOpaqueHost, ValidOpaqueHostDerivation.render]
        intro he
        have := congrArg String.toList he
        simp [String.toList_append] at this
      refine ⟨hne_str, fun c hc => ?_, fun hno => False.elim (hno ⟨v6, rfl⟩)⟩
      simp only [renderOpaqueHost, ValidOpaqueHostDerivation.render, String.toList_append,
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
    splitHostPort false (('[' :: v6.render.toList ++ [']']) ++ (p?.map (fun p => ':' :: p.renderList) |>.getD [])) =
      ('[' :: v6.render.toList ++ [']'], p?.map ValidURLPort.renderList) := by
  have hno : ∀ c ∈ v6.render.toList, c ≠ '[' ∧ c ≠ ']' := fun c hc =>
    let p := validIPv6Derivation_chars v6 c hc
    ⟨p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1⟩
  have hr : ('[' :: v6.render.toList ++ [']']) ++ (p?.map (fun p => ':' :: p.renderList) |>.getD []) =
      '[' :: (v6.render.toList ++ ']' :: (p?.map (fun p => ':' :: p.renderList) |>.getD [])) := by
    simp [List.append_assoc]
  rw [hr, splitHostPort_cons_noncolon _ (Or.inr (by decide))]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [splitHostPort_insideBrackets_true v6.render.toList _ hno]
  cases p? with
  | none => simp [splitHostPort_nil]
  | some p => simp [splitHostPort_false_colon]

private theorem splitHostPort_validHost {uts : UTS46} (h : ValidHostDerivation uts.toASCII)
    (p? : Option ValidURLPort) :
    splitHostPort false ((renderHost h).toList ++ (p?.map (fun p => ':' :: p.renderList) |>.getD [])) =
      ((renderHost h).toList, p?.map ValidURLPort.renderList) := by
  cases h with
  | ipv6 v6 =>
      simpa [renderHost, ValidHostDerivation.render, String.toList_append, List.append_assoc] using
        splitHostPort_ipv6 v6 p?
  | domain dom =>
      have hno := (validHost_props (.domain dom : ValidHostDerivation uts.toASCII)).2.2.2 (by rintro ⟨ps, he⟩; cases he)
      cases p? with
      | none => simpa using splitHostPort_none_of_no_colon false _ hno
      | some p => simpa using splitHostPort_colon_of_no_colon _ p.renderList hno
  | ipv4 v4 =>
      have hno := (validHost_props (.ipv4 v4 : ValidHostDerivation uts.toASCII)).2.2.2 (by rintro ⟨ps, he⟩; cases he)
      cases p? with
      | none => simpa using splitHostPort_none_of_no_colon false _ hno
      | some p => simpa using splitHostPort_colon_of_no_colon _ p.renderList hno

private theorem splitHostPort_validOpaqueHost (oh : ValidOpaqueHostDerivation)
    (p? : Option ValidURLPort) :
    splitHostPort false ((renderOpaqueHost oh).toList ++ (p?.map (fun p => ':' :: p.renderList) |>.getD [])) =
      ((renderOpaqueHost oh).toList, p?.map ValidURLPort.renderList) := by
  cases oh with
  | ipv6 v6 =>
      simpa [renderOpaqueHost, ValidOpaqueHostDerivation.render, String.toList_append, List.append_assoc] using
        splitHostPort_ipv6 v6 p?
  | units us hne hall =>
      have hno := (validOpaqueHost_props (.units us hne hall)).2.2 (by rintro ⟨ps, he⟩; cases he)
      cases p? with
      | none => simpa using splitHostPort_none_of_no_colon false _ hno
      | some p => simpa using splitHostPort_colon_of_no_colon _ p.renderList hno

private theorem validURLDerivation_no_c0OrSpace {uts : UTS46} {base : Option URLRecord}
    (d : ValidURLDerivation uts.toASCII base) :
    ∀ c ∈ d.renderList, isC0OrSpace c = false := by
  have hq : ∀ (q? : Option ValidURLQuery) c,
      c ∈ (match q? with | none => [] | some q => ['?'] ++ q.renderList) → isC0OrSpace c = false := by
    intro q? c hc
    cases q? with
    | none => simp at hc
    | some q =>
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with rfl | hqr
        · decide
        · exact (validURLUnits_list_chars q c hqr).1
  have hf : ∀ (f? : Option ValidURLFragment) c,
      c ∈ (match f? with | none => [] | some f => ['#'] ++ f.renderList) → isC0OrSpace c = false := by
    intro f? c hc
    cases f? with
    | none => simp at hc
    | some f =>
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with rfl | hfr
        · decide
        · exact (validURLUnits_list_chars f c hfr).1
  have hp : ∀ (p? : Option ValidURLPort) c,
      c ∈ (match p? with | none => [] | some p => [':'] ++ p.renderList) → isC0OrSpace c = false := by
    intro p? c hc
    cases p? with
    | none => simp at hc
    | some p =>
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with rfl | hpr
        · decide
        · exact (validURLPort_chars p c hpr).2.1
  have hpa : ∀ (pa? : Option ValidPathAbsolute) c,
      c ∈ (match pa? with | none => [] | some pa => pa.renderList) → isC0OrSpace c = false := by
    intro pa? c hc
    cases pa? with
    | none => simp at hc
    | some pa => exact ((validPathAbsolute_chars pa).2 c hc).1
  have hsrs : ∀ (sr : ValidSchemeRelativeSpecial uts.toASCII) c,
      c ∈ sr.renderList → isC0OrSpace c = false := by
    intro sr c hc
    simp only [ValidSchemeRelativeSpecial.renderList, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with (((rfl | rfl) | hh) | hpo) | hpa_c
    · decide
    · decide
    · exact ((validHost_props sr.host).2.2.1 c hh).1
    · exact hp sr.port c hpo
    · exact hpa sr.path c hpa_c
  have hsrf : ∀ (sr : ValidSchemeRelativeFile uts.toASCII) c,
      c ∈ sr.renderList → isC0OrSpace c = false := by
    intro sr c hc
    simp only [ValidSchemeRelativeFile.renderList, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl) | hbody
    · decide
    · decide
    · cases hb : sr.body with
      | empty => simp [ValidFileRelativeBody.renderList, hb] at hbody
      | pathOnly p =>
          rw [hb] at hbody
          exact ((validPathAbsolute_chars p).2 c hbody).1
      | hostPath h p? =>
          rw [hb] at hbody
          cases p? with
          | none => exact ((validHost_props h).2.2.1 c hbody).1
          | some p =>
              simp only [ValidFileRelativeBody.renderList, List.mem_append] at hbody
              rcases hbody with hh | hpc
              · exact ((validHost_props h).2.2.1 c hh).1
              · exact ((validPathAbsolute_chars p).2 c hpc).1
  have hsr : ∀ (sr : ValidSchemeRelative) c, c ∈ sr.renderList → isC0OrSpace c = false := by
    intro sr c hc
    simp only [ValidSchemeRelative.renderList, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | rfl) | hau) | hpc
    · decide
    · decide
    · cases hau_b : sr.hostPort with
      | empty => simp [hau_b, ValidOpaqueHostAndPort.renderList] at hau
      | hostPort oh p? =>
          rw [hau_b] at hau
          cases p? with
          | none => exact ((validOpaqueHost_props oh).2.1 c hau).1
          | some p =>
              simp only [ValidOpaqueHostAndPort.renderList, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hau
              rcases hau with (hoh | rfl) | hpr
              · exact ((validOpaqueHost_props oh).2.1 c hoh).1
              · decide
              · exact (validURLPort_chars p c hpr).2.1
    · exact hpa sr.path c hpc
  have isSchemeContChar_not_c0OrSpace : ∀ c, isASCII c = true →
      (isASCIIAlnum c || c == '+' || c == '-' || c == '.') = true → isC0OrSpace c = false := by
    intro c ha hsc
    have hle : c.toNat ≤ 0x7F := by simpa [isASCII] using ha
    have hfin : ∀ n : Fin 128,
        (isASCIIAlnum (Char.ofNat n.val) || Char.ofNat n.val == '+' ||
         Char.ofNat n.val == '-' || Char.ofNat n.val == '.') = true →
        isC0OrSpace (Char.ofNat n.val) = false := by decide
    have hc' : Char.ofNat c.toNat = c := Char.ofNat_toNat c
    simpa [hc'] using hfin ⟨c.toNat, by omega⟩ (by simpa [hc'] using hsc)
  intro c hc
  cases d with
  | absolute abs f? =>
      simp only [ValidURLDerivation.renderList, List.mem_append] at hc
      rcases hc with habs | hfc
      · simp only [ValidAbsoluteURL.renderList, List.mem_append] at habs
        rcases habs with hbd | hqc
        · cases hbd_c : abs.body with
          | special s _ body =>
              rw [hbd_c] at hbd
              simp only [ValidAbsoluteBody.renderList, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hbd
              rcases hbd with (hs | rfl) | hs
              · have hp := (isURLSchemeString_chars s.valid).2.2 c hs
                exact isSchemeContChar_not_c0OrSpace c hp.2.2.2.2.2 hp.1
              · decide
              · exact hsrs body c hs
          | file s _ body =>
              rw [hbd_c] at hbd
              simp only [ValidAbsoluteBody.renderList, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hbd
              rcases hbd with (hs | rfl) | hs
              · have hp := (isURLSchemeString_chars s.valid).2.2 c hs
                exact isSchemeContChar_not_c0OrSpace c hp.2.2.2.2.2 hp.1
              · decide
              · exact hsrf body c hs
          | nonSpecial s _ body =>
              rw [hbd_c] at hbd
              simp only [ValidAbsoluteBody.renderList, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hbd
              rcases hbd with (hs | rfl) | hnsb
              · have hp := (isURLSchemeString_chars s.valid).2.2 c hs
                exact isSchemeContChar_not_c0OrSpace c hp.2.2.2.2.2 hp.1
              · decide
              · cases body with
                | schemeRelative sr => exact hsr sr c hnsb
                | pathAbsNonAuth pa => exact ((validPathAbsoluteNonAuth_chars pa).2 c hnsb).1
                | opaquePath op => exact ((validOpaquePath_chars op).1 c hnsb).1
        · exact hq abs.query c hqc
      · exact hf f? c hfc
  | relative hBase rel =>
      cases rel with
      | opaqueBase _ frag =>
          simp only [ValidURLDerivation.renderList, ValidRelativeURLWithFragment.renderList,
            List.mem_append, List.mem_singleton] at hc
          rcases hc with rfl | hfr
          · decide
          · exact (validURLUnits_list_chars frag c hfr).1
      | normalBase _ rel f? =>
          simp only [ValidURLDerivation.renderList, ValidRelativeURLWithFragment.renderList,
            ValidRelativeURL.renderList, List.mem_append] at hc
          rcases hc with (hbd | hqc) | hfc
          · cases hrb : rel.body with
            | pathAbsNonAuth pa => rw [hrb] at hbd; exact ((validPathAbsoluteNonAuth_chars pa).2 c hbd).1
            | pathRelSchemeLess pr => rw [hrb] at hbd; exact ((validPathRelative_chars pr.path).2 c hbd).1
            | schemeRelativeSpecial _ _ sr => rw [hrb] at hbd; exact hsrs sr c hbd
            | schemeRelativeFile _ sr => rw [hrb] at hbd; exact hsrf sr c hbd
            | schemeRelativeNonSpecial _ sr => rw [hrb] at hbd; exact hsr sr c hbd
          · exact hq rel.query c hqc
          · exact hf f? c hfc

private theorem preprocessInputList_eq_self_of_valid {uts : UTS46} {base : Option URLRecord}
    (d : ValidURLDerivation uts.toASCII base) :
    preprocessInputList (renderURLGrammar d) true = (d.renderList, []) := by
  have herr : (preprocessInputList (renderURLGrammar d) true).2 = [] := by
    rw [preprocessInputList_errors_nil_iff]
    have hno := validURLDerivation_no_c0OrSpace d
    have hno' : ∀ c ∈ (renderURLGrammar d).toList, isC0OrSpace c = false := by
      intro c hc; exact hno c (by simpa [renderURLGrammar] using hc)
    refine ⟨fun h t hh ht => ?_, fun c hc => ?_⟩
    · exact ⟨hno' h (List.mem_of_head? hh), hno' t (List.mem_of_getLast? ht)⟩
    · cases htab : isASCIITabOrNewline c
      · rfl
      · have hc0 := isASCIITabOrNewline_imp_c0OrSpace htab
        rw [hno' c hc] at hc0; cases hc0
  have heq := preprocessInputList_eq_of_errors_nil (renderURLGrammar d) herr
  exact Prod.ext (by simpa [renderURLGrammar] using heq) herr

private theorem splitFirstChar_none_fst (p : Char → Bool) (cs pre : List Char)
    (h : splitFirstChar p cs = (pre, none)) : pre = cs := by
  induction cs generalizing pre with
  | nil => simp [splitFirstChar] at h; exact h
  | cons x xs ih =>
      simp only [splitFirstChar] at h
      cases hx : p x
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
        cases hsp : splitFirstChar p xs with
        | mk a b =>
            rw [hsp] at h
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rw [ih a hsp]
      · simp [hx] at h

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
            simp only [isASCIIAlpha, isASCIIUpperAlpha, isASCIILowerAlpha, Bool.or_eq_true,
              Bool.and_eq_true, decide_eq_true_eq] at ha; omega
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
                have hpeq := splitFirstChar_none_fst _ _ _ hsp
                rw [hpeq] at hsp
                have hnf := (splitFirstChar_eq_none_iff (fun c => !isSchemeContChar c) rest).mp hsp
                rcases hsuf with rfl | ⟨d, tail, rfl, hnc, hne⟩
                · simp [hsp]
                · have hsp2 : splitFirstChar (fun c => !isSchemeContChar c) (rest ++ d :: tail) =
                      (rest, some (d, tail)) := by
                    apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
                    exact ⟨rfl, by simp [hnc], fun x hx => hnf x hx⟩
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

private theorem startsWithSchemeColonList_eq_true_iff_scanSchemePrefixList_isSome (cs : List Char) :
    startsWithSchemeColonList cs = true ↔ (scanSchemePrefixList cs).isSome = true := by
  unfold startsWithSchemeColonList
  dsimp only
  constructor
  · intro h
    cases hsp : splitFirstChar (· == ':') cs with
    | mk pre tail? =>
        rw [hsp] at h
        cases tail? with
        | none => cases h
        | some p =>
            rcases p with ⟨d, after⟩
            have hfs := (splitFirstChar_eq_some_iff (· == ':') cs pre d after).mp hsp
            have hd : d = ':' := beq_iff_eq.mp hfs.2.1
            subst hd
            have hsch : isURLSchemeString (String.ofList pre) = true := h
            have hc := isURLSchemeString_chars hsch
            cases hpre : pre with
            | nil => simp [hpre] at hc
            | cons c0 rest =>
                have hc0 : isASCIIAlpha c0 = true := by simpa [hpre] using hc.2.1
                have hrest : ∀ x ∈ rest, isSchemeContChar x = true := fun x hx =>
                  (hc.2.2 x (by rw [hpre]; simp [hx])).1
                have hcs_eq : cs = (c0 :: rest) ++ ':' :: after := by
                  rw [hfs.1, hpre]
                have hsp2 : splitFirstChar (fun c => !isSchemeContChar c) (rest ++ ':' :: after) =
                    (rest, some (':', after)) := by
                  apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
                  exact ⟨rfl, rfl, fun x hx => by simp [hrest x hx]⟩
                rw [hcs_eq, List.cons_append, scanSchemePrefixList]
                simp [hc0, hsp2]
  · intro h
    cases hsc : scanSchemePrefixList cs with
    | none => rw [hsc] at h; cases h
    | some p =>
        rcases p with ⟨schemeStr, afterColon⟩
        cases cs with
        | nil => simp [scanSchemePrefixList] at hsc
        | cons c0 rest =>
            simp only [scanSchemePrefixList] at hsc
            by_cases ha : isASCIIAlpha c0
            · simp only [ha, ↓reduceIte] at hsc
              cases hsp : splitFirstChar (fun c => !isSchemeContChar c) rest with
              | mk tail tail? =>
                  rw [hsp] at hsc
                  cases tail? with
                  | none => simp at hsc
                  | some q =>
                      rcases q with ⟨d, ac⟩
                      by_cases hd : d = ':'
                      · subst hd
                        simp only [Option.some.injEq, Prod.mk.injEq] at hsc
                        rcases hsc with ⟨_, rfl⟩
                        have hfs := (splitFirstChar_eq_some_iff (fun c => !isSchemeContChar c) rest tail ':' ac).mp hsp
                        have hsch : isURLSchemeString (String.ofList (c0 :: tail)) = true := by
                          simp only [isURLSchemeString, String.toList_ofList, ha, Bool.true_and, List.all_eq_true]
                          intro x hx
                          have h1 := hfs.2.2 x hx
                          simp only [Bool.not_eq_false'] at h1
                          exact h1
                        have hno_c0 : c0 ≠ ':' := by
                          intro he; subst he; cases ha
                        have hno_tail : ∀ x ∈ c0 :: tail, (x == ':') = false := by
                          intro x hx
                          simp only [List.mem_cons] at hx
                          rcases hx with rfl | hxt
                          · exact beq_false_of_ne hno_c0
                          · have hn := hfs.2.2 x hxt
                            simp only [Bool.not_eq_false'] at hn
                            have hne : x ≠ ':' := fun he => by subst he; cases hn
                            exact beq_false_of_ne hne
                        have hsp2 : splitFirstChar (· == ':') (c0 :: rest) = (c0 :: tail, some (':', ac)) := by
                          apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
                          exact ⟨by simp [hfs.1], rfl, hno_tail⟩
                        rw [hsp2]
                        exact hsch
                      · exfalso
                        split at hsc
                        · next heq => exact hd (Prod.mk.inj (Option.some.inj (Prod.mk.inj heq).2)).1
                        · cases hsc
            · simp [ha] at hsc

private theorem startsWithSchemeColonList_eq_false_iff_scanSchemePrefixList_none (cs : List Char) :
    startsWithSchemeColonList cs = false ↔ scanSchemePrefixList cs = none := by
  have h := startsWithSchemeColonList_eq_true_iff_scanSchemePrefixList_isSome cs
  cases hs : startsWithSchemeColonList cs <;> cases hsc : scanSchemePrefixList cs <;> simp_all

private theorem startsWithWindowsDriveLetter_false_of_pathRelativeSchemeLess
    (pr : ValidPathRelativeSchemeLess) :
    startsWithWindowsDriveLetterList pr.path.renderList = false := by
  by_cases hwd : startsWithWindowsDriveLetterList pr.path.renderList = true
  · exfalso
    have hno_pipe : '|' ∉ pr.path.renderList := fun hm =>
      (validPathRelative_chars pr.path).2 '|' hm |>.2.2.2.2 rfl
    unfold startsWithWindowsDriveLetterList at hwd
    cases hrl : pr.path.renderList with
    | nil => simp [hrl] at hwd
    | cons c1 rest1 =>
        cases rest1 with
        | nil => simp [hrl] at hwd
        | cons c2 rest2 =>
            rw [hrl] at hwd
            cases rest2 with
            | nil =>
                simp only [isWindowsDriveLetterList, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwd
                rcases hwd.2 with rfl | rfl
                · have hnsc := pr.notSchemeColon
                  simp only [Bool.not_eq_true', startsWithSchemeColon, ValidPathRelative.render,
                    String.toList_ofList, hrl] at hnsc
                  have hne_col : c1 ≠ ':' := fun he => by subst he; cases hwd.1
                  have hs1 : startsWithSchemeColonList [c1, ':'] = true := by
                    simp [startsWithSchemeColonList, splitFirstChar, beq_false_of_ne hne_col,
                      isURLSchemeString, hwd.1]
                  rw [hs1] at hnsc
                  cases hnsc
                · exact hno_pipe (by rw [hrl]; simp)
            | cons c3 rest3 =>
                simp only [isWindowsDriveLetterList, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwd
                rcases hwd.1.2 with rfl | rfl
                · have hnsc := pr.notSchemeColon
                  simp only [Bool.not_eq_true', startsWithSchemeColon, ValidPathRelative.render,
                    String.toList_ofList, hrl] at hnsc
                  have hne_col : c1 ≠ ':' := fun he => by subst he; cases hwd.1.1
                  have hs1 : startsWithSchemeColonList (c1 :: ':' :: c3 :: rest3) = true := by
                    simp [startsWithSchemeColonList, splitFirstChar, beq_false_of_ne hne_col,
                      isURLSchemeString, hwd.1.1]
                  rw [hs1] at hnsc
                  cases hnsc
                · exact hno_pipe (by rw [hrl]; simp)
  · exact Bool.eq_false_iff.mpr hwd

/-! ## Section 2: Unambiguity (`ValidURLDerivation.unambiguous`) -/

private theorem list_map_renderList_injective {l₁ l₂ : List ValidURLPathSegment}
    (h : l₁.map (·.renderList) = l₂.map (·.renderList)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a₁ t₁ ih =>
      cases l₂ with
      | nil => simp at h
      | cons a₂ t₂ =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [validURLPathSegment_renderList_injective h.1, ih h.2]

private theorem validPathAbsolute_renderList_injective {p₁ p₂ : ValidPathAbsolute}
    (h : p₁.renderList = p₂.renderList) : p₁ = p₂ := by
  rw [validPathAbsolute_renderList_eq p₁, validPathAbsolute_renderList_eq p₂, List.cons.injEq] at h
  have hsegs_list : p₁.segs.map (·.renderList) = p₂.segs.map (·.renderList) := by
    apply intercalate_injective '/'
    · simp [p₁.nonempty]
    · simp [p₂.nonempty]
    · intro seg hseg hm
      rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      exact (validURLPathSegment_list_chars s '/' hm).2.1 rfl
    · intro seg hseg hm
      rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      exact (validURLPathSegment_list_chars s '/' hm).2.1 rfl
    · exact h.2
  have hsegs := list_map_renderList_injective hsegs_list
  cases p₁; cases p₂; simp only at hsegs; subst hsegs; rfl

private theorem validPathRelative_renderList_injective {p₁ p₂ : ValidPathRelative}
    (h : p₁.renderList = p₂.renderList) : p₁ = p₂ := by
  have hlist : List.intercalate ['/'] (p₁.segs.map (·.renderList)) =
      List.intercalate ['/'] (p₂.segs.map (·.renderList)) := h
  have hsegs_list : p₁.segs.map (·.renderList) = p₂.segs.map (·.renderList) := by
    apply intercalate_injective '/'
    · simp [p₁.nonempty]
    · simp [p₂.nonempty]
    · intro seg hseg hm
      rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      exact (validURLPathSegment_list_chars s '/' hm).2.1 rfl
    · intro seg hseg hm
      rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      exact (validURLPathSegment_list_chars s '/' hm).2.1 rfl
    · exact hlist
  have hsegs := list_map_renderList_injective hsegs_list
  cases p₁; cases p₂; simp only at hsegs; subst hsegs; rfl

private theorem validPathAbsolute_opt_injective {p₁ p₂ : Option ValidPathAbsolute}
    (h : (p₁.map (·.renderList) |>.getD []) = (p₂.map (·.renderList) |>.getD [])) :
    p₁ = p₂ := by
  cases p₁ with
  | none =>
      cases p₂ with
      | none => rfl
      | some p =>
          exfalso
          have hhead := (validPathAbsolute_chars p).1
          have hemp : p.renderList = [] := by simpa using h.symm
          rw [hemp] at hhead
          cases hhead
  | some p1 =>
      cases p₂ with
      | none =>
          exfalso
          have hhead := (validPathAbsolute_chars p1).1
          have hemp : p1.renderList = [] := by simpa using h
          rw [hemp] at hhead
          cases hhead
      | some p2 => exact congrArg some (validPathAbsolute_renderList_injective (by simpa using h))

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
              have haeq := splitFirstChar_none_fst _ _ _ hsp
              subst haeq
              rfl
          | some p =>
              have hs := (splitFirstChar_eq_some_iff (· == sep) pre a p.1 p.2).mp hsp
              have hbad := hpr p.1 (by rw [hs.1]; simp)
              rw [hs.2.1] at hbad; cases hbad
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
            ⟨rfl, beq_self_eq_true sep, fun x hx => beq_false_of_ne (hpre x hx)⟩

private theorem split_slash_host_port_path {h₁ h₂ : List Char} {p₁? p₂? : Option ValidPathAbsolute}
    (hh₁ : ∀ c ∈ h₁, c ≠ '/') (hh₂ : ∀ c ∈ h₂, c ≠ '/')
    (hEq : h₁ ++ (p₁?.map (·.renderList) |>.getD []) = h₂ ++ (p₂?.map (·.renderList) |>.getD [])) :
    h₁ = h₂ ∧ p₁? = p₂? := by
  have hs1 := splitFirstChar_opt_sep '/' (fun p : ValidPathAbsolute => p.renderList) h₁ p₁? hh₁ (fun p => (validPathAbsolute_chars p).1)
  have hs2 := splitFirstChar_opt_sep '/' (fun p : ValidPathAbsolute => p.renderList) h₂ p₂? hh₂ (fun p => (validPathAbsolute_chars p).1)
  rw [hEq, hs2] at hs1
  have hh := (Prod.mk.inj hs1).1.symm
  have hpeq : (p₁?.map (·.renderList) |>.getD []) = (p₂?.map (·.renderList) |>.getD []) := by
    rw [hh] at hEq
    exact List.append_cancel_left hEq
  exact ⟨hh, validPathAbsolute_opt_injective hpeq⟩

private theorem validSchemeRelativeSpecial_renderList_eq {toASCII : ToASCIIFn}
    (u : ValidSchemeRelativeSpecial toASCII) :
    u.renderList = ['/', '/'] ++ u.host.render.toList ++
      (u.port.map (fun p => ':' :: p.renderList) |>.getD []) ++
      (u.path.map (·.renderList) |>.getD []) := by
  cases hp : u.port <;> cases hpa : u.path <;> simp [ValidSchemeRelativeSpecial.renderList, hp, hpa]

private theorem validSchemeRelativeSpecial_renderList_injective {uts : UTS46}
    {d₁ d₂ : ValidSchemeRelativeSpecial uts.toASCII} (h : d₁.renderList = d₂.renderList) : d₁ = d₂ := by
  have hlist : ((renderHost d₁.host).toList ++ (d₁.port.map (fun p => ':' :: p.renderList) |>.getD [])) ++
      (d₁.path.map (·.renderList) |>.getD []) =
      ((renderHost d₂.host).toList ++ (d₂.port.map (fun p => ':' :: p.renderList) |>.getD [])) ++
      (d₂.path.map (·.renderList) |>.getD []) := by
    rw [validSchemeRelativeSpecial_renderList_eq d₁, validSchemeRelativeSpecial_renderList_eq d₂] at h
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and, List.append_assoc] at h
    simpa [renderHost, List.append_assoc] using h
  have hnoslash : ∀ (sr : ValidSchemeRelativeSpecial uts.toASCII) c,
      c ∈ (renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []) → c ≠ '/' := by
    intro sr c hc
    rcases List.mem_append.mp hc with hh | hp
    · exact ((validHost_props sr.host).2.2.1 c hh).2.1
    · cases hp? : sr.port with
      | none => simp [hp?] at hp
      | some p =>
          simp only [hp?, Option.map_some, Option.getD_some, List.mem_cons] at hp
          rcases hp with rfl | hpm
          · decide
          · exact (validURLPort_chars p c hpm).2.2.1
  rcases split_slash_host_port_path (hnoslash d₁) (hnoslash d₂) hlist with ⟨hhp, hpath⟩
  have hsp1 := splitHostPort_validHost d₁.host d₁.port
  have hsp2 := splitHostPort_validHost d₂.host d₂.port
  rw [hhp, hsp2] at hsp1
  have hf := Prod.mk.inj hsp1
  have hhost := hostGrammar_unique uts (string_ext_list hf.1.symm)
  have hport : d₁.port = d₂.port := by
    have h2 := hf.2
    cases p1 : d₁.port <;> cases p2 : d₂.port <;> simp [p1, p2] at h2 ⊢
    rename_i u1 u2
    exact ValidURLPort.renderList_injective h2.symm
  cases d₁; cases d₂; simp only at hhost hport hpath; subst hhost; subst hport; subst hpath; rfl

private theorem validOpaqueHostAndPort_renderList_injective {a₁ a₂ : ValidOpaqueHostAndPort}
    (h : a₁.renderList = a₂.renderList) : a₁ = a₂ := by
  cases a₁ with
  | empty =>
      cases a₂ with
      | empty => rfl
      | hostPort oh p? =>
          exfalso
          have hne := (validOpaqueHost_props oh).1
          simp only [ValidOpaqueHostAndPort.renderList] at h
          cases p? with
          | none => exact hne (string_ext_list (by simpa using h.symm))
          | some p => exact hne (string_ext_list (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h.symm).1).1)
  | hostPort oh1 p1? =>
      cases a₂ with
      | empty =>
          exfalso
          have hne := (validOpaqueHost_props oh1).1
          simp only [ValidOpaqueHostAndPort.renderList] at h
          cases p1? with
          | none => exact hne (string_ext_list (by simpa using h))
          | some p => exact hne (string_ext_list (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1)
      | hostPort oh2 p2? =>
          have h1 : ∀ (oh : ValidOpaqueHostDerivation) (p? : Option ValidURLPort),
              (ValidOpaqueHostAndPort.hostPort oh p?).renderList =
              (renderOpaqueHost oh).toList ++ (p?.map (fun p => ':' :: p.renderList) |>.getD []) := by
            intro oh p?
            cases p? <;> simp [ValidOpaqueHostAndPort.renderList]
          rw [h1, h1] at h
          have hsp1 := splitHostPort_validOpaqueHost oh1 p1?
          have hsp2 := splitHostPort_validOpaqueHost oh2 p2?
          rw [h, hsp2] at hsp1
          have hf := Prod.mk.inj hsp1
          have hoh := opaqueHostGrammar_unique (string_ext_list hf.1.symm)
          have hp : p1? = p2? := by
            have h2 := hf.2
            cases p1 : p1? <;> cases p2 : p2? <;> simp [p1, p2] at h2 ⊢
            rename_i u1 u2
            exact ValidURLPort.renderList_injective h2.symm
          subst hoh; subst hp; rfl

private theorem validSchemeRelative_renderList_eq (u : ValidSchemeRelative) :
    u.renderList = ['/', '/'] ++ u.hostPort.renderList ++ (u.path.map (·.renderList) |>.getD []) := by
  cases hpa : u.path <;> simp [ValidSchemeRelative.renderList, hpa]

private theorem validSchemeRelative_renderList_injective {d₁ d₂ : ValidSchemeRelative}
    (h : d₁.renderList = d₂.renderList) : d₁ = d₂ := by
  have ha_ns : ∀ (a : ValidOpaqueHostAndPort) c, c ∈ a.renderList → c ≠ '/' := by
    intro a c hc
    cases a with
    | empty => simp [ValidOpaqueHostAndPort.renderList] at hc
    | hostPort oh p? =>
        cases p? with
        | none => exact ((validOpaqueHost_props oh).2.1 c hc).2.1
        | some p =>
            simp only [ValidOpaqueHostAndPort.renderList, List.mem_append, List.mem_cons,
              List.not_mem_nil, or_false] at hc
            rcases hc with (hoh | rfl) | hpr
            · exact ((validOpaqueHost_props oh).2.1 c hoh).2.1
            · decide
            · exact (validURLPort_chars p c hpr).2.2.1
  rw [validSchemeRelative_renderList_eq d₁, validSchemeRelative_renderList_eq d₂] at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  rcases split_slash_host_port_path (ha_ns d₁.hostPort) (ha_ns d₂.hostPort) h with ⟨hau, hpa⟩
  have hau' := validOpaqueHostAndPort_renderList_injective hau
  cases d₁; cases d₂; simp only at hau' hpa; subst hau'; subst hpa; rfl

private theorem validSchemeRelativeFile_renderList_injective {uts : UTS46}
    {d₁ d₂ : ValidSchemeRelativeFile uts.toASCII} (h : d₁.renderList = d₂.renderList) : d₁ = d₂ := by
  simp only [ValidSchemeRelativeFile.renderList, List.cons_append, List.nil_append,
    List.cons.injEq, true_and] at h
  have host_head_ne_slash : ∀ (hv : ValidHostDerivation uts.toASCII),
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
          rw [hb1, hb2] at h
          dsimp only [ValidFileRelativeBody.renderList] at h
          have := (validPathAbsolute_chars p).1
          rw [← h] at this; cases this
      | hostPath hv p? =>
          rw [hb1, hb2] at h
          have hne := (host_head_ne_slash hv).1
          cases p? with
          | none => exact False.elim (hne (by simpa [ValidFileRelativeBody.renderList] using h.symm))
          | some p => exact False.elim (hne (List.append_eq_nil_iff.mp (by simpa [ValidFileRelativeBody.renderList] using h.symm)).1)
  | pathOnly p1 =>
      cases hb2 : d₂.body with
      | empty =>
          rw [hb1, hb2] at h
          dsimp only [ValidFileRelativeBody.renderList] at h
          have := (validPathAbsolute_chars p1).1
          rw [h] at this; cases this
      | pathOnly p2 =>
          rw [hb1, hb2] at h
          have hp := validPathAbsolute_renderList_injective h
          cases d₁; cases d₂; simp_all
      | hostPath hv p? =>
          rw [hb1, hb2] at h
          exfalso
          have hhead1 := (validPathAbsolute_chars p1).1
          have hhead2 := (host_head_ne_slash hv).2
          cases hl : (renderHost hv).toList with
          | nil => exact (host_head_ne_slash hv).1 hl
          | cons c0 rest =>
              apply hhead2
              rw [hl]
              cases p? with
              | none =>
                  have hh : p1.renderList = c0 :: rest := by
                    simpa [ValidFileRelativeBody.renderList, hl] using h
                  rw [← hh]; exact hhead1
              | some p =>
                  have hh : p1.renderList = (c0 :: rest) ++ p.renderList := by
                    simpa [ValidFileRelativeBody.renderList, hl] using h
                  rw [hh, List.cons_append] at hhead1
                  simp only [List.head?_cons] at hhead1 ⊢
                  exact hhead1
  | hostPath hv1 p1? =>
      cases hb2 : d₂.body with
      | empty =>
          rw [hb1, hb2] at h
          have hne := (host_head_ne_slash hv1).1
          cases p1? with
          | none => exact False.elim (hne (by simpa [ValidFileRelativeBody.renderList] using h))
          | some p => exact False.elim (hne (List.append_eq_nil_iff.mp (by simpa [ValidFileRelativeBody.renderList] using h)).1)
      | pathOnly p2 =>
          rw [hb1, hb2] at h
          exfalso
          have hhead2 := (validPathAbsolute_chars p2).1
          have hhead1 := (host_head_ne_slash hv1).2
          cases hl : (renderHost hv1).toList with
          | nil => exact (host_head_ne_slash hv1).1 hl
          | cons c0 rest =>
              apply hhead1
              rw [hl]
              cases p1? with
              | none =>
                  have hh : (c0 :: rest) = p2.renderList := by
                    simpa [ValidFileRelativeBody.renderList, hl] using h
                  rw [hh]; exact hhead2
              | some p =>
                  have hh : (c0 :: rest) ++ p.renderList = p2.renderList := by
                    simpa [ValidFileRelativeBody.renderList, hl] using h
                  rw [← hh] at hhead2
                  simpa using hhead2
      | hostPath hv2 p2? =>
          rw [hb1, hb2] at h
          have h2 : ∀ (hv : ValidHostDerivation uts.toASCII) (x? : Option ValidPathAbsolute),
              (ValidFileRelativeBody.hostPath hv x?).renderList =
              (renderHost hv).toList ++ (x?.map (·.renderList) |>.getD []) := by
            intro hv x?; cases x? <;> simp [ValidFileRelativeBody.renderList]
          rw [h2, h2] at h
          rcases split_slash_host_port_path
            (fun c hm => ((validHost_props hv1).2.2.1 c hm).2.1)
            (fun c hm => ((validHost_props hv2).2.2.1 c hm).2.1) h with ⟨hh, hp⟩
          have hh' := hostGrammar_unique uts (string_ext_list hh)
          cases d₁; cases d₂; simp_all

private theorem validNonSpecialBody_renderList_injective {b₁ b₂ : ValidNonSpecialBody}
    (h : b₁.renderList = b₂.renderList) : b₁ = b₂ := by
  cases b₁ with
  | schemeRelative sr1 =>
      cases b₂ with
      | schemeRelative sr2 => exact congrArg ValidNonSpecialBody.schemeRelative (validSchemeRelative_renderList_injective h)
      | pathAbsNonAuth pa2 =>
          exfalso
          rcases (validPathAbsoluteNonAuth_chars pa2).1 with ⟨rest, hpa, hns⟩
          simp only [ValidNonSpecialBody.renderList, ValidSchemeRelative.renderList,
            List.cons_append, List.nil_append] at h
          rw [hpa, List.cons.injEq] at h
          exact hns (by rw [← h.2]; simp)
      | opaquePath op2 =>
          exfalso
          have hns := (validOpaquePath_chars op2).2
          simp only [ValidNonSpecialBody.renderList, ValidSchemeRelative.renderList,
            List.cons_append, List.nil_append] at h
          exact hns (by rw [← h]; simp)
  | pathAbsNonAuth pa1 =>
      cases b₂ with
      | schemeRelative sr2 =>
          exfalso
          rcases (validPathAbsoluteNonAuth_chars pa1).1 with ⟨rest, hpa, hns⟩
          simp only [ValidNonSpecialBody.renderList, ValidSchemeRelative.renderList,
            List.cons_append, List.nil_append] at h
          rw [hpa, List.cons.injEq] at h
          exact hns (by rw [h.2]; simp)
      | pathAbsNonAuth pa2 =>
          have hp := validPathAbsolute_renderList_injective h
          cases pa1; cases pa2; simp only at hp; subst hp; rfl
      | opaquePath op2 =>
          exfalso
          have h1 := (validPathAbsolute_chars pa1.path).1
          have h2 := (validOpaquePath_chars op2).2
          have hpa_eq : pa1.path.renderList = op2.renderList := h
          rw [hpa_eq] at h1
          exact h2 h1
  | opaquePath op1 =>
      cases b₂ with
      | schemeRelative sr2 =>
          exfalso
          have hns := (validOpaquePath_chars op1).2
          simp only [ValidNonSpecialBody.renderList, ValidSchemeRelative.renderList,
            List.cons_append, List.nil_append] at h
          exact hns (by rw [h]; simp)
      | pathAbsNonAuth pa2 =>
          exfalso
          have h1 := (validPathAbsolute_chars pa2.path).1
          have h2 := (validOpaquePath_chars op1).2
          have hpa_eq : pa2.path.renderList = op1.renderList := h.symm
          rw [hpa_eq] at h1
          exact h2 h1
      | opaquePath op2 =>
          have hb := validURLUnits_renderList_injective h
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

private theorem opt_query_renderList_eq (q? : Option ValidURLQuery) :
    (match q? with | none => [] | some q => ['?'] ++ q.renderList) =
      (q?.map (fun q => '?' :: q.renderList) |>.getD []) := by
  cases q? <;> rfl

private theorem opt_frag_renderList_eq (f? : Option ValidURLFragment) :
    (match f? with | none => [] | some f => ['#'] ++ f.renderList) =
      (f?.map (fun f => '#' :: f.renderList) |>.getD []) := by
  cases f? <;> rfl

private theorem validAbsoluteBody_no_hash_q {uts : UTS46} (body : ValidAbsoluteBody uts.toASCII) :
    ∀ c ∈ body.renderList, c ≠ '#' := by
  have hno_p : ∀ (p? : Option ValidURLPort) c,
      c ∈ (match p? with | none => [] | some p => [':'] ++ p.renderList) → c ≠ '#' := by
    intro p? c hpm
    cases p? with
    | none => simp at hpm
    | some p =>
        simp only [List.mem_append, List.mem_singleton] at hpm
        rcases hpm with rfl | hr
        · decide
        · exact (validURLPort_chars p c hr).2.2.2.2.2
  have hno_pa : ∀ (pa? : Option ValidPathAbsolute) c,
      c ∈ (match pa? with | none => [] | some pa => pa.renderList) → c ≠ '#' := by
    intro pa? c hpm
    cases pa? with
    | none => simp at hpm
    | some pa => exact ((validPathAbsolute_chars pa).2 c hpm).2.2.2
  intro c hc
  cases body with
  | special s _ b =>
      simp only [ValidAbsoluteBody.renderList, ValidSchemeRelativeSpecial.renderList,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (hs | rfl) | (((rfl | rfl) | hh) | hpo) | hpa
      · exact ((isURLSchemeString_chars s.valid).2.2 c hs).2.2.2.2.1
      · decide
      · decide
      · decide
      · exact ((validHost_props b.host).2.2.1 c hh).2.2.2.2.1
      · exact hno_p b.port c hpo
      · exact hno_pa b.path c hpa
  | file s _ b =>
      simp only [ValidAbsoluteBody.renderList, ValidSchemeRelativeFile.renderList,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (hs | rfl) | ((rfl | rfl) | hbd)
      · exact ((isURLSchemeString_chars s.valid).2.2 c hs).2.2.2.2.1
      · decide
      · decide
      · decide
      · cases hb : b.body with
        | empty => simp [ValidFileRelativeBody.renderList, hb] at hbd
        | pathOnly p => rw [hb] at hbd; exact ((validPathAbsolute_chars p).2 c hbd).2.2.2
        | hostPath hv p? =>
            rw [hb] at hbd
            cases p? with
            | none => exact ((validHost_props hv).2.2.1 c hbd).2.2.2.2.1
            | some p =>
                simp only [ValidFileRelativeBody.renderList, List.mem_append] at hbd
                rcases hbd with hh | hpa
                · exact ((validHost_props hv).2.2.1 c hh).2.2.2.2.1
                · exact ((validPathAbsolute_chars p).2 c hpa).2.2.2
  | nonSpecial s _ b =>
      simp only [ValidAbsoluteBody.renderList, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with (hs | rfl) | hbd
      · exact ((isURLSchemeString_chars s.valid).2.2 c hs).2.2.2.2.1
      · decide
      · cases b with
        | schemeRelative sr =>
            simp only [ValidNonSpecialBody.renderList, ValidSchemeRelative.renderList,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbd
            rcases hbd with ((rfl | rfl) | hau) | hpa
            · decide
            · decide
            · cases hau_b : sr.hostPort with
              | empty => simp [hau_b, ValidOpaqueHostAndPort.renderList] at hau
              | hostPort oh p? =>
                  rw [hau_b] at hau
                  cases p? with
                  | none => exact ((validOpaqueHost_props oh).2.1 c hau).2.2.2.2.1
                  | some p =>
                      simp only [ValidOpaqueHostAndPort.renderList, List.mem_append, List.mem_cons,
                        List.not_mem_nil, or_false] at hau
                      rcases hau with (hoh | rfl) | hpr
                      · exact ((validOpaqueHost_props oh).2.1 c hoh).2.2.2.2.1
                      · decide
                      · exact (validURLPort_chars p c hpr).2.2.2.2.2
            · exact hno_pa sr.path c hpa
        | pathAbsNonAuth pa => exact ((validPathAbsoluteNonAuth_chars pa).2 c hbd).2.2.2
        | opaquePath op => exact ((validOpaquePath_chars op).1 c hbd).2.2.2.1

private theorem validAbsoluteURL_no_hash {uts : UTS46} (abs : ValidAbsoluteURL uts.toASCII) :
    ∀ c ∈ abs.renderList, c ≠ '#' := by
  intro c hc
  simp only [ValidAbsoluteURL.renderList, List.mem_append] at hc
  rcases hc with hb | hq
  · exact validAbsoluteBody_no_hash_q abs.body c hb
  · cases hq? : abs.query with
    | none => simp [hq?] at hq
    | some q =>
        rw [hq?] at hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with rfl | hr
        · decide
        · exact (validURLUnits_list_chars q c hr).2.2.1

private theorem validRelativeBody_no_hash_q {uts : UTS46} {base : URLRecord}
    (body : ValidRelativeBody uts.toASCII base) :
    ∀ c ∈ body.renderList, c ≠ '?' ∧ c ≠ '#' := by
  have hno_p : ∀ (p? : Option ValidURLPort) c,
      c ∈ (match p? with | none => [] | some p => [':'] ++ p.renderList) → c ≠ '?' ∧ c ≠ '#' := by
    intro p? c hpm
    cases p? with
    | none => simp at hpm
    | some p =>
        simp only [List.mem_append, List.mem_singleton] at hpm
        rcases hpm with rfl | hr
        · decide
        · have hp := validURLPort_chars p c hr
          exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hno_pa : ∀ (pa? : Option ValidPathAbsolute) c,
      c ∈ (match pa? with | none => [] | some pa => pa.renderList) → c ≠ '?' ∧ c ≠ '#' := by
    intro pa? c hpm
    cases pa? with
    | none => simp at hpm
    | some pa =>
        have hp := (validPathAbsolute_chars pa).2 c hpm
        exact ⟨hp.2.2.1, hp.2.2.2⟩
  intro c hc
  cases body with
  | pathAbsNonAuth pa =>
      have hp := (validPathAbsoluteNonAuth_chars pa).2 c hc
      exact ⟨hp.2.2.1, hp.2.2.2⟩
  | pathRelSchemeLess pr =>
      have hp := (validPathRelative_chars pr.path).2 c hc
      exact ⟨hp.2.2.1, hp.2.2.2.1⟩
  | schemeRelativeSpecial _ _ sr =>
      simp only [ValidRelativeBody.renderList, ValidSchemeRelativeSpecial.renderList,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (((rfl | rfl) | hh) | hpo) | hpa
      · decide
      · decide
      · have hp := (validHost_props sr.host).2.2.1 c hh
        exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
      · exact hno_p sr.port c hpo
      · exact hno_pa sr.path c hpa
  | schemeRelativeFile _ sr =>
      simp only [ValidRelativeBody.renderList, ValidSchemeRelativeFile.renderList,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | rfl) | hbd
      · decide
      · decide
      · cases hb : sr.body with
        | empty => simp [ValidFileRelativeBody.renderList, hb] at hbd
        | pathOnly p =>
            rw [hb] at hbd
            have hp := (validPathAbsolute_chars p).2 c hbd
            exact ⟨hp.2.2.1, hp.2.2.2⟩
        | hostPath hv p? =>
            rw [hb] at hbd
            cases p? with
            | none =>
                have hp := (validHost_props hv).2.2.1 c hbd
                exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
            | some p =>
                simp only [ValidFileRelativeBody.renderList, List.mem_append] at hbd
                rcases hbd with hh | hpa
                · have hp := (validHost_props hv).2.2.1 c hh
                  exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
                · exact hno_pa (some p) c (by simpa using hpa)
  | schemeRelativeNonSpecial _ sr =>
      simp only [ValidRelativeBody.renderList, ValidSchemeRelative.renderList,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with ((rfl | rfl) | hau) | hpa
      · decide
      · decide
      · cases hau_b : sr.hostPort with
        | empty => simp [hau_b, ValidOpaqueHostAndPort.renderList] at hau
        | hostPort oh p? =>
            rw [hau_b] at hau
            cases p? with
            | none =>
                have hp := (validOpaqueHost_props oh).2.1 c hau
                exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
            | some p =>
                simp only [ValidOpaqueHostAndPort.renderList, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false] at hau
                rcases hau with (hoh | rfl) | hpr
                · have hp := (validOpaqueHost_props oh).2.1 c hoh
                  exact ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
                · decide
                · have hp := validURLPort_chars p c hpr
                  exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩
      · exact hno_pa sr.path c hpa

private def absBodyScheme {toASCII : ToASCIIFn} : ValidAbsoluteBody toASCII → ValidURLScheme
  | .special s .. => s
  | .file s .. => s
  | .nonSpecial s .. => s

private def absBodyPartList {toASCII : ToASCIIFn} : ValidAbsoluteBody toASCII → List Char
  | .special _ _ b => b.renderList
  | .file _ _ b => b.renderList
  | .nonSpecial _ _ b => b.renderList

private theorem validAbsoluteBody_part_no_q {uts : UTS46} (b : ValidAbsoluteBody uts.toASCII) :
    ∀ c ∈ absBodyPartList b, c ≠ '?' := by
  have hno_p : ∀ (p? : Option ValidURLPort) c,
      c ∈ (match p? with | none => [] | some p => [':'] ++ p.renderList) → c ≠ '?' := by
    intro p? c hpm
    cases p? with
    | none => simp at hpm
    | some p =>
        simp only [List.mem_append, List.mem_singleton] at hpm
        rcases hpm with rfl | hr
        · decide
        · exact (validURLPort_chars p c hr).2.2.2.2.1
  have hno_pa : ∀ (pa? : Option ValidPathAbsolute) c,
      c ∈ (match pa? with | none => [] | some pa => pa.renderList) → c ≠ '?' := by
    intro pa? c hpm
    cases pa? with
    | none => simp at hpm
    | some pa => exact ((validPathAbsolute_chars pa).2 c hpm).2.2.1
  intro c hc
  cases b with
  | special _ _ body =>
      simp only [absBodyPartList, ValidSchemeRelativeSpecial.renderList, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (((rfl | rfl) | hh) | hpo) | hpa
      · decide
      · decide
      · exact ((validHost_props body.host).2.2.1 c hh).2.2.2.1
      · exact hno_p body.port c hpo
      · exact hno_pa body.path c hpa
  | file _ _ body =>
      simp only [absBodyPartList, ValidSchemeRelativeFile.renderList, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | rfl) | hbd
      · decide
      · decide
      · cases hb : body.body with
        | empty => simp [ValidFileRelativeBody.renderList, hb] at hbd
        | pathOnly p => rw [hb] at hbd; exact ((validPathAbsolute_chars p).2 c hbd).2.2.1
        | hostPath hv p? =>
            rw [hb] at hbd
            cases p? with
            | none => exact ((validHost_props hv).2.2.1 c hbd).2.2.2.1
            | some p =>
                simp only [ValidFileRelativeBody.renderList, List.mem_append] at hbd
                rcases hbd with hh | hpa
                · exact ((validHost_props hv).2.2.1 c hh).2.2.2.1
                · exact ((validPathAbsolute_chars p).2 c hpa).2.2.1
  | nonSpecial _ _ body =>
      cases body with
      | schemeRelative sr =>
          simp only [absBodyPartList, ValidNonSpecialBody.renderList, ValidSchemeRelative.renderList,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with ((rfl | rfl) | hau) | hpa
          · decide
          · decide
          · cases hau_b : sr.hostPort with
            | empty => simp [hau_b, ValidOpaqueHostAndPort.renderList] at hau
            | hostPort oh p? =>
                rw [hau_b] at hau
                cases p? with
                | none => exact ((validOpaqueHost_props oh).2.1 c hau).2.2.2.1
                | some p =>
                    simp only [ValidOpaqueHostAndPort.renderList, List.mem_append, List.mem_cons,
                      List.not_mem_nil, or_false] at hau
                    rcases hau with (hoh | rfl) | hpr
                    · exact ((validOpaqueHost_props oh).2.1 c hoh).2.2.2.1
                    · decide
                    · exact (validURLPort_chars p c hpr).2.2.2.2.1
          · exact hno_pa sr.path c hpa
      | pathAbsNonAuth pa => exact ((validPathAbsoluteNonAuth_chars pa).2 c hc).2.2.1
      | opaquePath op => exact ((validOpaquePath_chars op).1 c hc).2.2.1

private theorem validAbsoluteBody_renderList_eq {toASCII : ToASCIIFn} (b : ValidAbsoluteBody toASCII) :
    b.renderList = (absBodyScheme b).scheme.toList ++ ':' :: absBodyPartList b := by
  cases b <;> simp [ValidAbsoluteBody.renderList, absBodyScheme, absBodyPartList]

private theorem validAbsoluteBody_renderList_injective {uts : UTS46}
    {b₁ b₂ : ValidAbsoluteBody uts.toASCII} (h : b₁.renderList = b₂.renderList) : b₁ = b₂ := by
  have scheme_split : ∀ (b : ValidAbsoluteBody uts.toASCII),
      splitFirstChar (· == ':') b.renderList =
        ((absBodyScheme b).scheme.toList, some (':', absBodyPartList b)) := by
    intro b
    rw [validAbsoluteBody_renderList_eq]
    have hns : ∀ c ∈ (absBodyScheme b).scheme.toList, c ≠ ':' :=
      fun c hc => ((isURLSchemeString_chars (absBodyScheme b).valid).2.2 c hc).2.1
    exact (splitFirstChar_eq_some_iff _ _ _ _ _).mpr ⟨rfl, rfl, fun x hx => beq_false_of_ne (hns x hx)⟩
  have hs1 := scheme_split b₁
  have hs2 := scheme_split b₂
  rw [h, hs2] at hs1
  have hsch_str : (absBodyScheme b₁).scheme = (absBodyScheme b₂).scheme :=
    string_ext_list (Prod.mk.inj hs1).1.symm
  have hpart : absBodyPartList b₁ = absBodyPartList b₂ :=
    (Prod.mk.inj (Option.some.inj (Prod.mk.inj hs1).2)).2.symm
  cases b₁ with
  | special s1 hk1 body1 =>
      cases b₂ with
      | special s2 hk2 body2 =>
          simp only [absBodyScheme, absBodyPartList] at hsch_str hpart
          have hs : s1 = s2 := by cases s1; cases s2; simp at hsch_str; subst hsch_str; rfl
          have hb := validSchemeRelativeSpecial_renderList_injective hpart
          subst hs; subst hb; rfl
      | file s2 hk2 body2 =>
          simp only [absBodyScheme] at hsch_str
          have hs : s1 = s2 := by cases s1; cases s2; simp at hsch_str; subst hsch_str; rfl
          subst hs; rw [hk1] at hk2; cases hk2
      | nonSpecial s2 hk2 body2 =>
          simp only [absBodyScheme] at hsch_str
          have hs : s1 = s2 := by cases s1; cases s2; simp at hsch_str; subst hsch_str; rfl
          subst hs; rw [hk1] at hk2; cases hk2
  | file s1 hk1 body1 =>
      cases b₂ with
      | special s2 hk2 body2 =>
          simp only [absBodyScheme] at hsch_str
          have hs : s1 = s2 := by cases s1; cases s2; simp at hsch_str; subst hsch_str; rfl
          subst hs; rw [hk1] at hk2; cases hk2
      | file s2 hk2 body2 =>
          simp only [absBodyScheme, absBodyPartList] at hsch_str hpart
          have hs : s1 = s2 := by cases s1; cases s2; simp at hsch_str; subst hsch_str; rfl
          have hb := validSchemeRelativeFile_renderList_injective hpart
          subst hs; subst hb; rfl
      | nonSpecial s2 hk2 body2 =>
          simp only [absBodyScheme] at hsch_str
          have hs : s1 = s2 := by cases s1; cases s2; simp at hsch_str; subst hsch_str; rfl
          subst hs; rw [hk1] at hk2; cases hk2
  | nonSpecial s1 hk1 body1 =>
      cases b₂ with
      | special s2 hk2 body2 =>
          simp only [absBodyScheme] at hsch_str
          have hs : s1 = s2 := by cases s1; cases s2; simp at hsch_str; subst hsch_str; rfl
          subst hs; rw [hk1] at hk2; cases hk2
      | file s2 hk2 body2 =>
          simp only [absBodyScheme] at hsch_str
          have hs : s1 = s2 := by cases s1; cases s2; simp at hsch_str; subst hsch_str; rfl
          subst hs; rw [hk1] at hk2; cases hk2
      | nonSpecial s2 hk2 body2 =>
          simp only [absBodyScheme, absBodyPartList] at hsch_str hpart
          have hs : s1 = s2 := by cases s1; cases s2; simp at hsch_str; subst hsch_str; rfl
          have hb := validNonSpecialBody_renderList_injective hpart
          subst hs; subst hb; rfl

private theorem validAbsoluteURL_renderList_eq {toASCII : ToASCIIFn} (u : ValidAbsoluteURL toASCII) :
    u.renderList = u.body.renderList ++ (u.query.map (fun q => '?' :: q.renderList) |>.getD []) := by
  cases hq : u.query <;> simp [ValidAbsoluteURL.renderList, hq]

private theorem validAbsoluteURL_renderList_injective {uts : UTS46}
    {a₁ a₂ : ValidAbsoluteURL uts.toASCII} (h : a₁.renderList = a₂.renderList) : a₁ = a₂ := by
  rcases a₁ with ⟨b1, q1?⟩
  rcases a₂ with ⟨b2, q2?⟩
  rw [validAbsoluteURL_renderList_eq ⟨b1, q1?⟩, validAbsoluteURL_renderList_eq ⟨b2, q2?⟩] at h
  dsimp only at h
  have b_no_q : ∀ (b : ValidAbsoluteBody uts.toASCII) c, c ∈ b.renderList → c ≠ '?' := by
    intro b c hc
    rw [validAbsoluteBody_renderList_eq] at hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hs | rfl | hp
    · exact ((isURLSchemeString_chars (absBodyScheme b).valid).2.2 c hs).2.2.2.1
    · decide
    · exact validAbsoluteBody_part_no_q b c hp
  rcases split_query_body (b_no_q b1) (b_no_q b2) h with ⟨hb, hq⟩
  have hb' := validAbsoluteBody_renderList_injective hb
  subst hb'; subst hq; rfl

private theorem validRelativeBody_renderList_injective {uts : UTS46} {base : URLRecord}
    {b₁ b₂ : ValidRelativeBody uts.toASCII base} (h : b₁.renderList = b₂.renderList) : b₁ = b₂ := by
  have pa_not_ds : ∀ (pa : ValidPathAbsoluteNonAuthority), ¬ ∃ r, pa.renderList = '/' :: '/' :: r := by
    rintro pa ⟨r, hr⟩
    rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, hns⟩
    rw [hpa, List.cons.injEq] at hr
    exact hns (by rw [hr.2]; simp)
  have pr_not_slash : ∀ (pr : ValidPathRelativeSchemeLess), pr.renderList.head? ≠ some '/' :=
    fun pr => (validPathRelative_chars pr.path).1
  cases b₁ with
  | pathAbsNonAuth pa1 =>
      have hpa1 := (validPathAbsoluteNonAuth_chars pa1).1
      cases b₂ with
      | pathAbsNonAuth pa2 =>
          have hp := validPathAbsolute_renderList_injective h
          cases pa1; cases pa2; simp only at hp; subst hp; rfl
      | pathRelSchemeLess pr2 =>
          exfalso; rcases hpa1 with ⟨r, hr, _⟩
          have heq : pa1.renderList = pr2.renderList := h
          apply pr_not_slash pr2
          rw [← heq, hr]; rfl
      | schemeRelativeSpecial _ _ sr2 =>
          exfalso; apply pa_not_ds pa1
          refine ⟨sr2.renderList.drop 2, ?_⟩
          have heq : pa1.renderList = sr2.renderList := h
          rw [heq]
          simp [ValidSchemeRelativeSpecial.renderList]
      | schemeRelativeFile _ sr2 =>
          exfalso; apply pa_not_ds pa1
          refine ⟨sr2.renderList.drop 2, ?_⟩
          have heq : pa1.renderList = sr2.renderList := h
          rw [heq]
          simp [ValidSchemeRelativeFile.renderList]
      | schemeRelativeNonSpecial _ sr2 =>
          exfalso; apply pa_not_ds pa1
          refine ⟨sr2.renderList.drop 2, ?_⟩
          have heq : pa1.renderList = sr2.renderList := h
          rw [heq]
          simp [ValidSchemeRelative.renderList]
  | pathRelSchemeLess pr1 =>
      cases b₂ with
      | pathAbsNonAuth pa2 =>
          exfalso; rcases (validPathAbsoluteNonAuth_chars pa2).1 with ⟨r, hr, _⟩
          have heq : pr1.renderList = pa2.renderList := h
          apply pr_not_slash pr1
          rw [heq, hr]; rfl
      | pathRelSchemeLess pr2 =>
          have hp := validPathRelative_renderList_injective h
          cases pr1; cases pr2; simp only at hp; subst hp; rfl
      | schemeRelativeSpecial _ _ sr2 =>
          exfalso; apply pr_not_slash pr1
          have heq : pr1.renderList = sr2.renderList := h
          rw [heq]
          simp [ValidSchemeRelativeSpecial.renderList]
      | schemeRelativeFile _ sr2 =>
          exfalso; apply pr_not_slash pr1
          have heq : pr1.renderList = sr2.renderList := h
          rw [heq]
          simp [ValidSchemeRelativeFile.renderList]
      | schemeRelativeNonSpecial _ sr2 =>
          exfalso; apply pr_not_slash pr1
          have heq : pr1.renderList = sr2.renderList := h
          rw [heq]
          simp [ValidSchemeRelative.renderList]
  | schemeRelativeSpecial hsp1 hnf1 sr1 =>
      cases b₂ with
      | pathAbsNonAuth pa2 =>
          exfalso; apply pa_not_ds pa2
          refine ⟨sr1.renderList.drop 2, ?_⟩
          have heq : sr1.renderList = pa2.renderList := h
          rw [← heq]
          simp [ValidSchemeRelativeSpecial.renderList]
      | pathRelSchemeLess pr2 =>
          exfalso; apply pr_not_slash pr2
          have heq : sr1.renderList = pr2.renderList := h
          rw [← heq]
          simp [ValidSchemeRelativeSpecial.renderList]
      | schemeRelativeSpecial hsp2 hnf2 sr2 =>
          have hsr := validSchemeRelativeSpecial_renderList_injective h
          subst hsr; rfl
      | schemeRelativeFile hf2 sr2 =>
          exact False.elim (hnf1 hf2)
      | schemeRelativeNonSpecial hnsp2 sr2 =>
          exfalso; rw [hsp1] at hnsp2; cases hnsp2
  | schemeRelativeFile hf1 sr1 =>
      cases b₂ with
      | pathAbsNonAuth pa2 =>
          exfalso; apply pa_not_ds pa2
          refine ⟨sr1.renderList.drop 2, ?_⟩
          have heq : sr1.renderList = pa2.renderList := h
          rw [← heq]
          simp [ValidSchemeRelativeFile.renderList]
      | pathRelSchemeLess pr2 =>
          exfalso; apply pr_not_slash pr2
          have heq : sr1.renderList = pr2.renderList := h
          rw [← heq]
          simp [ValidSchemeRelativeFile.renderList]
      | schemeRelativeSpecial hsp2 hnf2 sr2 =>
          exact False.elim (hnf2 hf1)
      | schemeRelativeFile hf2 sr2 =>
          have hsr := validSchemeRelativeFile_renderList_injective h
          subst hsr; rfl
      | schemeRelativeNonSpecial hnsp2 sr2 =>
          exfalso; simp [URLRecord.isSpecial, hf1, isSpecialScheme] at hnsp2
  | schemeRelativeNonSpecial hnsp1 sr1 =>
      cases b₂ with
      | pathAbsNonAuth pa2 =>
          exfalso; apply pa_not_ds pa2
          refine ⟨sr1.renderList.drop 2, ?_⟩
          have heq : sr1.renderList = pa2.renderList := h
          rw [← heq]
          simp [ValidSchemeRelative.renderList]
      | pathRelSchemeLess pr2 =>
          exfalso; apply pr_not_slash pr2
          have heq : sr1.renderList = pr2.renderList := h
          rw [← heq]
          simp [ValidSchemeRelative.renderList]
      | schemeRelativeSpecial hsp2 hnf2 sr2 =>
          exfalso; rw [hsp2] at hnsp1; cases hnsp1
      | schemeRelativeFile hf2 sr2 =>
          exfalso; simp [URLRecord.isSpecial, hf2, isSpecialScheme] at hnsp1
      | schemeRelativeNonSpecial hnsp2 sr2 =>
          have hsr := validSchemeRelative_renderList_injective h
          subst hsr; rfl

private theorem validRelativeURL_renderList_eq {toASCII : ToASCIIFn} {base : URLRecord}
    (u : ValidRelativeURL toASCII base) :
    u.renderList = u.body.renderList ++ (u.query.map (fun q => '?' :: q.renderList) |>.getD []) := by
  cases hq : u.query <;> simp [ValidRelativeURL.renderList, hq]

private theorem validRelativeURLWithFragment_normalBase_renderList_eq {toASCII : ToASCIIFn}
    {base : URLRecord} (hNotOpq : base.opaquePath = false)
    (rel : ValidRelativeURL toASCII base) (f? : Option ValidURLFragment) :
    (ValidRelativeURLWithFragment.normalBase hNotOpq rel f?).renderList =
      rel.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD []) := by
  cases f? <;> simp [ValidRelativeURLWithFragment.renderList]

private theorem validURLDerivation_absolute_renderList_eq {toASCII : ToASCIIFn}
    {base : Option URLRecord} (abs : ValidAbsoluteURL toASCII) (f? : Option ValidURLFragment) :
    (ValidURLDerivation.absolute abs f? : ValidURLDerivation toASCII base).renderList =
      abs.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD []) := by
  cases f? <;> simp [ValidURLDerivation.renderList]

private theorem validRelativeURLWithFragment_renderList_injective {uts : UTS46} {base : URLRecord}
    {r₁ r₂ : ValidRelativeURLWithFragment uts.toASCII base} (h : r₁.renderList = r₂.renderList) : r₁ = r₂ := by
  have bq_no_hash : ∀ (body : ValidRelativeBody uts.toASCII base) (q? : Option ValidURLQuery) c,
      c ∈ body.renderList ++ (q?.map (fun q => '?' :: q.renderList) |>.getD []) → c ≠ '#' := by
    intro body q? c hc
    simp only [List.mem_append] at hc
    rcases hc with hbd | hqc
    · exact (validRelativeBody_no_hash_q body c hbd).2
    · cases q? with
      | none => simp at hqc
      | some q =>
          simp only [Option.map_some, Option.getD_some, List.mem_cons] at hqc
          rcases hqc with rfl | hqr
          · decide
          · exact (validURLUnits_list_chars q c hqr).2.2.1
  cases r₁ with
  | opaqueBase hop1 f1 =>
      cases r₂ with
      | opaqueBase hop2 f2 =>
          simp only [ValidRelativeURLWithFragment.renderList, List.singleton_append, List.cons.injEq,
            true_and] at h
          have hf := validURLUnits_renderList_injective h
          subst hf; rfl
      | normalBase hno2 _ _ =>
          exfalso; rw [hop1] at hno2; cases hno2
  | normalBase hno1 rel1 f1? =>
      cases r₂ with
      | opaqueBase hop2 _ =>
          exfalso; rw [hop2] at hno1; cases hno1
      | normalBase hno2 rel2 f2? =>
          rcases rel1 with ⟨b1, q1?⟩
          rcases rel2 with ⟨b2, q2?⟩
          rw [validRelativeURLWithFragment_normalBase_renderList_eq,
            validRelativeURLWithFragment_normalBase_renderList_eq,
            validRelativeURL_renderList_eq, validRelativeURL_renderList_eq] at h
          dsimp only at h
          rcases split_frag_body (bq_no_hash b1 q1?) (bq_no_hash b2 q2?) h with ⟨hbq, hf_eq⟩
          rcases split_query_body (fun c hc => (validRelativeBody_no_hash_q b1 c hc).1)
            (fun c hc => (validRelativeBody_no_hash_q b2 c hc).1) hbq with ⟨hbd, hq_eq⟩
          have hb := validRelativeBody_renderList_injective hbd
          subst hb; subst hq_eq; subst hf_eq; rfl

private theorem validRelativeURLWithFragment_scanSchemePrefix_none {uts : UTS46} {base : URLRecord}
    (rel : ValidRelativeURLWithFragment uts.toASCII base) :
    scanSchemePrefixList rel.renderList = none := by
  have qf_suf : ∀ (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      ((q?.map (fun q => '?' :: q.renderList) |>.getD []) ++
        (f?.map (fun f => '#' :: f.renderList) |>.getD [])) = [] ∨
      ∃ d tail, ((q?.map (fun q => '?' :: q.renderList) |>.getD []) ++
        (f?.map (fun f => '#' :: f.renderList) |>.getD [])) = d :: tail ∧
        isSchemeContChar d = false ∧ d ≠ ':' := by
    intro q? f?
    cases q? with
    | some q =>
        right
        refine ⟨'?', q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD []), ?_,
          by decide, by decide⟩
        simp
    | none =>
        cases f? with
        | none => left; simp
        | some f =>
            right
            refine ⟨'#', f.renderList, ?_, by decide, by decide⟩
            simp
  cases rel with
  | opaqueBase _ frag =>
      simp [ValidRelativeURLWithFragment.renderList, scanSchemePrefixList,
        show isASCIIAlpha '#' = false from by decide]
  | normalBase _ rel f? =>
      have hr : (ValidRelativeURLWithFragment.normalBase (by assumption) rel f?).renderList =
          rel.body.renderList ++
            ((rel.query.map (fun q => '?' :: q.renderList) |>.getD []) ++
              (f?.map (fun f => '#' :: f.renderList) |>.getD [])) := by
        rw [validRelativeURLWithFragment_normalBase_renderList_eq, validRelativeURL_renderList_eq,
          List.append_assoc]
      rw [hr]
      cases hrb : rel.body with
      | pathRelSchemeLess pr =>
          have hnsc := pr.notSchemeColon
          have hno : scanSchemePrefixList pr.renderList = none := by
            apply (startsWithSchemeColonList_eq_false_iff_scanSchemePrefixList_none pr.renderList).mp
            simpa [Bool.not_eq_true', startsWithSchemeColon, ValidPathRelativeSchemeLess.renderList,
              ValidPathRelativeSchemeLess.render, ValidPathRelative.render] using hnsc
          exact scanSchemePrefixList_append_noncont hno (qf_suf rel.query f?)
      | pathAbsNonAuth pa =>
          rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, _⟩
          simp [ValidRelativeBody.renderList, hpa, scanSchemePrefixList,
            show isASCIIAlpha '/' = false from by decide]
      | schemeRelativeSpecial _ _ sr =>
          simp [ValidRelativeBody.renderList, ValidSchemeRelativeSpecial.renderList, scanSchemePrefixList,
            show isASCIIAlpha '/' = false from by decide]
      | schemeRelativeFile _ sr =>
          simp [ValidRelativeBody.renderList, ValidSchemeRelativeFile.renderList, scanSchemePrefixList,
            show isASCIIAlpha '/' = false from by decide]
      | schemeRelativeNonSpecial _ sr =>
          simp [ValidRelativeBody.renderList, ValidSchemeRelative.renderList, scanSchemePrefixList,
            show isASCIIAlpha '/' = false from by decide]

private theorem validAbsoluteURL_scanSchemePrefix_some {uts : UTS46}
    (abs : ValidAbsoluteURL uts.toASCII) (f? : Option ValidURLFragment) :
    scanSchemePrefixList (ValidURLDerivation.absolute abs f? : ValidURLDerivation uts.toASCII none).renderList =
      some ((absBodyScheme abs.body).lower,
        absBodyPartList abs.body ++
          (abs.query.map (fun q => '?' :: q.renderList) |>.getD []) ++
          (f?.map (fun f => '#' :: f.renderList) |>.getD [])) := by
  have hr : (ValidURLDerivation.absolute abs f? : ValidURLDerivation uts.toASCII none).renderList =
      (absBodyScheme abs.body).scheme.toList ++ ':' ::
        (absBodyPartList abs.body ++
          (abs.query.map (fun q => '?' :: q.renderList) |>.getD []) ++
          (f?.map (fun f => '#' :: f.renderList) |>.getD [])) := by
    rw [validURLDerivation_absolute_renderList_eq, validAbsoluteURL_renderList_eq,
      validAbsoluteBody_renderList_eq]
    simp only [List.append_assoc, List.cons_append]
  rw [hr]
  exact validURLScheme_chars_split (absBodyScheme abs.body) _

/-- **Unambiguity (`#url-writing`)**: Any two URL grammar derivations with equal
    rendered strings are identical. -/
theorem ValidURLDerivation.unambiguous {uts : UTS46} {base : Option URLRecord}
    {d₁ d₂ : ValidURLDerivation uts.toASCII base}
    (h : renderURLGrammar d₁ = renderURLGrammar d₂) : d₁ = d₂ := by
  have hl : d₁.renderList = d₂.renderList := by
    simpa [renderURLGrammar] using congrArg String.toList h
  cases d₁ with
  | absolute a1 f1? =>
      cases d₂ with
      | absolute a2 f2? =>
          rw [validURLDerivation_absolute_renderList_eq, validURLDerivation_absolute_renderList_eq] at hl
          rcases split_frag_body (validAbsoluteURL_no_hash a1) (validAbsoluteURL_no_hash a2) hl with ⟨ha, hf⟩
          have ha' := validAbsoluteURL_renderList_injective ha
          subst ha'; subst hf; rfl
      | relative hb2 rel2 =>
          exfalso
          have h1 := validAbsoluteURL_scanSchemePrefix_some a1 f1?
          have h2 := validRelativeURLWithFragment_scanSchemePrefix_none rel2
          have hrend : (ValidURLDerivation.absolute a1 f1? : ValidURLDerivation uts.toASCII none).renderList =
              rel2.renderList := hl
          rw [hrend, h2] at h1
          cases h1
  | relative hb1 rel1 =>
      cases d₂ with
      | absolute a2 f2? =>
          exfalso
          have h1 := validRelativeURLWithFragment_scanSchemePrefix_none rel1
          have h2 := validAbsoluteURL_scanSchemePrefix_some a2 f2?
          have hrend : rel1.renderList =
              (ValidURLDerivation.absolute a2 f2? : ValidURLDerivation uts.toASCII none).renderList := hl
          rw [← hrend, h1] at h2
          cases h2
      | relative hb2 rel2 =>
          exact congrArg (ValidURLDerivation.relative hb1) (validRelativeURLWithFragment_renderList_injective hl)

/-! ## Section 3: Error Monotonicity, URL Units, Ports, Schemes, & Path Algebra -/

private theorem validateURLUnitHead_append_nonhex_local (x : Char) (pre : List Char) (d : Char)
    (post : List Char) (hnd : isASCIIHexDigit d = false) :
    validateURLUnitHead x (pre ++ d :: post) = validateURLUnitHead x pre := by
  unfold validateURLUnitHead
  cases pre with
  | nil => cases post <;> simp [hnd]
  | cons a rest => cases rest <;> simp [hnd]

/-! ### Error-prefix lemmas for all phases -/

private theorem phaseFragment_errors_prefix' (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    ∃ tail, (phaseFragment url errs cs).errors = errs ++ tail := by
  exact ⟨validateURLUnitsList cs, rfl⟩

private theorem phaseQuery_errors_prefix (url : URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseQuery url errs cs).errors = errs ++ tail := by
  unfold phaseQuery
  dsimp only
  cases hsp : splitFirstChar (· == '#') cs with
  | mk qChars tail? =>
      cases tail? with
      | none => exact ⟨validateURLUnitsList qChars, rfl⟩
      | some p =>
          rcases p with ⟨d, fChars⟩
          dsimp only
          rcases phaseFragment_errors_prefix'
            { url with
              query := some (url.query.getD "" ++ utf8QueryEncoder url.isSpecial (String.ofList qChars)),
              fragment := some "" }
            (errs ++ validateURLUnitsList qChars) fChars with ⟨t, ht⟩
          exact ⟨validateURLUnitsList qChars ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phaseOpaquePath_errors_prefix (url : URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseOpaquePath url errs cs).errors = errs ++ tail := by
  unfold phaseOpaquePath
  dsimp only
  cases hsp : splitFirstChar (fun c => c == '?' || c == '#') cs with
  | mk opChars tail? =>
      cases tail? with
      | none => exact ⟨validateURLUnitsList opChars, rfl⟩
      | some p =>
          rcases p with ⟨d, tail⟩
          dsimp only
          split
          · rcases phaseQuery_errors_prefix _ (errs ++ validateURLUnitsList opChars) tail with ⟨t, ht⟩
            exact ⟨validateURLUnitsList opChars ++ t, by simpa [List.append_assoc] using ht⟩
          · rcases phaseFragment_errors_prefix' _ (errs ++ validateURLUnitsList opChars) tail with ⟨t, ht⟩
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
      · rcases ih (applyPhasePathSegment url buf (some ch)).1
          (errs ++ (applyPhasePathSegment url buf (some ch)).2) [] with ⟨t, ht⟩
        exact ⟨(applyPhasePathSegment url buf (some ch)).2 ++ t, by simpa [List.append_assoc] using ht⟩
      · rcases ih url (errs ++ validateURLUnitHead ch rest)
          (buf ++ utf8PercentEncodeCharList inPathEncodeSet [ch]) with ⟨t, ht⟩
        exact ⟨validateURLUnitHead ch rest ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phasePath_errors_prefix (url : URLRecord)
    (errs : List ValidationError) (initBuf cs : List Char) :
    ∃ tail, (phasePath url errs initBuf cs).errors = errs ++ tail := by
  unfold phasePath
  dsimp only
  cases hsp : splitFirstChar (fun c => c == '?' || c == '#') cs with
  | mk pChars tail? =>
      cases hpb : phasePathBody url errs initBuf (tail?.map (·.1)) pChars with
      | mk u1 errs1 =>
          have ht1 : ∃ t1, errs1 = errs ++ t1 := by
            simpa [hpb] using phasePathBody_errors_prefix url errs initBuf (tail?.map (·.1)) pChars
          rcases ht1 with ⟨t1, ht1⟩
          cases tail? with
          | none => simp [ht1]
          | some p =>
              dsimp only
              split
              · rcases phaseQuery_errors_prefix { u1 with query := some "" } errs1 p.2 with ⟨t2, ht2⟩
                exact ⟨t1 ++ t2, by simpa [ht1, List.append_assoc] using ht2⟩
              · rcases phaseFragment_errors_prefix' { u1 with fragment := some "" } errs1 p.2 with ⟨t2, ht2⟩
                exact ⟨t1 ++ t2, by simpa [ht1, List.append_assoc] using ht2⟩

private theorem phasePathStart_errors_prefix (url : URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phasePathStart url errs cs).errors = errs ++ tail := by
  unfold phasePathStart
  split
  · split
    · exact phasePath_errors_prefix url errs [] _
    · rcases phasePath_errors_prefix url (errs ++ [.invalidReverseSolidus]) [] _ with ⟨t, ht⟩
      exact ⟨.invalidReverseSolidus :: t, by simpa [List.append_assoc] using ht⟩
    · exact phasePath_errors_prefix url errs [] _
  · split
    · exact phaseQuery_errors_prefix { url with query := some "" } errs _
    · exact phaseFragment_errors_prefix' { url with fragment := some "" } errs _
    · exact phasePath_errors_prefix url errs [] _
    · exact ⟨[], by simp⟩
    · exact phasePath_errors_prefix url errs [] _

private theorem phasePort_errors_prefix (url : URLRecord)
    (errs : List ValidationError) (pChars afterAuth : List Char) :
    ∃ tail, (phasePort url errs pChars afterAuth).errors = errs ++ tail := by
  unfold phasePort
  split
  · split
    · exact phasePathStart_errors_prefix url errs afterAuth
    · split
      · exact ⟨[_], rfl⟩
      · exact phasePathStart_errors_prefix _ errs afterAuth
  · exact ⟨[.portInvalid], rfl⟩

private theorem phaseHostPort_errors_prefix (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (hostPort afterAuth : List Char) :
    ∃ tail, (phaseHostPort hostFn toASCII url errs hostPort afterAuth).errors = errs ++ tail := by
  unfold phaseHostPort
  split
  · split
    · exact ⟨[.hostMissing], rfl⟩
    · dsimp only
      split
      · exact ⟨_, rfl⟩
      · rcases phasePort_errors_prefix _ (errs ++ (hostFn toASCII _ (!url.isSpecial)).errors) _ afterAuth with ⟨t, ht⟩
        exact ⟨(hostFn toASCII _ (!url.isSpecial)).errors ++ t, by simpa [List.append_assoc] using ht⟩
  · split
    · exact ⟨[.hostMissing], rfl⟩
    · dsimp only
      split
      · exact ⟨_, rfl⟩
      · rcases phasePathStart_errors_prefix _ (errs ++ (hostFn toASCII _ (!url.isSpecial)).errors) afterAuth with ⟨t, ht⟩
        exact ⟨(hostFn toASCII _ (!url.isSpecial)).errors ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phaseAuthority_errors_prefix (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    ∃ tail, (phaseAuthority hostFn toASCII url errs cs).errors = errs ++ tail := by
  unfold phaseAuthority
  dsimp only
  split
  · exact phaseHostPort_errors_prefix hostFn toASCII url errs _ _
  · split
    · exact ⟨List.replicate (splitOnChar '@' _).length .invalidCredentials ++ [.hostMissing],
        List.append_assoc _ _ _⟩
    · rcases phaseHostPort_errors_prefix hostFn toASCII _
          (errs ++ List.replicate (splitOnChar '@' _).length .invalidCredentials) _ _ with ⟨t, ht⟩
      exact ⟨_ ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phaseIgnoreSlashesAuthority_errors_prefix
    (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    ∃ tail, (phaseIgnoreSlashesAuthority hostFn toASCII url errs cs).errors = errs ++ tail := by
  unfold phaseIgnoreSlashesAuthority
  dsimp only
  rcases phaseAuthority_errors_prefix hostFn toASCII url (errs ++ (stripLeadingIgnoreSlashes cs).2)
    (stripLeadingIgnoreSlashes cs).1 with ⟨t, ht⟩
  exact ⟨(stripLeadingIgnoreSlashes cs).2 ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phaseFileHost_errors_prefix (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    ∃ tail, (phaseFileHost hostFn toASCII url errs cs).errors = errs ++ tail := by
  unfold phaseFileHost
  dsimp only
  split
  · rcases phasePath_errors_prefix url (errs ++ [.fileInvalidWindowsDriveLetterHost]) _ _ with ⟨t, ht⟩
    exact ⟨.fileInvalidWindowsDriveLetterHost :: t, by simpa [List.append_assoc] using ht⟩
  · split
    · exact phasePathStart_errors_prefix _ errs _
    · split
      · exact ⟨_, rfl⟩
      · rcases phasePathStart_errors_prefix _ (errs ++ (hostFn toASCII _ false).errors) _ with ⟨t, ht⟩
        exact ⟨(hostFn toASCII _ false).errors ++ t, by simpa [List.append_assoc] using ht⟩

private theorem phaseFileSlash_errors_prefix (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (base : Option URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseFileSlash hostFn toASCII base url errs cs).errors = errs ++ tail := by
  unfold phaseFileSlash
  split
  · exact phaseFileHost_errors_prefix hostFn toASCII url errs _
  · rcases phaseFileHost_errors_prefix hostFn toASCII url (errs ++ [.invalidReverseSolidus]) _ with ⟨t, ht⟩
    exact ⟨.invalidReverseSolidus :: t, by simpa [List.append_assoc] using ht⟩
  · exact phasePath_errors_prefix _ errs [] cs

private theorem phaseFile_errors_prefix (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (base : Option URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseFile hostFn toASCII base url errs cs).errors = errs ++ tail := by
  unfold phaseFile
  dsimp only
  split
  · exact phaseFileSlash_errors_prefix hostFn toASCII base _ errs _
  · rcases phaseFileSlash_errors_prefix hostFn toASCII base _ (errs ++ [.invalidReverseSolidus]) _ with ⟨t, ht⟩
    exact ⟨.invalidReverseSolidus :: t, by simpa [List.append_assoc] using ht⟩
  · split
    · split
      · split
        · exact ⟨[], by simp⟩
        · exact phaseQuery_errors_prefix _ errs _
        · exact phaseFragment_errors_prefix' _ errs _
        · split
          · exact phasePath_errors_prefix _ errs [] _
          · rcases phasePath_errors_prefix _ (errs ++ [.fileInvalidWindowsDriveLetter]) [] _ with ⟨t, ht⟩
            exact ⟨.fileInvalidWindowsDriveLetter :: t, by simpa [List.append_assoc] using ht⟩
      · exact phasePath_errors_prefix _ errs [] _
    · exact phasePath_errors_prefix _ errs [] _

private theorem phaseRelativeSlash_errors_prefix (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (b url : URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseRelativeSlash hostFn toASCII b url errs cs).errors = errs ++ tail := by
  unfold phaseRelativeSlash
  split
  · split
    · exact phaseIgnoreSlashesAuthority_errors_prefix hostFn toASCII url errs _
    · exact phaseAuthority_errors_prefix hostFn toASCII url errs _
  · split
    · rcases phaseIgnoreSlashesAuthority_errors_prefix hostFn toASCII url (errs ++ [.invalidReverseSolidus]) _ with ⟨t, ht⟩
      exact ⟨.invalidReverseSolidus :: t, by simpa [List.append_assoc] using ht⟩
    · exact phasePath_errors_prefix _ errs [] _
  · exact phasePath_errors_prefix _ errs [] _

private theorem phaseRelative_errors_prefix (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (b url : URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseRelative hostFn toASCII b url errs cs).errors = errs ++ tail := by
  unfold phaseRelative
  dsimp only
  split
  · exact phaseRelativeSlash_errors_prefix hostFn toASCII b _ errs _
  · split
    · rcases phaseRelativeSlash_errors_prefix hostFn toASCII b _ (errs ++ [.invalidReverseSolidus]) _ with ⟨t, ht⟩
      exact ⟨.invalidReverseSolidus :: t, by simpa [List.append_assoc] using ht⟩
    · exact phasePath_errors_prefix _ errs [] _
  · exact phaseQuery_errors_prefix _ errs _
  · exact phaseFragment_errors_prefix' _ errs _
  · exact ⟨[], by simp⟩
  · exact phasePath_errors_prefix _ errs [] _

private theorem phaseNoScheme_errors_prefix (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (base : Option URLRecord)
    (errs : List ValidationError) (cs : List Char) :
    ∃ tail, (phaseNoScheme hostFn toASCII base errs cs).errors = errs ++ tail := by
  unfold phaseNoScheme
  split
  · exact ⟨[.missingSchemeNonRelativeURL], rfl⟩
  · split
    · split
      · exact phaseFragment_errors_prefix' _ errs _
      · exact ⟨[.missingSchemeNonRelativeURL], rfl⟩
    · split
      · exact phaseRelative_errors_prefix hostFn toASCII _ _ errs cs
      · exact phaseFile_errors_prefix hostFn toASCII _ _ errs cs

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
          simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hu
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
    (isURLQueryExcluded) '%' = false ∧
      ∀ h, isASCIIHexDigit h = true → (isURLQueryExcluded) h = false :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem excl_pathSeg_props :
    (isURLPathSegmentExcluded) '%' = false ∧
      ∀ h, isASCIIHexDigit h = true → (isURLPathSegmentExcluded) h = false :=
  ⟨rfl, fun h hh => by
    have hp := isASCIIHexDigit_no_delim hh
    simp [isURLPathSegmentExcluded, beq_false_of_ne hp.2.1, beq_false_of_ne hp.2.2.2.1]⟩

private theorem excl_opaquePath_props :
    (isOpaquePathExcluded) '%' = false ∧
      ∀ h, isASCIIHexDigit h = true → (isOpaquePathExcluded) h = false :=
  ⟨rfl, fun _ hh => by
    simp [isOpaquePathExcluded, beq_false_of_ne (isASCIIHexDigit_no_delim hh).2.2.2.1]⟩

/-! ### Scheme & Port Helpers -/

private theorem scanSchemePrefixList_some_iff (cs : List Char) (schemeStr : String)
    (afterColon : List Char) :
    scanSchemePrefixList cs = some (schemeStr, afterColon) ↔
      ∃ s : ValidURLScheme, cs = s.scheme.toList ++ ':' :: afterColon ∧ schemeStr = s.lower := by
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
                      have h1 := hfs.2.2 x hx
                      simp only [Bool.not_eq_false'] at h1
                      exact h1
                    have hval : isURLSchemeString (String.ofList (c0 :: tail)) = true := by
                      simp only [isURLSchemeString, String.toList_ofList, ha, Bool.true_and]
                      exact hall
                    refine ⟨⟨String.ofList (c0 :: tail), hval⟩, ?_, ?_⟩
                    · simp [hfs.1]
                    · simp only [ValidURLScheme.lower, asciiLowercase, String.toList_ofList]
                      exact hsch.symm
                  · exfalso
                    split at h
                    · next heq => exact hd (Prod.mk.inj (Option.some.inj (Prod.mk.inj heq).2)).1
                    · cases h
        · simp [ha] at h
  · rintro ⟨s, rfl, rfl⟩
    exact validURLScheme_chars_split s afterColon

private theorem normalizePort_some_eq_parsePortBuffer (scheme : String)
    (cs : List Char) (hne : cs ≠ []) (hdig : cs.all isASCIIDigit = true)
    (hle : parseDecNatList cs ≤ 65535) :
    parsePortBuffer scheme cs = .ok (normalizePort scheme (some (.digits cs hne hdig hle))) := by
  unfold parsePortBuffer normalizePort ValidURLPort.toOptNat
  have hnot_gt : ¬ (parseDecNatList cs > 65535) := by omega
  have hle' : parseDecNatList cs ≤ 65535 := hle
  simp only [hle', Option.bind_some]
  have hmod : (UInt16.ofNat (parseDecNatList cs)).toNat = parseDecNatList cs := by
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  cases hd : defaultPort scheme with
  | none => rfl
  | some dp =>
      simp only [Option.map_some, beq_iff_eq, Option.some.injEq]
      by_cases heq : dp.toNat = parseDecNatList cs
      · have hdp : UInt16.ofNat (parseDecNatList cs) = dp := UInt16.toNat_inj.mp (hmod.trans heq.symm)
        simp [heq, hdp]
      · have hdp : UInt16.ofNat (parseDecNatList cs) ≠ dp := fun h => heq ((congrArg UInt16.toNat h).symm.trans hmod)
        simp [heq, hdp]

private theorem parsePortBuffer_ok_some_valid (scheme : String) (pChars : List Char)
    (hne : pChars ≠ []) (hall : pChars.all isASCIIDigit = true) (portVal : Option UInt16)
    (hok : parsePortBuffer scheme pChars = .ok portVal) :
    ∃ p : ValidURLPort, p.renderList = pChars ∧ normalizePort scheme (some p) = portVal := by
  unfold parsePortBuffer at hok
  dsimp only at hok
  by_cases hle : parseDecNatList pChars ≤ 65535
  · let p : ValidURLPort := .digits pChars hne hall hle
    have hpb := normalizePort_some_eq_parsePortBuffer scheme pChars hne hall hle
    cases hok.symm.trans hpb
    exact ⟨p, rfl, rfl⟩
  · simp [hle] at hok

/-! ### Windows Drive Letter, `stripLeadingIgnoreSlashes`, & Path Guards -/

private theorem startsWithWindowsDriveLetterList_append_qf (xs qf : List Char)
    (hqf : qf = [] ∨ qf.head? = some '?' ∨ qf.head? = some '#') :
    startsWithWindowsDriveLetterList (xs ++ qf) = startsWithWindowsDriveLetterList xs := by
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
                cases r2 <;> simp [startsWithWindowsDriveLetterList, isWindowsDriveLetterList,
                  show isASCIIAlpha '?' = false from by decide]
      · cases qf with
        | nil => cases hf
        | cons c1 r1 =>
            simp only [List.head?_cons, Option.some.injEq] at hf
            subst hf
            cases r1 with
            | nil => rfl
            | cons c2 r2 =>
                cases r2 <;> simp [startsWithWindowsDriveLetterList, isWindowsDriveLetterList,
                  show isASCIIAlpha '#' = false from by decide]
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
                cases r2 <;> simp [startsWithWindowsDriveLetterList, isWindowsDriveLetterList]
          · cases qf with
            | nil => cases hf
            | cons c2 r2 =>
                simp only [List.head?_cons, Option.some.injEq] at hf
                subst hf
                cases r2 <;> simp [startsWithWindowsDriveLetterList, isWindowsDriveLetterList]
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
                    simp [startsWithWindowsDriveLetterList]
              · cases qf with
                | nil => cases hf
                | cons c3 r3 =>
                    simp only [List.head?_cons, Option.some.injEq] at hf
                    subst hf
                    simp [startsWithWindowsDriveLetterList]
          | cons c3 rest3 =>
              simp [startsWithWindowsDriveLetterList]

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
      simp [splitFirstChar, hx, ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

private theorem not_startsWith_doubleSlash_of_head_ne (p : ValidPathAbsolute)
    (hp : (List.intercalate ['/'] (p.segs.map (·.renderList))).head? ≠ some '/') :
    (!p.render.startsWith "//") = true := by
  rw [Bool.not_eq_true']
  apply String.startsWith_string_eq_false_iff.mpr
  intro hpref
  rcases hpref with ⟨suf, hsuf⟩
  have hrl : p.render.toList = '/' :: '/' :: suf := by
    simpa [ValidPathAbsolute.render, show ("//" : String).toList = ['/', '/'] from rfl] using hsuf.symm
  have hrl2 := validPathAbsolute_renderList_eq p
  have hr_eq : p.render.toList = p.renderList := by simp [ValidPathAbsolute.render]
  rw [hr_eq, hrl2, List.cons.injEq] at hrl
  apply hp
  rw [hrl.2]
  rfl

/-! ### `phaseFragment`, `phaseQuery`, `phaseOpaquePath` -/

private theorem encodeOpaquePathChars_eq_utf8PercentEncode_of_no_space (b : Bool)
    (cs : List Char) (hnsp : ' ' ∉ cs) :
    encodeOpaquePathChars b cs = utf8PercentEncodeList inC0EncodeSet cs := by
  induction cs with
  | nil =>
      simp [encodeOpaquePathChars, utf8PercentEncodeList, utf8PercentEncodeCharList,
        utf8EncodeList, utf8PercentEncodeBytes]
  | cons c rest ih =>
      have hc : c ≠ ' ' := fun h => hnsp (h ▸ List.mem_cons_self)
      have hrest : ' ' ∉ rest := fun h => hnsp (List.mem_cons_of_mem _ h)
      cases rest with
      | nil =>
          have heq : encodeOpaquePathChars b [c] = String.ofList (utf8PercentEncodeCharList inC0EncodeSet [c]) := by
            unfold encodeOpaquePathChars
            split <;> simp_all [encodeOpaquePathChars]
          exact heq
      | cons c2 r2 =>
          have heq : encodeOpaquePathChars b (c :: c2 :: r2) =
              String.ofList (utf8PercentEncodeCharList inC0EncodeSet [c]) ++
                encodeOpaquePathChars b (c2 :: r2) := by
            conv => lhs; unfold encodeOpaquePathChars
            split <;> simp_all
          rw [heq, ih hrest, utf8PercentEncodeList, utf8PercentEncodeList]
          apply string_ext_list
          rw [String.toList_append, String.toList_ofList, String.toList_ofList, String.toList_ofList,
            utf8PercentEncodeList_cons inC0EncodeSet c (c2 :: r2)]

private theorem validOpaquePath_no_space (op : ValidOpaquePath) : ' ' ∉ op.renderList := by
  intro hm
  have := (validOpaquePath_chars op).1 ' ' hm |>.1
  cases this

private theorem phaseFragment_complete (url : URLRecord)
    (_hfr : url.fragment = none) (f : ValidURLFragment) :
    phaseFragment { url with fragment := some "" } [] f.renderList =
      ⟨some (attachQueryFragment utf8QueryEncoder url none (some f)), []⟩ := by
  have herr := (validateURLUnitsList_eq_nil_of_valid excl_query_props f).1
  unfold ValidURLUnits.renderList at herr
  unfold phaseFragment attachQueryFragment
  simp only [Option.getD_some, String.empty_append, List.nil_append,
    ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits, herr]

private theorem phaseFragment_sound (url : URLRecord)
    (_hfr : url.fragment = none) (cs : List Char) {u : URLRecord}
    (hp : phaseFragment { url with fragment := some "" } [] cs = ⟨some u, []⟩) :
    ∃ f : ValidURLFragment, f.renderList = cs ∧ u = attachQueryFragment utf8QueryEncoder url none (some f) := by
  unfold phaseFragment at hp
  simp only [List.nil_append, ParseOutcome.mk.injEq, Option.some.injEq] at hp
  rcases hp with ⟨hu, herr⟩
  rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_query_props cs herr (fun _ _ => rfl) with ⟨f, hf⟩
  refine ⟨f, hf, ?_⟩
  rw [← hu]
  have hf_eq : renderURLUnitsList f.units = cs := hf
  simp [attachQueryFragment, ValidURLUnits.render, renderURLUnits, hf_eq]

private theorem phaseQuery_complete (url : URLRecord)
    (_hq : url.query = none) (hfr : url.fragment = none)
    (q : ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseQuery { url with query := some "" } []
        (q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD [])) =
      ⟨some (attachQueryFragment utf8QueryEncoder url (some q) f?), []⟩ := by
  have hno : ∀ c ∈ q.renderList, c ≠ '#' := fun c hc =>
    (validURLUnits_list_chars q c hc).2.2.1
  have herr_q := (validateURLUnitsList_eq_nil_of_valid excl_query_props q).1
  unfold ValidURLUnits.renderList at herr_q
  have hs := splitFirstChar_opt_sep '#' (fun f : ValidURLFragment => '#' :: f.renderList)
    q.renderList f? hno (fun _ => rfl)
  unfold phaseQuery
  rw [hs]
  cases f? with
  | none =>
      simp [attachQueryFragment, URLRecord.isSpecial, hfr, herr_q, ValidURLUnits.render,
        ValidURLUnits.renderList, renderURLUnits]
  | some f =>
      simp only [Option.map_some, List.tail_cons]
      have hpf := phaseFragment_complete
        { url with query := some (utf8QueryEncoder url.isSpecial (String.ofList q.renderList)) } hfr f
      simpa [attachQueryFragment, URLRecord.isSpecial, herr_q, ValidURLUnits.render,
        ValidURLUnits.renderList, renderURLUnits] using hpf

private theorem phaseQuery_sound (url : URLRecord)
    (_hq : url.query = none) (hfr : url.fragment = none)
    (cs : List Char) {u : URLRecord}
    (hp : phaseQuery { url with query := some "" } [] cs = ⟨some u, []⟩) :
    ∃ (q : ValidURLQuery) (f? : Option ValidURLFragment),
      cs = q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD []) ∧
      u = attachQueryFragment utf8QueryEncoder url (some q) f? := by
  unfold phaseQuery at hp
  cases hsp : splitFirstChar (· == '#') cs with
  | mk qChars tail? =>
      rw [hsp] at hp
      cases tail? with
      | none =>
          simp only [List.nil_append, ParseOutcome.mk.injEq, Option.some.injEq] at hp
          rcases hp with ⟨hu, herr⟩
          rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_query_props qChars herr
            (fun _ _ => rfl) with ⟨q, hqr⟩
          have hcs : cs = qChars := by
            have h1 := splitFirstChar_none_fst _ _ _ hsp
            exact h1.symm
          refine ⟨q, none, ?_, ?_⟩
          · simp [hcs, hqr]
          · rw [← hu]
            have hqr' : renderURLUnitsList q.units = qChars := hqr
            simp [attachQueryFragment, URLRecord.isSpecial, hfr, ValidURLUnits.render,
              renderURLUnits, hqr']
      | some p =>
          rcases p with ⟨d, fChars⟩
          have hfs := (splitFirstChar_eq_some_iff (· == '#') cs qChars d fChars).mp hsp
          have hd : d = '#' := beq_iff_eq.mp hfs.2.1
          subst hd
          have herr_q : validateURLUnitsList qChars = [] :=
            eq_nil_of_append_eq_nil_prefix
              (phaseFragment_errors_prefix' _ (validateURLUnitsList qChars) fChars)
              (by simpa using congrArg ParseOutcome.errors hp)
          dsimp only at hp
          rw [herr_q, List.nil_append] at hp
          rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_query_props qChars herr_q
            (fun _ _ => rfl) with ⟨q, hqr⟩
          rcases phaseFragment_sound
            { url with query := some (utf8QueryEncoder url.isSpecial (String.ofList qChars)) }
            hfr fChars hp with ⟨f, hfr_eq, hu⟩
          refine ⟨q, some f, ?_, ?_⟩
          · simp [hfs.1, hqr, hfr_eq]
          · have hqr' : renderURLUnitsList q.units = qChars := hqr
            simpa [attachQueryFragment, URLRecord.isSpecial, hfr, ValidURLUnits.render,
              renderURLUnits, hqr'] using hu

private theorem phaseOpaquePath_complete (url : URLRecord)
    (hq : url.query = none) (hfr : url.fragment = none) (hop_empty : url.path = .opaque "")
    (op : ValidOpaquePath) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseOpaquePath url [] (op.renderList ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder
        { url with path := .opaque (utf8PercentEncodeString inC0EncodeSet op.render) } q? f?), []⟩ := by
  have hno_qf : ∀ c ∈ op.renderList, c ≠ '?' ∧ c ≠ '#' := fun c hc =>
    let p := (validOpaquePath_chars op).1 c hc
    ⟨p.2.2.1, p.2.2.2.1⟩
  have herr_op : validateURLUnitsList op.renderList = [] := by
    simpa [ValidOpaquePath.renderList] using
      (validateURLUnitsList_eq_nil_of_valid excl_opaquePath_props op.u).1
  have henc_op : ∀ b, encodeOpaquePathChars b op.renderList = utf8PercentEncodeString inC0EncodeSet op.render :=
    fun b => by
      rw [encodeOpaquePathChars_eq_utf8PercentEncode_of_no_space b op.renderList (validOpaquePath_no_space op)]
      simp [ValidOpaquePath.render, ValidURLUnits.render, renderURLUnits, ValidOpaquePath.renderList,
        ValidURLUnits.renderList, utf8PercentEncodeString]
  unfold phaseOpaquePath
  cases q? with
  | none =>
      cases f? with
      | none =>
          have hnone : splitFirstChar (fun c => c == '?' || c == '#') (op.renderList ++ qfRenderList none none) =
              (op.renderList, none) := by
            simp only [qfRenderList, List.append_nil]
            apply splitFirstChar_eq_pair_none
            intro c hc
            have h := hno_qf c hc
            simp [beq_false_of_ne h.1, beq_false_of_ne h.2]
          rw [hnone]
          simp [hop_empty, appendOpaquePath, herr_op, attachQueryFragment, henc_op false]
      | some f =>
          have hsome : splitFirstChar (fun c => c == '?' || c == '#') (op.renderList ++ qfRenderList none (some f)) =
              (op.renderList, some ('#', f.renderList)) := by
            apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
            refine ⟨by simp [qfRenderList], rfl, fun c hc => ?_⟩
            have h := hno_qf c hc
            simp [beq_false_of_ne h.1, beq_false_of_ne h.2]
          rw [hsome]
          simp only [List.nil_append, herr_op, show ('#' == '?') = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          have hpf := phaseFragment_complete
            { url with path := .opaque (utf8PercentEncodeString inC0EncodeSet op.render) } hfr f
          simpa [hop_empty, appendOpaquePath, attachQueryFragment, hq, henc_op true] using hpf
  | some q =>
      have hsome : splitFirstChar (fun c => c == '?' || c == '#') (op.renderList ++ qfRenderList (some q) f?) =
          (op.renderList, some ('?', q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD []))) := by
        apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
        refine ⟨by cases f? <;> simp [qfRenderList], rfl, fun c hc => ?_⟩
        have h := hno_qf c hc
        simp [beq_false_of_ne h.1, beq_false_of_ne h.2]
      rw [hsome]
      simp only [List.nil_append, herr_op, beq_self_eq_true, ↓reduceIte]
      have hpq := phaseQuery_complete
        { url with path := .opaque (utf8PercentEncodeString inC0EncodeSet op.render) } hq hfr q f?
      cases f? <;> simpa [hop_empty, appendOpaquePath, attachQueryFragment, henc_op true] using hpq

private theorem phaseOpaquePath_sound (url : URLRecord)
    (hq : url.query = none) (hfr : url.fragment = none) (hop_empty : url.path = .opaque "")
    (cs : List Char) (hns : cs.head? ≠ some '/') {u : URLRecord}
    (hp : phaseOpaquePath url [] cs = ⟨some u, []⟩) :
    ∃ (op : ValidOpaquePath) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      cs = op.renderList ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder
        { url with path := .opaque (utf8PercentEncodeString inC0EncodeSet op.render) } q? f? := by
  unfold phaseOpaquePath at hp
  cases hsp : splitFirstChar (fun c => c == '?' || c == '#') cs with
  | mk opChars tail? =>
      rw [hsp] at hp
      have mkOpaquePath (herr : validateURLUnitsList opChars = [])
          (hnoq : ∀ c ∈ opChars, c ≠ '?') (hop_ns : opChars.head? ≠ some '/') :
          ∃ op : ValidOpaquePath, op.renderList = opChars := by
        rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_opaquePath_props opChars herr
          (fun c hc => beq_false_of_ne (hnoq c hc)) with ⟨body, hb⟩
        have hns' : body.renderList.head? ≠ some '/' := by rwa [hb]
        exact ⟨⟨body, hns'⟩, hb⟩
      have enc_eq : ∀ b (op : ValidOpaquePath), op.renderList = opChars →
          encodeOpaquePathChars b opChars = utf8PercentEncodeString inC0EncodeSet op.render := by
        intro b op hop
        rw [← hop, encodeOpaquePathChars_eq_utf8PercentEncode_of_no_space b op.renderList (validOpaquePath_no_space op)]
        simp [ValidOpaquePath.render, ValidURLUnits.render, renderURLUnits, ValidOpaquePath.renderList,
          ValidURLUnits.renderList, utf8PercentEncodeString]
      cases tail? with
      | none =>
          simp only [List.nil_append, ParseOutcome.mk.injEq, Option.some.injEq] at hp
          rcases hp with ⟨hu, herr⟩
          have hcs_op : cs = opChars := (splitFirstChar_none_fst _ _ _ hsp).symm
          have hfs := (splitFirstChar_eq_none_iff (fun c => c == '?' || c == '#') cs).mp (hcs_op ▸ hsp)
          have hnoq : ∀ c ∈ opChars, c ≠ '?' := fun c hc => by
            have hb := hfs c (by rw [hcs_op]; exact hc)
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
            exact hb.1
          have hop_ns : opChars.head? ≠ some '/' := by rwa [← hcs_op]
          rcases mkOpaquePath herr hnoq hop_ns with ⟨op, hop⟩
          refine ⟨op, none, none, ?_, ?_⟩
          · simp [hcs_op, hop, qfRenderList]
          · rw [← hu]
            simp [hop_empty, appendOpaquePath, attachQueryFragment, enc_eq false op hop]
      | some p =>
          rcases p with ⟨d, tail⟩
          have hfs := (splitFirstChar_eq_some_iff (fun c => c == '?' || c == '#') cs opChars d tail).mp hsp
          have hnoq : ∀ c ∈ opChars, c ≠ '?' := fun c hc => by
            have hb := hfs.2.2 c hc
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
                (phaseQuery_errors_prefix _ (validateURLUnitsList opChars) tail)
                (by simpa using congrArg ParseOutcome.errors hp)
            rw [herr] at hp
            rcases mkOpaquePath herr hnoq hop_ns with ⟨op, hop⟩
            rcases phaseQuery_sound
              { url with path := appendOpaquePath url.path (encodeOpaquePathChars true opChars) }
              hq hfr tail hp with ⟨q, f?, htail, hu⟩
            refine ⟨op, some q, f?, ?_, ?_⟩
            · cases f? <;> simp [hfs.1, hop, qfRenderList, htail]
            · simpa [hop_empty, appendOpaquePath, enc_eq true op hop] using hu
          · have hd_hash : d = '#' := by
              have hbd := hfs.2.1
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
                (by simpa using congrArg ParseOutcome.errors hp)
            rw [herr] at hp
            rcases mkOpaquePath herr hnoq hop_ns with ⟨op, hop⟩
            rcases phaseFragment_sound
              { url with path := appendOpaquePath url.path (encodeOpaquePathChars true opChars) }
              hfr tail hp with ⟨f, htail, hu⟩
            refine ⟨op, none, some f, ?_, ?_⟩
            · simp [hfs.1, hop, qfRenderList, htail]
            · simpa [hop_empty, appendOpaquePath, enc_eq true op hop] using hu

/-! ### `phasePathBody` and `phasePath` Algebra -/

private theorem percentEncodeByteList_ne_2e (b : UInt8) (hb : b.toNat ≠ 0x2E) :
    (percentEncodeByteList b).map asciiLowerChar ≠ ['%', '2', 'e'] := by
  have hhi : ∀ d : Fin 16, asciiLowerChar (upperHexDigitChar d.val) = '2' → d.val = 2 := by decide
  have hlo : ∀ d : Fin 16, asciiLowerChar (upperHexDigitChar d.val) = 'e' → d.val = 14 := by decide
  intro heq
  simp only [percentEncodeByteList, List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
  have hlt1 : b.toNat >>> 4 < 16 := by
    have := b.toNat_lt
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have h1 : b.toNat >>> 4 = 2 := hhi ⟨b.toNat >>> 4, hlt1⟩ heq.2.1
  have hmod : b.toNat &&& 0xF = b.toNat % 16 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod b.toNat 4
  have hlt2 : b.toNat &&& 0xF < 16 := by rw [hmod]; omega
  have h2 : b.toNat &&& 0xF = 14 := hlo ⟨b.toNat &&& 0xF, hlt2⟩ heq.2.2
  rw [Nat.shiftRight_eq_div_pow] at h1
  rw [hmod] at h2
  omega

private theorem no_non2e_pct_in_dot_lower :
    ∀ (xs pre post : List Char) (a b : Char),
      (a ≠ '2' ∨ b ≠ 'e') →
      (xs = ['.'] ∨ xs = ['%', '2', 'e'] ∨ xs = ['.', '.'] ∨
       xs = ['.', '%', '2', 'e'] ∨ xs = ['%', '2', 'e', '.'] ∨
       xs = ['%', '2', 'e', '%', '2', 'e']) →
      xs ≠ pre ++ '%' :: a :: b :: post := by
  intro xs pre post a b hab hxs heq
  have hlen : xs.length ≤ 6 := by
    rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpre_len : pre.length ≤ 3 := by
    have hl := congrArg List.length heq
    simp only [List.length_append, List.length_cons] at hl
    omega
  rcases pre with _ | ⟨x0, pre1⟩
  · rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at heq <;>
      rcases hab with ha | hb <;> first | exact ha heq.1.symm | exact hb heq.2.1.symm
  · rcases pre1 with _ | ⟨x1, pre2⟩
    · rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at heq <;>
        rcases hab with ha | hb <;> first | exact ha heq.2.1.symm | exact hb heq.2.2.1.symm
    · rcases pre2 with _ | ⟨x2, pre3⟩
      · rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at heq
      · rcases pre3 with _ | ⟨x3, pre4⟩
        · rcases hxs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at heq <;>
            rcases hab with ha | hb <;> first | exact ha heq.2.2.2.1.symm | exact hb heq.2.2.2.2.1.symm
        · simp at hpre_len

private theorem inPathEncodeSet_nonASCII {b : UInt8} (hb : b.toNat > 0x7E) :
    inPathEncodeSet (Char.ofNat b.toNat) = true := by
  simp [inPathEncodeSet, inQueryEncodeSet, inC0EncodeSet_nonASCII hb]

private theorem utf8PercentEncodeChar_eq_singleton {inSet : Char → Bool} {c : Char}
    (hc : c.toNat ≤ 0x7F) (hf : inSet c = false) :
    utf8PercentEncodeCharList inSet [c] = [c] := by
  have hhasc := (utf8EncodeCharList_nonempty_and_range c).2.1 hc
  simp only [utf8PercentEncodeCharList, utf8EncodeList, hhasc,
    utf8PercentEncodeBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Char.ofNat_toNat, hf]
  simp

private theorem utf8PercentEncodeCharList_eq_self {inSet : Char → Bool} (cs : List Char)
    (hcs : ∀ c ∈ cs, c.toNat ≤ 0x7F ∧ inSet c = false) :
    utf8PercentEncodeCharList inSet cs = cs := by
  induction cs with
  | nil => simp [utf8PercentEncodeCharList, utf8PercentEncodeBytes, utf8EncodeList]
  | cons c rest ih =>
      have hc := hcs c List.mem_cons_self
      have h1 := utf8PercentEncodeChar_eq_singleton hc.1 hc.2
      have hrest := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      rw [utf8PercentEncodeList_cons inSet c rest, h1, hrest]
      rfl

private theorem utf8PercentEncode_dot_imp_eq (cs : List Char)
    (hdot : isSingleDotSegment (utf8PercentEncodeList inPathEncodeSet cs) = true ∨
            isDoubleDotSegment (utf8PercentEncodeList inPathEncodeSet cs) = true) :
    utf8PercentEncodeList inPathEncodeSet cs = String.ofList cs := by
  have hall : ∀ c ∈ cs, c.toNat ≤ 0x7F ∧ inPathEncodeSet c = false :=
    Classical.byContradiction fun hnot => by
    have ⟨c, hc⟩ := Classical.not_forall.mp hnot
    have hmem : c ∈ cs := Classical.byContradiction fun hnm => hc (fun hm => False.elim (hnm hm))
    have hbad : c.toNat ≤ 0x7F → inPathEncodeSet c ≠ false := fun hle hf => hc (fun _ => ⟨hle, hf⟩)
    rcases List.append_of_mem hmem with ⟨pre, post, rfl⟩
    have hchunk : ∃ a b, (utf8PercentEncodeCharList inPathEncodeSet [c]).map asciiLowerChar =
        '%' :: a :: b :: (utf8PercentEncodeBytes inPathEncodeSet (utf8EncodeList [c]).tail).map asciiLowerChar ∧
        (a ≠ '2' ∨ b ≠ 'e') := by
      rcases utf8EncodeCharList_nonempty_and_range c with ⟨hne, hasc, hnon⟩
      cases henc : utf8EncodeCharList c with
      | nil => exact False.elim (hne henc)
      | cons b0 bs0 =>
          have hb0_inSet : inPathEncodeSet (Char.ofNat b0.toNat) = true ∧ b0.toNat ≠ 0x2E := by
            by_cases hgt : c.toNat > 0x7F
            · have hb_gt := hnon hgt b0 (by rw [henc]; simp)
              exact ⟨inPathEncodeSet_nonASCII (by omega), by omega⟩
            · have hle : c.toNat ≤ 0x7F := by omega
              have henc1 := hasc hle
              rw [henc] at henc1
              simp only [List.cons.injEq] at henc1
              have hb0_eq : b0 = c.toNat.toUInt8 := henc1.1
              have hmod : (c.toNat.toUInt8).toNat = c.toNat := by
                rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              have hc_of : Char.ofNat b0.toNat = c := by
                rw [hb0_eq, hmod]; exact Char.ofNat_toNat c
              have hc_in : inPathEncodeSet c = true := Bool.eq_true_of_ne_false (hbad hle)
              have hne_dot : c ≠ '.' := fun he => by subst he; revert hc_in; decide
              have hne_2e : b0.toNat ≠ 0x2E := fun he =>
                hne_dot (Char.toNat_inj.mp (by rw [hb0_eq, hmod] at he; exact he))
              exact ⟨by rwa [hc_of], hne_2e⟩
          have hpb_eq : utf8PercentEncodeCharList inPathEncodeSet [c] =
              percentEncodeByteList b0 ++ utf8PercentEncodeBytes inPathEncodeSet bs0 := by
            simp [utf8PercentEncodeCharList, utf8EncodeList, henc, utf8PercentEncodeBytes, hb0_inSet.1]
          have hne2e := percentEncodeByteList_ne_2e b0 hb0_inSet.2
          refine ⟨asciiLowerChar (upperHexDigitChar (b0.toNat >>> 4)),
            asciiLowerChar (upperHexDigitChar (b0.toNat &&& 0xF)), ?_, ?_⟩
          · rw [hpb_eq, List.map_append]
            simp [percentEncodeByteList, show asciiLowerChar '%' = '%' from by decide,
              utf8EncodeList, henc]
          · by_cases hc1 : asciiLowerChar (upperHexDigitChar (b0.toNat >>> 4)) = '2'
            · right; intro hc2; apply hne2e
              simp [percentEncodeByteList, show asciiLowerChar '%' = '%' from by decide, hc1, hc2]
            · exact Or.inl hc1
    rcases hchunk with ⟨a, b, hch, hab⟩
    have hlower : (utf8PercentEncodeList inPathEncodeSet (pre ++ c :: post)).toList.map asciiLowerChar =
        (utf8PercentEncodeCharList inPathEncodeSet pre).map asciiLowerChar ++
          '%' :: a :: b ::
            ((utf8PercentEncodeBytes inPathEncodeSet (utf8EncodeList [c]).tail).map asciiLowerChar ++
              (utf8PercentEncodeCharList inPathEncodeSet post).map asciiLowerChar) := by
      have hsplit : utf8PercentEncodeCharList inPathEncodeSet (pre ++ c :: post) =
          utf8PercentEncodeCharList inPathEncodeSet pre ++
            utf8PercentEncodeCharList inPathEncodeSet [c] ++
            utf8PercentEncodeCharList inPathEncodeSet post := by
        simp [utf8PercentEncodeCharList, utf8PercentEncodeBytes, utf8EncodeList, List.flatMap_append]
      simp only [utf8PercentEncodeList, String.toList_ofList, hsplit, List.map_append]
      rw [hch]
      simp [List.append_assoc]
    have hxs_cases :
        let xs := (utf8PercentEncodeList inPathEncodeSet (pre ++ c :: post)).toList.map asciiLowerChar
        xs = ['.'] ∨ xs = ['%', '2', 'e'] ∨ xs = ['.', '.'] ∨
        xs = ['.', '%', '2', 'e'] ∨ xs = ['%', '2', 'e', '.'] ∨
        xs = ['%', '2', 'e', '%', '2', 'e'] := by
      rcases hdot with hs | hd
      · simp only [isSingleDotSegment, Bool.or_eq_true, beq_iff_eq] at hs
        rcases hs with hs | hs <;>
        · have h := congrArg String.toList hs
          simp only [asciiLowercase, String.toList_ofList] at h
          first | exact Or.inl h | exact Or.inr (Or.inl h)
      · simp only [isDoubleDotSegment, Bool.or_eq_true, beq_iff_eq, or_assoc] at hd
        rcases hd with hd | hd | hd | hd <;>
        · have h := congrArg String.toList hd
          simp only [asciiLowercase, String.toList_ofList] at h
          first
            | exact Or.inr (Or.inr (Or.inl h))
            | exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    exact no_non2e_pct_in_dot_lower _ _ _ a b hab hxs_cases hlower
  have henc_cs := utf8PercentEncodeCharList_eq_self cs hall
  simp [utf8PercentEncodeList, henc_cs]

private theorem asciiLowerChar_dot_chars_safe {c : Char}
    (hc : asciiLowerChar c = '.' ∨ asciiLowerChar c = '%' ∨
          asciiLowerChar c = '2' ∨ asciiLowerChar c = 'e') :
    c.toNat ≤ 0x7F ∧ inPathEncodeSet c = false := by
  by_cases hup : isASCIIUpperAlpha c
  · have hrange : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A := by
      simpa [isASCIIUpperAlpha, Bool.and_eq_true, decide_eq_true_eq] using hup
    have hlow : asciiLowerChar c = Char.ofNat (c.toNat + 0x20) := by simp [asciiLowerChar, hup]
    have hnat : c.toNat + 0x20 = 0x2E ∨ c.toNat + 0x20 = 0x25 ∨
        c.toNat + 0x20 = 0x32 ∨ c.toNat + 0x20 = 0x65 := by
      rcases hc with h | h | h | h <;>
      · have hn := congrArg Char.toNat (hlow.symm.trans h)
        rw [char_ofNat_toNat_lt (Or.inl (by omega))] at hn
        first
          | exact Or.inl (by simpa using hn)
          | exact Or.inr (Or.inl (by simpa using hn))
          | exact Or.inr (Or.inr (Or.inl (by simpa using hn)))
          | exact Or.inr (Or.inr (Or.inr (by simpa using hn)))
    have hc_E : c = 'E' := Char.toNat_inj.mp (by change c.toNat = 0x45; omega)
    subst hc_E; decide
  · have heq : c = asciiLowerChar c := by simp [asciiLowerChar, hup]
    rw [heq]
    rcases hc with h | h | h | h <;> rw [h] <;> decide

private theorem doubleDot_encode_eq {s : String} (h : isDoubleDotSegment s = true) :
    utf8PercentEncodeList inPathEncodeSet s.toList = s := by
  have hall : ∀ c ∈ s.toList, c.toNat ≤ 0x7F ∧ inPathEncodeSet c = false := by
    intro c hc
    have hmap : asciiLowerChar c ∈ s.toList.map asciiLowerChar := List.mem_map_of_mem hc
    simp only [isDoubleDotSegment, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
    have hchar : asciiLowerChar c = '.' ∨ asciiLowerChar c = '%' ∨
        asciiLowerChar c = '2' ∨ asciiLowerChar c = 'e' := by
      rcases h with he | he | he | he
      · have hl : s.toList.map asciiLowerChar = ['.', '.'] := by
          simpa [asciiLowercase] using congrArg String.toList he
        rw [hl] at hmap
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmap
        rcases hmap with h1 | h1 <;> exact Or.inl h1
      · have hl : s.toList.map asciiLowerChar = ['.', '%', '2', 'e'] := by
          simpa [asciiLowercase] using congrArg String.toList he
        rw [hl] at hmap
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmap
        rcases hmap with h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h1))
      · have hl : s.toList.map asciiLowerChar = ['%', '2', 'e', '.'] := by
          simpa [asciiLowercase] using congrArg String.toList he
        rw [hl] at hmap
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmap
        rcases hmap with h1 | h1 | h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h1))
        · exact Or.inl h1
      · have hl : s.toList.map asciiLowerChar = ['%', '2', 'e', '%', '2', 'e'] := by
          simpa [asciiLowercase] using congrArg String.toList he
        rw [hl] at hmap
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmap
        rcases hmap with h1 | h1 | h1 | h1 | h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h1))
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h1))
    exact asciiLowerChar_dot_chars_safe hchar
  have hcl := utf8PercentEncodeCharList_eq_self s.toList hall
  have heq : utf8PercentEncodeList inPathEncodeSet s.toList = String.ofList s.toList := by
    simp [utf8PercentEncodeList, hcl]
  simpa using heq

private theorem applyPhasePathSegment_nonSlash_eq_none (url : URLRecord) (buf : List Char) (c : Option Char)
    (hc : c = none ∨ ∃ d, c = some d ∧ d ≠ '/' ∧ (!url.isSpecial ∨ d ≠ '\\')) :
    applyPhasePathSegment url buf c = ((applyPhasePathSegment url buf none).1, []) := by
  unfold applyPhasePathSegment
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
  simp [hnot, hnc]

private theorem applyPhasePathSegment_scheme' (url : URLRecord) (buf : List Char) (c : Option Char) :
    (applyPhasePathSegment url buf c).1.scheme = url.scheme := by
  dsimp only [applyPhasePathSegment]
  have hsh : url.shortenPath.scheme = url.scheme := by
    unfold URLRecord.shortenPath
    cases url.path with
    | «opaque» _ => rfl
    | list segs =>
        dsimp only
        split <;> split <;> rfl
  split
  · split <;> simp [hsh]
  · split
    · simp
    · split <;> simp

private theorem applyPhasePathSegment_isSpecial' (url : URLRecord) (buf : List Char) (c : Option Char) :
    (applyPhasePathSegment url buf c).1.isSpecial = url.isSpecial := by
  simp [URLRecord.isSpecial, applyPhasePathSegment_scheme']

private theorem applyPhasePathSegment_query_fragment (url : URLRecord) (buf : List Char) (c : Option Char) :
    (applyPhasePathSegment url buf c).1.query = url.query ∧
    (applyPhasePathSegment url buf c).1.fragment = url.fragment := by
  dsimp only [applyPhasePathSegment]
  have hsh : url.shortenPath.query = url.query ∧ url.shortenPath.fragment = url.fragment := by
    unfold URLRecord.shortenPath
    cases url.path with
    | «opaque» _ => exact ⟨rfl, rfl⟩
    | list segs =>
        dsimp only
        split <;> split <;> exact ⟨rfl, rfl⟩
  split
  · split <;> simp [hsh]
  · split
    · simp
    · split <;> simp

private theorem applyPhasePathSegment_eq_applyPathSegment (url : URLRecord) (seg : ValidURLPathSegment)
    (isSlash : Bool) :
    applyPhasePathSegment url (evalPathSegmentBytes seg).toList (if isSlash then some '/' else none) =
      (applyPathSegment url seg (!isSlash), []) := by
  have hnot_bs : (url.isSpecial && ((if isSlash then some '/' else none) == some '\\')) = false := by
    cases isSlash <;> simp
  have hisSlash : ((if isSlash then some '/' else none) == some '/' ||
      (url.isSpecial && ((if isSlash then some '/' else none) == some '\\'))) = isSlash := by
    cases isSlash <;> simp
  cases seg with
  | doubleDot s hs =>
      have henc : evalPathSegmentBytes (.doubleDot s hs) = s := by
        simpa [evalPathSegmentBytes, ValidURLPathSegment.renderList] using doubleDot_encode_eq hs
      unfold applyPhasePathSegment applyPathSegment
      simp only [henc, String.ofList_toList, hs, ↓reduceIte, hnot_bs]
      cases isSlash <;> simp
  | singleDot s hs =>
      have henc : evalPathSegmentBytes (.singleDot s hs) = s := by
        simp only [evalPathSegmentBytes, ValidURLPathSegment.renderList]
        rcases singleDotSegment_eq_cases hs with rfl | rfl | rfl <;> decide
      have hnd := singleDot_not_doubleDot hs
      unfold applyPhasePathSegment applyPathSegment
      simp only [henc, String.ofList_toList, hnd, Bool.false_eq_true, ↓reduceIte, hs, Bool.true_and,
        hnot_bs]
      cases isSlash <;> simp
  | regular u hnot1 hnot2 =>
      have hns : isSingleDotSegment (evalPathSegmentBytes (.regular u hnot1 hnot2)) = false := by
        cases hs : isSingleDotSegment (evalPathSegmentBytes (.regular u hnot1 hnot2))
        · rfl
        · exfalso
          have heq := utf8PercentEncode_dot_imp_eq u.renderList (Or.inl hs)
          have hrender : evalPathSegmentBytes (.regular u hnot1 hnot2) = u.render := by
            simpa [evalPathSegmentBytes, ValidURLPathSegment.renderList, ValidURLUnits.render,
              renderURLUnits, ValidURLUnits.renderList] using heq
          rw [hrender] at hs
          simp [hs] at hnot1
      have hnd : isDoubleDotSegment (evalPathSegmentBytes (.regular u hnot1 hnot2)) = false := by
        cases hd : isDoubleDotSegment (evalPathSegmentBytes (.regular u hnot1 hnot2))
        · rfl
        · exfalso
          have heq := utf8PercentEncode_dot_imp_eq u.renderList (Or.inr hd)
          have hrender : evalPathSegmentBytes (.regular u hnot1 hnot2) = u.render := by
            simpa [evalPathSegmentBytes, ValidURLPathSegment.renderList, ValidURLUnits.render,
              renderURLUnits, ValidURLUnits.renderList] using heq
          rw [hrender] at hd
          simp [hd] at hnot2
      unfold applyPhasePathSegment applyPathSegment
      simp only [String.ofList_toList, hnd, Bool.false_eq_true, ↓reduceIte, hns, Bool.false_and,
        Bool.not_false, hnot_bs]
      split <;> rfl

private theorem evalPathSegmentBytes_toList (seg : ValidURLPathSegment) :
    utf8PercentEncodeCharList inPathEncodeSet seg.renderList = (evalPathSegmentBytes seg).toList := by
  simp [evalPathSegmentBytes, utf8PercentEncodeList]

private theorem phasePathBody_no_slash_append (url : URLRecord) (errs : List ValidationError)
    (buf : List Char) (endDelim : Option Char) (seg rest : List Char)
    (hseg : ∀ c ∈ seg, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\')) :
    phasePathBody url errs buf endDelim (seg ++ '/' :: rest) =
      phasePathBody (applyPhasePathSegment url (buf ++ utf8PercentEncodeCharList inPathEncodeSet seg) (some '/')).1
        (errs ++ validateURLUnitsList seg) [] endDelim rest := by
  induction seg generalizing errs buf with
  | nil =>
      simp only [List.nil_append, validateURLUnitsList, List.append_nil]
      conv => lhs; unfold phasePathBody
      have hseg0 : (applyPhasePathSegment url buf (some '/')).2 = [] := by
        unfold applyPhasePathSegment
        simp [show ('/' == '\\') = false from by decide]
      simp [hseg0, show utf8PercentEncodeCharList inPathEncodeSet [] = [] from by
        simp [utf8PercentEncodeCharList, utf8EncodeList, utf8PercentEncodeBytes]]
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
      rw [ih (errs ++ validateURLUnitHead ch xs) (buf ++ utf8PercentEncodeCharList inPathEncodeSet [ch]) hxs]
      simp only [List.append_assoc]
      rw [utf8PercentEncodeList_cons inPathEncodeSet ch xs]
      conv => rhs; arg 2; unfold validateURLUnitsList

private theorem phasePathBody_no_slash_end (url : URLRecord) (errs : List ValidationError)
    (buf : List Char) (endDelim : Option Char) (seg : List Char)
    (hseg : ∀ c ∈ seg, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\'))
    (hed : endDelim = none ∨ ∃ d, endDelim = some d ∧ d ≠ '/' ∧ (!url.isSpecial ∨ d ≠ '\\')) :
    phasePathBody url errs buf endDelim seg =
      ((applyPhasePathSegment url (buf ++ utf8PercentEncodeCharList inPathEncodeSet seg) none).1,
       errs ++ validateURLUnitsList seg) := by
  induction seg generalizing errs buf with
  | nil =>
      simp only [validateURLUnitsList]
      unfold phasePathBody
      rw [applyPhasePathSegment_nonSlash_eq_none url buf endDelim hed]
      simp [show utf8PercentEncodeCharList inPathEncodeSet [] = [] from by
        simp [utf8PercentEncodeCharList, utf8EncodeList, utf8PercentEncodeBytes]]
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
      rw [ih (errs ++ validateURLUnitHead ch xs) (buf ++ utf8PercentEncodeCharList inPathEncodeSet [ch]) hxs]
      simp only [List.append_assoc]
      rw [utf8PercentEncodeList_cons inPathEncodeSet ch xs]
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
        let p := validURLPathSegment_list_chars s c hc
        ⟨p.2.1, Or.inr p.2.2.1⟩
      have herr_s : validateURLUnitsList s.renderList = [] := by
        rw [← s.toUnits_renderList]
        exact (validateURLUnitsList_eq_nil_of_valid excl_pathSeg_props s.toUnits).1
      cases rest with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.intercalate_singleton]
          rw [phasePathBody_no_slash_end url errs [] endDelim s.renderList hs_chars hed]
          have hap := applyPhasePathSegment_eq_applyPathSegment url s false
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hap
          simp [List.nil_append, herr_s, List.append_nil, evalPathSegmentBytes_toList, hap,
            evalSegmentsAux]
      | cons s2 rs =>
          rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp),
            List.append_assoc, List.singleton_append]
          rw [phasePathBody_no_slash_append url errs [] endDelim s.renderList _ hs_chars]
          have hap := applyPhasePathSegment_eq_applyPathSegment url s true
          simp only [↓reduceIte, Bool.not_true] at hap
          simp only [List.nil_append, herr_s, List.append_nil, evalPathSegmentBytes_toList, hap]
          have hed' : endDelim = none ∨ ∃ d, endDelim = some d ∧ d ≠ '/' ∧
              (!(applyPathSegment url s false).isSpecial ∨ d ≠ '\\') := by
            have hsp_eq : (applyPathSegment url s false).isSpecial = url.isSpecial := by
              have := congrArg (fun x => x.1.isSpecial) hap
              rw [← this]
              exact applyPhasePathSegment_isSpecial' url (evalPathSegmentBytes s).toList (some '/')
            simpa [hsp_eq] using hed
          simpa [evalSegmentsAux] using ih _ errs hed' (by simp)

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
          have hcs_p : seg = pChars := splitFirstChar_none_fst _ _ _ hsp
          rw [hcs_p] at hsp
          have hfs := (splitFirstChar_eq_none_iff _ pChars).mp hsp
          have hseg_chars : ∀ c ∈ pChars, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\') := fun c hc => by
            have hb := hfs c hc
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
            exact ⟨hb.1, by cases hsp_u : url.isSpecial <;> simp_all⟩
          rw [phasePathBody_no_slash_end url [] [] endDelim pChars hseg_chars hed] at hp
          simp only [List.nil_append, Prod.mk.injEq] at hp
          rcases hp with ⟨hu, herr⟩
          have hno_excl : ∀ c ∈ pChars, (isURLPathSegmentExcluded) c = false := fun c hc => by
            simp [isURLPathSegmentExcluded, beq_false_of_ne (hseg_chars c hc).1,
              beq_false_of_ne (hnqf c hc).1]
          rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_pathSeg_props pChars herr hno_excl with ⟨u0, hu0⟩
          let s := ValidURLPathSegment.ofUnits u0
          have hs : s.renderList = pChars := (ValidURLPathSegment.ofUnits_renderList u0).trans hu0
          have hap := applyPhasePathSegment_eq_applyPathSegment url s false
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hap
          refine ⟨[s], by simp, ?_, ?_⟩
          · simpa using hs
          · have hev : (evalPathSegmentBytes s).toList =
                utf8PercentEncodeCharList inPathEncodeSet pChars := by
              rw [← evalPathSegmentBytes_toList s, hs]
            rw [← hev, hap] at hu
            simpa [evalSegmentsAux] using hu
      | some p =>
          rcases p with ⟨d, rest⟩
          have hfs := (splitFirstChar_eq_some_iff _ pChars seg d rest).mp hsp
          have hseg_chars : ∀ c ∈ seg, c ≠ '/' ∧ (!url.isSpecial ∨ c ≠ '\\') := fun c hc => by
            have hb := hfs.2.2 c hc
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
            exact ⟨hb.1, by cases hsp_u : url.isSpecial <;> simp_all⟩
          have hlen_lt : rest.length < pChars.length := by
            have h := congrArg List.length hfs.1
            simp only [List.length_append, List.length_cons] at h
            omega
          have hd_spec : d = '/' ∨ (url.isSpecial = true ∧ d = '\\') := by
            have hb := hfs.2.1
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
            exact hb
          rcases hd_spec with rfl | ⟨hsp_u, rfl⟩
          · rw [hfs.1] at hp
            rw [phasePathBody_no_slash_append url [] [] endDelim seg rest hseg_chars] at hp
            simp only [List.nil_append] at hp
            have herr_seg : validateURLUnitsList seg = [] :=
              eq_nil_of_append_eq_nil_prefix
                (phasePathBody_errors_prefix _ (validateURLUnitsList seg) [] endDelim rest)
                (by simpa using congrArg Prod.snd hp)
            rw [herr_seg] at hp
            have hno_excl : ∀ c ∈ seg, (isURLPathSegmentExcluded) c = false := fun c hc => by
              simp [isURLPathSegmentExcluded, beq_false_of_ne (hseg_chars c hc).1,
                beq_false_of_ne (hnqf c (by rw [hfs.1]; simp [hc])).1]
            rcases validURLUnits_of_validateURLUnitsList_eq_nil excl_pathSeg_props seg herr_seg hno_excl with ⟨u0, hu0⟩
            let s0 := ValidURLPathSegment.ofUnits u0
            have hs0 : s0.renderList = seg := (ValidURLPathSegment.ofUnits_renderList u0).trans hu0
            have hap := applyPhasePathSegment_eq_applyPathSegment url s0 true
            simp only [↓reduceIte, Bool.not_true] at hap
            have hev : utf8PercentEncodeCharList inPathEncodeSet seg = (evalPathSegmentBytes s0).toList := by
              rw [← hs0, evalPathSegmentBytes_toList]
            rw [hev, hap] at hp
            dsimp only at hp
            have hed' : endDelim = none ∨ ∃ d, endDelim = some d ∧ d ≠ '/' ∧
                (!(applyPathSegment url s0 false).isSpecial ∨ d ≠ '\\') := by
              have hsp_eq : (applyPathSegment url s0 false).isSpecial = url.isSpecial := by
                have := congrArg (fun x => x.1.isSpecial) hap
                rw [← this]
                exact applyPhasePathSegment_isSpecial' url (evalPathSegmentBytes s0).toList (some '/')
              simpa [hsp_eq] using hed
            have hnqf_rest : ∀ c ∈ rest, c ≠ '?' ∧ c ≠ '#' := fun c hc =>
              hnqf c (by rw [hfs.1]; simp [hc])
            rcases phasePathBody_sound _ endDelim hed' rest hnqf_rest hp with ⟨rsegs, hrne, hri, hru⟩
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
                  simp only [evalSegmentsAux]
                  exact hru
          · exfalso
            have step_bs : phasePathBody url [] [] endDelim (seg ++ '\\' :: rest) =
                phasePathBody (applyPhasePathSegment url (utf8PercentEncodeCharList inPathEncodeSet seg) (some '\\')).1
                  (validateURLUnitsList seg ++ [.invalidReverseSolidus]) [] endDelim rest := by
              have hsc := hseg_chars
              clear hsp hfs hlen_lt hnqf hp hseg_chars
              suffices ∀ (errs : List ValidationError) (buf : List Char),
                  phasePathBody url errs buf endDelim (seg ++ '\\' :: rest) =
                    phasePathBody (applyPhasePathSegment url (buf ++ utf8PercentEncodeCharList inPathEncodeSet seg) (some '\\')).1
                      (errs ++ validateURLUnitsList seg ++ [.invalidReverseSolidus]) [] endDelim rest by
                simpa using this [] []
              intro errs buf
              induction seg generalizing errs buf with
              | nil =>
                  simp only [List.nil_append, List.append_nil, validateURLUnitsList]
                  conv => lhs; unfold phasePathBody
                  have hseg0 : (applyPhasePathSegment url buf (some '\\')).2 = [.invalidReverseSolidus] := by
                    unfold applyPhasePathSegment; simp [hsp_u]
                  simp [hsp_u, hseg0, show utf8PercentEncodeCharList inPathEncodeSet [] = [] from by
                    simp [utf8PercentEncodeCharList, utf8EncodeList, utf8PercentEncodeBytes]]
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
                  rw [ih hxs (errs ++ validateURLUnitHead ch xs) (buf ++ utf8PercentEncodeCharList inPathEncodeSet [ch])]
                  have hv : validateURLUnitsList (ch :: xs) =
                      validateURLUnitHead ch xs ++ validateURLUnitsList xs := rfl
                  rw [hv]
                  simp only [List.append_assoc]
                  rw [utf8PercentEncodeList_cons inPathEncodeSet ch xs]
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

private theorem applyPathSegment_query_fragment (url : URLRecord) (seg : ValidURLPathSegment)
    (isLast : Bool) :
    (applyPathSegment url seg isLast).query = url.query ∧
    (applyPathSegment url seg isLast).fragment = url.fragment := by
  have h1 := applyPhasePathSegment_query_fragment url (evalPathSegmentBytes seg).toList (if !isLast then some '/' else none)
  have hap := applyPhasePathSegment_eq_applyPathSegment url seg (!isLast)
  simp only [Bool.not_not] at hap
  rw [hap] at h1
  exact h1

private theorem applyPathSegment_isSpecial (url : URLRecord) (seg : ValidURLPathSegment)
    (isLast : Bool) :
    (applyPathSegment url seg isLast).isSpecial = url.isSpecial := by
  have h1 := applyPhasePathSegment_isSpecial' url (evalPathSegmentBytes seg).toList (if !isLast then some '/' else none)
  have hap := applyPhasePathSegment_eq_applyPathSegment url seg (!isLast)
  simp only [Bool.not_not] at hap
  rw [hap] at h1
  exact h1

private theorem evalSegmentsAux_query_fragment (url : URLRecord) (hq : url.query = none)
    (hfr : url.fragment = none) (segs : List ValidURLPathSegment) (hne : segs ≠ []) :
    (evalSegmentsAux url segs).query = none ∧ (evalSegmentsAux url segs).fragment = none := by
  induction segs generalizing url with
  | nil => exact False.elim (hne rfl)
  | cons s rs ih =>
      cases rs with
      | nil =>
          have hp' := applyPathSegment_query_fragment url s true
          exact ⟨hp'.1.trans hq, hp'.2.trans hfr⟩
      | cons s2 rs2 =>
          have hp' := applyPathSegment_query_fragment url s false
          exact ih _ (hp'.1.trans hq) (hp'.2.trans hfr) (by simp)

private theorem phasePath_complete (url : URLRecord)
    (hq : url.query = none) (hfr : url.fragment = none)
    (segs : List ValidURLPathSegment) (hne : segs ≠ [])
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phasePath url [] [] (List.intercalate ['/'] (segs.map (·.renderList)) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalSegmentsAux url segs) q? f?), []⟩ := by
  have hno_qf : ∀ c ∈ List.intercalate ['/'] (segs.map (·.renderList)), c ≠ '?' ∧ c ≠ '#' := by
    intro c hc
    rcases mem_intercalate_elem '/' (segs.map (·.renderList)) c hc with ⟨seg, hseg, hcs⟩ | rfl
    · rw [List.mem_map] at hseg
      rcases hseg with ⟨s, _, rfl⟩
      have hp := validURLPathSegment_list_chars s c hcs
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
            simp only [qfRenderList, List.append_nil]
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
            refine ⟨by simp [qfRenderList], rfl, fun c hc => ?_⟩
            have h := hno_qf c hc
            simp [beq_false_of_ne h.1, beq_false_of_ne h.2]
          rw [hsome]
          simp only [Option.map_some, show ('#' == '?') = false from rfl, Bool.false_eq_true, ↓reduceIte]
          have hed : (some '#' : Option Char) = none ∨ ∃ d, (some '#' : Option Char) = some d ∧ d ≠ '/' ∧ (!url.isSpecial ∨ d ≠ '\\') :=
            Or.inr ⟨'#', rfl, by decide, Or.inr (by decide)⟩
          rw [phasePathBody_complete url [] (some '#') hed segs hne]
          have hfr_eval := (evalSegmentsAux_query_fragment url hq hfr segs hne).2
          exact phaseFragment_complete (evalSegmentsAux url segs) hfr_eval f
  | some q =>
      have hsome : splitFirstChar (fun c => c == '?' || c == '#')
          (List.intercalate ['/'] (segs.map (·.renderList)) ++ qfRenderList (some q) f?) =
          (List.intercalate ['/'] (segs.map (·.renderList)),
            some ('?', q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD []))) := by
        apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
        refine ⟨by cases f? <;> simp [qfRenderList], rfl, fun c hc => ?_⟩
        have h := hno_qf c hc
        simp [beq_false_of_ne h.1, beq_false_of_ne h.2]
      rw [hsome]
      simp only [Option.map_some, beq_self_eq_true, ↓reduceIte]
      have hed : (some '?' : Option Char) = none ∨ ∃ d, (some '?' : Option Char) = some d ∧ d ≠ '/' ∧ (!url.isSpecial ∨ d ≠ '\\') :=
        Or.inr ⟨'?', rfl, by decide, Or.inr (by decide)⟩
      rw [phasePathBody_complete url [] (some '?') hed segs hne]
      have hq_eval := evalSegmentsAux_query_fragment url hq hfr segs hne
      exact phaseQuery_complete (evalSegmentsAux url segs) hq_eval.1 hq_eval.2 q f?

private theorem phasePath_sound (url : URLRecord)
    (hq : url.query = none) (hfr : url.fragment = none)
    (cs : List Char) {u : URLRecord}
    (hp : phasePath url [] [] cs = ⟨some u, []⟩) :
    ∃ (segs : List ValidURLPathSegment) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      segs ≠ [] ∧ cs = List.intercalate ['/'] (segs.map (·.renderList)) ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder (evalSegmentsAux url segs) q? f? := by
  unfold phasePath at hp
  dsimp only at hp
  cases hsp : splitFirstChar (fun c => c == '?' || c == '#') cs with
  | mk pChars tail? =>
      have hnqf : ∀ c ∈ pChars, c ≠ '?' ∧ c ≠ '#' := by
        cases tail? with
        | none =>
            have hcs_p : pChars = cs := splitFirstChar_none_fst _ _ _ hsp
            rw [hcs_p] at hsp
            have hfs := (splitFirstChar_eq_none_iff _ cs).mp hsp
            intro c hc
            have hb := hfs c (by rw [← hcs_p]; exact hc)
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
            exact hb
        | some p =>
            have hfs := (splitFirstChar_eq_some_iff _ cs pChars p.1 p.2).mp hsp
            intro c hc
            have hb := hfs.2.2 c hc
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
            exact hb
      cases tail? with
      | none =>
          have hcs_p : pChars = cs := splitFirstChar_none_fst _ _ _ hsp
          rw [hsp] at hp
          simp only [Option.map_none, ParseOutcome.mk.injEq, Option.some.injEq] at hp
          have hbody : phasePathBody url [] [] none pChars = (u, []) := by
            rcases hp with ⟨hu, herr⟩
            exact Prod.ext hu herr
          rcases phasePathBody_sound url none (Or.inl rfl) pChars hnqf hbody with ⟨segs, hne, hri, hru⟩
          refine ⟨segs, none, none, hne, ?_, ?_⟩
          · simp [← hcs_p, hri, qfRenderList]
          · simp [attachQueryFragment, hru]
      | some p =>
          rcases p with ⟨d, rest⟩
          rw [hsp] at hp
          dsimp only [Option.map_some] at hp
          have hfs := (splitFirstChar_eq_some_iff _ cs pChars d rest).mp hsp
          have hed : (some d : Option Char) = none ∨
              ∃ d', (some d : Option Char) = some d' ∧ d' ≠ '/' ∧ (!url.isSpecial ∨ d' ≠ '\\') := by
            have hb := hfs.2.1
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
                    (phaseQuery_errors_prefix { u1 with query := some "" } errs1 rest)
                    (by simpa using congrArg ParseOutcome.errors hp)
                subst herr1
                rcases phasePathBody_sound url (some '?') hed pChars hnqf hbody_eq with ⟨segs, hne, hri, rfl⟩
                have heqf := evalSegmentsAux_query_fragment url hq hfr segs hne
                rcases phaseQuery_sound (evalSegmentsAux url segs) heqf.1 heqf.2 rest hp with
                  ⟨q, f?, hrest, hu⟩
                refine ⟨segs, some q, f?, hne, ?_, hu⟩
                cases f? <;> simp [hfs.1, hri, qfRenderList, hrest]
              · have hdh : d = '#' := by
                  have hb := hfs.2.1
                  simp only [Bool.or_eq_true, beq_iff_eq] at hb
                  rcases hb with hq' | hf'
                  · exact False.elim (hd hq')
                  · exact hf'
                subst hdh
                simp only [show ('#' == '?') = false from rfl, Bool.false_eq_true, ↓reduceIte] at hp
                have herr1 : errs1 = [] :=
                  eq_nil_of_append_eq_nil_prefix
                    (phaseFragment_errors_prefix' { u1 with fragment := some "" } errs1 rest)
                    (by simpa using congrArg ParseOutcome.errors hp)
                subst herr1
                rcases phasePathBody_sound url (some '#') hed pChars hnqf hbody_eq with ⟨segs, hne, hri, rfl⟩
                have heqf := evalSegmentsAux_query_fragment url hq hfr segs hne
                rcases phaseFragment_sound (evalSegmentsAux url segs) heqf.2 rest hp with
                  ⟨f, hrest, hu⟩
                refine ⟨segs, none, some f, hne, ?_, hu⟩
                simp [hfs.1, hri, qfRenderList, hrest]

private theorem segs_head_ne_nil_of_head_ne_slash (segs : List ValidURLPathSegment) (hne : segs ≠ [])
    (cs : List Char) (hinter : List.intercalate ['/'] (segs.map (·.renderList)) = cs)
    (hhead : cs.head? ≠ some '/') :
    match segs with
    | s0 :: _ :: _ => s0.renderList ≠ []
    | _ => True := by
  cases segs with
  | nil => exact False.elim (hne rfl)
  | cons s0 rest =>
      cases rest with
      | nil => trivial
      | cons s1 rs =>
          dsimp only
          rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp)] at hinter
          intro hs0
          rw [hs0, List.nil_append] at hinter
          apply hhead
          rw [← hinter]
          simp

private theorem segs_single_unit_empty_of_nil (segs : List ValidURLPathSegment) (hne : segs ≠ [])
    (hinter : List.intercalate ['/'] (segs.map (·.renderList)) = []) :
    ∃ s0 : ValidURLPathSegment, segs = [s0] ∧ s0.renderList = [] := by
  cases segs with
  | nil => exact False.elim (hne rfl)
  | cons s0 rest =>
      cases rest with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.intercalate_singleton] at hinter
          exact ⟨s0, rfl, hinter⟩
      | cons s1 rs =>
          rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp)] at hinter
          simp at hinter

private theorem evalSegmentsAux_single_empty {url : URLRecord} {s0 : ValidURLPathSegment}
    (hs0 : s0.renderList = []) :
    evalSegmentsAux url [s0] = { url with path := appendPathSegment url.path "" } := by
  cases s0 with
  | singleDot s h =>
      exfalso
      rcases singleDotSegment_eq_cases h with rfl | rfl | rfl <;>
        simp [ValidURLPathSegment.renderList] at hs0
  | doubleDot s h =>
      exfalso
      have hs_emp : s = "" := string_ext_list (by simpa [ValidURLPathSegment.renderList] using hs0)
      subst hs_emp
      have hff : isDoubleDotSegment "" = false := by decide
      rw [hff] at h; cases h
  | regular u h1 h2 =>
      have hu_emp : u.renderList = [] := by simpa [ValidURLPathSegment.renderList] using hs0
      have hev : evalPathSegmentBytes (.regular u h1 h2) = "" := by
        simp [evalPathSegmentBytes, ValidURLPathSegment.renderList, hu_emp, utf8PercentEncodeList,
          utf8PercentEncodeCharList, utf8EncodeList, utf8PercentEncodeBytes]
      simp [evalSegmentsAux, applyPathSegment, hev, show isWindowsDriveLetter "" = false from rfl]

/-! ### `phasePathStart` Equivalence -/

private theorem phasePathStart_special_complete (url : URLRecord)
    (hsp : url.isSpecial = true) (hpath : url.path = .list [])
    (hq : url.query = none) (hfr : url.fragment = none)
    (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phasePathStart url [] ((path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder
        (match path? with | none => { url with path := .list [""] } | some p => evalSegmentsAux url p.segs)
        q? f?), []⟩ := by
  unfold phasePathStart
  simp only [hsp, ↓reduceIte]
  cases path? with
  | none =>
      simp only [Option.map_none, Option.getD_none, List.nil_append]
      let empSeg : ValidURLPathSegment := .regular ⟨[], fun _ h => by cases h⟩ (by decide) (by decide)
      have hemp_rl : empSeg.renderList = [] := rfl
      have heval_emp : evalSegmentsAux url [empSeg] = { url with path := .list [""] } := by
        rw [evalSegmentsAux_single_empty hemp_rl, hpath]
        rfl
      have hcall : phasePath url [] [] (qfRenderList q? f?) =
          ⟨some (attachQueryFragment utf8QueryEncoder { url with path := .list [""] } q? f?), []⟩ := by
        simpa [heval_emp, hemp_rl] using phasePath_complete url hq hfr [empSeg] (by simp) q? f?
      cases q? with
      | some q => simpa [qfRenderList] using hcall
      | none =>
          cases f? with
          | some f => simpa [qfRenderList] using hcall
          | none => simpa [qfRenderList] using hcall
  | some p =>
      simp only [Option.map_some, Option.getD_some, ValidPathAbsolute.render,
        String.toList_ofList, validPathAbsolute_renderList_eq, List.cons_append]
      exact phasePath_complete url hq hfr p.segs p.nonempty q? f?

private theorem phasePathStart_special_sound (url : URLRecord)
    (hsp : url.isSpecial = true) (hpath : url.path = .list [])
    (hq : url.query = none) (hfr : url.fragment = none)
    (cs : List Char) (hcs : cs = [] ∨ ∃ d rest, cs = d :: rest ∧ isAuthDelim true d = true)
    {u : URLRecord}
    (hp : phasePathStart url [] cs = ⟨some u, []⟩) :
    ∃ (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      cs = (path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder
        (match path? with | none => { url with path := .list [""] } | some p => evalSegmentsAux url p.segs)
        q? f? := by
  unfold phasePathStart at hp
  simp only [hsp, ↓reduceIte] at hp
  rcases hcs with rfl | ⟨d, rest, rfl, hd⟩
  · rcases phasePath_sound url hq hfr [] hp with ⟨segs, q?, f?, hne, hcs_eq, hu⟩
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
    rw [evalSegmentsAux_single_empty hs0, hpath] at hu
    simpa [attachQueryFragment, appendPathSegment] using hu
  · by_cases hd1 : d = '/'
    · subst hd1
      rcases phasePath_sound url hq hfr rest hp with ⟨segs, q?, f?, hne, hrest, hu⟩
      let p : ValidPathAbsolute := ⟨segs, hne⟩
      refine ⟨some p, q?, f?, ?_, hu⟩
      simp [p, ValidPathAbsolute.render, validPathAbsolute_renderList_eq, hrest]
    · by_cases hd2 : d = '\\'
      · subst hd2
        exfalso
        have herr := eq_nil_of_append_eq_nil_prefix
          (phasePath_errors_prefix url [.invalidReverseSolidus] [] rest)
          (by simpa using congrArg ParseOutcome.errors hp)
        cases herr
      · have hd3 : d = '?' ∨ d = '#' := by
          simp only [isAuthDelim, Bool.true_and, Bool.or_eq_true, beq_iff_eq] at hd
          rcases hd with ((h1 | h2) | h3) | h4
          · exact False.elim (hd1 h1)
          · exact Or.inl h2
          · exact Or.inr h3
          · exact False.elim (hd2 h4)
        have hp' : phasePath url [] [] (d :: rest) = ⟨some u, []⟩ := by
          rcases hd3 with rfl | rfl <;> exact hp
        rcases phasePath_sound url hq hfr (d :: rest) hp' with ⟨segs, q?, f?, hne, hcs_eq, hu⟩
        have hnil_segs : List.intercalate ['/'] (segs.map (·.renderList)) = [] := by
          cases h_int : List.intercalate ['/'] (segs.map (·.renderList)) with
          | nil => rfl
          | cons c0 cs0 =>
              exfalso
              have hc0 : c0 ∈ List.intercalate ['/'] (segs.map (·.renderList)) := by rw [h_int]; simp
              have hno_qf : c0 ≠ '?' ∧ c0 ≠ '#' := by
                rcases mem_intercalate_elem '/' (segs.map (·.renderList)) c0 hc0 with ⟨seg, hseg, hm⟩ | rfl
                · rw [List.mem_map] at hseg; rcases hseg with ⟨s, _, rfl⟩
                  have hp0 := validURLPathSegment_list_chars s c0 hm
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
        · rw [evalSegmentsAux_single_empty hs0, hpath] at hu
          simpa [appendPathSegment] using hu

private theorem phasePathStart_nonSpecial_complete (url : URLRecord)
    (hns : url.isSpecial = false) (hq : url.query = none) (hfr : url.fragment = none)
    (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phasePathStart url [] ((path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder
        (match path? with | none => url | some p => evalSegmentsAux url p.segs)
        q? f?), []⟩ := by
  unfold phasePathStart
  simp only [hns, Bool.false_eq_true, ↓reduceIte]
  cases path? with
  | none =>
      simp only [Option.map_none, Option.getD_none, List.nil_append]
      cases q? with
      | some q =>
          have hqf : qfRenderList (some q) f? =
              '?' :: (q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD [])) := by
            cases f? <;> simp [qfRenderList]
          rw [hqf]
          exact phaseQuery_complete url hq hfr q f?
      | none =>
          cases f? with
          | some f =>
              simp only [qfRenderList, List.nil_append]
              exact phaseFragment_complete url hfr f
          | none =>
              simp [qfRenderList, attachQueryFragment]
  | some p =>
      simp only [Option.map_some, Option.getD_some, ValidPathAbsolute.render,
        String.toList_ofList, validPathAbsolute_renderList_eq, List.cons_append]
      exact phasePath_complete url hq hfr p.segs p.nonempty q? f?

private theorem phasePathStart_nonSpecial_sound (url : URLRecord)
    (hns : url.isSpecial = false) (hq : url.query = none) (hfr : url.fragment = none)
    (cs : List Char) (hcs : cs = [] ∨ ∃ d rest, cs = d :: rest ∧ isAuthDelim false d = true)
    {u : URLRecord}
    (hp : phasePathStart url [] cs = ⟨some u, []⟩) :
    ∃ (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      cs = (path?.map (·.render.toList) |>.getD []) ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder
        (match path? with | none => url | some p => evalSegmentsAux url p.segs)
        q? f? := by
  unfold phasePathStart at hp
  simp only [hns, Bool.false_eq_true, ↓reduceIte] at hp
  rcases hcs with rfl | ⟨d, rest, rfl, hd⟩
  · simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hp
    exact ⟨none, none, none, rfl, by simp [attachQueryFragment, hp.1]⟩
  · by_cases hd1 : d = '?'
    · subst hd1
      rcases phaseQuery_sound url hq hfr rest hp with ⟨q, f?, hrest, hu⟩
      refine ⟨none, some q, f?, ?_, hu⟩
      cases f? <;> simp [qfRenderList, hrest]
    · by_cases hd2 : d = '#'
      · subst hd2
        rcases phaseFragment_sound url hfr rest hp with ⟨f, hrest, hu⟩
        refine ⟨none, none, some f, ?_, hu⟩
        simp [qfRenderList, hrest]
      · have hd3 : d = '/' := by
          simp only [isAuthDelim, Bool.false_and, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hd
          rcases hd with (h1 | h2) | h3
          · exact h1
          · exact False.elim (hd1 h2)
          · exact False.elim (hd2 h3)
        subst hd3
        rcases phasePath_sound url hq hfr rest hp with ⟨segs, q?, f?, hne, hrest, hu⟩
        let p : ValidPathAbsolute := ⟨segs, hne⟩
        refine ⟨some p, q?, f?, ?_, hu⟩
        simp [p, ValidPathAbsolute.render, validPathAbsolute_renderList_eq, hrest]

/-! ## Section 4: Per-Phase & Top-Level `phasedParser` Equivalence -/

private theorem list_take2_eq_cons_cons {α : Type} {xs : List α} {a b : α}
    (h : xs.take 2 = [a, b]) : ∃ rest, xs = a :: b :: rest := by
  cases xs with
  | nil => simp at h
  | cons x0 r0 =>
      cases r0 with
      | nil => simp at h
      | cons x1 r1 =>
          simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at h
          rcases h with ⟨rfl, rfl, _⟩
          exact ⟨r1, rfl⟩

private theorem optPath_render_toList (p? : Option ValidPathAbsolute) :
    (p?.map (·.render.toList) |>.getD []) = (p?.map (·.renderList) |>.getD []) := by
  cases p? <;> simp [ValidPathAbsolute.render]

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

private theorem applyPathSegment_scheme' (url : URLRecord) (seg : ValidURLPathSegment)
    (isLast : Bool) : (applyPathSegment url seg isLast).scheme = url.scheme := by
  have h1 := applyPhasePathSegment_scheme' url (evalPathSegmentBytes seg).toList (if !isLast then some '/' else none)
  have hap := applyPhasePathSegment_eq_applyPathSegment url seg (!isLast)
  simp only [Bool.not_not] at hap
  have h2 : (applyPhasePathSegment url (evalPathSegmentBytes seg).toList
      (if (!isLast) = true then some '/' else none)).fst.scheme =
      (applyPathSegment url seg isLast).scheme := by rw [hap]
  exact h2.symm.trans h1

private theorem evalSegmentsAux_scheme (url : URLRecord) (segs : List ValidURLPathSegment) :
    (evalSegmentsAux url segs).scheme = url.scheme := by
  induction segs generalizing url with
  | nil => rfl
  | cons s rest ih =>
      cases rest with
      | nil => exact applyPathSegment_scheme' url s true
      | cons s2 rs =>
          exact (ih _).trans (applyPathSegment_scheme' url s false)

private theorem attachQueryFragment_split (enc : QueryEncoder) (u : URLRecord)
    (hfr : u.fragment = none) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    attachQueryFragment enc (attachQueryFragment enc u q? none) none f? =
      attachQueryFragment enc u q? f? := by
  cases q? <;> cases f? <;> simp [attachQueryFragment, hfr]

private theorem attachQueryFragment_scheme (enc : QueryEncoder) (u : URLRecord)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    (attachQueryFragment enc u q? f?).scheme = u.scheme := by
  cases q? <;> cases f? <;> simp [attachQueryFragment]

private theorem validURLPort_parse_iff (scheme : String) (p : ValidURLPort) :
    p.renderList.all isASCIIDigit = true ∧
      ((p.renderList = [] ∧ normalizePort scheme (some p) = none) ∨
       (p.renderList ≠ [] ∧ parsePortBuffer scheme p.renderList = .ok (normalizePort scheme (some p)))) := by
  cases p with
  | empty =>
      refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
      simp [normalizePort, ValidURLPort.toOptNat]
  | digits cs hne hdig hle =>
      refine ⟨hdig, Or.inr ⟨hne, ?_⟩⟩
      exact normalizePort_some_eq_parsePortBuffer scheme cs hne hdig hle

/-! ### `phasePort` -/

private theorem phasePort_special_complete (url : URLRecord)
    (hsp : url.isSpecial = true) (hpo : url.port = none) (hpath : url.path = .list [])
    (hq : url.query = none) (hfr : url.fragment = none) (p : ValidURLPort)
    (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phasePort url [] p.renderList ((path?.map (·.renderList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder
        (let u' := { url with port := normalizePort url.scheme (some p) }
         match path? with | none => { u' with path := .list [""] } | some pa => evalSegmentsAux u' pa.segs)
        q? f?), []⟩ := by
  rw [← optPath_render_toList path?]
  rcases validURLPort_parse_iff url.scheme p with ⟨hall, ⟨hemp, hev⟩ | ⟨hne, hok⟩⟩
  · unfold phasePort
    simp only [hemp, List.all_nil, List.isEmpty_nil, ↓reduceIte]
    rcases url with ⟨sc, us, pw, ho, po, pa, qu, fr⟩
    dsimp only at hsp hpo hpath hq hfr hev ⊢
    subst hpo
    simpa [hev] using phasePathStart_special_complete
      { scheme := sc, username := us, password := pw, host := ho, port := none, path := pa, query := qu, fragment := fr }
      hsp hpath hq hfr path? q? f?
  · unfold phasePort
    have hne_b : p.renderList.isEmpty = false := by
      cases hr : p.renderList with
      | nil => exact False.elim (hne hr)
      | cons _ _ => rfl
    simp only [hall, hne_b, Bool.false_eq_true, ↓reduceIte, hok]
    exact phasePathStart_special_complete { url with port := normalizePort url.scheme (some p) }
      (by simpa [URLRecord.isSpecial] using hsp) hpath hq hfr path? q? f?

private theorem phasePort_special_sound (url : URLRecord)
    (hsp : url.isSpecial = true) (hpo : url.port = none) (hpath : url.path = .list [])
    (hq : url.query = none) (hfr : url.fragment = none) (pChars afterAuth : List Char)
    (ha : afterAuth = [] ∨ ∃ d rest, afterAuth = d :: rest ∧ isAuthDelim true d = true)
    {u : URLRecord}
    (hp : phasePort url [] pChars afterAuth = ⟨some u, []⟩) :
    ∃ (p : ValidURLPort) (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      p.renderList = pChars ∧
      afterAuth = (path?.map (·.renderList) |>.getD []) ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder
        (let u' := { url with port := normalizePort url.scheme (some p) }
         match path? with | none => { u' with path := .list [""] } | some pa => evalSegmentsAux u' pa.segs)
        q? f? := by
  unfold phasePort at hp
  by_cases hall : pChars.all isASCIIDigit = true
  · simp only [hall, ↓reduceIte] at hp
    by_cases hemp : pChars.isEmpty = true
    · have hp_nil : pChars = [] := by cases pChars <;> simp_all
      subst hp_nil
      simp only [List.isEmpty_nil, ↓reduceIte] at hp
      rcases phasePathStart_special_sound url hsp hpath hq hfr afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
      refine ⟨.empty, path?, q?, f?, rfl, haa.trans (by rw [optPath_render_toList]), ?_⟩
      rcases url with ⟨sc_, us_, pw_, ho_, po_, pa_, qu_, fr_⟩
      dsimp only at hpo ⊢
      subst hpo
      simpa [normalizePort, ValidURLPort.toOptNat] using hu
    · have hemp_f : pChars.isEmpty = false := Bool.eq_false_iff.mpr hemp
      have hne : pChars ≠ [] := fun h => by subst h; simp at hemp
      simp only [hemp_f, Bool.false_eq_true, ↓reduceIte] at hp
      cases hpb : parsePortBuffer url.scheme pChars with
      | error e => simp [hpb] at hp
      | ok portVal =>
          simp only [hpb] at hp
          rcases parsePortBuffer_ok_some_valid url.scheme pChars hne hall portVal hpb with ⟨p, hpr, hev⟩
          rcases phasePathStart_special_sound { url with port := portVal }
            (by simpa [URLRecord.isSpecial] using hsp) hpath hq hfr afterAuth ha hp with
            ⟨path?, q?, f?, haa, hu⟩
          refine ⟨p, path?, q?, f?, hpr, haa.trans (by rw [optPath_render_toList]), ?_⟩
          simpa [hev] using hu
  · simp [hall] at hp

private theorem phasePort_nonSpecial_complete (url : URLRecord)
    (hns : url.isSpecial = false) (hpo : url.port = none) (hq : url.query = none)
    (hfr : url.fragment = none) (p : ValidURLPort) (path? : Option ValidPathAbsolute)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phasePort url [] p.renderList ((path?.map (·.renderList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder
        (let u' := { url with port := normalizePort url.scheme (some p) }
         match path? with | none => u' | some pa => evalSegmentsAux u' pa.segs)
        q? f?), []⟩ := by
  rw [← optPath_render_toList path?]
  rcases validURLPort_parse_iff url.scheme p with ⟨hall, ⟨hemp, hev⟩ | ⟨hne, hok⟩⟩
  · unfold phasePort
    simp only [hemp, List.isEmpty_nil, ↓reduceIte, hev]
    have hp_eq : { url with port := none } = url := by cases url; simp_all
    rw [hp_eq]
    exact phasePathStart_nonSpecial_complete url hns hq hfr path? q? f?
  · unfold phasePort
    have hne_b : p.renderList.isEmpty = false := by
      cases hr : p.renderList with
      | nil => exact False.elim (hne hr)
      | cons _ _ => rfl
    simp only [hall, hne_b, Bool.false_eq_true, ↓reduceIte, hok]
    exact phasePathStart_nonSpecial_complete { url with port := normalizePort url.scheme (some p) }
      (by simpa [URLRecord.isSpecial] using hns) hq hfr path? q? f?

private theorem phasePort_nonSpecial_sound (url : URLRecord)
    (hns : url.isSpecial = false) (hpo : url.port = none) (hq : url.query = none)
    (hfr : url.fragment = none) (pChars afterAuth : List Char)
    (ha : afterAuth = [] ∨ ∃ d rest, afterAuth = d :: rest ∧ isAuthDelim false d = true)
    {u : URLRecord}
    (hp : phasePort url [] pChars afterAuth = ⟨some u, []⟩) :
    ∃ (p : ValidURLPort) (path? : Option ValidPathAbsolute) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      p.renderList = pChars ∧
      afterAuth = (path?.map (·.renderList) |>.getD []) ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder
        (let u' := { url with port := normalizePort url.scheme (some p) }
         match path? with | none => u' | some pa => evalSegmentsAux u' pa.segs)
        q? f? := by
  unfold phasePort at hp
  by_cases hall : pChars.all isASCIIDigit = true
  · simp only [hall, ↓reduceIte] at hp
    by_cases hemp : pChars.isEmpty = true
    · have hp_nil : pChars = [] := by cases pChars <;> simp_all
      subst hp_nil
      simp only [List.isEmpty_nil, ↓reduceIte] at hp
      rcases phasePathStart_nonSpecial_sound url hns hq hfr afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
      refine ⟨.empty, path?, q?, f?, rfl, haa.trans (by rw [optPath_render_toList]), ?_⟩
      rcases url with ⟨sc_, us_, pw_, ho_, po_, pa_, qu_, fr_⟩
      dsimp only at hpo ⊢
      subst hpo
      simpa [normalizePort, ValidURLPort.toOptNat] using hu
    · have hemp_f : pChars.isEmpty = false := Bool.eq_false_iff.mpr hemp
      have hne : pChars ≠ [] := fun h => by subst h; simp at hemp
      simp only [hemp_f, Bool.false_eq_true, ↓reduceIte] at hp
      cases hpb : parsePortBuffer url.scheme pChars with
      | error e => simp [hpb] at hp
      | ok portVal =>
          simp only [hpb] at hp
          rcases parsePortBuffer_ok_some_valid url.scheme pChars hne hall portVal hpb with ⟨p, hpr, hev⟩
          rcases phasePathStart_nonSpecial_sound { url with port := portVal }
            (by simpa [URLRecord.isSpecial] using hns) hq hfr afterAuth ha hp with
            ⟨path?, q?, f?, haa, hu⟩
          refine ⟨p, path?, q?, f?, hpr, haa.trans (by rw [optPath_render_toList]), ?_⟩
          simpa [hev] using hu
  · simp [hall] at hp

/-! ### `phaseHostPort`, `phaseAuthority`, `phaseIgnoreSlashesAuthority` (Special & Non-Special) -/

private theorem phaseHostPort_special_complete (uts : UTS46) (scheme : String)
    (hsp : isSpecialScheme scheme = true)
    (sr : ValidSchemeRelativeSpecial uts.toASCII) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseHostPort @hostParser uts.toASCII { scheme := scheme } []
      ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []))
      ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalSchemeRelativeSpecial scheme sr) q? f?), []⟩ := by
  have hsp_u : ({ scheme := scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
  have hhost := hostGrammar_sound uts sr.host
  have hne : (renderHost sr.host).toList.isEmpty = false := by
    cases hl : (renderHost sr.host).toList with
    | nil => exact False.elim ((validHost_props sr.host).1 (string_ext_list (by simpa using hl)))
    | cons _ _ => rfl
  unfold phaseHostPort
  rw [splitHostPort_validHost sr.host sr.port]
  cases hpo : sr.port with
  | none =>
      simp only [Option.map_none, hsp_u, Bool.true_and, hne, Bool.false_eq_true, ↓reduceIte,
        Bool.not_true, String.ofList_toList, hhost, List.nil_append]
      rw [← optPath_render_toList sr.path]
      cases hpa : sr.path <;>
        simpa [evalSchemeRelativeSpecial, hpo, hpa, normalizePort] using
          phasePathStart_special_complete
            { scheme := scheme, host := some (evalHostGrammar sr.host), port := none }
            hsp_u rfl rfl rfl sr.path q? f?
  | some p =>
      simp only [Option.map_some, hne, Bool.false_eq_true, ↓reduceIte, hsp_u, Bool.not_true,
        String.ofList_toList, hhost, List.nil_append]
      cases hpa : sr.path <;>
        simpa [evalSchemeRelativeSpecial, hpo, hpa] using
          phasePort_special_complete
            { scheme := scheme, host := some (evalHostGrammar sr.host), port := none }
            hsp_u rfl rfl rfl rfl p sr.path q? f?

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

private theorem phaseHostPort_special_sound (uts : UTS46) (scheme : String)
    (hsp : isSpecialScheme scheme = true) (hostPort afterAuth : List Char)
    (ha : afterAuth = [] ∨ ∃ d rest, afterAuth = d :: rest ∧ isAuthDelim true d = true)
    {u : URLRecord}
    (hp : phaseHostPort @hostParser uts.toASCII { scheme := scheme } [] hostPort afterAuth = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelativeSpecial uts.toASCII) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      hostPort ++ afterAuth =
        ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD [])) ++
          ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?) ∧
      u = attachQueryFragment utf8QueryEncoder (evalSchemeRelativeSpecial scheme sr) q? f? := by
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
            cases hres : (hostParser uts.toASCII (String.ofList hChars) false).1 with
            | none => simp [hres] at hp
            | some h =>
                have herr_h : (hostParser uts.toASCII (String.ofList hChars) false).2 = [] := by
                  rw [hres] at hp
                  exact eq_nil_of_append_eq_nil_prefix
                    (phasePort_errors_prefix _ ([] ++ (hostParser uts.toASCII (String.ofList hChars) false).2) pChars afterAuth)
                    (by simpa using congrArg ParseOutcome.errors hp)
                have hparse_h : hostParser uts.toASCII (String.ofList hChars) false = ⟨some h, []⟩ := by
                  cases hr : hostParser uts.toASCII (String.ofList hChars) false with
                  | mk v e => simp only [hr] at hres herr_h; rw [hres, herr_h]
                rcases hostGrammar_complete uts hparse_h with ⟨hv, hrend, rfl⟩
                rw [hres, herr_h, List.nil_append] at hp
                dsimp only at hp
                rcases phasePort_special_sound { scheme := scheme, host := some (evalHostGrammar hv) }
                  hsp_u rfl rfl rfl rfl pChars afterAuth ha hp with ⟨p, path?, q?, f?, hpr, haa, hu⟩
                have hjoin : hostPort = hChars ++ ':' :: pChars := by
                  have := hsplit; rw [hsh] at this; exact this
                have hr_hv : (renderHost hv).toList = hChars := by simpa using congrArg String.toList hrend
                refine ⟨⟨hv, some p, path?⟩, q?, f?, ?_, ?_⟩
                · simp [hjoin, ← hr_hv, hpr, haa]
                · cases path? <;> simpa [evalSchemeRelativeSpecial] using hu
      | none =>
          simp only [hsh, hsp_u, Bool.true_and] at hp
          by_cases hemp : hChars.isEmpty = true
          · simp [hemp] at hp
          · have hemp_f : hChars.isEmpty = false := Bool.eq_false_iff.mpr hemp
            simp only [hemp_f, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hp
            cases hres : (hostParser uts.toASCII (String.ofList hChars) false).1 with
            | none => simp [hres] at hp
            | some h =>
                have herr_h : (hostParser uts.toASCII (String.ofList hChars) false).2 = [] := by
                  rw [hres] at hp
                  exact eq_nil_of_append_eq_nil_prefix
                    (phasePathStart_errors_prefix _ ([] ++ (hostParser uts.toASCII (String.ofList hChars) false).2) afterAuth)
                    (by simpa using congrArg ParseOutcome.errors hp)
                have hparse_h : hostParser uts.toASCII (String.ofList hChars) false = ⟨some h, []⟩ := by
                  cases hr : hostParser uts.toASCII (String.ofList hChars) false with
                  | mk v e => simp only [hr] at hres herr_h; rw [hres, herr_h]
                rcases hostGrammar_complete uts hparse_h with ⟨hv, hrend, rfl⟩
                rw [hres, herr_h, List.nil_append] at hp
                dsimp only at hp
                rcases phasePathStart_special_sound
                  { scheme := scheme, host := some (evalHostGrammar hv) }
                  hsp_u rfl rfl rfl afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
                have hjoin : hostPort = hChars := by
                  have := hsplit; rw [hsh] at this; exact this
                have hr_hv : (renderHost hv).toList = hChars := by simpa using congrArg String.toList hrend
                refine ⟨⟨hv, none, path?⟩, q?, f?, ?_, ?_⟩
                · simp [hjoin, ← hr_hv, haa, optPath_render_toList]
                · cases path? <;> simpa [evalSchemeRelativeSpecial, normalizePort] using hu

private theorem phaseHostPort_nonSpecial_complete (uts : UTS46) (scheme : String)
    (hns : isSpecialScheme scheme = false)
    (sr : ValidSchemeRelative) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseHostPort @hostParser uts.toASCII { scheme := scheme } []
      sr.hostPort.renderList ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalSchemeRelative scheme sr) q? f?), []⟩ := by
  have hns_u : ({ scheme := scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hns]
  cases hau : sr.hostPort with
  | empty =>
      have hemp_host : hostParser uts.toASCII "" true = ⟨some .empty, []⟩ :=
        (opaqueHostParser_valid_iff uts "" .empty).mpr (Or.inl ⟨rfl, rfl⟩)
      unfold phaseHostPort
      simp only [ValidOpaqueHostAndPort.renderList, splitHostPort_nil, hns_u, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Bool.not_false, String.ofList_nil, hemp_host, List.nil_append]
      rw [← optPath_render_toList sr.path]
      cases hpa : sr.path <;>
        simpa [evalSchemeRelative, hau, hpa] using
          phasePathStart_nonSpecial_complete { scheme := scheme, host := some .empty }
            hns_u rfl rfl sr.path q? f?
  | hostPort oh p? =>
      have hhost := opaqueHostGrammar_sound uts oh
      have hne : (renderOpaqueHost oh).toList.isEmpty = false := by
        cases hl : (renderOpaqueHost oh).toList with
        | nil => exact False.elim ((validOpaqueHost_props oh).1 (string_ext_list (by simpa using hl)))
        | cons _ _ => rfl
      unfold phaseHostPort
      have hrl_eq : (ValidOpaqueHostAndPort.hostPort oh p?).renderList =
          (renderOpaqueHost oh).toList ++ (p?.map (fun p => ':' :: p.renderList) |>.getD []) := by
        cases p? <;> simp [ValidOpaqueHostAndPort.renderList, renderOpaqueHost]
      rw [hrl_eq, splitHostPort_validOpaqueHost oh p?]
      cases hpo : p? with
      | none =>
          simp only [Option.map_none, hns_u, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Bool.not_false, String.ofList_toList, hhost, List.nil_append]
          rw [← optPath_render_toList sr.path]
          cases hpa : sr.path <;>
            simpa [evalSchemeRelative, hau, hpo, hpa, normalizePort] using
              phasePathStart_nonSpecial_complete
                { scheme := scheme, host := some (evalOpaqueHostGrammar oh), port := none }
                hns_u rfl rfl sr.path q? f?
      | some p =>
          simp only [Option.map_some, hne, Bool.false_eq_true, ↓reduceIte, hns_u, Bool.not_false,
            String.ofList_toList, hhost, List.nil_append]
          cases hpa : sr.path <;>
            simpa [evalSchemeRelative, hau, hpo, hpa] using
              phasePort_nonSpecial_complete
                { scheme := scheme, host := some (evalOpaqueHostGrammar oh), port := none }
                hns_u rfl rfl rfl p sr.path q? f?

private theorem phaseHostPort_nonSpecial_sound (uts : UTS46) (scheme : String)
    (hns : isSpecialScheme scheme = false) (hostPort afterAuth : List Char)
    (ha : afterAuth = [] ∨ ∃ d rest, afterAuth = d :: rest ∧ isAuthDelim false d = true)
    {u : URLRecord}
    (hp : phaseHostPort @hostParser uts.toASCII { scheme := scheme } [] hostPort afterAuth = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelative) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      hostPort ++ afterAuth =
        sr.hostPort.renderList ++ ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?) ∧
      u = attachQueryFragment utf8QueryEncoder (evalSchemeRelative scheme sr) q? f? := by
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
            cases hres : (hostParser uts.toASCII (String.ofList hChars) true).1 with
            | none => simp [hres] at hp
            | some h =>
                have herr_h : (hostParser uts.toASCII (String.ofList hChars) true).2 = [] := by
                  rw [hres] at hp
                  exact eq_nil_of_append_eq_nil_prefix
                    (phasePort_errors_prefix _ ([] ++ (hostParser uts.toASCII (String.ofList hChars) true).2) pChars afterAuth)
                    (by simpa using congrArg ParseOutcome.errors hp)
                have hparse_h : hostParser uts.toASCII (String.ofList hChars) true = ⟨some h, []⟩ := by
                  cases hr : hostParser uts.toASCII (String.ofList hChars) true with
                  | mk v e => simp only [hr] at hres herr_h; rw [hres, herr_h]
                rcases opaqueHostGrammar_complete uts hparse_h with ⟨heq0, _⟩ | ⟨oh, hrend, rfl⟩
                · exfalso
                  have hnil : hChars = [] := by simpa using congrArg String.toList heq0
                  subst hnil; simp at hemp
                · rw [hres, herr_h, List.nil_append] at hp
                  dsimp only at hp
                  rcases phasePort_nonSpecial_sound { scheme := scheme, host := some (evalOpaqueHostGrammar oh) }
                    hns_u rfl rfl rfl pChars afterAuth ha hp with ⟨p, path?, q?, f?, hpr, haa, hu⟩
                  have hjoin : hostPort = hChars ++ ':' :: pChars := by rw [hsh] at hsplit; exact hsplit
                  have hr : (renderOpaqueHost oh).toList = hChars := by simpa using congrArg String.toList hrend
                  refine ⟨⟨.hostPort oh (some p), path?⟩, q?, f?, ?_, ?_⟩
                  · simp [ValidOpaqueHostAndPort.renderList, hjoin, ← hr, hpr, haa, renderOpaqueHost]
                  · cases path? <;> simpa [evalSchemeRelative] using hu
      | none =>
          simp only [hsh, hns_u, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hp
          cases hres : (hostParser uts.toASCII (String.ofList hChars) true).1 with
          | none => simp [hres] at hp
          | some h =>
              have herr_h : (hostParser uts.toASCII (String.ofList hChars) true).2 = [] := by
                rw [hres] at hp
                exact eq_nil_of_append_eq_nil_prefix
                  (phasePathStart_errors_prefix _ ([] ++ (hostParser uts.toASCII (String.ofList hChars) true).2) afterAuth)
                  (by simpa using congrArg ParseOutcome.errors hp)
              have hparse_h : hostParser uts.toASCII (String.ofList hChars) true = ⟨some h, []⟩ := by
                cases hr : hostParser uts.toASCII (String.ofList hChars) true with
                | mk v e => simp only [hr] at hres herr_h; rw [hres, herr_h]
              have hjoin : hostPort = hChars := by rw [hsh] at hsplit; exact hsplit
              rcases opaqueHostGrammar_complete uts hparse_h with ⟨heq0, rfl⟩ | ⟨oh, hrend, rfl⟩
              · have hnil : hChars = [] := by simpa using congrArg String.toList heq0
                subst hnil
                rw [hres, herr_h, List.nil_append] at hp
                dsimp only at hp
                rcases phasePathStart_nonSpecial_sound { scheme := scheme, host := some .empty }
                  hns_u rfl rfl afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
                refine ⟨⟨.empty, path?⟩, q?, f?, ?_, ?_⟩
                · simp [ValidOpaqueHostAndPort.renderList, hjoin, haa, optPath_render_toList]
                · cases path? <;> simpa [evalSchemeRelative] using hu
              · rw [hres, herr_h, List.nil_append] at hp
                dsimp only at hp
                rcases phasePathStart_nonSpecial_sound
                  { scheme := scheme, host := some (evalOpaqueHostGrammar oh) }
                  hns_u rfl rfl afterAuth ha hp with ⟨path?, q?, f?, haa, hu⟩
                have hr : (renderOpaqueHost oh).toList = hChars := by simpa using congrArg String.toList hrend
                refine ⟨⟨.hostPort oh none, path?⟩, q?, f?, ?_, ?_⟩
                · simp [ValidOpaqueHostAndPort.renderList, hjoin, ← hr, haa, optPath_render_toList, renderOpaqueHost]
                · cases path? <;> simpa [evalSchemeRelative, normalizePort] using hu

private theorem phaseAuthority_special_complete (uts : UTS46) (scheme : String)
    (hsp : isSpecialScheme scheme = true)
    (sr : ValidSchemeRelativeSpecial uts.toASCII) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseAuthority @hostParser uts.toASCII { scheme := scheme } []
      ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []) ++
        ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?)) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalSchemeRelativeSpecial scheme sr) q? f?), []⟩ := by
  have hsp_u : ({ scheme := scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
  have hauth_no : ∀ c ∈ (renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []),
      isAuthDelim true c = false ∧ c ≠ '@' := by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with hh | hp
    · have hp := (validHost_props sr.host).2.2.1 c hh
      simp [isAuthDelim, beq_false_of_ne hp.2.1, beq_false_of_ne hp.2.2.1,
        beq_false_of_ne hp.2.2.2.1, beq_false_of_ne hp.2.2.2.2.1, hp.2.2.2.2.2]
    · cases hpo : sr.port with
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
  have hafter_head : ∀ (path? : Option ValidPathAbsolute) (q1? : Option ValidURLQuery) (f1? : Option ValidURLFragment),
      ((path?.map (·.renderList) |>.getD []) ++ qfRenderList q1? f1?) = [] ∨
      ∃ d rest, ((path?.map (·.renderList) |>.getD []) ++ qfRenderList q1? f1?) = d :: rest ∧
        isAuthDelim true d = true := by
    intro pa? q1? f1?
    cases pa? with
    | some pa =>
        rcases validPathAbsolute_chars pa with ⟨hh, _⟩
        cases hl : pa.renderList with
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
  rcases hafter_head sr.path q? f? with hemp | ⟨d, rest, heq, hd⟩
  · have hnone : splitFirstChar (isAuthDelim true)
        ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []) ++
          ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?)) =
        ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []), none) := by
      rw [hemp, List.append_nil]
      exact splitFirstChar_eq_pair_none (isAuthDelim true) _ (fun c hc => (hauth_no c hc).1)
    rw [hnone]
    have hlast : splitLastChar (· == '@')
        ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD [])) = none :=
      (splitLastChar_eq_none_iff _ _).mpr (fun c hc => beq_false_of_ne (hauth_no c hc).2)
    rw [hlast]
    dsimp only
    have hcall := phaseHostPort_special_complete uts scheme hsp sr q? f?
    rw [hemp] at hcall
    exact hcall
  · have hsome : splitFirstChar (isAuthDelim true)
        ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []) ++
          ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?)) =
        ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []), some (d, rest)) := by
      apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
      exact ⟨by rw [heq], hd, fun c hc => (hauth_no c hc).1⟩
    rw [hsome]
    have hlast : splitLastChar (· == '@')
        ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD [])) = none :=
      (splitLastChar_eq_none_iff _ _).mpr (fun c hc => beq_false_of_ne (hauth_no c hc).2)
    rw [hlast]
    dsimp only
    have hcall := phaseHostPort_special_complete uts scheme hsp sr q? f?
    rw [heq] at hcall
    exact hcall

private theorem phaseAuthority_special_sound (uts : UTS46) (scheme : String)
    (hsp : isSpecialScheme scheme = true) (cs : List Char) {u : URLRecord}
    (hp : phaseAuthority @hostParser uts.toASCII { scheme := scheme } [] cs = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelativeSpecial uts.toASCII) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: '/' :: cs = sr.renderList ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder (evalSchemeRelativeSpecial scheme sr) q? f? := by
  have hsp_u : ({ scheme := scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
  unfold phaseAuthority at hp
  simp only [hsp_u] at hp
  cases hsp1 : splitFirstChar (isAuthDelim true) cs with
  | mk authChars tail? =>
      have hjoin : cs = authChars ++ (match tail? with | none => [] | some (d, rest) => d :: rest) := by
        cases tail? with
        | none =>
            simpa using (splitFirstChar_none_fst (isAuthDelim true) cs authChars hsp1).symm
        | some p =>
            exact ((splitFirstChar_eq_some_iff (isAuthDelim true) cs authChars p.1 p.2).mp hsp1).1
      have hafter : (match tail? with | none => ([] : List Char) | some (d, rest) => d :: rest) = [] ∨
          ∃ d rest, (match tail? with | none => ([] : List Char) | some (d, rest) => d :: rest) = d :: rest ∧
            isAuthDelim true d = true := by
        cases tail? with
        | none => left; rfl
        | some p =>
            have hd := ((splitFirstChar_eq_some_iff (isAuthDelim true) cs authChars p.1 p.2).mp hsp1).2.1
            exact Or.inr ⟨p.1, p.2, rfl, hd⟩
      rw [hsp1] at hp
      dsimp only at hp
      cases hlast : splitLastChar (· == '@') authChars with
      | some tr =>
          exfalso
          rcases tr with ⟨pre, ch, hostPort⟩
          rw [hlast] at hp
          dsimp only at hp
          by_cases hemp : hostPort.isEmpty
          · simp [hemp] at hp
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hp
            have herr := eq_nil_of_append_eq_nil_prefix
              (phaseHostPort_errors_prefix @hostParser uts.toASCII _ _ hostPort _)
              (by simpa using congrArg ParseOutcome.errors hp)
            have hne := splitOnChar_ne_nil '@' pre
            cases hlen : (splitOnChar '@' pre).length with
            | zero => exact hne (List.eq_nil_of_length_eq_zero hlen)
            | succ n => simp [hlen] at herr
      | none =>
          rw [hlast] at hp
          rcases phaseHostPort_special_sound uts scheme hsp authChars _ hafter hp with ⟨sr, q?, f?, hc, hu⟩
          refine ⟨sr, q?, f?, ?_, hu⟩
          rw [validSchemeRelativeSpecial_renderList_eq sr]
          cases tail? <;> rw [hjoin] <;> simpa [List.append_assoc, renderHost] using congrArg ('/' :: '/' :: ·) hc

private theorem phaseAuthority_nonSpecial_complete (uts : UTS46) (scheme : String)
    (hns : isSpecialScheme scheme = false)
    (sr : ValidSchemeRelative) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseAuthority @hostParser uts.toASCII { scheme := scheme } []
      (sr.hostPort.renderList ++ ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?)) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalSchemeRelative scheme sr) q? f?), []⟩ := by
  have hns_u : ({ scheme := scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hns]
  have hauth_no : ∀ c ∈ sr.hostPort.renderList, isAuthDelim false c = false ∧ c ≠ '@' := by
    intro c hc
    cases hau : sr.hostPort with
    | empty => simp [hau, ValidOpaqueHostAndPort.renderList] at hc
    | hostPort oh p? =>
        rw [hau] at hc
        have hc' : c ∈ (renderOpaqueHost oh).toList ++ (p?.map (fun p => ':' :: p.renderList) |>.getD []) := by
          cases p? <;> simpa [ValidOpaqueHostAndPort.renderList, renderOpaqueHost] using hc
        rcases List.mem_append.mp hc' with hh | hp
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
  have hafter_head : ∀ (path? : Option ValidPathAbsolute) (q1? : Option ValidURLQuery) (f1? : Option ValidURLFragment),
      ((path?.map (·.renderList) |>.getD []) ++ qfRenderList q1? f1?) = [] ∨
      ∃ d rest, ((path?.map (·.renderList) |>.getD []) ++ qfRenderList q1? f1?) = d :: rest ∧
        isAuthDelim false d = true := by
    intro pa? q1? f1?
    cases pa? with
    | some pa =>
        rcases validPathAbsolute_chars pa with ⟨hh, _⟩
        cases hl : pa.renderList with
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
  rcases hafter_head sr.path q? f? with hemp | ⟨d, rest, heq, hd⟩
  · have hnone : splitFirstChar (isAuthDelim false)
        (sr.hostPort.renderList ++ ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?)) =
        (sr.hostPort.renderList, none) := by
      rw [hemp, List.append_nil]
      exact splitFirstChar_eq_pair_none (isAuthDelim false) _ (fun c hc => (hauth_no c hc).1)
    rw [hnone]
    have hlast : splitLastChar (· == '@') sr.hostPort.renderList = none :=
      (splitLastChar_eq_none_iff _ _).mpr (fun c hc => beq_false_of_ne (hauth_no c hc).2)
    rw [hlast]
    dsimp only
    have hcall := phaseHostPort_nonSpecial_complete uts scheme hns sr q? f?
    rw [hemp] at hcall
    exact hcall
  · have hsome : splitFirstChar (isAuthDelim false)
        (sr.hostPort.renderList ++ ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?)) =
        (sr.hostPort.renderList, some (d, rest)) := by
      apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
      exact ⟨by rw [heq], hd, fun c hc => (hauth_no c hc).1⟩
    rw [hsome]
    have hlast : splitLastChar (· == '@') sr.hostPort.renderList = none :=
      (splitLastChar_eq_none_iff _ _).mpr (fun c hc => beq_false_of_ne (hauth_no c hc).2)
    rw [hlast]
    dsimp only
    have hcall := phaseHostPort_nonSpecial_complete uts scheme hns sr q? f?
    rw [heq] at hcall
    exact hcall

private theorem phaseAuthority_nonSpecial_sound (uts : UTS46) (scheme : String)
    (hns : isSpecialScheme scheme = false) (cs : List Char) {u : URLRecord}
    (hp : phaseAuthority @hostParser uts.toASCII { scheme := scheme } [] cs = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelative) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: '/' :: cs = sr.renderList ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder (evalSchemeRelative scheme sr) q? f? := by
  have hns_u : ({ scheme := scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hns]
  unfold phaseAuthority at hp
  simp only [hns_u] at hp
  cases hsp1 : splitFirstChar (isAuthDelim false) cs with
  | mk authChars tail? =>
      have hjoin : cs = authChars ++ (match tail? with | none => [] | some (d, rest) => d :: rest) := by
        cases tail? with
        | none =>
            simpa using (splitFirstChar_none_fst (isAuthDelim false) cs authChars hsp1).symm
        | some p =>
            exact ((splitFirstChar_eq_some_iff (isAuthDelim false) cs authChars p.1 p.2).mp hsp1).1
      have hafter : (match tail? with | none => ([] : List Char) | some (d, rest) => d :: rest) = [] ∨
          ∃ d rest, (match tail? with | none => ([] : List Char) | some (d, rest) => d :: rest) = d :: rest ∧
            isAuthDelim false d = true := by
        cases tail? with
        | none => left; rfl
        | some p =>
            have hd := ((splitFirstChar_eq_some_iff (isAuthDelim false) cs authChars p.1 p.2).mp hsp1).2.1
            exact Or.inr ⟨p.1, p.2, rfl, hd⟩
      rw [hsp1] at hp
      dsimp only at hp
      cases hlast : splitLastChar (· == '@') authChars with
      | some tr =>
          exfalso
          rcases tr with ⟨pre, ch, hostPort⟩
          rw [hlast] at hp
          dsimp only at hp
          by_cases hemp : hostPort.isEmpty
          · simp [hemp] at hp
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hp
            have herr := eq_nil_of_append_eq_nil_prefix
              (phaseHostPort_errors_prefix @hostParser uts.toASCII _ _ hostPort _)
              (by simpa using congrArg ParseOutcome.errors hp)
            have hne := splitOnChar_ne_nil '@' pre
            cases hlen : (splitOnChar '@' pre).length with
            | zero => exact hne (List.eq_nil_of_length_eq_zero hlen)
            | succ n => simp [hlen] at herr
      | none =>
          rw [hlast] at hp
          rcases phaseHostPort_nonSpecial_sound uts scheme hns authChars _ hafter hp with ⟨sr, q?, f?, hc, hu⟩
          refine ⟨sr, q?, f?, ?_, hu⟩
          rw [validSchemeRelative_renderList_eq sr]
          cases tail? <;> rw [hjoin] <;> simpa [List.append_assoc] using congrArg ('/' :: '/' :: ·) hc

private theorem phaseIgnoreSlashesAuthority_complete (uts : UTS46) (scheme : String)
    (hsp : isSpecialScheme scheme = true)
    (sr : ValidSchemeRelativeSpecial uts.toASCII) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseIgnoreSlashesAuthority @hostParser uts.toASCII { scheme := scheme } []
      ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []) ++
        ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?)) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalSchemeRelativeSpecial scheme sr) q? f?), []⟩ := by
  have hhead : ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []) ++
      ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?)).head? ≠ some '/' ∧
      ((renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []) ++
      ((sr.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?)).head? ≠ some '\\' := by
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
  exact phaseAuthority_special_complete uts scheme hsp sr q? f?

private theorem phaseIgnoreSlashesAuthority_sound (uts : UTS46) (scheme : String)
    (hsp : isSpecialScheme scheme = true) (cs : List Char) {u : URLRecord}
    (hp : phaseIgnoreSlashesAuthority @hostParser uts.toASCII { scheme := scheme } [] cs = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelativeSpecial uts.toASCII) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: '/' :: cs = sr.renderList ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder (evalSchemeRelativeSpecial scheme sr) q? f? := by
  unfold phaseIgnoreSlashesAuthority at hp
  dsimp only at hp
  have herr_sl : (stripLeadingIgnoreSlashes cs).2 = [] :=
    eq_nil_of_append_eq_nil_prefix
      (phaseAuthority_errors_prefix @hostParser uts.toASCII { scheme := scheme }
        ([] ++ (stripLeadingIgnoreSlashes cs).2) (stripLeadingIgnoreSlashes cs).1)
      (by simpa using congrArg ParseOutcome.errors hp)
  have hst := ((stripLeadingIgnoreSlashes_eq_nil_iff cs).mp herr_sl).2.2
  rw [hst] at hp
  simp only [List.nil_append] at hp
  exact phaseAuthority_special_sound uts scheme hsp cs hp

/-! ### `phaseFileHost`, `phaseFileSlash`, & `phaseFile` -/

private theorem phaseFileHost_complete (uts : UTS46)
    (sr : ValidSchemeRelativeFile uts.toASCII) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseFileHost @hostParser uts.toASCII { scheme := "file", host := some .empty } []
      (sr.body.renderList ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalSchemeRelativeFile sr) q? f?), []⟩ := by
  have hsp_u : ({ scheme := "file", host := some .empty } : URLRecord).isSpecial = true := by decide
  have hfile_chars : ∀ (pa? : Option ValidPathAbsolute) (q1? : Option ValidURLQuery) (f1? : Option ValidURLFragment),
      ((pa?.map (·.renderList) |>.getD []) ++ qfRenderList q1? f1?) = [] ∨
      ∃ d rest, ((pa?.map (·.renderList) |>.getD []) ++ qfRenderList q1? f1?) = d :: rest ∧
        isFileHostDelim d = true := by
    intro pa? q1? f1?
    cases pa? with
    | some pa =>
        rcases validPathAbsolute_chars pa with ⟨hh, _⟩
        cases hl : pa.renderList with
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
  cases hbd : sr.body with
  | empty =>
      simp only [ValidFileRelativeBody.renderList, List.nil_append]
      have hcall0 := phasePathStart_special_complete { scheme := "file", host := some .empty }
        hsp_u rfl rfl rfl none q? f?
      simp only [Option.map_none, Option.getD_none, List.nil_append] at hcall0
      rcases hfile_chars none q? f? with hemp | ⟨d, rest, heq, hd⟩
      · have hemp' : qfRenderList q? f? = [] := by simpa using hemp
        have hwd_nil : isWindowsDriveLetter (String.ofList []) = false := rfl
        rw [hemp'] at hcall0
        simp only [hemp', splitFirstChar, hwd_nil, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
        simpa [evalSchemeRelativeFile, hbd] using hcall0
      · have heq' : qfRenderList q? f? = d :: rest := by simpa using heq
        have hsp_eq : splitFirstChar isFileHostDelim (d :: rest) = ([], some (d, rest)) := by
          simp [splitFirstChar, hd]
        have hwd_nil : isWindowsDriveLetter (String.ofList []) = false := rfl
        rw [heq'] at hcall0
        simp only [heq', hsp_eq, hwd_nil, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
        simpa [evalSchemeRelativeFile, hbd] using hcall0
  | pathOnly p =>
      simp only [ValidFileRelativeBody.renderList]
      have hpr_cons : ∃ rest0, p.renderList = '/' :: rest0 := by
        rcases validPathAbsolute_chars p with ⟨hphead, _⟩
        cases hpl : p.renderList with
        | nil => rw [hpl] at hphead; cases hphead
        | cons c0 rest0 =>
            rw [hpl] at hphead; simp at hphead; subst hphead
            exact ⟨rest0, rfl⟩
      rcases hpr_cons with ⟨rest0, hpl⟩
      have hsp_eq : splitFirstChar isFileHostDelim (p.renderList ++ qfRenderList q? f?) =
          ([], some ('/', rest0 ++ qfRenderList q? f?)) := by
        rw [hpl, List.cons_append]
        simp [splitFirstChar, isFileHostDelim]
      have hwd_nil : isWindowsDriveLetter (String.ofList []) = false := rfl
      simp only [hsp_eq, hwd_nil, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
      have hcall0 := phasePathStart_special_complete { scheme := "file", host := some .empty }
        hsp_u rfl rfl rfl (some p) q? f?
      simp only [Option.map_some, Option.getD_some, ValidPathAbsolute.render, String.toList_ofList, hpl,
        List.cons_append] at hcall0
      simpa [evalSchemeRelativeFile, hbd] using hcall0
  | hostPath h p? =>
      have hrl_eq : (ValidFileRelativeBody.hostPath h p?).renderList =
          (renderHost h).toList ++ (p?.map (·.renderList) |>.getD []) := by
        cases p? <;> simp [ValidFileRelativeBody.renderList, renderHost]
      rw [hrl_eq, List.append_assoc]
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
            ((renderHost h).toList ++ ((p?.map (·.renderList) |>.getD []) ++ qfRenderList q? f?)) =
            ((renderHost h).toList, tail?) ∧
          (match tail? with | none => [] | some (d, rest) => d :: rest) =
            (p?.map (·.renderList) |>.getD []) ++ qfRenderList q? f? := by
        rcases hfile_chars p? q? f? with hemp | ⟨d, rest, heq, hd⟩
        · refine ⟨none, ?_, hemp.symm⟩
          rw [hemp, List.append_nil]
          exact splitFirstChar_eq_pair_none isFileHostDelim _ hno_del
        · refine ⟨some (d, rest), ?_, heq.symm⟩
          exact (splitFirstChar_eq_some_iff _ _ _ _ _).mpr ⟨by rw [heq], hd, hno_del⟩
      rcases hsp_pair with ⟨tail?, hsp, htail_eq⟩
      rw [hsp]
      clear hsp
      have hcall : phasePathStart { scheme := "file", host := some (fileLocalhost (evalHostGrammar h)) } []
          ((p?.map (·.renderList) |>.getD []) ++ qfRenderList q? f?) =
          ⟨some (attachQueryFragment utf8QueryEncoder
            (let u0 : URLRecord := { scheme := "file", host := some (fileLocalhost (evalHostGrammar h)) }
             match p? with | none => { u0 with path := .list [""] } | some pa => evalSegmentsAux u0 pa.segs)
            q? f?), []⟩ := by
        rw [← optPath_render_toList p?]
        cases hpp : p? <;>
          simpa [hpp] using phasePathStart_special_complete { scheme := "file", host := some (fileLocalhost (evalHostGrammar h)) }
            rfl rfl rfl rfl p? q? f?
      cases tail? <;>
        · dsimp only at htail_eq ⊢
          rw [htail_eq]
          simp only [String.ofList_toList, hnowd, Bool.false_eq_true, ↓reduceIte, hne_b, hhost,
            List.nil_append, renderHost]
          cases hgv : evalHostGrammar h with
          | domain s =>
              by_cases hs : s = "localhost"
              · subst hs
                cases hpp : p? <;>
                  simpa [evalSchemeRelativeFile, hbd, hgv, fileLocalhost, hpp] using hcall
              · cases hpp : p? <;>
                  simpa [evalSchemeRelativeFile, hbd, hgv, fileLocalhost, hs, hpp] using hcall
          | ipv4 a =>
              cases hpp : p? <;>
                simpa [evalSchemeRelativeFile, hbd, hgv, fileLocalhost, hpp] using hcall
          | ipv6 ps =>
              cases hpp : p? <;>
                simpa [evalSchemeRelativeFile, hbd, hgv, fileLocalhost, hpp] using hcall
          | «opaque» s =>
              cases hpp : p? <;>
                simpa [evalSchemeRelativeFile, hbd, hgv, fileLocalhost, hpp] using hcall
          | empty =>
              cases hpp : p? <;>
                simpa [evalSchemeRelativeFile, hbd, hgv, fileLocalhost, hpp] using hcall

private theorem splitFirstChar_join (p : Char → Bool) (cs fhChars : List Char)
    (tail? : Option (Char × List Char))
    (h : splitFirstChar p cs = (fhChars, tail?)) :
    cs = fhChars ++ (tail?.map (fun q => q.1 :: q.2) |>.getD []) := by
  cases tail? with
  | none =>
      simpa using (splitFirstChar_none_fst p cs fhChars h).symm
  | some q =>
      exact ((splitFirstChar_eq_some_iff p cs fhChars q.1 q.2).mp h).1

private theorem phaseFileHost_sound (uts : UTS46) (cs : List Char) {u : URLRecord}
    (hp : phaseFileHost @hostParser uts.toASCII { scheme := "file", host := some .empty } [] cs = ⟨some u, []⟩) :
    ∃ (sr : ValidSchemeRelativeFile uts.toASCII) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: '/' :: cs = sr.renderList ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder (evalSchemeRelativeFile sr) q? f? := by
  have hsp_u : ({ scheme := "file", host := some .empty } : URLRecord).isSpecial = true := by decide
  unfold phaseFileHost at hp
  dsimp only at hp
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
            have hd := ((splitFirstChar_eq_some_iff isFileHostDelim cs fhChars d r).mp hsp).2.1
            have ha : isAuthDelim true d = true := by
              simp only [isFileHostDelim, isAuthDelim, Bool.true_and, Bool.or_eq_true, beq_iff_eq] at hd ⊢
              rcases hd with ((rfl | rfl) | rfl) | rfl <;> simp
            exact Or.inr ⟨d, r, rfl, ha⟩
      rw [hsp] at hp
      dsimp only at hp
      by_cases hwd : isWindowsDriveLetter (String.ofList fhChars) = true
      · exfalso
        simp only [hwd, ↓reduceIte] at hp
        have herr := eq_nil_of_append_eq_nil_prefix
          (phasePath_errors_prefix _ [.fileInvalidWindowsDriveLetterHost] fhChars _)
          (by simpa using congrArg ParseOutcome.errors hp)
        cases herr
      · have hwd_f : isWindowsDriveLetter (String.ofList fhChars) = false := Bool.eq_false_iff.mpr hwd
        simp only [hwd_f, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hemp : fhChars.isEmpty = true
        · have hnil : fhChars = [] := by cases fhChars <;> simp_all
          subst hnil
          simp only [List.isEmpty_nil, ↓reduceIte] at hp
          rcases phasePathStart_special_sound { scheme := "file", host := some .empty }
            hsp_u rfl rfl rfl _ hafter hp with ⟨path?, q?, f?, haa, hu⟩
          have hcs_rhs : cs = (path?.map (·.renderList) |>.getD []) ++ qfRenderList q? f? := by
            rw [hjoin, List.nil_append]
            cases tail? <;> exact haa.trans (by rw [optPath_render_toList])
          cases path? with
          | none =>
              refine ⟨⟨.empty⟩, q?, f?, ?_, ?_⟩
              · simp [ValidSchemeRelativeFile.renderList, ValidFileRelativeBody.renderList, hcs_rhs]
              · simpa [evalSchemeRelativeFile] using hu
          | some p =>
              refine ⟨⟨.pathOnly p⟩, q?, f?, ?_, ?_⟩
              · simp [ValidSchemeRelativeFile.renderList, ValidFileRelativeBody.renderList, hcs_rhs]
              · simpa [evalSchemeRelativeFile] using hu
        · have hemp_f : fhChars.isEmpty = false := Bool.eq_false_iff.mpr hemp
          simp only [hemp_f, Bool.false_eq_true, ↓reduceIte] at hp
          cases hres : (hostParser uts.toASCII (String.ofList fhChars) false).1 with
          | none => simp [hres] at hp
          | some h =>
              have herr_h : (hostParser uts.toASCII (String.ofList fhChars) false).2 = [] := by
                rw [hres] at hp
                exact eq_nil_of_append_eq_nil_prefix
                  (phasePathStart_errors_prefix _ ([] ++ (hostParser uts.toASCII (String.ofList fhChars) false).2) _)
                  (by simpa using congrArg ParseOutcome.errors hp)
              have hparse_h : hostParser uts.toASCII (String.ofList fhChars) false = ⟨some h, []⟩ := by
                cases hr : hostParser uts.toASCII (String.ofList fhChars) false with
                | mk v e => simp only [hr] at hres herr_h; rw [hres, herr_h]
              rcases hostGrammar_complete uts hparse_h with ⟨hv, hrend, rfl⟩
              rw [hres, herr_h, List.nil_append] at hp
              dsimp only at hp
              rcases phasePathStart_special_sound
                { scheme := "file", host := some (fileLocalhost (evalHostGrammar hv)) }
                rfl rfl rfl rfl _ hafter hp with ⟨path?, q?, f?, haa, hu⟩
              have hr_fh : (renderHost hv).toList = fhChars := by simpa using congrArg String.toList hrend
              have hcs_rhs : cs = fhChars ++ ((path?.map (·.renderList) |>.getD []) ++ qfRenderList q? f?) := by
                rw [hjoin]
                cases tail? <;> exact congrArg (fhChars ++ ·) (haa.trans (by rw [optPath_render_toList]))
              refine ⟨⟨.hostPath hv path?⟩, q?, f?, ?_, ?_⟩
              · rw [hcs_rhs, ← hr_fh]
                cases path? <;> simp [ValidSchemeRelativeFile.renderList, ValidFileRelativeBody.renderList,
                  List.append_assoc, renderHost]
              · cases hgv : evalHostGrammar hv with
                | domain s =>
                    by_cases hs : s = "localhost"
                    · subst hs
                      cases path? <;> simpa [evalSchemeRelativeFile, fileLocalhost, hgv] using hu
                    · cases path? <;> simpa [evalSchemeRelativeFile, fileLocalhost, hgv, hs] using hu
                | ipv4 a =>
                    cases path? <;> simpa [evalSchemeRelativeFile, fileLocalhost, hgv] using hu
                | ipv6 ps =>
                    cases path? <;> simpa [evalSchemeRelativeFile, fileLocalhost, hgv] using hu
                | «opaque» s =>
                    cases path? <;> simpa [evalSchemeRelativeFile, fileLocalhost, hgv] using hu
                | empty =>
                    cases path? <;> simpa [evalSchemeRelativeFile, fileLocalhost, hgv] using hu

private theorem phaseFileSlash_schemeRelative_complete (uts : UTS46) (base : Option URLRecord)
    (sr : ValidSchemeRelativeFile uts.toASCII) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseFileSlash @hostParser uts.toASCII base { scheme := "file", host := some .empty } []
      (sr.renderList.drop 1 ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalSchemeRelativeFile sr) q? f?), []⟩ := by
  have hdrop : sr.renderList.drop 1 = '/' :: sr.body.renderList := by
    simp [ValidSchemeRelativeFile.renderList]
  rw [hdrop, List.cons_append]
  unfold phaseFileSlash
  exact phaseFileHost_complete uts sr q? f?

private theorem fileSlashBase_query_fragment (b : URLRecord) (cond : Bool) :
    let uBase : URLRecord := { scheme := "file", host := b.host }
    let r := if cond then
        match b.path with
        | .list (p0 :: _) =>
            if isNormalizedWindowsDriveLetter p0 then { uBase with path := appendPathSegment uBase.path p0 }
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
        | cons p0 _ => by_cases h : isNormalizedWindowsDriveLetter p0 = true <;> simp [h, uBase]
  · exact ⟨rfl, rfl⟩

private theorem phaseFileSlash_pathAbsolute_complete (uts : UTS46)
    (b : URLRecord) (hfile : b.scheme = "file")
    (pa : ValidPathAbsoluteNonAuthority) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseFileSlash @hostParser uts.toASCII (some b) { scheme := "file", host := some .empty } []
      (pa.renderList.drop 1 ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalPathAbsoluteNonAuth (some b) pa) q? f?), []⟩ := by
  rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, hns⟩
  have hdrop : pa.renderList.drop 1 = rest := by rw [hpa]; rfl
  have hns_bs : rest.head? ≠ some '\\' := by
    cases hrl : rest with
    | nil => simp
    | cons c0 _ =>
        have hc0 : c0 ∈ pa.renderList := by rw [hpa, hrl]; simp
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
      simpa [ValidPathAbsoluteNonAuthority.renderList, validPathAbsolute_renderList_eq] using hr.symm
    have hwd_eq : startsWithWindowsDriveLetterList (rest ++ qfRenderList q? f?) =
        startsWithWindowsDriveLetterList (List.intercalate ['/'] (pa.path.segs.map (·.renderList))) := by
      rw [← hrest_inter]
      exact startsWithWindowsDriveLetterList_append_qf rest (qfRenderList q? f?) (qfRenderList_head_props q? f?)
    have hqf_u := fileSlashBase_query_fragment b (!startsWithWindowsDriveLetterList (rest ++ qfRenderList q? f?))
    rw [hrest_inter]
    simp only [hfile, beq_self_eq_true, ↓reduceIte]
    cases hbp : b.path with
    | «opaque» _ =>
        simpa [evalPathAbsoluteNonAuth, hfile, hwd_eq, ← hrest_inter, hbp, hdrop] using
          phasePath_complete _ hqf_u.1 hqf_u.2 pa.path.segs pa.path.nonempty q? f?
    | list ps =>
        cases ps with
        | nil =>
            simpa [evalPathAbsoluteNonAuth, hfile, hwd_eq, ← hrest_inter, hbp, hdrop] using
              phasePath_complete _ hqf_u.1 hqf_u.2 pa.path.segs pa.path.nonempty q? f?
        | cons p0 tail =>
            by_cases hp0 : isNormalizedWindowsDriveLetter p0 = true <;>
              simpa [evalPathAbsoluteNonAuth, hfile, hwd_eq, ← hrest_inter, hbp, hp0, hdrop,
                appendPathSegment] using
                phasePath_complete _ hqf_u.1 hqf_u.2 pa.path.segs pa.path.nonempty q? f?

private theorem phaseFileSlash_sound (uts : UTS46) (base : Option URLRecord)
    (cs : List Char)
    (hcan : cs.head? = some '/' ∨ ∃ b, base = some b ∧ b.scheme = "file")
    {u : URLRecord}
    (hp : phaseFileSlash @hostParser uts.toASCII base { scheme := "file", host := some .empty } [] cs = ⟨some u, []⟩) :
    (∃ (sr : ValidSchemeRelativeFile uts.toASCII) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: cs = sr.renderList ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder (evalSchemeRelativeFile sr) q? f?) ∨
    (∃ (b : URLRecord) (pa : ValidPathAbsoluteNonAuthority) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      base = some b ∧ b.scheme = "file" ∧ cs.head? ≠ some '/' ∧
      '/' :: cs = pa.renderList ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder (evalPathAbsoluteNonAuth (some b) pa) q? f?) := by
  have path_case : ∀ (b : URLRecord), base = some b → b.scheme = "file" → cs.head? ≠ some '/' →
      (phasePath
        (let uBase : URLRecord := { scheme := "file", host := b.host }
         if !(startsWithWindowsDriveLetterList cs) then
           match b.path with
           | .list (p0 :: _) =>
               if isNormalizedWindowsDriveLetter p0 then { uBase with path := appendPathSegment uBase.path p0 }
               else uBase
           | _ => uBase
         else uBase) [] [] cs = ⟨some u, []⟩) →
      ∃ (b : URLRecord) (pa : ValidPathAbsoluteNonAuthority) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
        base = some b ∧ b.scheme = "file" ∧ cs.head? ≠ some '/' ∧
        '/' :: cs = pa.renderList ++ qfRenderList q? f? ∧
        u = attachQueryFragment utf8QueryEncoder (evalPathAbsoluteNonAuth (some b) pa) q? f? := by
    intro b hb hbfile hns1 hp_path
    subst hb
    have hsub_qf := fileSlashBase_query_fragment b (!startsWithWindowsDriveLetterList cs)
    rcases phasePath_sound _ hsub_qf.1 hsub_qf.2 cs hp_path with ⟨segs, q?, f?, hne, hcs_eq, hu⟩
    have hp_head : (List.intercalate ['/'] (segs.map (·.renderList))).head? ≠ some '/' := by
      cases hpi : List.intercalate ['/'] (segs.map (·.renderList)) with
      | nil => simp
      | cons c0 _ =>
          intro he; simp at he; subst he
          apply hns1
          rw [hcs_eq, hpi]; simp
    have hnds := not_startsWith_doubleSlash_of_head_ne ⟨segs, hne⟩ hp_head
    let pa : ValidPathAbsoluteNonAuthority := ⟨⟨segs, hne⟩, hnds⟩
    have hpa_rl : pa.renderList = '/' :: List.intercalate ['/'] (segs.map (·.renderList)) :=
      validPathAbsolute_renderList_eq ⟨segs, hne⟩
    have hwd_eq : startsWithWindowsDriveLetterList cs =
        startsWithWindowsDriveLetterList (pa.renderList.drop 1) := by
      rw [hpa_rl, List.drop_succ_cons, List.drop_zero, hcs_eq]
      exact startsWithWindowsDriveLetterList_append_qf _ (qfRenderList q? f?) (qfRenderList_head_props q? f?)
    refine ⟨b, pa, q?, f?, rfl, hbfile, hns1, ?_, ?_⟩
    · simp [hpa_rl, hcs_eq]
    · cases hbp : b.path with
      | «opaque» _ =>
          simpa [pa, evalPathAbsoluteNonAuth, hbfile, hwd_eq, hbp] using hu
      | list ps =>
          cases ps with
          | nil =>
              simpa [pa, evalPathAbsoluteNonAuth, hbfile, hwd_eq, hbp] using hu
          | cons p0 tail =>
              by_cases hp0 : isNormalizedWindowsDriveLetter p0 = true <;>
                simpa [pa, evalPathAbsoluteNonAuth, hbfile, hwd_eq, hbp, hp0, appendPathSegment] using hu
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
        exact Or.inl (phaseFileHost_sound uts rest hp)
      · by_cases hc2 : c = '\\'
        · subst hc2
          exfalso
          have herr := eq_nil_of_append_eq_nil_prefix
            (phaseFileHost_errors_prefix @hostParser uts.toASCII _ [.invalidReverseSolidus] rest)
            (by simpa using congrArg ParseOutcome.errors hp)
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

private theorem shortenPath_query_fragment_none (u : URLRecord) (hq : u.query = none) (hfr : u.fragment = none) :
    u.shortenPath.query = none ∧ u.shortenPath.fragment = none := by
  unfold URLRecord.shortenPath
  cases hp : u.path with
  | «opaque» _ => exact ⟨hq, hfr⟩
  | list ps =>
      dsimp only
      split <;> first | exact ⟨hq, hfr⟩ | (split <;> exact ⟨hq, hfr⟩)

private theorem attachQueryFragment_evalPathRelative_nonempty
    (b : URLRecord) (pr : ValidPathRelativeSchemeLess)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment)
    (hne : pr.path.renderList ≠ []) :
    attachQueryFragment utf8QueryEncoder (evalPathRelative b pr q?.isSome) q? f? =
      attachQueryFragment utf8QueryEncoder
        (let baseRec : URLRecord :=
           if b.scheme == "file" then
             { scheme := "file", host := b.host, path := b.path, query := b.query }
           else
             { scheme := b.scheme, username := b.username, password := b.password,
               host := b.host, port := b.port, path := b.path, query := b.query }
         evalSegmentsAux { baseRec with query := none }.shortenPath pr.path.segs)
        q? f? := by
  have hne_b : pr.path.renderList.isEmpty = false := by
    cases hr : pr.path.renderList with
    | nil => exact False.elim (hne hr)
    | cons _ _ => rfl
  unfold evalPathRelative
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte]

private theorem evalPathRelative_empty_segs (b : URLRecord)
    (pr : ValidPathRelativeSchemeLess) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment)
    (hemp : pr.path.renderList = []) :
    attachQueryFragment utf8QueryEncoder (evalPathRelative b pr q?.isSome) q? f? =
      attachQueryFragment utf8QueryEncoder
        (let baseRec : URLRecord :=
          if b.scheme == "file" then
            { scheme := "file", host := b.host, path := b.path, query := b.query }
          else
            { scheme := b.scheme, username := b.username, password := b.password,
              host := b.host, port := b.port, path := b.path, query := b.query }
         match q? with
         | none => baseRec
         | some _ => { baseRec with query := none })
        q? f? := by
  unfold evalPathRelative
  simp only [hemp, List.isEmpty_nil, ↓reduceIte]
  cases q? <;> rfl

private theorem phaseFile_rel_complete (uts : UTS46)
    (b : URLRecord) (hbfile : b.scheme = "file")
    (body : ValidRelativeBody uts.toASCII b) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseFile @hostParser uts.toASCII (some b) {} [] (body.renderList ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalRelativeBody b q?.isSome body) q? f?), []⟩ := by
  cases body with
  | schemeRelativeSpecial _ hnf _ => exact False.elim (hnf hbfile)
  | schemeRelativeNonSpecial hnsp _ =>
      have hspf : isSpecialScheme "file" = true := by decide
      have : b.isSpecial = true := by simp [URLRecord.isSpecial, hbfile, hspf]
      rw [this] at hnsp; cases hnsp
  | schemeRelativeFile _ sr =>
      have hdrop : sr.renderList = '/' :: (sr.renderList.drop 1) := by
        simp [ValidSchemeRelativeFile.renderList]
      simp only [ValidRelativeBody.renderList, evalRelativeBody]
      rw [hdrop, List.cons_append]
      unfold phaseFile
      exact phaseFileSlash_schemeRelative_complete uts (some b) sr q? f?
  | pathAbsNonAuth pa =>
      rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, _⟩
      have hdrop : pa.renderList.drop 1 = rest := by rw [hpa]; rfl
      simp only [ValidRelativeBody.renderList, evalRelativeBody]
      rw [hpa, List.cons_append]
      unfold phaseFile
      simpa [hdrop] using phaseFileSlash_pathAbsolute_complete uts b hbfile pa q? f?
  | pathRelSchemeLess pr =>
      have hns_slash : pr.renderList.head? ≠ some '/' := (validPathRelative_chars pr.path).1
      have hns_bs : pr.renderList.head? ≠ some '\\' := by
        cases hrl : pr.renderList with
        | nil => simp
        | cons c0 _ =>
            have hc0 : c0 ∈ pr.renderList := by rw [hrl]; simp
            simp [(validPathRelative_chars pr.path).2 c0 hc0 |>.2.1]
      have hwd_false : startsWithWindowsDriveLetterList (pr.renderList ++ qfRenderList q? f?) = false := by
        rw [startsWithWindowsDriveLetterList_append_qf _ (qfRenderList q? f?) (qfRenderList_head_props q? f?)]
        exact startsWithWindowsDriveLetter_false_of_pathRelativeSchemeLess pr
      by_cases hemp : pr.path.renderList = []
      · have hev := evalPathRelative_empty_segs b pr q? f? hemp
        have hpr_nil : pr.renderList = [] := hemp
        simp only [ValidRelativeBody.renderList, evalRelativeBody]
        rw [hev, hpr_nil, List.nil_append]
        unfold phaseFile
        simp only [hbfile, beq_self_eq_true, ↓reduceIte]
        cases q? with
        | some q =>
            have hqf : qfRenderList (some q) f? = '?' :: (q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD [])) := by
              cases f? <;> simp [qfRenderList]
            rw [hqf]
            have hres := phaseQuery_complete { scheme := "file", host := b.host, path := b.path, query := none }
              rfl rfl q f?
            cases f? <;> simpa [hbfile, attachQueryFragment] using hres
        | none =>
            cases f? with
            | some f =>
                have hqf : qfRenderList none (some f) = '#' :: f.renderList := by simp [qfRenderList]
                rw [hqf]
                have hres := phaseFragment_complete { scheme := "file", host := b.host, path := b.path, query := b.query } rfl f
                simpa [hbfile, attachQueryFragment] using hres
            | none =>
                simp [qfRenderList, attachQueryFragment]
      · have hev := attachQueryFragment_evalPathRelative_nonempty b pr q? f? hemp
        simp only [ValidRelativeBody.renderList, evalRelativeBody]
        rw [hev]
        have hcs_ne : pr.renderList ≠ [] := hemp
        cases hprl : pr.renderList with
        | nil => exact False.elim (hcs_ne hprl)
        | cons c0 rest0 =>
            have hne1 : c0 ≠ '/' := fun h => hns_slash (by simp [hprl, h])
            have hne2 : c0 ≠ '\\' := fun h => hns_bs (by simp [hprl, h])
            have hc0_m : c0 ∈ pr.renderList := by rw [hprl]; simp
            have hc0_p := (validPathRelative_chars pr.path).2 c0 hc0_m
            have hne3 : c0 ≠ '?' := hc0_p.2.2.1
            have hne4 : c0 ≠ '#' := hc0_p.2.2.2.1
            have hmatch_pf :
                phaseFile @hostParser uts.toASCII (some b) {} [] (c0 :: (rest0 ++ qfRenderList q? f?)) =
                  phasePath
                    ({ scheme := "file", host := b.host, path := b.path, query := none } : URLRecord).shortenPath
                    [] [] (c0 :: (rest0 ++ qfRenderList q? f?)) := by
              unfold phaseFile
              dsimp only
              simp only [hbfile, beq_self_eq_true, ↓reduceIte]
              split
              · next _ heq => exact False.elim (hne1 (List.cons.inj heq).1)
              · next _ heq => exact False.elim (hne2 (List.cons.inj heq).1)
              · split
                · contradiction
                · next _ heq => exact False.elim (hne3 (List.cons.inj heq).1)
                · next _ heq => exact False.elim (hne4 (List.cons.inj heq).1)
                · have hwd' : startsWithWindowsDriveLetterList (c0 :: (rest0 ++ qfRenderList q? f?)) = false := by
                    simpa [hprl] using hwd_false
                  simp [hwd']
            rw [List.cons_append, hmatch_pf, ← List.cons_append]
            have hpr_inter : c0 :: rest0 = List.intercalate ['/'] (pr.path.segs.map (·.renderList)) := hprl.symm
            rw [hpr_inter]
            simpa [hbfile] using
              phasePath_complete
                ({ scheme := "file", host := b.host, path := b.path, query := none } : URLRecord).shortenPath
                (shortenPath_query_fragment_none _ rfl rfl).1
                (shortenPath_query_fragment_none _ rfl rfl).2
                pr.path.segs pr.path.nonempty q? f?

private theorem mkEmptyPathRelativeSchemeLess :
    ∃ pr : ValidPathRelativeSchemeLess,
      pr.renderList = [] ∧
      pr.path.renderList = [] ∧
      pr.path.segs.length = 1 := by
  let u0 : ValidURLUnits isURLPathSegmentExcluded := ⟨[], fun _ h => by cases h⟩
  let s0 : ValidURLPathSegment := .regular u0 (by decide) (by decide)
  let pr0 : ValidPathRelative :=
    ⟨[s0], by simp, by simp [u0, s0, ValidURLPathSegment.renderList, ValidURLUnits.renderList, renderURLUnitsList]⟩
  let pr : ValidPathRelativeSchemeLess :=
    ⟨pr0, by
      simp [pr0, s0, u0, startsWithSchemeColon, startsWithSchemeColonList, ValidPathRelative.render,
        ValidPathRelative.renderList, ValidURLPathSegment.renderList, ValidURLUnits.renderList,
        renderURLUnitsList, splitFirstChar]⟩
  exact ⟨pr, rfl, rfl, rfl⟩

private theorem phaseFile_rel_sound (uts : UTS46)
    (b : URLRecord) (hbfile : b.scheme = "file")
    (cs : List Char) (hnosch : scanSchemePrefixList cs = none) {u : URLRecord}
    (hp : phaseFile @hostParser uts.toASCII (some b) {} [] cs = ⟨some u, []⟩) :
    ∃ (body : ValidRelativeBody uts.toASCII b) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      cs = body.renderList ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder (evalRelativeBody b q?.isSome body) q? f? := by
  unfold phaseFile at hp
  dsimp only at hp
  cases hcs : cs with
  | nil =>
      subst hcs
      simp only [hbfile, beq_self_eq_true, ↓reduceIte, ParseOutcome.mk.injEq, Option.some.injEq] at hp
      rcases mkEmptyPathRelativeSchemeLess with ⟨pr, hprl, hprp, _⟩
      refine ⟨.pathRelSchemeLess pr, none, none, by simp [ValidRelativeBody.renderList, hprl, qfRenderList], ?_⟩
      rcases hp with ⟨rfl, _⟩
      simp [evalRelativeBody, evalPathRelative, hprp, attachQueryFragment, hbfile]
  | cons c rest =>
      subst hcs
      by_cases hc1 : c = '/'
      · subst hc1
        have hp' : phaseFileSlash @hostParser uts.toASCII (some b) { scheme := "file", host := some .empty } [] rest = ⟨some u, []⟩ := hp
        rcases phaseFileSlash_sound uts (some b) rest (Or.inr ⟨b, rfl, hbfile⟩) hp' with
          ⟨sr, q?, f?, hrs, hu⟩ | ⟨b', pa, q?, f?, hb', _, _, hpa, hu⟩
        · exact ⟨.schemeRelativeFile hbfile sr, q?, f?, hrs, hu⟩
        · cases hb'
          exact ⟨.pathAbsNonAuth pa, q?, f?, hpa, hu⟩
      · by_cases hc2 : c = '\\'
        · subst hc2
          exfalso
          have herr := eq_nil_of_append_eq_nil_prefix
            (phaseFileSlash_errors_prefix @hostParser uts.toASCII (some b) _ [.invalidReverseSolidus] rest)
            (by simpa using congrArg ParseOutcome.errors hp)
          cases herr
        · simp only [hbfile, beq_self_eq_true, ↓reduceIte] at hp
          by_cases hc3 : c = '?'
          · subst hc3
            have hp' : phaseQuery { scheme := "file", host := b.host, path := b.path, query := some "" } [] rest = ⟨some u, []⟩ := by
              split at hp
              · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
              · next _ heq => exact False.elim (hc2 (List.cons.inj heq).1)
              · exact hp
            rcases phaseQuery_sound { scheme := "file", host := b.host, path := b.path, query := none } rfl rfl rest hp' with
              ⟨q, f?, hrest, hu⟩
            rcases mkEmptyPathRelativeSchemeLess with ⟨pr, hprl, hprp, _⟩
            refine ⟨.pathRelSchemeLess pr, some q, f?, ?_, ?_⟩
            · cases f? <;> simp [hrest, ValidRelativeBody.renderList, hprl, qfRenderList]
            · cases f? <;> simpa [evalRelativeBody, evalPathRelative, hprp, hbfile, attachQueryFragment] using hu
          · by_cases hc4 : c = '#'
            · subst hc4
              have hp' : phaseFragment { scheme := "file", host := b.host, path := b.path, query := b.query, fragment := some "" } [] rest = ⟨some u, []⟩ := by
                split at hp
                · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
                · next _ heq => exact False.elim (hc2 (List.cons.inj heq).1)
                · exact hp
              rcases phaseFragment_sound { scheme := "file", host := b.host, path := b.path, query := b.query } rfl rest hp' with
                ⟨f, hrest, hu⟩
              rcases mkEmptyPathRelativeSchemeLess with ⟨pr, hprl, hprp, _⟩
              refine ⟨.pathRelSchemeLess pr, none, some f, ?_, ?_⟩
              · rw [← hrest]; simp [ValidRelativeBody.renderList, hprl, qfRenderList]
              · simpa [evalRelativeBody, evalPathRelative, hprp, hbfile, attachQueryFragment] using hu
            · have hp' : (if !(startsWithWindowsDriveLetterList (c :: rest)) then
                  phasePath ({ scheme := "file", host := b.host, path := b.path, query := none } : URLRecord).shortenPath [] [] (c :: rest)
                else
                  phasePath { scheme := "file", host := b.host, path := .list [], query := none } [.fileInvalidWindowsDriveLetter] [] (c :: rest)) = ⟨some u, []⟩ := by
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
                  (phasePath_errors_prefix _ [.fileInvalidWindowsDriveLetter] [] (c :: rest))
                  (by simpa using congrArg ParseOutcome.errors hp')
                cases herr
              · have hwd_f : startsWithWindowsDriveLetterList (c :: rest) = false := Bool.eq_false_iff.mpr hwd
                simp only [hwd_f, Bool.not_false, ↓reduceIte] at hp'
                rcases phasePath_sound _
                  (shortenPath_query_fragment_none _ rfl rfl).1
                  (shortenPath_query_fragment_none _ rfl rfl).2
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
                let pr0 : ValidPathRelative := ⟨segs, hne, hhead_ns⟩
                have hnosch_pr : !startsWithSchemeColon pr0.render = true := by
                  have hns_sc := scanSchemePrefixList_none_of_append_none pr0.renderList (qfRenderList q? f?)
                    (by simpa [pr0, ValidPathRelative.renderList, ← hcs_eq] using hnosch)
                  have hsc_f : startsWithSchemeColonList pr0.renderList = false :=
                    (startsWithSchemeColonList_eq_false_iff_scanSchemePrefixList_none pr0.renderList).mpr hns_sc
                  simp [startsWithSchemeColon, ValidPathRelative.render, hsc_f]
                let pr : ValidPathRelativeSchemeLess := ⟨pr0, hnosch_pr⟩
                have hev := attachQueryFragment_evalPathRelative_nonempty b pr q? f? hno_emp
                refine ⟨.pathRelSchemeLess pr, q?, f?, ?_, ?_⟩
                · simpa [ValidRelativeBody.renderList, pr, pr0, ValidPathRelativeSchemeLess.renderList, ValidPathRelative.renderList] using hcs_eq
                · simp only [evalRelativeBody]
                  rw [hev]
                  simpa [hbfile] using hu

/-! ### `phaseRelativeSlash`, `phaseRelative`, & `phaseNoScheme` -/

private theorem phaseRelativeSlash_complete (uts : UTS46)
    (b : URLRecord) (hnf : b.scheme ≠ "file")
    (body : ValidRelativeBody uts.toASCII b) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment)
    (hslash : (∃ hsp hnf' sr, body = .schemeRelativeSpecial hsp hnf' sr) ∨
              (∃ hnsp sr, body = .schemeRelativeNonSpecial hnsp sr) ∨
              (∃ pa, body = .pathAbsNonAuth pa)) :
    phaseRelativeSlash @hostParser uts.toASCII b { scheme := b.scheme } [] (body.renderList.drop 1 ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalRelativeBody b q?.isSome body) q? f?), []⟩ := by
  unfold phaseRelativeSlash
  rcases hslash with ⟨hsp, hnf', sr, rfl⟩ | ⟨hnsp, sr, rfl⟩ | ⟨pa, rfl⟩
  · have hsp_u : ({ scheme := b.scheme } : URLRecord).isSpecial = true := hsp
    have hsp_b : isSpecialScheme b.scheme = true := by simpa [URLRecord.isSpecial] using hsp
    have hdrop : sr.renderList.drop 1 = '/' :: (sr.renderList.drop 2) := by
      rw [validSchemeRelativeSpecial_renderList_eq sr]; rfl
    have hdrop2 : sr.renderList.drop 2 =
        (renderHost sr.host).toList ++ (sr.port.map (fun p => ':' :: p.renderList) |>.getD []) ++
          (sr.path.map (·.renderList) |>.getD []) := by
      rw [validSchemeRelativeSpecial_renderList_eq sr]
      simp [List.append_assoc, renderHost]
    simp only [ValidRelativeBody.renderList, evalRelativeBody]
    rw [hdrop, List.cons_append]
    simp only [hsp_u, ↓reduceIte]
    rw [hdrop2, List.append_assoc]
    exact phaseIgnoreSlashesAuthority_complete uts b.scheme hsp_b sr q? f?
  · have hns_u : ({ scheme := b.scheme } : URLRecord).isSpecial = false := hnsp
    have hns_b : isSpecialScheme b.scheme = false := by simpa [URLRecord.isSpecial] using hnsp
    have hdrop : sr.renderList.drop 1 = '/' :: (sr.renderList.drop 2) := by
      rw [validSchemeRelative_renderList_eq sr]; rfl
    have hdrop2 : sr.renderList.drop 2 =
        sr.hostPort.renderList ++ (sr.path.map (·.renderList) |>.getD []) := by
      rw [validSchemeRelative_renderList_eq sr]
      simp
    simp only [ValidRelativeBody.renderList, evalRelativeBody]
    rw [hdrop, List.cons_append]
    simp only [hns_u, Bool.false_eq_true, ↓reduceIte]
    rw [hdrop2, List.append_assoc]
    exact phaseAuthority_nonSpecial_complete uts b.scheme hns_b sr q? f?
  · rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, hns⟩
    have hdrop : pa.renderList.drop 1 = rest := by rw [hpa]; rfl
    have hns_bs : rest.head? ≠ some '\\' := by
      cases hrl : rest with
      | nil => simp
      | cons c0 _ =>
          have hc0 : c0 ∈ pa.renderList := by rw [hpa, hrl]; simp
          simp [(validPathAbsoluteNonAuth_chars pa).2 c0 hc0 |>.2.1]
    simp only [ValidRelativeBody.renderList, evalRelativeBody]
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
        simpa [ValidPathAbsoluteNonAuthority.renderList, validPathAbsolute_renderList_eq] using hr.symm
      rw [hrest_inter]
      simpa [evalPathAbsoluteNonAuth, beq_false_of_ne hnf] using
        phasePath_complete _ rfl rfl pa.path.segs pa.path.nonempty q? f?

private theorem phaseRelativeSlash_sound (uts : UTS46)
    (b : URLRecord) (hnf : b.scheme ≠ "file") (cs : List Char) {u : URLRecord}
    (hp : phaseRelativeSlash @hostParser uts.toASCII b { scheme := b.scheme } [] cs = ⟨some u, []⟩) :
    ∃ (body : ValidRelativeBody uts.toASCII b) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      '/' :: cs = body.renderList ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder (evalRelativeBody b q?.isSome body) q? f? := by
  have path_branch : cs.head? ≠ some '/' →
      phasePath { scheme := b.scheme, username := b.username, password := b.password,
                  host := b.host, port := b.port } [] [] cs = ⟨some u, []⟩ →
      ∃ (pa : ValidPathAbsoluteNonAuthority) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
        '/' :: cs = pa.renderList ++ qfRenderList q? f? ∧
        u = attachQueryFragment utf8QueryEncoder (evalPathAbsoluteNonAuth (some b) pa) q? f? := by
    intro hns1 hp_path
    rcases phasePath_sound _ rfl rfl cs hp_path with ⟨segs, q?, f?, hne, hcs_eq, hu⟩
    have hp_head : (List.intercalate ['/'] (segs.map (·.renderList))).head? ≠ some '/' := by
      cases hpi : List.intercalate ['/'] (segs.map (·.renderList)) with
      | nil => simp
      | cons c0 _ =>
          intro he; simp at he; subst he
          apply hns1
          rw [hcs_eq, hpi]; simp
    have hnds := not_startsWith_doubleSlash_of_head_ne ⟨segs, hne⟩ hp_head
    let pa : ValidPathAbsoluteNonAuthority := ⟨⟨segs, hne⟩, hnds⟩
    refine ⟨pa, q?, f?, ?_, ?_⟩
    · simp [pa, ValidPathAbsoluteNonAuthority.renderList, validPathAbsolute_renderList_eq, hcs_eq]
    · simpa [evalPathAbsoluteNonAuth, beq_false_of_ne hnf] using hu
  unfold phaseRelativeSlash at hp
  cases hcs : cs with
  | nil =>
      subst hcs
      rcases path_branch (by simp) hp with ⟨pa, q?, f?, hpa, hu⟩
      exact ⟨.pathAbsNonAuth pa, q?, f?, hpa, hu⟩
  | cons c rest =>
      subst hcs
      by_cases hc1 : c = '/'
      · subst hc1
        by_cases hsp : isSpecialScheme b.scheme = true
        · have hsp_u : ({ scheme := b.scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
          simp only [hsp_u, ↓reduceIte] at hp
          rcases phaseIgnoreSlashesAuthority_sound uts b.scheme hsp rest hp with ⟨sr, q?, f?, hsr, hu⟩
          exact ⟨.schemeRelativeSpecial hsp_u hnf sr, q?, f?, hsr, hu⟩
        · have hspf : isSpecialScheme b.scheme = false := Bool.eq_false_iff.mpr hsp
          have hns_u : ({ scheme := b.scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hspf]
          simp only [hns_u, Bool.false_eq_true, ↓reduceIte] at hp
          rcases phaseAuthority_nonSpecial_sound uts b.scheme hspf rest hp with ⟨sr, q?, f?, hsr, hu⟩
          exact ⟨.schemeRelativeNonSpecial hns_u sr, q?, f?, hsr, hu⟩
      · by_cases hc2 : c = '\\'
        · subst hc2
          by_cases hsp : isSpecialScheme b.scheme = true
          · exfalso
            have hsp_u : ({ scheme := b.scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
            simp only [hsp_u, ↓reduceIte] at hp
            have herr := eq_nil_of_append_eq_nil_prefix
              (phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _ [.invalidReverseSolidus] rest)
              (by simpa using congrArg ParseOutcome.errors hp)
            cases herr
          · exfalso
            have hspf : isSpecialScheme b.scheme = false := Bool.eq_false_iff.mpr hsp
            have hns_u : ({ scheme := b.scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hspf]
            simp only [hns_u, Bool.false_eq_true, ↓reduceIte] at hp
            rcases phasePath_sound _ rfl rfl ('\\' :: rest) hp with ⟨segs, q?, f?, hne, hcs_eq, _⟩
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
                  exact (validURLPathSegment_list_chars s '\\' hm').2.2.1 rfl
                · cases hbad
        · have hp' : phasePath { scheme := b.scheme, username := b.username, password := b.password,
                                 host := b.host, port := b.port } [] [] (c :: rest) = ⟨some u, []⟩ := by
            dsimp only at hp
            split at hp
            · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
            · next _ heq => exact False.elim (hc2 (List.cons.inj heq).1)
            · exact hp
          rcases path_branch (by simp [hc1]) hp' with ⟨pa, q?, f?, hpa, hu⟩
          exact ⟨.pathAbsNonAuth pa, q?, f?, hpa, hu⟩

private theorem phaseRelative_complete (uts : UTS46)
    (b : URLRecord) (hnf : b.scheme ≠ "file")
    (body : ValidRelativeBody uts.toASCII b) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) :
    phaseRelative @hostParser uts.toASCII b {} [] (body.renderList ++ qfRenderList q? f?) =
      ⟨some (attachQueryFragment utf8QueryEncoder (evalRelativeBody b q?.isSome body) q? f?), []⟩ := by
  cases body with
  | schemeRelativeFile hfile _ => exact False.elim (hnf hfile)
  | schemeRelativeSpecial hsp hnf' sr =>
      have hdrop : sr.renderList = '/' :: (sr.renderList.drop 1) := by
        rw [validSchemeRelativeSpecial_renderList_eq sr]; rfl
      unfold phaseRelative
      simp only [ValidRelativeBody.renderList]
      rw [hdrop, List.cons_append]
      exact phaseRelativeSlash_complete uts b hnf (.schemeRelativeSpecial hsp hnf' sr) q? f?
        (Or.inl ⟨hsp, hnf', sr, rfl⟩)
  | schemeRelativeNonSpecial hnsp sr =>
      have hdrop : sr.renderList = '/' :: (sr.renderList.drop 1) := by
        rw [validSchemeRelative_renderList_eq sr]; rfl
      unfold phaseRelative
      simp only [ValidRelativeBody.renderList]
      rw [hdrop, List.cons_append]
      exact phaseRelativeSlash_complete uts b hnf (.schemeRelativeNonSpecial hnsp sr) q? f?
        (Or.inr (Or.inl ⟨hnsp, sr, rfl⟩))
  | pathAbsNonAuth pa =>
      rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, _⟩
      have hdrop : (ValidRelativeBody.pathAbsNonAuth pa : ValidRelativeBody uts.toASCII b).renderList.drop 1 = rest := by
        simp [ValidRelativeBody.renderList, hpa]
      unfold phaseRelative
      simp only [ValidRelativeBody.renderList]
      rw [hpa, List.cons_append]
      have hcall := phaseRelativeSlash_complete uts b hnf (.pathAbsNonAuth pa) q? f?
        (Or.inr (Or.inr ⟨pa, rfl⟩))
      rw [hdrop] at hcall
      exact hcall
  | pathRelSchemeLess pr =>
      have hns_slash : pr.renderList.head? ≠ some '/' := (validPathRelative_chars pr.path).1
      have hns_bs : pr.renderList.head? ≠ some '\\' := by
        cases hrl : pr.renderList with
        | nil => simp
        | cons c0 _ =>
            have hc0 : c0 ∈ pr.renderList := by rw [hrl]; simp
            simp [(validPathRelative_chars pr.path).2 c0 hc0 |>.2.1]
      by_cases hemp : pr.path.renderList = []
      · have hev := evalPathRelative_empty_segs b pr q? f? hemp
        have hpr_nil : pr.renderList = [] := hemp
        simp only [ValidRelativeBody.renderList, evalRelativeBody]
        rw [hev, hpr_nil, List.nil_append]
        unfold phaseRelative
        cases q? with
        | some q =>
            have hqf : qfRenderList (some q) f? = '?' :: (q.renderList ++ (f?.map (fun f => '#' :: f.renderList) |>.getD [])) := by
              cases f? <;> simp [qfRenderList]
            rw [hqf]
            simpa [beq_false_of_ne hnf] using
              phaseQuery_complete
                { scheme := b.scheme, username := b.username, password := b.password,
                  host := b.host, port := b.port, path := b.path, query := none }
                rfl rfl q f?
        | none =>
            cases f? with
            | some f =>
                have hqf : qfRenderList none (some f) = '#' :: f.renderList := by simp [qfRenderList]
                rw [hqf]
                simpa [beq_false_of_ne hnf] using
                  phaseFragment_complete
                    { scheme := b.scheme, username := b.username, password := b.password,
                      host := b.host, port := b.port, path := b.path, query := b.query }
                    rfl f
            | none =>
                simp [qfRenderList, attachQueryFragment, beq_false_of_ne hnf]
      · have hev := attachQueryFragment_evalPathRelative_nonempty b pr q? f? hemp
        simp only [ValidRelativeBody.renderList, evalRelativeBody]
        rw [hev]
        have hcs_ne : pr.renderList ≠ [] := hemp
        cases hprl : pr.renderList with
        | nil => exact False.elim (hcs_ne hprl)
        | cons c0 rest0 =>
            have hne1 : c0 ≠ '/' := fun h => hns_slash (by simp [hprl, h])
            have hne2 : c0 ≠ '\\' := fun h => hns_bs (by simp [hprl, h])
            have hc0_m : c0 ∈ pr.renderList := by rw [hprl]; simp
            have hc0_p := (validPathRelative_chars pr.path).2 c0 hc0_m
            have hne3 : c0 ≠ '?' := hc0_p.2.2.1
            have hne4 : c0 ≠ '#' := hc0_p.2.2.2.1
            have hmatch_pr :
                phaseRelative @hostParser uts.toASCII b {} [] (c0 :: (rest0 ++ qfRenderList q? f?)) =
                  phasePath
                    ({ scheme := b.scheme, username := b.username, password := b.password,
                       host := b.host, port := b.port, path := b.path, query := none } : URLRecord).shortenPath
                    [] [] (c0 :: (rest0 ++ qfRenderList q? f?)) := by
              unfold phaseRelative
              dsimp only
              split
              · next _ heq => exact False.elim (hne1 (List.cons.inj heq).1)
              · next _ heq => exact False.elim (hne2 (List.cons.inj heq).1)
              · next _ heq => exact False.elim (hne3 (List.cons.inj heq).1)
              · next _ heq => exact False.elim (hne4 (List.cons.inj heq).1)
              · contradiction
              · next _ _ heq => rw [heq]
            rw [List.cons_append, hmatch_pr, ← List.cons_append]
            have hpr_inter : c0 :: rest0 = List.intercalate ['/'] (pr.path.segs.map (·.renderList)) := hprl.symm
            rw [hpr_inter]
            simpa [beq_false_of_ne hnf] using
              phasePath_complete
                ({ scheme := b.scheme, username := b.username, password := b.password,
                   host := b.host, port := b.port, path := b.path, query := none } : URLRecord).shortenPath
                (shortenPath_query_fragment_none _ rfl rfl).1
                (shortenPath_query_fragment_none _ rfl rfl).2
                pr.path.segs pr.path.nonempty q? f?

private theorem phaseRelative_sound (uts : UTS46)
    (b : URLRecord) (hnf : b.scheme ≠ "file")
    (cs : List Char) (hnosch : scanSchemePrefixList cs = none) {u : URLRecord}
    (hp : phaseRelative @hostParser uts.toASCII b {} [] cs = ⟨some u, []⟩) :
    ∃ (body : ValidRelativeBody uts.toASCII b) (q? : Option ValidURLQuery) (f? : Option ValidURLFragment),
      cs = body.renderList ++ qfRenderList q? f? ∧
      u = attachQueryFragment utf8QueryEncoder (evalRelativeBody b q?.isSome body) q? f? := by
  unfold phaseRelative at hp
  dsimp only at hp
  cases hcs : cs with
  | nil =>
      subst hcs
      simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hp
      rcases mkEmptyPathRelativeSchemeLess with ⟨pr, hprl, hprp, _⟩
      refine ⟨.pathRelSchemeLess pr, none, none, by simp [ValidRelativeBody.renderList, hprl, qfRenderList], ?_⟩
      rcases hp with ⟨rfl, _⟩
      simp [evalRelativeBody, evalPathRelative, hprp, attachQueryFragment, beq_false_of_ne hnf]
  | cons c rest =>
      subst hcs
      by_cases hc1 : c = '/'
      · subst hc1
        exact phaseRelativeSlash_sound uts b hnf rest hp
      · by_cases hc2 : c = '\\'
        · subst hc2
          by_cases hsp : isSpecialScheme b.scheme = true
          · exfalso
            have hsp_u : ({ scheme := b.scheme } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
            simp only [hsp_u, ↓reduceIte] at hp
            have herr := eq_nil_of_append_eq_nil_prefix
              (phaseRelativeSlash_errors_prefix @hostParser uts.toASCII b _ [.invalidReverseSolidus] rest)
              (by simpa using congrArg ParseOutcome.errors hp)
            cases herr
          · exfalso
            have hspf : isSpecialScheme b.scheme = false := Bool.eq_false_iff.mpr hsp
            have hns_u : ({ scheme := b.scheme } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hspf]
            simp only [hns_u, Bool.false_eq_true, ↓reduceIte] at hp
            rcases phasePath_sound _
              (shortenPath_query_fragment_none _ rfl rfl).1
              (shortenPath_query_fragment_none _ rfl rfl).2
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
                  exact (validURLPathSegment_list_chars s '\\' hm').2.2.1 rfl
                · cases hbad
        · by_cases hc3 : c = '?'
          · subst hc3
            rcases phaseQuery_sound
              { scheme := b.scheme, username := b.username, password := b.password,
                host := b.host, port := b.port, path := b.path } rfl rfl rest hp with ⟨q, f?, hrest, hu⟩
            rcases mkEmptyPathRelativeSchemeLess with ⟨pr, hprl, hprp, _⟩
            refine ⟨.pathRelSchemeLess pr, some q, f?, ?_, ?_⟩
            · cases f? <;> simp [hrest, ValidRelativeBody.renderList, hprl, qfRenderList]
            · cases f? <;> simpa [evalRelativeBody, evalPathRelative, hprp, attachQueryFragment, beq_false_of_ne hnf] using hu
          · by_cases hc4 : c = '#'
            · subst hc4
              rcases phaseFragment_sound
                { scheme := b.scheme, username := b.username, password := b.password,
                  host := b.host, port := b.port, path := b.path, query := b.query } rfl rest hp with ⟨f, hrest, hu⟩
              rcases mkEmptyPathRelativeSchemeLess with ⟨pr, hprl, hprp, _⟩
              refine ⟨.pathRelSchemeLess pr, none, some f, ?_, ?_⟩
              · rw [← hrest]; simp [ValidRelativeBody.renderList, hprl, qfRenderList]
              · simpa [evalRelativeBody, evalPathRelative, hprp, attachQueryFragment, beq_false_of_ne hnf] using hu
            · have hp' : phasePath
                  ({ scheme := b.scheme, username := b.username, password := b.password,
                     host := b.host, port := b.port, path := b.path, query := none } : URLRecord).shortenPath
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
              rcases phasePath_sound _
                (shortenPath_query_fragment_none _ rfl rfl).1
                (shortenPath_query_fragment_none _ rfl rfl).2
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
              let pr0 : ValidPathRelative := ⟨segs, hne, hhead_ns⟩
              have hnosch_pr : !startsWithSchemeColon pr0.render = true := by
                have hns_sc := scanSchemePrefixList_none_of_append_none pr0.renderList (qfRenderList q? f?)
                  (by simpa [pr0, ValidPathRelative.renderList, ← hcs_eq] using hnosch)
                have hsc_f : startsWithSchemeColonList pr0.renderList = false :=
                  (startsWithSchemeColonList_eq_false_iff_scanSchemePrefixList_none pr0.renderList).mpr hns_sc
                simp [startsWithSchemeColon, ValidPathRelative.render, hsc_f]
              let pr : ValidPathRelativeSchemeLess := ⟨pr0, hnosch_pr⟩
              have hev := attachQueryFragment_evalPathRelative_nonempty b pr q? f? hno_emp
              refine ⟨.pathRelSchemeLess pr, q?, f?, ?_, ?_⟩
              · simpa [ValidRelativeBody.renderList, pr, pr0, ValidPathRelativeSchemeLess.renderList, ValidPathRelative.renderList] using hcs_eq
              · simp only [evalRelativeBody]
                rw [hev]
                simpa [beq_false_of_ne hnf] using hu

private theorem phaseNoScheme_complete (uts : UTS46)
    (b : URLRecord) (rel : ValidRelativeURLWithFragment uts.toASCII b) :
    phaseNoScheme @hostParser uts.toASCII (some b) [] rel.renderList =
      ⟨some (evalRelativeURLWithFragment utf8QueryEncoder rel), []⟩ := by
  unfold phaseNoScheme
  cases rel with
  | opaqueBase hop frag =>
      have hres := phaseFragment_complete { scheme := b.scheme, path := b.path, query := b.query } rfl frag
      simp only [hop, ↓reduceIte, ValidRelativeURLWithFragment.renderList, List.singleton_append]
      simpa [evalRelativeURLWithFragment] using hres
  | normalBase hnop relBody frag? =>
      have hno_op : b.opaquePath = false := hnop
      simp only [hno_op, Bool.false_eq_true, ↓reduceIte]
      have hrend : (ValidRelativeURLWithFragment.normalBase hnop relBody frag?).renderList =
          relBody.body.renderList ++ qfRenderList relBody.query frag? := by
        cases hq : relBody.query <;> cases frag? <;>
          simp [ValidRelativeURLWithFragment.renderList, ValidRelativeURL.renderList, qfRenderList, hq, List.append_assoc]
      rw [hrend]
      by_cases hbfile : b.scheme = "file"
      · have hbf : (b.scheme != "file") = false := by simp [hbfile]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        simpa [evalRelativeURLWithFragment, evalRelativeURL] using
          phaseFile_rel_complete uts b hbfile relBody.body relBody.query frag?
      · have hbf : (b.scheme != "file") = true := by simp [hbfile]
        simp only [hbf, ↓reduceIte]
        simpa [evalRelativeURLWithFragment, evalRelativeURL] using
          phaseRelative_complete uts b hbfile relBody.body relBody.query frag?

private theorem phaseNoScheme_sound (uts : UTS46)
    (base : Option URLRecord) (cs : List Char) (hnosch : scanSchemePrefixList cs = none) {u : URLRecord}
    (hp : phaseNoScheme @hostParser uts.toASCII base [] cs = ⟨some u, []⟩) :
    ∃ (_hBase : base.isSome = true) (rel : ValidRelativeURLWithFragment uts.toASCII (base.getD {})),
      rel.renderList = cs ∧ evalRelativeURLWithFragment utf8QueryEncoder rel = u := by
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
              rcases phaseFragment_sound { scheme := b.scheme, path := b.path, query := b.query } rfl rest hp with
                ⟨f, hfr_eq, hu⟩
              refine ⟨rfl, .opaqueBase hop f, ?_, ?_⟩
              · simp [ValidRelativeURLWithFragment.renderList, hfr_eq]
              · simp [evalRelativeURLWithFragment, hu]
            · exfalso
              have hnot : ∀ t, c :: rest = '#' :: t → False := fun _ h => hhash (List.cons.inj h).1
              split at hp
              · next _ heq => exact hnot _ heq
              · cases hp
      · have hop_f : b.opaquePath = false := Bool.eq_false_iff.mpr hop
        simp only [hop_f, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hbfile : b.scheme = "file"
        · have hbf : (b.scheme != "file") = false := by simp [hbfile]
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hp
          rcases phaseFile_rel_sound uts b hbfile cs hnosch hp with
            ⟨body, q?, f?, hcs_eq, hu⟩
          refine ⟨rfl, .normalBase hop_f ⟨body, q?⟩ f?, ?_, ?_⟩
          · cases q? <;> cases f? <;>
              simpa [ValidRelativeURLWithFragment.renderList, ValidRelativeURL.renderList, qfRenderList, List.append_assoc] using hcs_eq.symm
          · simpa [evalRelativeURLWithFragment, evalRelativeURL] using hu.symm
        · have hbf : (b.scheme != "file") = true := by simp [hbfile]
          simp only [hbf, ↓reduceIte] at hp
          rcases phaseRelative_sound uts b hbfile cs hnosch hp with ⟨body, q?, f?, hcs_eq, hu⟩
          refine ⟨rfl, .normalBase hop_f ⟨body, q?⟩ f?, ?_, ?_⟩
          · cases q? <;> cases f? <;>
              simpa [ValidRelativeURLWithFragment.renderList, ValidRelativeURL.renderList, qfRenderList, List.append_assoc] using hcs_eq.symm
          · simpa [evalRelativeURLWithFragment, evalRelativeURL] using hu.symm

/-! ### Full `phasedParser` Soundness & Completeness -/

/-- Completeness of `phasedParser` with respect to `ValidURLDerivation` and `evalURLGrammar`. -/
theorem phasedParser_complete (uts : UTS46) {base : Option URLRecord}
    (d : ValidURLDerivation uts.toASCII base) :
    phasedParser uts.toASCII (renderURLGrammar d) base = ⟨some (evalURLGrammar d utf8QueryEncoder), []⟩ := by
  have hpre := preprocessInputList_eq_self_of_valid d
  unfold phasedParser phasedParserWith
  rw [hpre]
  dsimp only
  cases d with
  | absolute abs f? =>
      rcases abs with ⟨abs_body, q?⟩
      cases abs_body with
      | special s hsp body =>
          have hrend : (ValidURLDerivation.absolute ⟨.special s hsp body, q?⟩ f? : ValidURLDerivation uts.toASCII base).renderList =
              s.scheme.toList ++ ':' :: ('/' :: '/' :: (renderHost body.host).toList ++
                (body.port.map (fun p => ':' :: p.renderList) |>.getD []) ++
                (body.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?) := by
            have hsr := validSchemeRelativeSpecial_renderList_eq body
            cases hq : q? <;> cases hf : f? <;>
              simp [ValidURLDerivation.renderList, ValidAbsoluteURL.renderList, ValidAbsoluteBody.renderList,
                hsr, qfRenderList, List.append_assoc, renderHost]
          have hsc' : scanSchemePrefixList
              (ValidURLDerivation.absolute ⟨.special s hsp body, q?⟩ f? : ValidURLDerivation uts.toASCII base).renderList =
              some (s.lower, '/' :: '/' :: ((renderHost body.host).toList ++
                (body.port.map (fun p => ':' :: p.renderList) |>.getD []) ++
                ((body.path.map (·.renderList) |>.getD []) ++ qfRenderList q? f?))) := by
            simpa [hrend, List.append_assoc] using validURLScheme_chars_split s _
          rw [hsc']
          dsimp only
          have hkind : s.lower ≠ "file" ∧ isSpecialScheme s.lower = true := by
            have hk := hsp
            unfold ValidURLScheme.kind at hk
            rw [← ValidURLScheme.lower.eq_1] at hk
            by_cases hf : s.lower = "file"
            · simp [hf] at hk
            · by_cases hs : isSpecialScheme s.lower = true
              · exact ⟨hf, hs⟩
              · simp [beq_false_of_ne hf, hs] at hk
          have hnf : (s.lower == "file") = false := beq_false_of_ne hkind.1
          have hsp_u : ({ scheme := s.lower } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hkind.2]
          unfold phaseAfterScheme
          simp only [hnf, Bool.false_eq_true, ↓reduceIte, hsp_u, evalURLGrammar, evalAbsoluteURL, evalAbsoluteBody]
          cases base with
          | none => exact phaseIgnoreSlashesAuthority_complete uts s.lower hkind.2 body q? f?
          | some b =>
              by_cases hb : b.scheme == s.lower <;> simp only [hb]
              · exact phaseIgnoreSlashesAuthority_complete uts s.lower hkind.2 body q? f?
              · exact phaseIgnoreSlashesAuthority_complete uts s.lower hkind.2 body q? f?
      | file s hf body =>
          have hkind : s.lower = "file" := by
            unfold ValidURLScheme.kind at hf
            dsimp only at hf
            split at hf
            · next h => exact eq_of_beq h
            · split at hf <;> cases hf
          have hsc' := validURLScheme_chars_split s (body.renderList ++ qfRenderList q? f?)
          have hrend : (ValidURLDerivation.absolute ⟨.file s hf body, q?⟩ f? : ValidURLDerivation uts.toASCII base).renderList =
              s.scheme.toList ++ ':' :: (body.renderList ++ qfRenderList q? f?) := by
            cases hq : q? <;> cases hff : f? <;>
              simp [ValidURLDerivation.renderList, ValidAbsoluteURL.renderList, ValidAbsoluteBody.renderList,
                qfRenderList, List.append_assoc]
          have hsc_e : scanSchemePrefixList
              (ValidURLDerivation.absolute ⟨.file s hf body, q?⟩ f? : ValidURLDerivation uts.toASCII base).renderList =
              some ("file", body.renderList ++ qfRenderList q? f?) := by
            rw [hrend, ← hkind]; exact hsc'
          rw [hsc_e]
          dsimp only
          have htake2 : (body.renderList ++ qfRenderList q? f?).take 2 = ['/', '/'] := by
            simp [ValidSchemeRelativeFile.renderList]
          unfold phaseAfterScheme
          simp only [beq_self_eq_true, ↓reduceIte, htake2, evalURLGrammar, evalAbsoluteURL, evalAbsoluteBody]
          have hdrop : body.renderList = '/' :: (body.renderList.drop 1) := by
            simp [ValidSchemeRelativeFile.renderList]
          rw [hdrop, List.cons_append]
          unfold phaseFile
          exact phaseFileSlash_schemeRelative_complete uts base body q? f?
      | nonSpecial s hnsp body =>
          have hkind : isSpecialScheme s.lower = false := by
            unfold ValidURLScheme.kind at hnsp
            dsimp only at hnsp
            split at hnsp
            · cases hnsp
            · split at hnsp
              · cases hnsp
              · next hns => exact Bool.eq_false_iff.mpr hns
          have hnf : (s.lower == "file") = false :=
            beq_false_of_ne (fun heq => by rw [heq] at hkind; cases hkind)
          have hns_u : ({ scheme := s.lower } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hkind]
          have hsc' := validURLScheme_chars_split s (body.renderList ++ qfRenderList q? f?)
          have hrend : (ValidURLDerivation.absolute ⟨.nonSpecial s hnsp body, q?⟩ f? : ValidURLDerivation uts.toASCII base).renderList =
              s.scheme.toList ++ ':' :: (body.renderList ++ qfRenderList q? f?) := by
            cases hq : q? <;> cases hff : f? <;>
              simp [ValidURLDerivation.renderList, ValidAbsoluteURL.renderList, ValidAbsoluteBody.renderList,
                qfRenderList, List.append_assoc]
          have hsc_e : scanSchemePrefixList
              (ValidURLDerivation.absolute ⟨.nonSpecial s hnsp body, q?⟩ f? : ValidURLDerivation uts.toASCII base).renderList =
              some (s.lower, body.renderList ++ qfRenderList q? f?) := by
            rw [hrend]; exact hsc'
          rw [hsc_e]
          dsimp only
          unfold phaseAfterScheme
          simp only [hnf, Bool.false_eq_true, ↓reduceIte, hns_u, evalURLGrammar, evalAbsoluteURL, evalAbsoluteBody]
          cases body with
          | schemeRelative sr =>
              have hdrop : sr.renderList = '/' :: '/' :: (sr.renderList.drop 2) := by
                rw [validSchemeRelative_renderList_eq sr]; rfl
              have hdrop2 : sr.renderList.drop 2 =
                  sr.hostPort.renderList ++ (sr.path.map (·.renderList) |>.getD []) := by
                rw [validSchemeRelative_renderList_eq sr]; simp
              simp only [ValidNonSpecialBody.renderList]
              rw [hdrop, List.cons_append, List.cons_append, hdrop2, List.append_assoc]
              exact phaseAuthority_nonSpecial_complete uts s.lower hkind sr q? f?
          | pathAbsNonAuth pa =>
              rcases (validPathAbsoluteNonAuth_chars pa).1 with ⟨rest, hpa, hns_slash⟩
              simp only [ValidNonSpecialBody.renderList, hpa, List.cons_append]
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
                simpa [ValidPathAbsoluteNonAuthority.renderList, validPathAbsolute_renderList_eq] using hr.symm
              split
              · next _ heq => exact False.elim (hnot_slash_hd (by rw [(List.cons.inj heq).2]; rfl))
              · next _ heq =>
                  rw [← (List.cons.inj heq).2, hrest_inter]
                  exact phasePath_complete { scheme := s.lower } rfl rfl pa.path.segs pa.path.nonempty q? f?
              · next _ h => exact False.elim (h _ rfl)
          | opaquePath op =>
              have hns_op := (validOpaquePath_chars op).2
              have hnot_slash_hd : (op.renderList ++ qfRenderList q? f?).head? ≠ some '/' := by
                cases hol : op.renderList with
                | nil =>
                    rcases qfRenderList_head_props q? f? with he | hqh | hfh
                    · simp [he]
                    · cases hql : qfRenderList q? f? with | nil => rw [hql] at hqh; cases hqh | cons c _ => rw [hql] at hqh; simp at hqh; subst hqh; simp
                    · cases hql : qfRenderList q? f? with | nil => rw [hql] at hfh; cases hfh | cons c _ => rw [hql] at hfh; simp at hfh; subst hfh; simp
                | cons c _ => simp_all
              simp only [ValidNonSpecialBody.renderList]
              split
              · next _ heq => exact False.elim (hnot_slash_hd (by rw [heq]; rfl))
              · next _ heq => exact False.elim (hnot_slash_hd (by rw [heq]; rfl))
              · exact phaseOpaquePath_complete { scheme := s.lower, path := .opaque "" } rfl rfl rfl op q? f?
  | relative _hBase rel =>
      cases base with
      | none => simp at _hBase
      | some b =>
          have hnosch := validRelativeURLWithFragment_scanSchemePrefix_none rel
          simp only [ValidURLDerivation.renderList, hnosch, evalURLGrammar]
          exact phaseNoScheme_complete uts b rel

/-- Soundness and component alignment of `phasedParser` with respect to
    `ValidURLDerivation` and `evalURLGrammar` for any `base : Option URLRecord`. -/
theorem phasedParser_sound (uts : UTS46) (input : String) (base : Option URLRecord := none)
    {u : URLRecord} (hp : phasedParser uts.toASCII input base = ⟨some u, []⟩) :
    ∃ d : ValidURLDerivation uts.toASCII base,
      renderURLGrammar d = input ∧ evalURLGrammar d utf8QueryEncoder = u := by
  unfold phasedParser phasedParserWith at hp
  cases hpre : preprocessInputList input true with
  | mk cs preErrs =>
      rw [hpre] at hp
      dsimp only at hp
      have hpre_nil : preErrs = [] := by
        cases hsc : scanSchemePrefixList cs with
        | none =>
            rw [hsc] at hp
            exact eq_nil_of_append_eq_nil_prefix
              (phaseNoScheme_errors_prefix @hostParser uts.toASCII base preErrs cs)
              (by simpa using congrArg ParseOutcome.errors hp)
        | some sc =>
            rcases sc with ⟨schemeStr, afterColon⟩
            rw [hsc] at hp
            dsimp only at hp
            unfold phaseAfterScheme at hp
            dsimp only at hp
            by_cases hf : schemeStr == "file"
            · simp only [hf, ↓reduceIte] at hp
              have hpref : ∃ tail, preErrs ++ tail = [] := by
                by_cases ht2 : afterColon.take 2 == ['/', '/']
                · simp only [ht2, ↓reduceIte] at hp
                  rcases phaseFile_errors_prefix @hostParser uts.toASCII base { scheme := schemeStr } preErrs afterColon with ⟨t, ht⟩
                  have he := congrArg ParseOutcome.errors hp
                  rw [ht] at he
                  exact ⟨t, he⟩
                · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hp
                  rcases phaseFile_errors_prefix @hostParser uts.toASCII base { scheme := schemeStr }
                    (preErrs ++ [.specialSchemeMissingFollowingSolidus]) afterColon with ⟨t, ht⟩
                  have he := congrArg ParseOutcome.errors hp
                  rw [ht, List.append_assoc] at he
                  exact ⟨.specialSchemeMissingFollowingSolidus :: t, he⟩
              rcases hpref with ⟨t, ht⟩
              exact (List.append_eq_nil_iff.mp ht).1
            · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hp
              by_cases hsp : ({ scheme := schemeStr } : URLRecord).isSpecial = true
              · simp only [hsp, ↓reduceIte] at hp
                have hpref : ∃ tail, preErrs ++ tail = [] := by
                  cases hbase_eq : base with
                  | none =>
                      rw [hbase_eq] at hp; dsimp only at hp
                      split at hp
                      · rcases phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _ preErrs _ with ⟨t, ht⟩
                        have he := congrArg ParseOutcome.errors hp; rw [ht] at he; exact ⟨t, he⟩
                      · rcases phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _
                          (preErrs ++ [.specialSchemeMissingFollowingSolidus]) _ with ⟨t, ht⟩
                        have he := congrArg ParseOutcome.errors hp; rw [ht, List.append_assoc] at he
                        exact ⟨.specialSchemeMissingFollowingSolidus :: t, he⟩
                  | some b =>
                      rw [hbase_eq] at hp; dsimp only at hp
                      by_cases hb : b.scheme == schemeStr
                      · simp only [hb, ↓reduceIte] at hp
                        split at hp
                        · rcases phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _ preErrs _ with ⟨t, ht⟩
                          have he := congrArg ParseOutcome.errors hp; rw [ht] at he; exact ⟨t, he⟩
                        · rcases phaseRelative_errors_prefix @hostParser uts.toASCII b _
                            (preErrs ++ [.specialSchemeMissingFollowingSolidus]) afterColon with ⟨t, ht⟩
                          have he := congrArg ParseOutcome.errors hp; rw [ht, List.append_assoc] at he
                          exact ⟨.specialSchemeMissingFollowingSolidus :: t, he⟩
                      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hp
                        split at hp
                        · rcases phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _ preErrs _ with ⟨t, ht⟩
                          have he := congrArg ParseOutcome.errors hp; rw [ht] at he; exact ⟨t, he⟩
                        · rcases phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _
                            (preErrs ++ [.specialSchemeMissingFollowingSolidus]) _ with ⟨t, ht⟩
                          have he := congrArg ParseOutcome.errors hp; rw [ht, List.append_assoc] at he
                          exact ⟨.specialSchemeMissingFollowingSolidus :: t, he⟩
                rcases hpref with ⟨t, ht⟩
                exact (List.append_eq_nil_iff.mp ht).1
              · have hspf : ({ scheme := schemeStr } : URLRecord).isSpecial = false := Bool.eq_false_iff.mpr hsp
                simp only [hspf, Bool.false_eq_true, ↓reduceIte] at hp
                split at hp
                · rcases phaseAuthority_errors_prefix @hostParser uts.toASCII _ preErrs _ with ⟨t, ht⟩
                  have he := congrArg ParseOutcome.errors hp; rw [ht] at he
                  exact (List.append_eq_nil_iff.mp he).1
                · rcases phasePath_errors_prefix _ preErrs [] _ with ⟨t, ht⟩
                  have he := congrArg ParseOutcome.errors hp; rw [ht] at he
                  exact (List.append_eq_nil_iff.mp he).1
                · rcases phaseOpaquePath_errors_prefix _ preErrs _ with ⟨t, ht⟩
                  have he := congrArg ParseOutcome.errors hp; rw [ht] at he
                  exact (List.append_eq_nil_iff.mp he).1
      subst hpre_nil
      have hcs_input : cs = input.toList := by
        have hp_eq := preprocessInputList_eq_of_errors_nil input (by rw [hpre])
        rw [hpre] at hp_eq
        exact hp_eq
      rw [hcs_input] at hp
      clear hpre hcs_input
      cases hsc : scanSchemePrefixList input.toList with
      | none =>
          rw [hsc] at hp
          rcases phaseNoScheme_sound uts base input.toList hsc hp with ⟨hBase, rel, hrl, hev⟩
          exact ⟨.relative hBase rel, string_ext_list (by simpa [renderURLGrammar, ValidURLDerivation.renderList] using hrl), hev⟩
      | some sc =>
          rcases sc with ⟨schemeStr, afterColon⟩
          rw [hsc] at hp
          dsimp only at hp
          unfold phaseAfterScheme at hp
          dsimp only at hp
          rcases (scanSchemePrefixList_some_iff input.toList schemeStr afterColon).mp hsc with ⟨s, hinput, hs_low⟩
          subst hs_low
          by_cases hfile : s.lower == "file"
          · have hsfile : s.lower = "file" := eq_of_beq hfile
            have hkind : s.kind = .file := by simp [ValidURLScheme.kind, ← ValidURLScheme.lower.eq_1, hsfile]
            simp only [hfile, ↓reduceIte] at hp
            by_cases ht2 : (afterColon.take 2 == ['/', '/']) = true
            · simp only [ht2, ↓reduceIte] at hp
              have ht2' : afterColon.take 2 = ['/', '/'] := eq_of_beq ht2
              rcases list_take2_eq_cons_cons ht2' with ⟨rest, rfl⟩
              have hps : phaseFileSlash @hostParser uts.toASCII base { scheme := "file", host := some .empty } [] ('/' :: rest) = ⟨some u, []⟩ := by
                unfold phaseFile at hp
                rw [hsfile] at hp
                exact hp
              rcases phaseFileSlash_sound uts base ('/' :: rest) (Or.inl rfl) hps with
                ⟨sr, q?, f?, hsr, hu⟩ | ⟨_, _, _, _, _, _, hbad, _⟩
              · refine ⟨.absolute ⟨.file s hkind sr, q?⟩ f?, ?_, ?_⟩
                · apply string_ext_list
                  rw [hinput, hsr]
                  cases q? <;> cases f? <;>
                    simp [renderURLGrammar, ValidURLDerivation.renderList, ValidAbsoluteURL.renderList,
                      ValidAbsoluteBody.renderList, qfRenderList, List.append_assoc]
                · simp only [evalURLGrammar, evalAbsoluteURL, evalAbsoluteBody]
                  exact hu.symm
              · exact False.elim (hbad rfl)
            · exfalso
              have ht2f : (afterColon.take 2 == ['/', '/']) = false := Bool.eq_false_iff.mpr ht2
              simp only [ht2f, Bool.false_eq_true, ↓reduceIte] at hp
              have herr := eq_nil_of_append_eq_nil_prefix
                (phaseFile_errors_prefix @hostParser uts.toASCII base _ [.specialSchemeMissingFollowingSolidus] afterColon)
                (by simpa using congrArg ParseOutcome.errors hp)
              cases herr
          · have hnf : s.lower ≠ "file" := fun h => hfile (beq_iff_eq.mpr h)
            simp only [hfile, Bool.false_eq_true, ↓reduceIte] at hp
            by_cases hsp : isSpecialScheme s.lower = true
            · have hsp_u : ({ scheme := s.lower } : URLRecord).isSpecial = true := by simp [URLRecord.isSpecial, hsp]
              have hkind : s.kind = .special := by
                simp [ValidURLScheme.kind, ← ValidURLScheme.lower.eq_1, beq_false_of_ne hnf, hsp]
              simp only [hsp_u, ↓reduceIte] at hp
              have extract_slashes : ∀ (base' : Option URLRecord) (rest_case : List Char),
                  (phaseIgnoreSlashesAuthority @hostParser uts.toASCII { scheme := s.lower } [] rest_case = ⟨some u, []⟩) →
                  '/' :: '/' :: rest_case = afterColon →
                  ∃ d : ValidURLDerivation uts.toASCII base', renderURLGrammar d = input ∧ evalURLGrammar d utf8QueryEncoder = u := by
                intro base' rest_case hp_auth hac
                rcases phaseIgnoreSlashesAuthority_sound uts s.lower hsp rest_case hp_auth with
                  ⟨sr, q?, f?, hsr, hu⟩
                refine ⟨.absolute ⟨.special s hkind sr, q?⟩ f?, ?_, ?_⟩
                · apply string_ext_list
                  rw [hinput, ← hac, hsr]
                  cases q? <;> cases f? <;>
                    simp [renderURLGrammar, ValidURLDerivation.renderList, ValidAbsoluteURL.renderList,
                      ValidAbsoluteBody.renderList, qfRenderList, List.append_assoc]
                · simp only [evalURLGrammar, evalAbsoluteURL, evalAbsoluteBody]
                  exact hu.symm
              cases hbase_eq : base with
              | none =>
                  rw [hbase_eq] at hp; dsimp only at hp
                  cases hac : afterColon with
                  | nil =>
                      exfalso
                      rw [hac] at hp
                      have herr := eq_nil_of_append_eq_nil_prefix
                        (phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _ [.specialSchemeMissingFollowingSolidus] [])
                        (by simpa using congrArg ParseOutcome.errors hp)
                      cases herr
                  | cons c1 r1 =>
                      cases r1 with
                      | nil =>
                          exfalso
                          rw [hac] at hp
                          have herr := eq_nil_of_append_eq_nil_prefix
                            (phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _ [.specialSchemeMissingFollowingSolidus] [c1])
                            (by simpa using congrArg ParseOutcome.errors hp)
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
                            · next _ _ h => exact hnot ⟨(List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩
                            · have herr := eq_nil_of_append_eq_nil_prefix
                                (phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _ [.specialSchemeMissingFollowingSolidus] (c1 :: c2 :: r2))
                                (by simpa using congrArg ParseOutcome.errors hp)
                              cases herr
              | some b =>
                  rw [hbase_eq] at hp; dsimp only at hp
                  by_cases hbeq : b.scheme == s.lower
                  · simp only [hbeq, ↓reduceIte] at hp
                    cases hac : afterColon with
                    | nil =>
                        exfalso
                        rw [hac] at hp
                        have herr := eq_nil_of_append_eq_nil_prefix
                          (phaseRelative_errors_prefix @hostParser uts.toASCII b _ [.specialSchemeMissingFollowingSolidus] [])
                          (by simpa using congrArg ParseOutcome.errors hp)
                        cases herr
                    | cons c1 r1 =>
                        cases r1 with
                        | nil =>
                            exfalso
                            rw [hac] at hp
                            have herr := eq_nil_of_append_eq_nil_prefix
                              (phaseRelative_errors_prefix @hostParser uts.toASCII b _ [.specialSchemeMissingFollowingSolidus] [c1])
                              (by simpa using congrArg ParseOutcome.errors hp)
                            cases herr
                        | cons c2 r2 =>
                            by_cases hss : c1 = '/' ∧ c2 = '/'
                            · rcases hss with ⟨rfl, rfl⟩
                              rw [hac] at hp
                              exact extract_slashes (some b) r2 hp hac.symm
                            · exfalso
                              rw [hac] at hp
                              split at hp
                              · next _ _ h => exact hss ⟨(List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩
                              · have herr := eq_nil_of_append_eq_nil_prefix
                                  (phaseRelative_errors_prefix @hostParser uts.toASCII b _ [.specialSchemeMissingFollowingSolidus] (c1 :: c2 :: r2))
                                  (by simpa using congrArg ParseOutcome.errors hp)
                                cases herr
                  · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hp
                    cases hac : afterColon with
                    | nil =>
                        exfalso
                        rw [hac] at hp
                        have herr := eq_nil_of_append_eq_nil_prefix
                          (phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _ [.specialSchemeMissingFollowingSolidus] [])
                          (by simpa using congrArg ParseOutcome.errors hp)
                        cases herr
                    | cons c1 r1 =>
                        cases r1 with
                        | nil =>
                            exfalso
                            rw [hac] at hp
                            have herr := eq_nil_of_append_eq_nil_prefix
                              (phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _ [.specialSchemeMissingFollowingSolidus] [c1])
                              (by simpa using congrArg ParseOutcome.errors hp)
                            cases herr
                        | cons c2 r2 =>
                            by_cases hss : c1 = '/' ∧ c2 = '/'
                            · rcases hss with ⟨rfl, rfl⟩
                              rw [hac] at hp
                              exact extract_slashes (some b) r2 hp hac.symm
                            · exfalso
                              rw [hac] at hp
                              split at hp
                              · next _ _ h => exact hss ⟨(List.cons.inj h).1, (List.cons.inj (List.cons.inj h).2).1⟩
                              · have herr := eq_nil_of_append_eq_nil_prefix
                                  (phaseIgnoreSlashesAuthority_errors_prefix @hostParser uts.toASCII _ [.specialSchemeMissingFollowingSolidus] (c1 :: c2 :: r2))
                                  (by simpa using congrArg ParseOutcome.errors hp)
                                cases herr
            · have hspf : isSpecialScheme s.lower = false := Bool.eq_false_iff.mpr hsp
              have hns_u : ({ scheme := s.lower } : URLRecord).isSpecial = false := by simp [URLRecord.isSpecial, hspf]
              have hkind : s.kind = .nonSpecial := by
                simp [ValidURLScheme.kind, ← ValidURLScheme.lower.eq_1, beq_false_of_ne hnf, hspf]
              simp only [hns_u, Bool.false_eq_true, ↓reduceIte] at hp
              cases hac : afterColon with
              | nil =>
                  rw [hac] at hp
                  rcases phaseOpaquePath_sound { scheme := s.lower, path := .opaque "" } rfl rfl rfl [] (by simp) hp with
                    ⟨op, q?, f?, hop_eq, hu⟩
                  refine ⟨.absolute ⟨.nonSpecial s hkind (.opaquePath op), q?⟩ f?, ?_, ?_⟩
                  · apply string_ext_list
                    rw [hinput, hac]
                    have hnil_op := hop_eq
                    simp only [qfRenderList] at hnil_op
                    cases q? <;> cases f?
                    · simp only [List.append_nil] at hnil_op
                      simp [renderURLGrammar, ValidURLDerivation.renderList, ValidAbsoluteURL.renderList,
                        ValidAbsoluteBody.renderList, ValidNonSpecialBody.renderList, ← hnil_op]
                    · simp only [List.nil_append] at hnil_op
                      have hlen := congrArg List.length hnil_op; simp at hlen
                    · simp only [List.append_nil] at hnil_op
                      have hlen := congrArg List.length hnil_op; simp at hlen
                    · have hlen := congrArg List.length hnil_op; simp at hlen
                  · simp only [evalURLGrammar, evalAbsoluteURL, evalAbsoluteBody, evalOpaquePath]
                    exact hu.symm
              | cons c1 r1 =>
                  by_cases hc1 : c1 = '/'
                  · subst hc1
                    by_cases hr1 : ∃ r2, r1 = '/' :: r2
                    · rcases hr1 with ⟨r2, rfl⟩
                      rw [hac] at hp
                      rcases phaseAuthority_nonSpecial_sound uts s.lower hspf r2 hp with ⟨sr, q?, f?, hsr, hu⟩
                      refine ⟨.absolute ⟨.nonSpecial s hkind (.schemeRelative sr), q?⟩ f?, ?_, ?_⟩
                      · apply string_ext_list
                        have htail : afterColon = sr.renderList ++ qfRenderList q? f? := hac.trans hsr
                        rw [hinput, htail]
                        cases q? <;> cases f? <;>
                          simp [renderURLGrammar, ValidURLDerivation.renderList, ValidAbsoluteURL.renderList,
                            ValidAbsoluteBody.renderList, ValidNonSpecialBody.renderList, qfRenderList, List.append_assoc]
                      · simp only [evalURLGrammar, evalAbsoluteURL, evalAbsoluteBody]
                        exact hu.symm
                    · have hr1_ns : r1.head? ≠ some '/' := by
                        cases r1 with
                        | nil => simp
                        | cons c2 r2 => intro h; simp at h; subst h; exact hr1 ⟨r2, rfl⟩
                      have hp' : phasePath { scheme := s.lower } [] [] r1 = ⟨some u, []⟩ := by
                        rw [hac] at hp
                        split at hp
                        · next r2 heq =>
                          exfalso; exact hr1 ⟨r2, (List.cons.inj heq).2⟩
                        · next rest heq =>
                          rw [(List.cons.inj heq).2]
                          exact hp
                        · next _ h => exact False.elim (h r1 rfl)
                      rcases phasePath_sound { scheme := s.lower } rfl rfl r1 hp' with ⟨segs, q?, f?, hne, hr1_eq, hu⟩
                      have hp_head : (List.intercalate ['/'] (segs.map (·.renderList))).head? ≠ some '/' := by
                        cases hpi : List.intercalate ['/'] (segs.map (·.renderList)) with
                        | nil => simp
                        | cons c0 _ => intro he; simp at he; subst he; apply hr1_ns; rw [hr1_eq, hpi]; simp
                      have hnds := not_startsWith_doubleSlash_of_head_ne ⟨segs, hne⟩ hp_head
                      let pa : ValidPathAbsoluteNonAuthority := ⟨⟨segs, hne⟩, hnds⟩
                      refine ⟨.absolute ⟨.nonSpecial s hkind (.pathAbsNonAuth pa), q?⟩ f?, ?_, ?_⟩
                      · apply string_ext_list
                        have htail : afterColon = pa.renderList ++ qfRenderList q? f? := by
                          simp only [pa, ValidPathAbsoluteNonAuthority.renderList, validPathAbsolute_renderList_eq,
                            hac, hr1_eq, List.cons_append]
                        rw [hinput, htail]
                        cases q? <;> cases f? <;>
                          simp [renderURLGrammar, ValidURLDerivation.renderList, ValidAbsoluteURL.renderList,
                            ValidAbsoluteBody.renderList, ValidNonSpecialBody.renderList, qfRenderList, List.append_assoc]
                      · simp only [evalURLGrammar, evalAbsoluteURL, evalAbsoluteBody]
                        exact hu.symm
                  · have hp' : phaseOpaquePath { scheme := s.lower, path := .opaque "" } [] (c1 :: r1) = ⟨some u, []⟩ := by
                      rw [hac] at hp
                      split at hp
                      · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
                      · next _ heq => exact False.elim (hc1 (List.cons.inj heq).1)
                      · exact hp
                    rcases phaseOpaquePath_sound { scheme := s.lower, path := .opaque "" } rfl rfl rfl
                      (c1 :: r1) (by simp [hc1]) hp' with ⟨op, q?, f?, hop_eq, hu⟩
                    refine ⟨.absolute ⟨.nonSpecial s hkind (.opaquePath op), q?⟩ f?, ?_, ?_⟩
                    · apply string_ext_list
                      have htail : afterColon = op.renderList ++ qfRenderList q? f? := hac.trans hop_eq
                      rw [hinput, htail]
                      cases q? <;> cases f? <;>
                        simp [renderURLGrammar, ValidURLDerivation.renderList, ValidAbsoluteURL.renderList,
                          ValidAbsoluteBody.renderList, ValidNonSpecialBody.renderList, qfRenderList, List.append_assoc]
                    · simp only [evalURLGrammar, evalAbsoluteURL, evalAbsoluteBody, evalOpaquePath]
                      exact hu.symm

/-! ## Section 5: Top-Level URL Grammar ↔ `basicURLParserFull` Equivalence & Uniqueness -/

/-- **Soundness & Component Alignment**: Any zero-error parse of `basicURLParserFull`
    (`urlOverride = none`, `stateOverride = none`, `encodingIsUTF8 = true`) witnesses a
    `ValidURLDerivation` rendering verbatim to `input` and evaluating to the exact `URLRecord`. -/
theorem basicURLParserFull_sound
    (uts : UTS46) (encodeQuery : QueryEncodeFn) (input : String) (base : Option URLRecord := none)
    {u : URLRecord} (hp : basicURLParserFull uts.toASCII encodeQuery input base none none true = ⟨some u, []⟩) :
    ∃ d : ValidURLDerivation uts.toASCII base,
      renderURLGrammar d = input ∧ evalURLGrammar d utf8QueryEncoder = u := by
  rw [basicURLParserFull_eq_phasedParser uts.toASCII encodeQuery input base] at hp
  exact phasedParser_sound uts input base hp

/-- **Completeness & Component Alignment**: Rendering any `ValidURLDerivation` and parsing it
    with `basicURLParserFull` (`urlOverride = none`, `stateOverride = none`, `encodingIsUTF8 = true`)
    succeeds with zero validation errors and produces the exact evaluated `URLRecord`. -/
theorem basicURLParserFull_complete
    (uts : UTS46) (encodeQuery : QueryEncodeFn) {base : Option URLRecord}
    (d : ValidURLDerivation uts.toASCII base) :
    basicURLParserFull uts.toASCII encodeQuery (renderURLGrammar d) base none none true =
      ⟨some (evalURLGrammar d utf8QueryEncoder), []⟩ := by
  rw [basicURLParserFull_eq_phasedParser uts.toASCII encodeQuery (renderURLGrammar d) base]
  exact phasedParser_complete uts d

/-- **Exact Zero-Error Acceptance (`#url-writing`)**: `basicURLParserFull`
    (`urlOverride = none`, `stateOverride = none`, `encodingIsUTF8 = true`) accepts
    `input` with zero validation errors iff `input` is in the language of `ValidURLDerivation`. -/
theorem basicURLParserFull_zero_errors_iff
    (uts : UTS46) (encodeQuery : QueryEncodeFn) (input : String) (base : Option URLRecord := none) :
    (∃ u, basicURLParserFull uts.toASCII encodeQuery input base none none true = ⟨some u, []⟩) ↔
      ∃ d : ValidURLDerivation uts.toASCII base, renderURLGrammar d = input := by
  constructor
  · rintro ⟨u, hp⟩
    rcases basicURLParserFull_sound uts encodeQuery input base hp with ⟨d, hd, _⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, rfl⟩
    exact ⟨evalURLGrammar d utf8QueryEncoder, basicURLParserFull_complete uts encodeQuery d⟩

/-- **Unique Derivation**: Every zero-error parse of `basicURLParserFull` determines a
    unique `ValidURLDerivation uts.toASCII base` rendering to `input` and evaluating to `u`. -/
theorem basicURLParserFull_unique_derivation
    (uts : UTS46) (encodeQuery : QueryEncodeFn) (input : String) (base : Option URLRecord := none)
    {u : URLRecord} (hp : basicURLParserFull uts.toASCII encodeQuery input base none none true = ⟨some u, []⟩) :
    ∃ d : ValidURLDerivation uts.toASCII base,
      (renderURLGrammar d = input ∧ evalURLGrammar d utf8QueryEncoder = u) ∧
      ∀ d' : ValidURLDerivation uts.toASCII base, renderURLGrammar d' = input → d' = d := by
  rcases basicURLParserFull_sound uts encodeQuery input base hp with ⟨d, hrend, heval⟩
  refine ⟨d, ⟨hrend, heval⟩, fun d' hrend' => ?_⟩
  exact ValidURLDerivation.unambiguous (hrend'.trans hrend.symm)

/-- Convenience wrapper for `basicURLParser` (`encodingIsUTF8 = true`). -/
theorem basicURLParser_sound
    (uts : UTS46) (encodeQuery : QueryEncodeFn) (input : String) (base : Option URLRecord := none)
    {u : URLRecord} (hp : basicURLParser uts.toASCII encodeQuery input base true = ⟨some u, []⟩) :
    ∃ d : ValidURLDerivation uts.toASCII base,
      renderURLGrammar d = input ∧ evalURLGrammar d utf8QueryEncoder = u :=
  basicURLParserFull_sound uts encodeQuery input base hp

/-- Convenience wrapper for `basicURLParser` completeness (`encodingIsUTF8 = true`). -/
theorem basicURLParser_complete
    (uts : UTS46) (encodeQuery : QueryEncodeFn) {base : Option URLRecord}
    (d : ValidURLDerivation uts.toASCII base) :
    basicURLParser uts.toASCII encodeQuery (renderURLGrammar d) base true =
      ⟨some (evalURLGrammar d utf8QueryEncoder), []⟩ :=
  basicURLParserFull_complete uts encodeQuery d

/-- Convenience wrapper for `basicURLParser` exact zero-error acceptance (`#url-writing`). -/
theorem basicURLParser_zero_errors_iff
    (uts : UTS46) (encodeQuery : QueryEncodeFn) (input : String) (base : Option URLRecord := none) :
    (∃ u, basicURLParser uts.toASCII encodeQuery input base true = ⟨some u, []⟩) ↔
      ∃ d : ValidURLDerivation uts.toASCII base, renderURLGrammar d = input :=
  basicURLParserFull_zero_errors_iff uts encodeQuery input base

/-- Convenience wrapper for `basicURLParserFull_uts` uniqueness. -/
theorem basicURLParserFull_uts_unique_derivation
    (uts : UTS46) (encodeQuery : QueryEncoder) (input : String) (base : Option URLRecord := none)
    {u : URLRecord} (hp : basicURLParserFull_uts uts encodeQuery input base none none true = ⟨some u, []⟩) :
    ∃ d : ValidURLDerivation uts.toASCII base,
      (renderURLGrammar d = input ∧ evalURLGrammar d utf8QueryEncoder = u) ∧
      ∀ d' : ValidURLDerivation uts.toASCII base, renderURLGrammar d' = input → d' = d :=
  basicURLParserFull_unique_derivation uts encodeQuery input base hp

end URL


