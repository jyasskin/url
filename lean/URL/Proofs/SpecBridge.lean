import URL.Proofs.Equiv

/-!
# AST Grammar Acceptance ↔ Structured Derivation Equivalence (`#url-writing`)

Proves `acceptsUrlSpec_true_iff_exists_derivation` and `acceptsUrlSpec_false_iff_exists_derivation`,
bridging the declarative AST evaluator `AcceptsUrlSpec` (`matchesUrlExprAt` over `urlGrammarRule`
in `URL.Spec.UrlWriting`) to Arch B's structured derivations `ValidURLDerivation` /
`ValidURLDerivation_unmodified`, and exposes `basicURLParserWithSpec_patched_zero_errors_iff_acceptsUrlSpec`.
-/

namespace URL

private def matchesUrlNt (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (nt : UrlNonterminal) (s : String) : Prop :=
  matchesUrlExprAt req uts base nt.rank "" s (urlGrammarRule req nt).rhs

/-! ## AST Matching Unfolding Helpers -/

private theorem matches_ref_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint : String) (nt : UrlNonterminal) (hr : nt.rank < r) {s : String} :
    matchesUrlExprAt req uts base r hint s (.ref nt) ↔ matchesUrlNt req uts base nt s := by
  rw [matchesUrlExprAt.eq_def]
  simp only [hr, ↓reduceDIte]
  rfl

private theorem matches_refWithBase_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint : String) (nt : UrlNonterminal) (hr : nt.rank < r) {s : String} :
    matchesUrlExprAt req uts base r hint s (.refWithBase nt) ↔ matchesUrlNt req uts base nt s := by
  rw [matchesUrlExprAt.eq_def]
  simp only [hr, ↓reduceDIte]
  rfl

private theorem matches_charLit_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint : String) (c : Char) {s : String} :
    matchesUrlExprAt req uts base r hint s (.charLit c) ↔ s = String.singleton c := by
  rw [matchesUrlExprAt.eq_def]

private theorem matches_strLit_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint : String) (lit : String) {s : String} :
    matchesUrlExprAt req uts base r hint s (.strLit lit) ↔ s = lit := by
  rw [matchesUrlExprAt.eq_def]

private theorem matches_opt_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint : String) (e : UrlGrammarExpr) {s : String} :
    matchesUrlExprAt req uts base r hint s (.opt e) ↔
      s = "" ∨ matchesUrlExprAt req uts base r hint s e := by
  rw [matchesUrlExprAt.eq_def]

private theorem matches_alt_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint : String) (opts : List UrlGrammarExpr) {s : String} :
    matchesUrlExprAt req uts base r hint s (.alt opts) ↔
      ∃ e, e ∈ opts ∧ matchesUrlExprAt req uts base r hint s e := by
  rw [matchesUrlExprAt.eq_def]
  simp only [exists_prop]

private theorem matches_seq2_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint : String) (e1 e2 : UrlGrammarExpr) {s : String} :
    matchesUrlExprAt req uts base r hint s (.seq [e1, e2]) ↔
      ∃ s1 s2, s = s1 ++ s2 ∧
        matchesUrlExprAt req uts base r hint s1 e1 ∧
        matchesUrlExprAt req uts base r hint s2 e2 := by
  rw [matchesUrlExprAt.eq_10]
  · simp only [matchesUrlExprAt.eq_8]
  · intro h; cases h
  · intro _ _ _ h; cases h

private theorem matches_seq3_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint : String) (e1 e2 e3 : UrlGrammarExpr) {s : String} :
    matchesUrlExprAt req uts base r hint s (.seq [e1, e2, e3]) ↔
      ∃ s1 s2 s3, s = s1 ++ s2 ++ s3 ∧
        matchesUrlExprAt req uts base r hint s1 e1 ∧
        matchesUrlExprAt req uts base r hint s2 e2 ∧
        matchesUrlExprAt req uts base r hint s3 e3 := by
  rw [matchesUrlExprAt.eq_10]
  · simp only [matches_seq2_iff]
    constructor
    · rintro ⟨s1, s23, rfl, h1, s2, s3, rfl, h2, h3⟩
      exact ⟨s1, s2, s3, by simp [String.append_assoc], h1, h2, h3⟩
    · rintro ⟨s1, s2, s3, rfl, h1, h2, h3⟩
      exact ⟨s1, s2 ++ s3, by simp [String.append_assoc], h1, s2, s3, rfl, h2, h3⟩
  · intro h; cases h
  · intro _ _ _ h; cases h

private theorem matches_seq4_strLit_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint lit : String) (e2 e3 e4 : UrlGrammarExpr) {s : String} :
    matchesUrlExprAt req uts base r hint s (.seq [.strLit lit, e2, e3, e4]) ↔
      ∃ s2 s3 s4, s = lit ++ s2 ++ s3 ++ s4 ∧
        matchesUrlExprAt req uts base r hint s2 e2 ∧
        matchesUrlExprAt req uts base r hint s3 e3 ∧
        matchesUrlExprAt req uts base r hint s4 e4 := by
  rw [matchesUrlExprAt.eq_10]
  · simp only [matches_strLit_iff, matches_seq3_iff]
    constructor
    · rintro ⟨s1, s234, rfl, rfl, s2, s3, s4, rfl, h2, h3, h4⟩
      exact ⟨s2, s3, s4, by simp [String.append_assoc], h2, h3, h4⟩
    · rintro ⟨s2, s3, s4, rfl, h2, h3, h4⟩
      exact ⟨lit, s2 ++ s3 ++ s4, by simp [String.append_assoc], rfl, s2, s3, s4, rfl, h2, h3, h4⟩
  · intro h; cases h
  · intro _ _ h _; cases h

private theorem matches_switch_schemeValue (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint s : String) (cases : List (UrlSwitchCase × UrlGrammarExpr)) :
    matchesUrlExprAt req uts base r hint s (.switchOn .schemeValue cases) ↔
      let caseKind : UrlSwitchCase :=
        if hint == "file" then .fileScheme
        else if isSpecialScheme hint then .specialNotFile
        else .otherwise
      match cases.find? (fun p => p.1 == caseKind) with
      | some (_, body) => matchesUrlExprAt req uts base r hint s body
      | none => False := by
  rw [matchesUrlExprAt.eq_15]
  dsimp only
  split
  · simp_all
  · rename_i heq_none
    split
    · rename_i h2
      have hmem := List.mem_of_find?_eq_some h2
      have hs := List.find?_some h2
      exact absurd hs (List.find?_eq_none.mp heq_none _ hmem)
    · simp

private theorem matches_switch_baseHasOpaquePath (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint s : String) (cases : List (UrlSwitchCase × UrlGrammarExpr)) :
    matchesUrlExprAt req uts base r hint s (.switchOn .baseHasOpaquePath cases) ↔
      let hasOpaque := match base with | some b => b.opaquePath | none => false
      let caseKind : UrlSwitchCase := if hasOpaque then .opaquePathTrue else .otherwise
      match cases.find? (fun p => p.1 == caseKind) with
      | some (_, body) => matchesUrlExprAt req uts base r hint s body
      | none => False := by
  cases base with
  | none =>
      rw [matchesUrlExprAt.eq_17]; dsimp only
      split
      · simp_all
      · rename_i heq
        have hf : cases.find? (fun p => p.1 == UrlSwitchCase.otherwise) = none :=
          List.find?_eq_none.mpr (by simpa [beq_iff_eq] using heq)
        simp [hf]
  | some b =>
      rw [matchesUrlExprAt.eq_16]; dsimp only
      split
      · simp_all
      · rename_i heq
        have hf : cases.find? (fun p => p.1 == (if b.opaquePath then .opaquePathTrue else .otherwise)) = none :=
          List.find?_eq_none.mpr (by simpa [beq_iff_eq] using heq)
        simp [hf]

private theorem matches_switch_baseScheme (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hint s : String) (cases : List (UrlSwitchCase × UrlGrammarExpr)) :
    matchesUrlExprAt req uts base r hint s (.switchOn .baseScheme cases) ↔
      match base with
      | none => False
      | some b =>
          let caseKind : UrlSwitchCase :=
            if b.scheme == "file" then .fileScheme
            else if isSpecialScheme b.scheme then .specialNotFile
            else .otherwise
          match cases.find? (fun p => p.1 == caseKind) with
          | some (_, body) => matchesUrlExprAt req uts base r hint s body
          | none => False := by
  cases base with
  | none =>
      dsimp only
      exact iff_of_eq (matchesUrlExprAt.eq_18 req uts r hint s cases)
  | some b =>
      rw [matchesUrlExprAt.eq_19]; dsimp only
      split
      · simp_all
      · rename_i heq_none
        split
        · rename_i h2
          have hmem := List.mem_of_find?_eq_some h2
          have hs := List.find?_some h2
          exact absurd hs (List.find?_eq_none.mp heq_none _ hmem)
        · simp

/-! ## Leaf & Component Equivalence Lemmas -/

private theorem isURLUnits_iff {excluded : Char → Bool} {s : String} :
    isURLUnits excluded s = true ↔ ∃ u : ValidURLUnits excluded, u.render = s := by
  unfold isURLUnits
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨us, hus⟩
    obtain ⟨hv, hrend⟩ := parseURLUnitsList_eq_some_iff.mp hus
    exact ⟨⟨us, hv⟩, String.ext (by simpa [ValidURLUnits.render, renderURLUnits] using hrend)⟩
  · rintro ⟨⟨us, hv⟩, rfl⟩
    refine ⟨us, ?_⟩
    simpa [ValidURLUnits.render, renderURLUnits] using parseURLUnitsList_of_valid hv

private theorem renderURLUnitsList_eq_nil_iff {us : List URLUnit} :
    renderURLUnitsList us = [] ↔ us = [] := by
  cases us with
  | nil => simp [renderURLUnitsList]
  | cons u _ =>
      cases u <;> simp [renderURLUnitsList, URLUnit.renderList]

private theorem validURLPathSegment_no_slash (seg : ValidURLPathSegment) :
    '/' ∉ seg.renderList := by
  intro hmem
  simp only [ValidURLUnits.renderList, renderURLUnitsList, List.mem_flatMap] at hmem
  rcases hmem with ⟨u, hu, hcu⟩
  have hv := seg.valid u hu
  cases u with
  | cp x =>
      simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hv
      simp only [URLUnit.renderList, List.mem_singleton] at hcu
      subst hcu
      have : ('/' == '/' || '/' == '?') = true := by decide
      rw [hv.2] at this
      cases this
  | pct h1 h2 =>
      simp only [URLUnit.valid, Bool.and_eq_true, Bool.not_eq_true'] at hv
      simp only [URLUnit.renderList, List.mem_cons, List.not_mem_nil, or_false] at hcu
      rcases hcu with h0 | h0 | h0
      · cases h0
      · rw [← h0] at hv; simp at hv
      · rw [← h0] at hv; simp at hv

private theorem matches_query_iff (req : Bool) (uts : UTS46) (base : Option URLRecord) (s : String) :
    matchesUrlNt req uts base .query s ↔ ∃ q : ValidURLQuery, q.render = s := by
  unfold matchesUrlNt urlGrammarRule
  rw [matchesUrlExprAt.eq_def]; dsimp only
  have hex : (fun c => ([] : List Char).contains c) = (fun _ => false) := by funext c; rfl
  rw [hex]
  exact isURLUnits_iff (excluded := fun _ => false)

private theorem matches_fragment_iff (req : Bool) (uts : UTS46) (base : Option URLRecord) (s : String) :
    matchesUrlNt req uts base .fragment s ↔ ∃ f : ValidURLFragment, f.render = s := by
  unfold matchesUrlNt urlGrammarRule
  rw [matchesUrlExprAt.eq_def]; dsimp only
  have hex : (fun c => ([] : List Char).contains c) = (fun _ => false) := by funext c; rfl
  rw [hex]
  exact isURLUnits_iff (excluded := fun _ => false)

private theorem matches_optQuery_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hr : 2 < r) {hint s : String} :
    matchesUrlExprAt req uts base r hint s (.opt (.seq [.charLit '?', .ref .query])) ↔
      ∃ q? : Option ValidURLQuery, (q?.map (fun q => "?" ++ q.render) |>.getD "") = s := by
  simp only [matches_opt_iff, matches_seq2_iff, matches_charLit_iff,
    matches_ref_iff req uts base r hint .query hr, matches_query_iff]
  constructor
  · rintro (rfl | ⟨s1, s2, rfl, rfl, q, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some q, rfl⟩
  · rintro ⟨q?, rfl⟩
    cases q? with
    | none => exact Or.inl rfl
    | some q => exact Or.inr ⟨"?", q.render, rfl, rfl, q, rfl⟩

private theorem matches_optFragment_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hr : 2 < r) {hint s : String} :
    matchesUrlExprAt req uts base r hint s (.opt (.seq [.charLit '#', .ref .fragment])) ↔
      ∃ f? : Option ValidURLFragment, (f?.map (fun f => "#" ++ f.render) |>.getD "") = s := by
  simp only [matches_opt_iff, matches_seq2_iff, matches_charLit_iff,
    matches_ref_iff req uts base r hint .fragment hr, matches_fragment_iff]
  constructor
  · rintro (rfl | ⟨s1, s2, rfl, rfl, f, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some f, rfl⟩
  · rintro ⟨f?, rfl⟩
    cases f? with
    | none => exact Or.inl rfl
    | some f => exact Or.inr ⟨"#", f.render, rfl, rfl, f, rfl⟩

private theorem matches_scheme_iff (req : Bool) (uts : UTS46) (base : Option URLRecord) (s : String) :
    matchesUrlNt req uts base .scheme s ↔ ∃ sch : ValidURLScheme, sch.raw = s := by
  unfold matchesUrlNt urlGrammarRule
  rw [matchesUrlExprAt.eq_def]; dsimp only
  exact ⟨fun h => ⟨⟨s, h⟩, rfl⟩, fun ⟨sch, h⟩ => h ▸ sch.valid⟩

private theorem matches_port_iff (req : Bool) (uts : UTS46) (base : Option URLRecord) (s : String) :
    matchesUrlNt req uts base .port s ↔ ∃ p : ValidURLPort, p.raw = s := by
  unfold matchesUrlNt urlGrammarRule
  rw [matches_alt_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, rfl | rfl, he⟩
    · rw [matches_strLit_iff] at he; subst he
      exact ⟨⟨"", by decide⟩, rfl⟩
    · rw [matchesUrlExprAt.eq_def] at he; dsimp only at he
      have hval : isValidPortString s = true := by
        simp only [isValidPortString, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        right
        refine ⟨⟨?_, he.2.1⟩, he.2.2⟩
        cases hs : s.isEmpty
        · rfl
        · have hs' : s = "" := String.isEmpty_iff.mp hs
          simp [hs'] at he
      exact ⟨⟨s, hval⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    have hv := p.valid
    simp only [isValidPortString, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      decide_eq_true_eq] at hv
    rcases hv with hp0 | ⟨⟨hne, hdig⟩, hle⟩
    · refine ⟨.strLit "", Or.inl rfl, ?_⟩
      rw [matches_strLit_iff]; exact hp0
    · refine ⟨.portMax 65535, Or.inr rfl, ?_⟩
      rw [matchesUrlExprAt.eq_def]; dsimp only
      exact ⟨hne, hdig, hle⟩

private theorem matches_pathSeg_iff (req : Bool) (uts : UTS46) (base : Option URLRecord) (s : String) :
    matchesUrlNt req uts base .pathSeg s ↔ ∃ u : ValidURLPathSegment, u.render = s := by
  unfold matchesUrlNt urlGrammarRule
  rw [matchesUrlExprAt.eq_def]; dsimp only
  have hex : (fun c => (['/', '?'] : List Char).contains c) = (fun c => c == '/' || c == '?') := by
    funext c; by_cases h1 : c = '/' <;> by_cases h2 : c = '?' <;> simp [h1, h2]
  rw [hex]
  exact isURLUnits_iff (excluded := fun c => c == '/' || c == '?')

private theorem choose_pathSegs_list (ps : List (List Char))
    (h : ∀ p ∈ ps, ∃ u : ValidURLPathSegment, u.render = String.ofList p) :
    ∃ segs : List ValidURLPathSegment, segs.length = ps.length ∧ segs.map (·.renderList) = ps := by
  induction ps with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p rest ih =>
      obtain ⟨u, hu⟩ := h p (by simp)
      obtain ⟨segs, hlen, hmap⟩ := ih (fun q hq => h q (by simp [hq]))
      refine ⟨u :: segs, by simp [hlen], ?_⟩
      have hrl : u.renderList = p := by
        have := congrArg String.toList hu
        simpa [ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits] using this
      simp [hrl, hmap]

private theorem matches_sepByPathSeg_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (r : Nat) (hr : 2 < r) (s : String) :
    matchesUrlExprAt req uts base r "" s (.sepByAtLeast .pathSeg 1 '/') ↔
      ∃ segs : List ValidURLPathSegment, segs ≠ [] ∧ List.intercalate ['/'] (segs.map (·.renderList)) = s.toList := by
  rw [matchesUrlExprAt.eq_def]; dsimp only
  simp only [hr, UrlNonterminal.rank, ↓reduceDIte]
  constructor
  · rintro ⟨hlen, hall⟩
    let parts := splitOnChar '/' s.toList
    have hmem : ∀ p ∈ parts, ∃ u : ValidURLPathSegment, u.render = String.ofList p := by
      intro p hp
      have hm : matchesUrlNt req uts base .pathSeg (String.ofList p) := hall p hp
      exact (matches_pathSeg_iff req uts base (String.ofList p)).mp hm
    obtain ⟨segs, hseg_len, hmap⟩ := choose_pathSegs_list parts hmem
    have hne : segs ≠ [] := by
      intro hs
      have hp_pos : parts.length ≥ 1 := hlen
      rw [← hseg_len, hs, List.length_nil] at hp_pos
      cases hp_pos
    refine ⟨segs, hne, ?_⟩
    rw [hmap]
    exact splitOnChar_intercalate '/' s.toList
  · rintro ⟨segs, hne, hs⟩
    have hmap_ne : segs.map (·.renderList) ≠ [] := by
      intro h; cases segs with | nil => exact hne rfl | cons _ _ => simp at h
    have hno : ∀ seg ∈ segs.map (·.renderList), '/' ∉ seg := by
      intro seg hseg
      rw [List.mem_map] at hseg
      rcases hseg with ⟨u, _, rfl⟩
      exact validURLPathSegment_no_slash u
    have hsplit : splitOnChar '/' s.toList = segs.map (·.renderList) := by
      rw [← hs]
      exact splitOnChar_of_intercalate '/' (segs.map (·.renderList)) hmap_ne hno
    rw [hsplit]
    constructor
    · cases segs with
      | nil => exact False.elim (hne rfl)
      | cons _ _ => simp
    · intro seg hseg
      rw [List.mem_map] at hseg
      rcases hseg with ⟨u, _, rfl⟩
      exact (matches_pathSeg_iff req uts base (String.ofList u.renderList)).mpr ⟨u, rfl⟩

private theorem matches_pathAbs_iff (req : Bool) (uts : UTS46) (base : Option URLRecord) (s : String) :
    matchesUrlNt req uts base .pathAbs s ↔ ∃ p : ValidPathAbsolute, p.render = s := by
  unfold matchesUrlNt urlGrammarRule
  simp only [matches_seq2_iff, matches_charLit_iff]
  constructor
  · rintro ⟨s1, s2, rfl, rfl, hs2⟩
    obtain ⟨segs, hne, hlist⟩ := (matches_sepByPathSeg_iff req uts base 3 (by decide) s2).mp hs2
    refine ⟨⟨segs, hne⟩, ?_⟩
    apply String.ext
    simp [ValidPathAbsolute.render, ValidPathAbsolute.renderList, hlist, String.toList_append]
  · rintro ⟨p, rfl⟩
    let rest := String.ofList (List.intercalate ['/'] (p.segs.map (·.renderList)))
    refine ⟨"/", rest, ?_, rfl, ?_⟩
    · apply String.ext
      simp [ValidPathAbsolute.render, ValidPathAbsolute.renderList, rest, String.toList_append]
    · exact (matches_sepByPathSeg_iff req uts base 3 (by decide) rest).mpr
        ⟨p.segs, p.nonEmpty, by simp [rest]⟩

private theorem double_slash_prefix_cons_slash_iff (xs : List Char) :
    ['/', '/'] <+: '/' :: xs ↔ xs.head? = some '/' := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 := List.cons.inj ht
    rw [← h1.2]
    rfl
  · intro hh
    cases xs with
    | nil => simp at hh
    | cons c cs =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨cs, rfl⟩

private theorem head_segs_eq_slash_iff (segs : List ValidURLPathSegment) :
    segs ≠ [] →
    ((List.intercalate ['/'] (segs.map (·.renderList))).head? ≠ some '/' ↔
      (match segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True)) := by
  intro hne
  cases segs with
  | nil => exact False.elim (hne rfl)
  | cons s0 rest =>
      cases rest with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.intercalate_singleton]
          constructor
          · intro _; trivial
          · intro _ hh
            cases hs0 : s0.renderList with
            | nil => simp [hs0] at hh
            | cons c0 _ =>
                simp only [hs0, List.head?_cons, Option.some.injEq] at hh
                subst hh
                exact validURLPathSegment_no_slash s0 (by rw [hs0]; simp)
      | cons s1 rs =>
          rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp)]
          by_cases hus : s0.units = []
          · have hs0 : s0.renderList = [] := renderURLUnitsList_eq_nil_iff.mpr hus
            simp [hs0, hus]
          · have hs0_ne : s0.renderList ≠ [] := fun h => hus (renderURLUnitsList_eq_nil_iff.mp h)
            constructor
            · intro _ h0; exact hus h0
            · intro _ hh
              cases hs0 : s0.renderList with
              | nil => exact hs0_ne hs0
              | cons c0 _ =>
                  simp only [hs0, List.cons_append, List.head?_cons, Option.some.injEq] at hh
                  subst hh
                  exact validURLPathSegment_no_slash s0 (by rw [hs0]; simp)

private theorem head_segs_eq_slash_rel_iff (segs : List ValidURLPathSegment) (hne : segs ≠ []) :
    (List.intercalate ['/'] (segs.map (·.renderList))).head? ≠ some '/' ↔
      (match segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True) := by
  cases segs with
  | nil => exact False.elim (hne rfl)
  | cons s0 rest =>
      cases rest with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.intercalate_singleton]
          constructor
          · intro _; trivial
          · intro _ hh
            cases hs0 : s0.renderList with
            | nil => simp [hs0] at hh
            | cons c0 _ =>
                simp only [hs0, List.head?_cons, Option.some.injEq] at hh
                subst hh
                exact validURLPathSegment_no_slash s0 (by rw [hs0]; simp)
      | cons s1 rs =>
          rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp)]
          by_cases hus : s0.units = []
          · have hs0 : s0.renderList = [] := renderURLUnitsList_eq_nil_iff.mpr hus
            simp [hs0, hus]
          · have hs0_ne : s0.renderList ≠ [] := fun h => hus (renderURLUnitsList_eq_nil_iff.mp h)
            constructor
            · intro _ h0; exact hus h0
            · intro _ hh
              cases hs0 : s0.renderList with
              | nil => exact hs0_ne hs0
              | cons c0 _ =>
                  simp only [hs0, List.cons_append, List.head?_cons, Option.some.injEq] at hh
                  subst hh
                  exact validURLPathSegment_no_slash s0 (by rw [hs0]; simp)

private theorem notStartsWith_doubleSlash_iff (p : ValidPathAbsolute) :
    ¬ p.render.startsWith "//" = true ↔
      (match p.segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True) := by
  rw [String.startsWith_string_iff]
  have hrl : p.render.toList = '/' :: List.intercalate ['/'] (p.segs.map (·.renderList)) := by
    simp [ValidPathAbsolute.render, ValidPathAbsolute.renderList]
  have hpat : ("//").toList = ['/', '/'] := rfl
  rw [hpat, hrl, double_slash_prefix_cons_slash_iff]
  exact head_segs_eq_slash_iff p.segs p.nonEmpty

private theorem matches_pathAbsNonAuth_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (s : String) :
    matchesUrlNt req uts base .pathAbsNonAuth s ↔
      ∃ pa : ValidPathAbsoluteNonAuthority, pa.render = s := by
  unfold matchesUrlNt urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  rw [matchesUrlExprAt.eq_def]; dsimp only
  simp only [evalUrlCond]
  rw [matches_ref_iff req uts base 4 "" .pathAbs (by decide), matches_pathAbs_iff]
  constructor
  · rintro ⟨⟨p, rfl⟩, hns⟩
    exact ⟨⟨p, (notStartsWith_doubleSlash_iff p).mp hns⟩, rfl⟩
  · rintro ⟨⟨p, hnds⟩, rfl⟩
    exact ⟨⟨p, rfl⟩, (notStartsWith_doubleSlash_iff p).mpr hnds⟩

private theorem matches_pathRel_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (s : String) :
    matchesUrlNt req uts base .pathRel s ↔ ∃ p : ValidPathRelative, p.render = s := by
  unfold matchesUrlNt urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  rw [matchesUrlExprAt.eq_def]; dsimp only
  simp only [evalUrlCond]
  rw [matches_sepByPathSeg_iff req uts base 3 (by decide) s]
  constructor
  · rintro ⟨⟨segs, hne, hs⟩, hh⟩
    have hh' : (List.intercalate ['/'] (segs.map (·.renderList))).head? ≠ some '/' := by
      simpa [hs] using hh
    exact ⟨⟨segs, hne, (head_segs_eq_slash_rel_iff segs hne).mp hh'⟩,
      String.ext (by simp [ValidPathRelative.render, ValidPathRelative.renderList, hs])⟩
  · rintro ⟨⟨segs, hne, hns⟩, rfl⟩
    refine ⟨⟨segs, hne, by simp [ValidPathRelative.render, ValidPathRelative.renderList]⟩, ?_⟩
    simpa [ValidPathRelative.render, ValidPathRelative.renderList] using
      (head_segs_eq_slash_rel_iff segs hne).mpr hns

private theorem matches_pathRelSchemeless_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (s : String) :
    matchesUrlNt req uts base .pathRelSchemeless s ↔
      ∃ p : ValidPathRelativeSchemeLess, p.render = s := by
  unfold matchesUrlNt urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  rw [matchesUrlExprAt.eq_def]; dsimp only
  simp only [evalUrlCond]
  rw [matches_ref_iff req uts base 4 "" .pathRel (by decide), matches_pathRel_iff]
  constructor
  · rintro ⟨⟨p, rfl⟩, hns⟩
    have hns' : scanSchemePrefixList p.renderList = none := by
      simpa [ValidPathRelative.render] using hns
    exact ⟨⟨p, hns'⟩, rfl⟩
  · rintro ⟨⟨p, hns⟩, rfl⟩
    have hns' : scanSchemePrefixList p.render.toList = none := by
      simpa [ValidPathRelative.render] using hns
    exact ⟨⟨p, rfl⟩, hns'⟩

private theorem matches_opaquePath_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (s : String) :
    matchesUrlNt req uts base .opaquePath s ↔ ∃ p : ValidOpaquePath, p.render = s := by
  unfold matchesUrlNt urlGrammarRule
  rw [matchesUrlExprAt.eq_def]; dsimp only
  simp only [evalUrlCond]
  rw [matchesUrlExprAt.eq_def]; dsimp only
  have hex : (fun c => (['?'] : List Char).contains c) = (fun c => c == '?') := by
    funext c; by_cases h1 : c = '?' <;> simp [h1]
  rw [hex, isURLUnits_iff]
  have hhead_iff : ∀ u : ValidURLUnits (fun c => c == '?'),
      u.render.toList.head? ≠ some '/' ↔ u.units.head? ≠ some (.cp '/') := by
    intro u
    cases hu : u.units with
    | nil => simp [ValidURLUnits.render, renderURLUnits, renderURLUnitsList, hu]
    | cons x xs =>
        cases x with
        | cp c =>
            simp only [ValidURLUnits.render, renderURLUnits, renderURLUnitsList, hu, List.flatMap_cons,
              URLUnit.renderList, List.cons_append, List.nil_append, String.toList_ofList,
              List.head?_cons, ne_eq, Option.some.injEq, URLUnit.cp.injEq]
        | pct h1 h2 =>
            simp [ValidURLUnits.render, renderURLUnits, renderURLUnitsList, hu, URLUnit.renderList]
  constructor
  · rintro ⟨⟨u, rfl⟩, hns⟩
    exact ⟨⟨u, (hhead_iff u).mp hns⟩, rfl⟩
  · rintro ⟨⟨u, hns⟩, rfl⟩
    exact ⟨⟨u, rfl⟩, (hhead_iff u).mpr hns⟩

private theorem matches_opaqueHostAndPort_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (s : String) :
    matchesUrlNt req uts base .opaqueHostAndPort s ↔ ∃ oh : ValidOpaqueHostAndPort, oh.render = s := by
  unfold matchesUrlNt urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  rw [matches_alt_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, rfl | rfl, he⟩
    · rw [matches_strLit_iff] at he; subst he
      exact ⟨.empty, rfl⟩
    · simp only [matches_seq2_iff, matches_opt_iff, matches_charLit_iff,
        matches_ref_iff req uts base 4 "" .port (by decide), matches_port_iff] at he
      rcases he with ⟨ohStr, tailStr, rfl, hoh, htail⟩
      rw [matchesUrlExprAt.eq_def] at hoh; dsimp only at hoh
      obtain ⟨oh, rfl⟩ := (acceptsOpaqueHostSpec_iff_exists_derivation uts ohStr).mp hoh
      rcases htail with rfl | ⟨cStr, pStr, rfl, rfl, p, rfl⟩
      · exact ⟨.hostPort oh none, by simp [ValidOpaqueHostAndPort.render]⟩
      · exact ⟨.hostPort oh (some p), by simp [ValidOpaqueHostAndPort.render]⟩
  · rintro ⟨oh, rfl⟩
    cases oh with
    | empty =>
        refine ⟨.strLit "", Or.inl rfl, ?_⟩
        rw [matches_strLit_iff]; rfl
    | hostPort oh p? =>
        refine ⟨.seq [.opaqueHostRef, .opt (.seq [.charLit ':', .ref .port])], Or.inr rfl, ?_⟩
        simp only [matches_seq2_iff, matches_opt_iff, matches_charLit_iff,
          matches_ref_iff req uts base 4 "" .port (by decide), matches_port_iff]
        refine ⟨renderOpaqueHost oh, (p?.map (fun p => ":" ++ p.raw) |>.getD ""), rfl, ?_, ?_⟩
        · rw [matchesUrlExprAt.eq_def]; dsimp only
          exact (acceptsOpaqueHostSpec_iff_exists_derivation uts (renderOpaqueHost oh)).mpr ⟨oh, rfl⟩
        · cases p? with
          | none => exact Or.inl rfl
          | some p => exact Or.inr ⟨":", p.raw, rfl, rfl, p, rfl⟩

private theorem matches_schemeRelSpecial_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (s : String) :
    matchesUrlNt req uts base .schemeRelSpecial s ↔
      ∃ d : ValidSchemeRelativeSpecial uts, d.render = s := by
  unfold matchesUrlNt urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  rw [matches_seq4_strLit_iff]
  constructor
  · rintro ⟨hostStr, portOptStr, pathOptStr, rfl, hhost, hportOpt, hpathOpt⟩
    rw [matchesUrlExprAt.eq_def] at hhost; dsimp only at hhost
    obtain ⟨h, rfl⟩ := (acceptsHostSpec_iff_exists_derivation uts hostStr).mp hhost
    simp only [matches_opt_iff, matches_seq2_iff, matches_charLit_iff,
      matches_ref_iff req uts base 5 "" .port (by decide), matches_port_iff] at hportOpt
    simp only [matches_opt_iff, matches_ref_iff req uts base 5 "" .pathAbs (by decide),
      matches_pathAbs_iff] at hpathOpt
    have hport : ∃ port? : Option ValidURLPort,
        (port?.map (fun p => ":" ++ p.raw) |>.getD "") = portOptStr := by
      rcases hportOpt with rfl | ⟨cStr, pStr, rfl, rfl, p, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some p, rfl⟩
    have hpath : ∃ path? : Option ValidPathAbsolute,
        (path?.map (·.render) |>.getD "") = pathOptStr := by
      rcases hpathOpt with rfl | ⟨pa, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some pa, rfl⟩
    obtain ⟨port?, hp_eq⟩ := hport
    obtain ⟨path?, hpa_eq⟩ := hpath
    exact ⟨⟨h, port?, path?⟩, by simp [ValidSchemeRelativeSpecial.render, hp_eq, hpa_eq, String.append_assoc]⟩
  · rintro ⟨d, rfl⟩
    refine ⟨renderHost d.host, (d.port?.map (fun p => ":" ++ p.raw) |>.getD ""),
      (d.path?.map (·.render) |>.getD ""),
      by simp [ValidSchemeRelativeSpecial.render, String.append_assoc], ?_, ?_, ?_⟩
    · rw [matchesUrlExprAt.eq_def]; dsimp only
      exact (acceptsHostSpec_iff_exists_derivation uts (renderHost d.host)).mpr ⟨d.host, rfl⟩
    · simp only [matches_opt_iff, matches_seq2_iff, matches_charLit_iff,
        matches_ref_iff req uts base 5 "" .port (by decide), matches_port_iff]
      cases d.port? with
      | none => exact Or.inl rfl
      | some p => exact Or.inr ⟨":", p.raw, rfl, rfl, p, rfl⟩
    · simp only [matches_opt_iff, matches_ref_iff req uts base 5 "" .pathAbs (by decide), matches_pathAbs_iff]
      cases d.path? with
      | none => exact Or.inl rfl
      | some pa => exact Or.inr ⟨pa, rfl⟩

private theorem matches_schemeRel_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (s : String) :
    matchesUrlNt req uts base .schemeRel s ↔ ∃ d : ValidSchemeRelative, d.render = s := by
  unfold matchesUrlNt urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  simp only [matches_seq3_iff, matches_strLit_iff,
    matches_ref_iff req uts base 5 "" .opaqueHostAndPort (by decide), matches_opaqueHostAndPort_iff,
    matches_opt_iff, matches_ref_iff req uts base 5 "" .pathAbs (by decide), matches_pathAbs_iff]
  constructor
  · rintro ⟨s1, authStr, pathOptStr, rfl, rfl, ⟨auth, rfl⟩, hpathOpt⟩
    rcases hpathOpt with rfl | ⟨pa, rfl⟩
    · exact ⟨⟨auth, none⟩, by simp [ValidSchemeRelative.render]⟩
    · exact ⟨⟨auth, some pa⟩, by simp [ValidSchemeRelative.render, String.append_assoc]⟩
  · rintro ⟨d, rfl⟩
    refine ⟨"//", d.auth.render, (d.path?.map (·.render) |>.getD ""),
      by simp [ValidSchemeRelative.render, String.append_assoc], rfl, ⟨d.auth, rfl⟩, ?_⟩
    cases d.path? with
    | none => exact Or.inl rfl
    | some pa => exact Or.inr ⟨pa, rfl⟩

private theorem matches_schemeRelFile_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (s : String) :
    matchesUrlNt req uts base .schemeRelFile s ↔ ∃ d : ValidSchemeRelativeFile uts, d.render = s := by
  unfold matchesUrlNt urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  simp only [matches_seq3_iff, matches_strLit_iff, matches_opt_iff,
    matches_ref_iff req uts base 5 "" .pathAbs (by decide), matches_pathAbs_iff]
  constructor
  · rintro ⟨s1, hostOptStr, pathOptStr, rfl, rfl, hhostOpt, hpathOpt⟩
    have hhost : ∃ h? : Option (ValidHostDerivation uts), (h?.map renderHost |>.getD "") = hostOptStr := by
      rcases hhostOpt with rfl | hh
      · exact ⟨none, rfl⟩
      · rw [matchesUrlExprAt.eq_def] at hh; dsimp only at hh
        obtain ⟨h, rfl⟩ := (acceptsHostSpec_iff_exists_derivation uts hostOptStr).mp hh
        exact ⟨some h, rfl⟩
    have hpath : ∃ pa? : Option ValidPathAbsolute, (pa?.map (·.render) |>.getD "") = pathOptStr := by
      rcases hpathOpt with rfl | ⟨pa, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some pa, rfl⟩
    obtain ⟨h?, hh_eq⟩ := hhost
    obtain ⟨pa?, hpa_eq⟩ := hpath
    cases h? with
    | none =>
        cases pa? with
        | none =>
            exact ⟨⟨.empty⟩, by simp [ValidSchemeRelativeFile.render, ← hh_eq, ← hpa_eq]⟩
        | some pa =>
            exact ⟨⟨.pathOnly pa⟩, by simp [ValidSchemeRelativeFile.render, ← hh_eq, ← hpa_eq]⟩
    | some h =>
        exact ⟨⟨.hostAndPath h pa?⟩, by simp [ValidSchemeRelativeFile.render, ← hh_eq, ← hpa_eq, String.append_assoc]⟩
  · rintro ⟨⟨body⟩, rfl⟩
    refine ⟨"//",
      (match body with | .hostAndPath h _ => renderHost h | _ => ""),
      (match body with
        | .empty => ""
        | .hostAndPath _ p? => p?.map (fun (pa : ValidPathAbsolute) => pa.render) |>.getD ""
        | .pathOnly p => p.render),
      ?_, rfl, ?_, ?_⟩
    · cases body <;> simp [ValidSchemeRelativeFile.render, String.append_assoc]
    · cases body with
      | empty => exact Or.inl rfl
      | pathOnly _ => exact Or.inl rfl
      | hostAndPath h _ =>
          right
          rw [matchesUrlExprAt.eq_def]; dsimp only
          exact (acceptsHostSpec_iff_exists_derivation uts (renderHost h)).mpr ⟨h, rfl⟩
    · cases body with
      | empty => exact Or.inl rfl
      | pathOnly p => exact Or.inr ⟨p, rfl⟩
      | hostAndPath _ p? =>
          cases p? with
          | none => exact Or.inl rfl
          | some pa => exact Or.inr ⟨pa, rfl⟩

private theorem matches_absURL_iff (req : Bool) (uts : UTS46) (base : Option URLRecord) (s : String) :
    matchesUrlNt req uts base .absURL s ↔ ∃ abs : ValidAbsoluteURL uts, abs.render = s := by
  unfold matchesUrlNt urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  rw [matchesUrlExprAt.eq_def]; dsimp only
  constructor
  · rintro ⟨sch, rest, rfl, hsch, swStr, tailStr, rfl, hsw, htail⟩
    simp only [UrlNonterminal.rank, show (2 : Nat) < 6 from by decide, ↓reduceDIte] at hsch
    obtain ⟨sc, rfl⟩ := (matches_scheme_iff req uts base sch).mp hsch
    obtain ⟨q?, hq_eq⟩ := (matches_optQuery_iff req uts base 6 (by decide) (hint := sc.lower) (s := tailStr)).mp htail
    rw [matches_switch_schemeValue] at hsw
    dsimp only at hsw
    cases hkind : sc.kind with
    | file =>
        have hfl : (sc.lower == "file") = true := by
          unfold ValidURLScheme.kind at hkind; dsimp only at hkind
          split at hkind
          · assumption
          · split at hkind <;> cases hkind
        simp only [ValidURLScheme.lower] at hfl
        simp [hfl] at hsw
        rw [matches_ref_iff req uts base 6 _ .schemeRelFile (by decide)] at hsw
        obtain ⟨body, rfl⟩ := (matches_schemeRelFile_iff req uts base swStr).mp hsw
        exact ⟨.file sc hkind body q?, by simp [ValidAbsoluteURL.render, hq_eq, String.append_assoc]⟩
    | special =>
        have hfl : (sc.lower == "file") = false := by
          unfold ValidURLScheme.kind at hkind; dsimp only at hkind
          split at hkind
          · cases hkind
          · next hf => exact Bool.eq_false_iff.mpr hf
        have hsp : isSpecialScheme sc.lower = true := by
          unfold ValidURLScheme.kind at hkind; dsimp only at hkind
          split at hkind
          · cases hkind
          · split at hkind
            · assumption
            · cases hkind
        simp only [ValidURLScheme.lower] at hfl hsp
        simp [hfl, hsp] at hsw
        rw [matches_ref_iff req uts base 6 _ .schemeRelSpecial (by decide)] at hsw
        obtain ⟨body, rfl⟩ := (matches_schemeRelSpecial_iff req uts base swStr).mp hsw
        exact ⟨.special sc hkind body q?, by simp [ValidAbsoluteURL.render, hq_eq, String.append_assoc]⟩
    | nonSpecial =>
        have hfl : (sc.lower == "file") = false := by
          unfold ValidURLScheme.kind at hkind; dsimp only at hkind
          split at hkind
          · cases hkind
          · next hf => exact Bool.eq_false_iff.mpr hf
        have hsp : isSpecialScheme sc.lower = false := by
          unfold ValidURLScheme.kind at hkind; dsimp only at hkind
          split at hkind
          · cases hkind
          · split at hkind
            · cases hkind
            · next hns => exact Bool.eq_false_iff.mpr hns
        simp only [ValidURLScheme.lower] at hfl hsp
        simp [hfl, hsp] at hsw
        rw [matches_alt_iff] at hsw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
        rcases hsw with ⟨e, rfl | rfl | rfl, he⟩
        · rw [matches_ref_iff req uts base 6 _ .schemeRel (by decide)] at he
          obtain ⟨sr, rfl⟩ := (matches_schemeRel_iff req uts base swStr).mp he
          exact ⟨.nonSpecial sc hkind (.schemeRelative sr) q?,
            by simp [ValidAbsoluteURL.render, ValidNonSpecialBody.render, hq_eq, String.append_assoc]⟩
        · rw [matches_ref_iff req uts base 6 _ .pathAbsNonAuth (by decide)] at he
          obtain ⟨pa, rfl⟩ := (matches_pathAbsNonAuth_iff req uts base swStr).mp he
          exact ⟨.nonSpecial sc hkind (.pathAbsoluteNonAuth pa) q?,
            by simp [ValidAbsoluteURL.render, ValidNonSpecialBody.render, hq_eq, String.append_assoc]⟩
        · rw [matches_ref_iff req uts base 6 _ .opaquePath (by decide)] at he
          obtain ⟨op, rfl⟩ := (matches_opaquePath_iff req uts base swStr).mp he
          exact ⟨.nonSpecial sc hkind (.opaquePath op) q?,
            by simp [ValidAbsoluteURL.render, ValidNonSpecialBody.render, hq_eq, String.append_assoc]⟩
  · rintro ⟨abs, rfl⟩
    cases abs with
    | special sc hsp body q? =>
        let qStr := q?.map (fun q => "?" ++ q.render) |>.getD ""
        refine ⟨sc.raw, body.render ++ qStr, by simp [ValidAbsoluteURL.render, qStr, String.append_assoc], ?_,
          body.render, qStr, rfl, ?_, (matches_optQuery_iff req uts base 6 (by decide) (hint := sc.lower) (s := qStr)).mpr ⟨q?, rfl⟩⟩
        · simp only [UrlNonterminal.rank, show (2 : Nat) < 6 from by decide, ↓reduceDIte]
          exact (matches_scheme_iff req uts base sc.raw).mpr ⟨sc, rfl⟩
        · rw [matches_switch_schemeValue]; dsimp only
          have hfl : (sc.lower == "file") = false := by
            unfold ValidURLScheme.kind at hsp; dsimp only at hsp; split at hsp
            · cases hsp
            · next hf => exact Bool.eq_false_iff.mpr hf
          have hsp' : isSpecialScheme sc.lower = true := by
            unfold ValidURLScheme.kind at hsp; dsimp only at hsp; split at hsp
            · cases hsp
            · split at hsp; assumption; cases hsp
          simp only [ValidURLScheme.lower] at hfl hsp'
          simp [hfl, hsp']
          rw [matches_ref_iff req uts base 6 _ .schemeRelSpecial (by decide)]
          exact (matches_schemeRelSpecial_iff req uts base body.render).mpr ⟨body, rfl⟩
    | file sc hf body q? =>
        let qStr := q?.map (fun q => "?" ++ q.render) |>.getD ""
        refine ⟨sc.raw, body.render ++ qStr, by simp [ValidAbsoluteURL.render, qStr, String.append_assoc], ?_,
          body.render, qStr, rfl, ?_, (matches_optQuery_iff req uts base 6 (by decide) (hint := sc.lower) (s := qStr)).mpr ⟨q?, rfl⟩⟩
        · simp only [UrlNonterminal.rank, show (2 : Nat) < 6 from by decide, ↓reduceDIte]
          exact (matches_scheme_iff req uts base sc.raw).mpr ⟨sc, rfl⟩
        · rw [matches_switch_schemeValue]; dsimp only
          have hfl : (sc.lower == "file") = true := by
            unfold ValidURLScheme.kind at hf; dsimp only at hf; split at hf; assumption; split at hf <;> cases hf
          simp only [ValidURLScheme.lower] at hfl
          simp [hfl]
          rw [matches_ref_iff req uts base 6 _ .schemeRelFile (by decide)]
          exact (matches_schemeRelFile_iff req uts base body.render).mpr ⟨body, rfl⟩
    | nonSpecial sc hnsp body q? =>
        let qStr := q?.map (fun q => "?" ++ q.render) |>.getD ""
        refine ⟨sc.raw, body.render ++ qStr, by simp [ValidAbsoluteURL.render, qStr, String.append_assoc], ?_,
          body.render, qStr, rfl, ?_, (matches_optQuery_iff req uts base 6 (by decide) (hint := sc.lower) (s := qStr)).mpr ⟨q?, rfl⟩⟩
        · simp only [UrlNonterminal.rank, show (2 : Nat) < 6 from by decide, ↓reduceDIte]
          exact (matches_scheme_iff req uts base sc.raw).mpr ⟨sc, rfl⟩
        · rw [matches_switch_schemeValue]; dsimp only
          have hfl : (sc.lower == "file") = false := by
            unfold ValidURLScheme.kind at hnsp; dsimp only at hnsp; split at hnsp
            · cases hnsp
            · next hf => exact Bool.eq_false_iff.mpr hf
          have hsp' : isSpecialScheme sc.lower = false := by
            unfold ValidURLScheme.kind at hnsp; dsimp only at hnsp; split at hnsp
            · cases hnsp
            · split at hnsp
              · cases hnsp
              · next hns => exact Bool.eq_false_iff.mpr hns
          simp only [ValidURLScheme.lower] at hfl hsp'
          simp [hfl, hsp']
          rw [matches_alt_iff]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          cases body with
          | schemeRelative sr =>
              refine ⟨.ref .schemeRel, Or.inl rfl, ?_⟩
              rw [matches_ref_iff req uts base 6 _ .schemeRel (by decide)]
              exact (matches_schemeRel_iff req uts base sr.render).mpr ⟨sr, rfl⟩
          | pathAbsoluteNonAuth pa =>
              refine ⟨.ref .pathAbsNonAuth, Or.inr (Or.inl rfl), ?_⟩
              rw [matches_ref_iff req uts base 6 _ .pathAbsNonAuth (by decide)]
              exact (matches_pathAbsNonAuth_iff req uts base pa.render).mpr ⟨pa, rfl⟩
          | opaquePath op =>
              refine ⟨.ref .opaquePath, Or.inr (Or.inr rfl), ?_⟩
              rw [matches_ref_iff req uts base 6 _ .opaquePath (by decide)]
              exact (matches_opaquePath_iff req uts base op.render).mpr ⟨op, rfl⟩

private theorem matches_absWithFrag_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (s : String) :
    matchesUrlNt req uts base .absWithFrag s ↔
      ∃ abs : ValidAbsoluteURL uts, ∃ f? : Option ValidURLFragment,
        abs.render ++ (f?.map (fun f => "#" ++ f.render) |>.getD "") = s := by
  unfold matchesUrlNt urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  simp only [matches_seq2_iff, matches_ref_iff req uts base 7 "" .absURL (by decide),
    matches_absURL_iff, matches_optFragment_iff req uts base 7 (by decide)]
  constructor
  · rintro ⟨absStr, fStr, rfl, ⟨abs, rfl⟩, ⟨f?, rfl⟩⟩
    exact ⟨abs, f?, rfl⟩
  · rintro ⟨abs, f?, rfl⟩
    refine ⟨abs.render, _, rfl, ⟨abs, rfl⟩, ⟨f?, rfl⟩⟩

private theorem matches_relURL_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (s : String) :
    matchesUrlNt req uts base .relURL s ↔
      ∃ body : ValidRelativeBody uts base, ∃ q? : Option ValidURLQuery,
        body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") = s := by
  unfold matchesUrlNt urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  simp only [matches_seq2_iff, matches_alt_iff, matches_optQuery_iff req uts base 6 (by decide)]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨bStr, qStr, rfl, ⟨e, rfl | rfl | rfl, he⟩, ⟨q?, rfl⟩⟩
    · rw [matches_ref_iff req uts base 6 "" .pathAbsNonAuth (by decide), matches_pathAbsNonAuth_iff] at he
      obtain ⟨pa, rfl⟩ := he
      exact ⟨.pathAbsoluteNonAuth pa, q?, rfl⟩
    · rw [matches_ref_iff req uts base 6 "" .pathRelSchemeless (by decide),
        matches_pathRelSchemeless_iff] at he
      obtain ⟨pr, rfl⟩ := he
      exact ⟨.pathRelativeSchemeLess pr, q?, rfl⟩
    · rw [matches_switch_baseScheme] at he; dsimp only at he
      cases hb_eq : base with
      | none => simp [hb_eq] at he
      | some b =>
          simp only [hb_eq] at he
          by_cases hfl : b.scheme = "file"
          · have hfl_b : (b.scheme == "file") = true := beq_iff_eq.mpr hfl
            simp [hfl_b] at he
            rw [matches_ref_iff req uts (some b) 6 "" .schemeRelFile (by decide),
              matches_schemeRelFile_iff] at he
            obtain ⟨sr, rfl⟩ := he
            exact ⟨.schemeRelativeFile b rfl hfl sr, q?, rfl⟩
          · have hfl_b : (b.scheme == "file") = false := Bool.eq_false_iff.mpr (fun h => hfl (eq_of_beq h))
            by_cases hsp : isSpecialScheme b.scheme = true
            · simp [hfl_b, hsp] at he
              rw [matches_ref_iff req uts (some b) 6 "" .schemeRelSpecial (by decide),
                matches_schemeRelSpecial_iff] at he
              obtain ⟨sr, rfl⟩ := he
              exact ⟨.schemeRelativeSpecial b rfl ⟨hsp, hfl⟩ sr, q?, rfl⟩
            · have hsp_f : isSpecialScheme b.scheme = false := Bool.eq_false_iff.mpr hsp
              simp [hfl_b, hsp_f] at he
              rw [matches_ref_iff req uts (some b) 6 "" .schemeRel (by decide),
                matches_schemeRel_iff] at he
              obtain ⟨sr, rfl⟩ := he
              exact ⟨.schemeRelative b rfl hsp_f sr, q?, rfl⟩
  · rintro ⟨body, q?, rfl⟩
    refine ⟨body.render, _, rfl, ?_, ⟨q?, rfl⟩⟩
    cases body with
    | pathAbsoluteNonAuth pa =>
        refine ⟨.ref .pathAbsNonAuth, Or.inl rfl, ?_⟩
        rw [matches_ref_iff req uts base 6 "" .pathAbsNonAuth (by decide), matches_pathAbsNonAuth_iff]
        exact ⟨pa, rfl⟩
    | pathRelativeSchemeLess pr =>
        refine ⟨.ref .pathRelSchemeless, Or.inr (Or.inl rfl), ?_⟩
        rw [matches_ref_iff req uts base 6 "" .pathRelSchemeless (by decide), matches_pathRelSchemeless_iff]
        exact ⟨pr, rfl⟩
    | schemeRelativeSpecial b hb hsp sr =>
        refine ⟨_, Or.inr (Or.inr rfl), ?_⟩
        rw [matches_switch_baseScheme]; dsimp only
        have hfl_b : (b.scheme == "file") = false := Bool.eq_false_iff.mpr (fun h => hsp.2 (eq_of_beq h))
        simp [hb, hfl_b, hsp.1]
        rw [matches_ref_iff req uts (some b) 6 "" .schemeRelSpecial (by decide), matches_schemeRelSpecial_iff]
        exact ⟨sr, rfl⟩
    | schemeRelativeFile b hb hf sr =>
        refine ⟨_, Or.inr (Or.inr rfl), ?_⟩
        rw [matches_switch_baseScheme]; dsimp only
        have hfl_b : (b.scheme == "file") = true := beq_iff_eq.mpr hf
        simp [hb, hfl_b]
        rw [matches_ref_iff req uts (some b) 6 "" .schemeRelFile (by decide), matches_schemeRelFile_iff]
        exact ⟨sr, rfl⟩
    | schemeRelative b hb hnsp sr =>
        refine ⟨_, Or.inr (Or.inr rfl), ?_⟩
        rw [matches_switch_baseScheme]; dsimp only
        have hfl_b : (b.scheme == "file") = false := Bool.eq_false_iff.mpr (fun h => by
          rw [eq_of_beq h] at hnsp; revert hnsp; decide)
        simp [hb, hfl_b, hnsp]
        rw [matches_ref_iff req uts (some b) 6 "" .schemeRel (by decide), matches_schemeRel_iff]
        exact ⟨sr, rfl⟩

private theorem matches_relWithFrag_iff (req : Bool) (uts : UTS46) (base : Option URLRecord)
    (hbaseReq : req = true → base.isSome = true) (s : String) :
    matchesUrlNt req uts base .relWithFrag s ↔
      ∃ rel : ValidRelativeURLWithFragment req uts base, rel.render = s := by
  unfold matchesUrlNt urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  rw [matches_switch_baseHasOpaquePath]; dsimp only
  cases hb_eq : base with
  | none =>
      have hreq_f : req = false := by
        cases req with | false => rfl | true => exfalso; have := hbaseReq rfl; simp [hb_eq] at this
      subst hreq_f
      dsimp only
      simp only [show (false = true) ↔ False from by decide, ↓reduceIte,
        List.find?,
        show (UrlSwitchCase.opaquePathTrue == UrlSwitchCase.otherwise) = false from by decide,
        show (UrlSwitchCase.otherwise == UrlSwitchCase.otherwise) = true from by decide]
      rw [matches_seq2_iff]
      simp only [matches_refWithBase_iff false uts none 7 "" .relURL (by decide),
        matches_relURL_iff, matches_optFragment_iff false uts none 7 (by decide)]
      constructor
      · rintro ⟨relStr, fStr, rfl, ⟨body, q?, rfl⟩, ⟨f?, rfl⟩⟩
        exact ⟨.nonOpaque (by simp) body q? f?, by simp [ValidRelativeURLWithFragment.render, String.append_assoc]⟩
      · rintro ⟨rel, rfl⟩
        cases rel with
        | opaqueBaseFrag _ hnone _ _ => cases hnone
        | nonOpaque _ body q? f? =>
            refine ⟨body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD ""), _,
              by simp [ValidRelativeURLWithFragment.render, String.append_assoc],
              ⟨body, q?, rfl⟩, ⟨f?, rfl⟩⟩
  | some b =>
      cases hop : b.opaquePath with
      | true =>
          dsimp only
          simp only [hop, ↓reduceIte, List.find?,
            show (UrlSwitchCase.opaquePathTrue == UrlSwitchCase.opaquePathTrue) = true from by decide]
          rw [matches_seq2_iff]
          simp only [matches_charLit_iff,
            matches_ref_iff req uts (some b) 7 "" .fragment (by decide), matches_fragment_iff]
          constructor
          · rintro ⟨s1, fStr, rfl, rfl, ⟨frag, rfl⟩⟩
            exact ⟨.opaqueBaseFrag b rfl hop frag, by simp [ValidRelativeURLWithFragment.render]⟩
          · rintro ⟨rel, rfl⟩
            cases rel with
            | nonOpaque hbase _ _ _ =>
                exfalso
                cases req with
                | true => simp only [↓reduceIte] at hbase; exact hbase.2 b rfl hop
                | false => simp only [Bool.false_eq_true, ↓reduceIte] at hbase; exact hbase b rfl hop
            | opaqueBaseFrag b' hb' _ frag =>
                cases hb'
                exact ⟨"#", frag.render, by simp [ValidRelativeURLWithFragment.render], rfl, ⟨frag, rfl⟩⟩
      | false =>
          dsimp only
          simp only [hop, Bool.false_eq_true, ↓reduceIte, List.find?,
            show (UrlSwitchCase.opaquePathTrue == UrlSwitchCase.otherwise) = false from by decide,
            show (UrlSwitchCase.otherwise == UrlSwitchCase.otherwise) = true from by decide]
          rw [matches_seq2_iff]
          simp only [matches_refWithBase_iff req uts (some b) 7 "" .relURL (by decide),
            matches_relURL_iff, matches_optFragment_iff req uts (some b) 7 (by decide)]
          have hbase_inv : if req then (some b).isSome = true ∧ ∀ b', some b = some b' → ¬ b'.opaquePath
              else ∀ b', some b = some b' → ¬ b'.opaquePath := by
            have hno : ∀ b', some b = some b' → ¬ b'.opaquePath := by
              intro b' h'; cases h'; simp [hop]
            cases req <;> simp [hno]
          constructor
          · rintro ⟨relStr, fStr, rfl, ⟨body, q?, rfl⟩, ⟨f?, rfl⟩⟩
            exact ⟨.nonOpaque hbase_inv body q? f?, by simp [ValidRelativeURLWithFragment.render, String.append_assoc]⟩
          · rintro ⟨rel, rfl⟩
            cases rel with
            | opaqueBaseFrag b' hb' hop' _ =>
                cases hb'; rw [hop'] at hop; cases hop
            | nonOpaque _ body q? f? =>
                refine ⟨body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD ""), _,
                  by simp [ValidRelativeURLWithFragment.render, String.append_assoc],
                  ⟨body, q?, rfl⟩, ⟨f?, rfl⟩⟩

/-- `AcceptsUrlSpec true` (the patched `#url-writing` grammar AST) holds iff there exists a
    `ValidURLDerivation` rendering verbatim to `input`. -/
theorem acceptsUrlSpec_true_iff_exists_derivation (uts : UTS46) (base : Option URLRecord)
    (input : String) :
    AcceptsUrlSpec true uts base input ↔
      ∃ d : ValidURLDerivation uts base, renderURLGrammar d = input := by
  unfold AcceptsUrlSpec urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  rw [matches_alt_iff]
  simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, rfl | rfl, he⟩
    · rw [matches_ref_iff true uts base 8 "" .absWithFrag (by decide), matches_absWithFrag_iff] at he
      obtain ⟨abs, f?, rfl⟩ := he
      exact ⟨.absolute abs f?, rfl⟩
    · rw [matchesUrlExprAt.eq_def] at he; dsimp only at he
      simp only [evalUrlCond] at he
      rcases he with ⟨hbase, hrel⟩
      rw [matches_refWithBase_iff true uts base 8 "" .relWithFrag (by decide)] at hrel
      obtain ⟨rel, rfl⟩ := (matches_relWithFrag_iff true uts base (fun _ => hbase) input).mp hrel
      exact ⟨.relative rel, rfl⟩
  · rintro ⟨d, rfl⟩
    cases d with
    | absolute abs f? =>
        refine ⟨.ref .absWithFrag, Or.inl rfl, ?_⟩
        rw [matches_ref_iff true uts base 8 "" .absWithFrag (by decide), matches_absWithFrag_iff]
        exact ⟨abs, f?, rfl⟩
    | relative rel =>
        have hbase : base.isSome = true := by
          cases rel with
          | opaqueBaseFrag _ hb _ _ => simp [hb]
          | nonOpaque h _ _ _ => simp only [↓reduceIte] at h; exact h.1
        refine ⟨_, Or.inr rfl, ?_⟩
        rw [matchesUrlExprAt.eq_def]; dsimp only
        refine ⟨hbase, ?_⟩
        rw [matches_refWithBase_iff true uts base 8 "" .relWithFrag (by decide)]
        exact (matches_relWithFrag_iff true uts base (fun _ => hbase) _).mpr ⟨rel, rfl⟩

/-- `AcceptsUrlSpec false` (unmodified `#url-writing` grammar AST omitting `base ≠ null`) holds iff
    there exists a `ValidURLDerivation_unmodified` rendering verbatim to `input`. -/
theorem acceptsUrlSpec_false_iff_exists_derivation (uts : UTS46) (base : Option URLRecord)
    (input : String) :
    AcceptsUrlSpec false uts base input ↔
      ∃ d : ValidURLDerivation_unmodified uts base, renderURLGrammar_unmodified d = input := by
  unfold AcceptsUrlSpec urlGrammarRule
  dsimp only [UrlNonterminal.rank]
  rw [matches_alt_iff]
  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, rfl | rfl, he⟩
    · rw [matches_ref_iff false uts base 8 "" .absWithFrag (by decide), matches_absWithFrag_iff] at he
      obtain ⟨abs, f?, rfl⟩ := he
      exact ⟨.absolute abs f?, rfl⟩
    · rw [matches_refWithBase_iff false uts base 8 "" .relWithFrag (by decide)] at he
      obtain ⟨rel, rfl⟩ := (matches_relWithFrag_iff false uts base (fun h => by cases h) input).mp he
      exact ⟨.relative rel, rfl⟩
  · rintro ⟨d, rfl⟩
    cases d with
    | absolute abs f? =>
        refine ⟨.ref .absWithFrag, Or.inl rfl, ?_⟩
        rw [matches_ref_iff false uts base 8 "" .absWithFrag (by decide), matches_absWithFrag_iff]
        exact ⟨abs, f?, rfl⟩
    | relative rel =>
        refine ⟨_, Or.inr rfl, ?_⟩
        rw [matches_refWithBase_iff false uts base 8 "" .relWithFrag (by decide)]
        exact (matches_relWithFrag_iff false uts base (fun h => by cases h) _).mpr ⟨rel, rfl⟩

/-- End-to-end equivalence directly between `basicURLParserWithSpec` (`URL.Spec.UrlParser`) and
    `AcceptsUrlSpec true` (`URL.Spec.UrlWriting`). -/
theorem basicURLParserWithSpec_patched_zero_errors_iff_acceptsUrlSpec
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b) :
    (∃ u, basicURLParserWithSpec hostParser_patched uts utf8QueryEncoder enc input base = ⟨some u, []⟩) ↔
      AcceptsUrlSpec true uts base input := by
  rw [basicURLParserWithSpec_patched_zero_errors_iff uts enc input base hbase]
  exact (acceptsUrlSpec_true_iff_exists_derivation uts base input).symm

end URL
