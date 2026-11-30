import URL.Proofs.Equiv

namespace URL

/-! ## Section 6: Direct `URLSpecTree` Linkage (Zero Spec/Proof Drift) -/

private theorem string_ext_list {a b : String} (h : a.toList = b.toList) : a = b :=
  String.ext h

private theorem beq_false_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false :=
  Bool.eq_false_iff.mpr (fun heq => h (eq_of_beq heq))

private theorem validURLPathSegment_no_slash (s : ValidURLPathSegment) :
    ∀ c ∈ s.renderList, c ≠ '/' := by
  intro c hc hEq
  subst hEq
  have hmem : ∃ u ∈ s.units, '/' ∈ u.renderList := by
    simpa [ValidURLUnits.renderList, renderURLUnitsList, List.mem_flatMap] using hc
  rcases hmem with ⟨u, hu, hcu⟩
  have hv := s.valid u hu
  cases u with
  | cp x =>
      simp only [URLUnit.renderList, List.mem_singleton] at hcu
      subst hcu
      simp [URLUnit.valid] at hv
  | pct h1 h2 =>
      simp only [URLUnit.renderList, List.mem_cons, List.not_mem_nil, or_false] at hcu
      simp only [URLUnit.valid, Bool.and_eq_true] at hv
      rcases hcu with h | rfl | rfl
      · cases h
      · simp [isASCIIHexDigit] at hv
      · simp [isASCIIHexDigit] at hv

private theorem optSome_heq {uts : UTS46} {base : Option URLRecord} {e : URLGExpr}
    {s1 s2 : String} {d1 : URLSpecExprTree uts base e s1} {d2 : URLSpecExprTree uts base e s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.optSome d1) (URLSpecExprTree.optSome d2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem noneCase_heq {uts : UTS46} {base : Option URLRecord} {s1 s2 : String}
    (h : s1 = s2) :
    HEq (@URLTrailingSpec.noneCase uts base s1) (@URLTrailingSpec.noneCase uts base s2) := by
  subst h; rfl

private theorem seq_expr_heq {uts : UTS46} {base : Option URLRecord} {items : List URLGExpr}
    {s1 s2 : String} {d1 : URLSpecSeqTree uts base items s1} {d2 : URLSpecSeqTree uts base items s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.seq d1) (URLSpecExprTree.seq d2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem alt_expr_heq {uts : UTS46} {base : Option URLRecord}
    {alts : List URLGExpr} {e : URLGExpr} {he1 he2 : e ∈ alts}
    {s1 s2 : String} {d1 : URLSpecExprTree uts base e s1} {d2 : URLSpecExprTree uts base e s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (@URLSpecExprTree.alt uts base alts e he1 s1 d1)
        (@URLSpecExprTree.alt uts base alts e he2 s2 d2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem notDoubleSlash_heq {uts : UTS46} {base : Option URLRecord} {nt : URLNT}
    {s1 s2 : String} {d1 : URLSpecTree uts base nt s1} {d2 : URLSpecTree uts base nt s2}
    {h1 : !s1.startsWith "//" = true} {h2 : !s2.startsWith "//" = true}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.notDoubleSlash d1 h1) (URLSpecExprTree.notDoubleSlash d2 h2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem notSlash_heq {uts : UTS46} {base : Option URLRecord} {e : URLGExpr}
    {s1 s2 : String} {d1 : URLSpecExprTree uts base e s1} {d2 : URLSpecExprTree uts base e s2}
    {h1 : !s1.startsWith "/" = true} {h2 : !s2.startsWith "/" = true}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.notSlash d1 h1) (URLSpecExprTree.notSlash d2 h2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem notSchemeColon_heq {uts : UTS46} {base : Option URLRecord} {nt : URLNT}
    {s1 s2 : String} {d1 : URLSpecTree uts base nt s1} {d2 : URLSpecTree uts base nt s2}
    {h1 : scanSchemePrefixList s1.toList = none} {h2 : scanSchemePrefixList s2.toList = none}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.notSchemeColon d1 h1) (URLSpecExprTree.notSchemeColon d2 h2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem ifBaseOpaqueTrue_heq {uts : UTS46} {base : Option URLRecord}
    {tE eE : URLGExpr} {h1 h2 : ∃ b, base = some b ∧ b.opaquePath = true}
    {s1 s2 : String} {d1 : URLSpecExprTree uts base tE s1} {d2 : URLSpecExprTree uts base tE s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.ifBaseOpaqueTrue h1 d1 : URLSpecExprTree uts base (.ifBaseOpaquePath tE eE) s1)
        (URLSpecExprTree.ifBaseOpaqueTrue h2 d2 : URLSpecExprTree uts base (.ifBaseOpaquePath tE eE) s2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem ifBaseOpaqueFalse_heq {uts : UTS46} {base : Option URLRecord}
    {tE eE : URLGExpr} {h1 h2 : ∀ b, base = some b → b.opaquePath = false}
    {s1 s2 : String} {d1 : URLSpecExprTree uts base eE s1} {d2 : URLSpecExprTree uts base eE s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.ifBaseOpaqueFalse h1 d1 : URLSpecExprTree uts base (.ifBaseOpaquePath tE eE) s1)
        (URLSpecExprTree.ifBaseOpaqueFalse h2 d2 : URLSpecExprTree uts base (.ifBaseOpaquePath tE eE) s2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem switchSpecial_heq {uts : UTS46} {base : Option URLRecord}
    {sp f o : URLGExpr} {h1 h2 : ∃ b, base = some b ∧ b.isSpecial = true ∧ b.scheme ≠ "file"}
    {s1 s2 : String} {d1 : URLSpecExprTree uts base sp s1} {d2 : URLSpecExprTree uts base sp s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.switchSpecial h1 d1 : URLSpecExprTree uts base (.switchOnBaseScheme sp f o) s1)
        (URLSpecExprTree.switchSpecial h2 d2 : URLSpecExprTree uts base (.switchOnBaseScheme sp f o) s2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem switchFile_heq {uts : UTS46} {base : Option URLRecord}
    {sp f o : URLGExpr} {h1 h2 : ∃ b, base = some b ∧ b.scheme = "file"}
    {s1 s2 : String} {d1 : URLSpecExprTree uts base f s1} {d2 : URLSpecExprTree uts base f s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.switchFile h1 d1 : URLSpecExprTree uts base (.switchOnBaseScheme sp f o) s1)
        (URLSpecExprTree.switchFile h2 d2 : URLSpecExprTree uts base (.switchOnBaseScheme sp f o) s2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem switchOther_heq {uts : UTS46} {base : Option URLRecord}
    {sp f o : URLGExpr} {h1 h2 : ∃ b, base = some b ∧ b.isSpecial = false}
    {s1 s2 : String} {d1 : URLSpecExprTree uts base o s1} {d2 : URLSpecExprTree uts base o s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.switchOther h1 d1 : URLSpecExprTree uts base (.switchOnBaseScheme sp f o) s1)
        (URLSpecExprTree.switchOther h2 d2 : URLSpecExprTree uts base (.switchOnBaseScheme sp f o) s2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem whenNonNullBase_heq {uts : UTS46} {base : Option URLRecord}
    {inner : URLGExpr} {h1 h2 : base.isSome = true}
    {s1 s2 : String} {d1 : URLSpecExprTree uts base inner s1} {d2 : URLSpecExprTree uts base inner s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.whenNonNullBase h1 d1 : URLSpecExprTree uts base (.whenNonNullBase inner) s1)
        (URLSpecExprTree.whenNonNullBase h2 d2 : URLSpecExprTree uts base (.whenNonNullBase inner) s2) := by
  subst hs; cases eq_of_heq hd; rfl

private abbrev expectedURLRule (nt : URLNT) : URLRuleDef :=
  match urlWritingRules with
  | r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: r6 :: r7 :: r8 :: r9 ::
    r10 :: r11 :: r12 :: r13 :: r14 :: r15 :: r16 :: r17 :: r18 :: r19 :: _ =>
      match nt with
      | .validURLString => r0
      | .absoluteURLWithFragmentString => r1
      | .absoluteURLString => r2
      | .urlSchemeString => r3
      | .relativeURLWithFragmentString => r4
      | .relativeURLString => r5
      | .schemeRelativeSpecialURLString => r6
      | .urlPortString => r7
      | .schemeRelativeURLString => r8
      | .opaqueHostAndPortString => r9
      | .schemeRelativeFileURLString => r10
      | .pathAbsoluteURLString => r11
      | .pathAbsoluteNonAuthorityURLString => r12
      | .pathRelativeURLString => r13
      | .pathRelativeSchemeLessURLString => r14
      | .opaquePathURLString => r15
      | .urlPathSegmentString => r16
      | .urlQueryString => r17
      | .urlFragmentString => r18
      | .urlUnits => r19
  | _ => { nt := nt, dfnAttrs := "", dfnText := "", verb := "", rhs := .urlUnitsDef }

private theorem expectedURLRule_nt (nt : URLNT) : (expectedURLRule nt).nt = nt := by
  cases nt <;> rfl

private theorem expectedURLRule_mem (nt : URLNT) : expectedURLRule nt ∈ urlWritingRules := by
  cases nt <;>
    exact by
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

private theorem urlRule_eq_expected {r : URLRuleDef} (hmem : r ∈ urlWritingRules) :
    r = expectedURLRule r.nt := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | n + 20 => dsimp [urlWritingRules] at hi; omega

private structure RuleView (uts : UTS46) (base : Option URLRecord) (nt : URLNT) (s : String) where
  sBody : String
  hbody : URLSpecExprTree uts base (expectedURLRule nt).rhs sBody
  htail : URLTrailingSpec uts base (expectedURLRule nt).sharedTrailingOpt sBody s

private def viewRule {uts : UTS46} {base : Option URLRecord} {nt : URLNT} {s : String}
    (t : URLSpecTree uts base nt s) : RuleView uts base nt s :=
  match t with
  | @URLSpecTree.rule _ _ r hmem sBody s hbody htail =>
      let hrule : r = expectedURLRule r.nt := urlRule_eq_expected hmem
      ⟨sBody, hrule ▸ hbody, hrule ▸ htail⟩

private def castSpecTree {uts : UTS46} {base : Option URLRecord} {nt1 nt2 : URLNT} {s : String}
    (h : nt1 = nt2) (t : URLSpecTree uts base nt1 s) : URLSpecTree uts base nt2 s :=
  h ▸ t

private theorem castSpecTree_heq {uts : UTS46} {base : Option URLRecord} {nt1 nt2 : URLNT} {s : String}
    (h : nt1 = nt2) (t : URLSpecTree uts base nt1 s) : HEq (castSpecTree h t) t := by
  subst h; rfl

private theorem eqRec_heq' {α : Sort u} {P : α → Sort v} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h; rfl

private def mkSpecRule {uts : UTS46} {base : Option URLRecord}
    (nt : URLNT) {sBody s : String}
    (hbody : URLSpecExprTree uts base (expectedURLRule nt).rhs sBody)
    (htail : URLTrailingSpec uts base (expectedURLRule nt).sharedTrailingOpt sBody s) :
    URLSpecTree uts base nt s :=
  castSpecTree (expectedURLRule_nt nt)
    (URLSpecTree.rule (expectedURLRule nt) (expectedURLRule_mem nt) hbody htail)

private theorem rule_heq_subst {uts : UTS46} {base : Option URLRecord}
    (r r' : URLRuleDef) (hr : r = r') (hmem : r ∈ urlWritingRules) (hmem' : r' ∈ urlWritingRules)
    {sBody s : String}
    (hbody : URLSpecExprTree uts base r.rhs sBody)
    (htail : URLTrailingSpec uts base r.sharedTrailingOpt sBody s) :
    HEq
      (URLSpecTree.rule r' hmem' (hr ▸ hbody) (hr ▸ htail))
      (URLSpecTree.rule r hmem hbody htail) := by
  subst hr; rfl

private theorem mkSpecRule_viewRule {uts : UTS46} {base : Option URLRecord}
    {nt : URLNT} {s : String} (t : URLSpecTree uts base nt s) :
    mkSpecRule nt (viewRule t).hbody (viewRule t).htail = t := by
  cases t with
  | rule r hmem hbody htail =>
      dsimp only [viewRule, mkSpecRule]
      apply eq_of_heq
      refine (castSpecTree_heq (expectedURLRule_nt r.nt) _).trans ?_
      exact rule_heq_subst r (expectedURLRule r.nt) (urlRule_eq_expected hmem)
        hmem (expectedURLRule_mem r.nt) hbody htail

private theorem mkSpecRule_congr {uts : UTS46} {base : Option URLRecord} {nt : URLNT}
    {sBody1 sBody2 s1 s2 : String}
    {b1 : URLSpecExprTree uts base (expectedURLRule nt).rhs sBody1}
    {b2 : URLSpecExprTree uts base (expectedURLRule nt).rhs sBody2}
    {t1 : URLTrailingSpec uts base (expectedURLRule nt).sharedTrailingOpt sBody1 s1}
    {t2 : URLTrailingSpec uts base (expectedURLRule nt).sharedTrailingOpt sBody2 s2}
    (hsb : sBody1 = sBody2) (hss : s1 = s2) (hb : HEq b1 b2) (ht : HEq t1 t2) :
    HEq (mkSpecRule nt b1 t1) (mkSpecRule nt b2 t2) := by
  subst hsb; subst hss
  cases eq_of_heq hb; cases eq_of_heq ht
  rfl

private theorem mkSpecRule_of_viewRule {uts : UTS46} {base : Option URLRecord}
    {nt : URLNT} {s sBody : String}
    {hb : URLSpecExprTree uts base (expectedURLRule nt).rhs sBody}
    {ht : URLTrailingSpec uts base (expectedURLRule nt).sharedTrailingOpt sBody s}
    {t : URLSpecTree uts base nt s} (hvr : viewRule t = ⟨sBody, hb, ht⟩) :
    mkSpecRule nt hb ht = t := by
  have hm := mkSpecRule_viewRule t
  rw [hvr] at hm
  exact hm

private def unwrapNT {uts : UTS46} {base : Option URLRecord} {target : URLNT} {s : String} :
    URLSpecExprTree uts base (.nt target) s → URLSpecTree uts base target s
  | .nt d => d

@[simp] private theorem unwrapNT_nt {uts : UTS46} {base : Option URLRecord} {target : URLNT} {s : String}
    (d : URLSpecTree uts base target s) : unwrapNT (.nt d) = d := rfl

private def unwrapWhenNonNullBase {uts : UTS46} {base : Option URLRecord}
    {inner : URLGExpr} {s : String} :
    URLSpecExprTree uts base (.whenNonNullBase inner) s →
      PProd (base.isSome = true) (URLSpecExprTree uts base inner s)
  | .whenNonNullBase hb d => ⟨hb, d⟩

@[simp] private theorem unwrapWhenNonNullBase_mk {uts : UTS46} {base : Option URLRecord}
    {inner : URLGExpr} {s : String} (hb : base.isSome = true) (d : URLSpecExprTree uts base inner s) :
    unwrapWhenNonNullBase (.whenNonNullBase hb d) = ⟨hb, d⟩ := rfl

private def unwrapSeq {uts : UTS46} {base : Option URLRecord}
    {items : List URLGExpr} {s : String} :
    URLSpecExprTree uts base (.seq items) s → URLSpecSeqTree uts base items s
  | .seq d => d

@[simp] private theorem unwrapSeq_seq {uts : UTS46} {base : Option URLRecord}
    {items : List URLGExpr} {s : String} (d : URLSpecSeqTree uts base items s) :
    unwrapSeq (.seq d) = d := rfl

private def unwrapHostNT {uts : UTS46} {base : Option URLRecord}
    {target : HostNT} {s : String} :
    URLSpecExprTree uts base (.hostNT target) s → HostSpecTree uts target s
  | .hostNT d => d

@[simp] private theorem unwrapHostNT_hostNT {uts : UTS46} {base : Option URLRecord}
    {target : HostNT} {s : String} (d : HostSpecTree uts target s) :
    unwrapHostNT (@URLSpecExprTree.hostNT uts base target s d) = d := rfl

private structure Seq2View (uts : UTS46) (base : Option URLRecord)
    (e1 e2 : URLGExpr) (s : String) where
  s1 : String
  s2 : String
  d1 : URLSpecExprTree uts base e1 s1
  d2 : URLSpecExprTree uts base e2 s2
  hs : s = s1 ++ (s2 ++ "")

private def viewSeq2 {uts : UTS46} {base : Option URLRecord}
    {e1 e2 : URLGExpr} {s : String} (t : URLSpecSeqTree uts base [e1, e2] s) :
    Seq2View uts base e1 e2 s :=
  match t with
  | .cons d1 r1 =>
      match r1 with
      | .cons d2 r2 =>
          match r2 with
          | .nil => ⟨_, _, d1, d2, rfl⟩

private theorem viewSeq2_congr {uts : UTS46} {base : Option URLRecord}
    {e1 e2 : URLGExpr} {s : String} (t : URLSpecSeqTree uts base [e1, e2] s)
    {s1' s2' : String}
    {d1' : URLSpecExprTree uts base e1 s1'}
    {d2' : URLSpecExprTree uts base e2 s2'}
    (h1 : HEq d1' (viewSeq2 t).d1) (h2 : HEq d2' (viewSeq2 t).d2)
    (hs1 : s1' = (viewSeq2 t).s1) (hs2 : s2' = (viewSeq2 t).s2) :
    HEq (URLSpecSeqTree.cons d1' (.cons d2' .nil)) t := by
  cases t with
  | cons d1 r1 =>
    cases r1 with
    | cons d2 r2 =>
      cases r2 with
      | nil =>
        dsimp only [viewSeq2] at hs1 hs2 h1 h2
        subst hs1; subst hs2
        cases eq_of_heq h1; cases eq_of_heq h2
        rfl

private structure Seq3View (uts : UTS46) (base : Option URLRecord)
    (e1 e2 e3 : URLGExpr) (s : String) where
  s1 : String
  s2 : String
  s3 : String
  d1 : URLSpecExprTree uts base e1 s1
  d2 : URLSpecExprTree uts base e2 s2
  d3 : URLSpecExprTree uts base e3 s3
  hs : s = s1 ++ (s2 ++ (s3 ++ ""))

private def viewSeq3 {uts : UTS46} {base : Option URLRecord}
    {e1 e2 e3 : URLGExpr} {s : String} (t : URLSpecSeqTree uts base [e1, e2, e3] s) :
    Seq3View uts base e1 e2 e3 s :=
  match t with
  | .cons d1 r1 =>
      match r1 with
      | .cons d2 r2 =>
          match r2 with
          | .cons d3 r3 =>
              match r3 with
              | .nil => ⟨_, _, _, d1, d2, d3, rfl⟩

private theorem viewSeq3_congr {uts : UTS46} {base : Option URLRecord}
    {e1 e2 e3 : URLGExpr} {s : String} (t : URLSpecSeqTree uts base [e1, e2, e3] s)
    {s1' s2' s3' : String}
    {d1' : URLSpecExprTree uts base e1 s1'}
    {d2' : URLSpecExprTree uts base e2 s2'}
    {d3' : URLSpecExprTree uts base e3 s3'}
    (h1 : HEq d1' (viewSeq3 t).d1) (h2 : HEq d2' (viewSeq3 t).d2) (h3 : HEq d3' (viewSeq3 t).d3)
    (hs1 : s1' = (viewSeq3 t).s1) (hs2 : s2' = (viewSeq3 t).s2) (hs3 : s3' = (viewSeq3 t).s3) :
    HEq (URLSpecSeqTree.cons d1' (.cons d2' (.cons d3' .nil))) t := by
  cases t with
  | cons d1 r1 =>
    cases r1 with
    | cons d2 r2 =>
      cases r2 with
      | cons d3 r3 =>
        cases r3 with
        | nil =>
          dsimp only [viewSeq3] at hs1 hs2 hs3 h1 h2 h3
          subst hs1; subst hs2; subst hs3
          cases eq_of_heq h1; cases eq_of_heq h2; cases eq_of_heq h3
          rfl

private structure Seq4View (uts : UTS46) (base : Option URLRecord)
    (e1 e2 e3 e4 : URLGExpr) (s : String) where
  s1 : String
  s2 : String
  s3 : String
  s4 : String
  d1 : URLSpecExprTree uts base e1 s1
  d2 : URLSpecExprTree uts base e2 s2
  d3 : URLSpecExprTree uts base e3 s3
  d4 : URLSpecExprTree uts base e4 s4
  hs : s = s1 ++ (s2 ++ (s3 ++ (s4 ++ "")))

private def viewSeq4 {uts : UTS46} {base : Option URLRecord}
    {e1 e2 e3 e4 : URLGExpr} {s : String} (t : URLSpecSeqTree uts base [e1, e2, e3, e4] s) :
    Seq4View uts base e1 e2 e3 e4 s :=
  match t with
  | .cons d1 r1 =>
      match r1 with
      | .cons d2 r2 =>
          match r2 with
          | .cons d3 r3 =>
              match r3 with
              | .cons d4 r4 =>
                  match r4 with
                  | .nil => ⟨_, _, _, _, d1, d2, d3, d4, rfl⟩

private theorem viewSeq4_congr {uts : UTS46} {base : Option URLRecord}
    {e1 e2 e3 e4 : URLGExpr} {s : String} (t : URLSpecSeqTree uts base [e1, e2, e3, e4] s)
    {s1' s2' s3' s4' : String}
    {d1' : URLSpecExprTree uts base e1 s1'}
    {d2' : URLSpecExprTree uts base e2 s2'}
    {d3' : URLSpecExprTree uts base e3 s3'}
    {d4' : URLSpecExprTree uts base e4 s4'}
    (h1 : HEq d1' (viewSeq4 t).d1) (h2 : HEq d2' (viewSeq4 t).d2)
    (h3 : HEq d3' (viewSeq4 t).d3) (h4 : HEq d4' (viewSeq4 t).d4)
    (hs1 : s1' = (viewSeq4 t).s1) (hs2 : s2' = (viewSeq4 t).s2)
    (hs3 : s3' = (viewSeq4 t).s3) (hs4 : s4' = (viewSeq4 t).s4) :
    HEq (URLSpecSeqTree.cons d1' (.cons d2' (.cons d3' (.cons d4' .nil)))) t := by
  cases t with
  | cons d1 r1 =>
    cases r1 with
    | cons d2 r2 =>
      cases r2 with
      | cons d3 r3 =>
        cases r3 with
        | cons d4 r4 =>
          cases r4 with
          | nil =>
            dsimp only [viewSeq4] at hs1 hs2 hs3 hs4 h1 h2 h3 h4
            subst hs1; subst hs2; subst hs3; subst hs4
            cases eq_of_heq h1; cases eq_of_heq h2; cases eq_of_heq h3; cases eq_of_heq h4
            rfl

private theorem host_to_hostSpecTree_inv' (uts : UTS46) {s : String}
    (t : HostSpecTree uts .validHostString s) :
    HEq (host_to_hostSpecTree uts (hostSpecTree_to_host uts t)) t := by
  cases t with
  | hostDomain d => cases d with | domainStr d' => cases d' with | domainSteps _ _ => rfl
  | hostIPv4 d => cases d with | ipv4Addr _ => rfl
  | hostIPv6 d => cases d with | ipv6Addr _ => rfl

private theorem opaque_to_hostSpecTree_inv' (uts : UTS46) {s : String}
    (t : HostSpecTree uts .validOpaqueHostString s) :
    HEq (opaque_to_hostSpecTree uts (hostSpecTree_to_opaque t)) t := by
  cases t with
  | opaqueUnits _ _ _ => rfl
  | opaqueIPv6 d => cases d with | ipv6Addr _ => rfl

/-! ### Spec-faithful canonical rendering (matching `URLSpecTree` concatenation) -/

private def specRenderOptPair (sep : Char) {α : Type} (f : α → String) : Option α → String
  | none => ""
  | some x => String.singleton sep ++ f x

private def specRenderOpt {α : Type} (f : α → String) : Option α → String
  | none => ""
  | some x => f x

private def specRenderPort (p : ValidURLPort) : String :=
  if p.raw == "" then "" else p.raw

private def specRenderPathAbs (p : ValidPathAbsolute) : String :=
  String.singleton urlGrammarSpec.pathSep ++
    (String.intercalate (String.singleton urlGrammarSpec.pathSep) (p.segs.map (·.render)) ++ "")

private def specRenderPathRel (p : ValidPathRelative) : String :=
  String.intercalate (String.singleton urlGrammarSpec.pathSep) (p.segs.map (·.render))

private def specRenderSchemeRelSpecial {uts : UTS46} (d : ValidSchemeRelativeSpecial uts) : String :=
  urlGrammarSpec.authorityPrefix ++
    (renderHost d.host ++
      (specRenderOptPair ':' specRenderPort d.port? ++
        (specRenderOpt specRenderPathAbs d.path? ++ "")))

private def specRenderOpaqueHostAndPort : ValidOpaqueHostAndPort → String
  | .empty => ""
  | .hostPort oh p? => renderOpaqueHost oh ++ (specRenderOptPair ':' specRenderPort p? ++ "")

private def specRenderSchemeRel (d : ValidSchemeRelative) : String :=
  urlGrammarSpec.authorityPrefix ++
    (specRenderOpaqueHostAndPort d.auth ++ (specRenderOpt specRenderPathAbs d.path? ++ ""))

private def specRenderSchemeRelFile {uts : UTS46} (d : ValidSchemeRelativeFile uts) : String :=
  urlGrammarSpec.authorityPrefix ++
    ((match d.body with
      | .empty => ""
      | .hostAndPath h p? => renderHost h ++ (specRenderOpt specRenderPathAbs p? ++ "")
      | .pathOnly p => specRenderPathAbs p) ++ "")

private def specRenderAbsBody {uts : UTS46} : ValidAbsoluteURL uts → String
  | .special s _ body _ =>
      s.raw ++ (String.singleton urlGrammarSpec.schemeSep ++ (specRenderSchemeRelSpecial body ++ ""))
  | .file s _ body _ =>
      s.raw ++ (String.singleton urlGrammarSpec.schemeSep ++ (specRenderSchemeRelFile body ++ ""))
  | .nonSpecial s _ body _ =>
      s.raw ++
        (String.singleton urlGrammarSpec.schemeSep ++
          ((match body with
            | .schemeRelative sr => specRenderSchemeRel sr
            | .pathAbsoluteNonAuth pa => specRenderPathAbs pa.path
            | .opaquePath op => op.body.render) ++ ""))

private def specRenderAbs {uts : UTS46} (d : ValidAbsoluteURL uts) : String :=
  let baseStr := specRenderAbsBody d
  match d with
  | .special _ _ _ q? | .file _ _ _ q? | .nonSpecial _ _ _ q? =>
      match q? with
      | none => baseStr
      | some q => baseStr ++ String.singleton urlGrammarSpec.queryPrefix ++ q.render

private def specRenderRelBody {uts : UTS46} {base : Option URLRecord} :
    ValidRelativeBody uts base → String
  | .pathAbsoluteNonAuth pa => specRenderPathAbs pa.path
  | .pathRelativeSchemeLess pr => specRenderPathRel pr.path
  | .schemeRelativeSpecial _ _ _ b => specRenderSchemeRelSpecial b
  | .schemeRelativeFile _ _ _ b => specRenderSchemeRelFile b
  | .schemeRelative _ _ _ b => specRenderSchemeRel b

private def specRenderRelWithFrag {uts : UTS46} {base : Option URLRecord} :
    ValidRelativeURLWithFragment urlGrammarSpec.requireBaseForRelative uts base → String
  | .opaqueBaseFrag _ _ _ frag => String.singleton urlGrammarSpec.fragPrefix ++ (frag.render ++ "")
  | .nonOpaque _ body q? f? =>
      let b :=
        match q? with
        | none => specRenderRelBody body
        | some q => specRenderRelBody body ++ String.singleton urlGrammarSpec.queryPrefix ++ q.render
      b ++ (specRenderOptPair urlGrammarSpec.fragPrefix (·.render) f? ++ "")

private def specRenderURL {uts : UTS46} {base : Option URLRecord} :
    ValidURLDerivation uts base → String
  | .absolute abs f? => specRenderAbs abs ++ (specRenderOptPair urlGrammarSpec.fragPrefix (·.render) f? ++ "")
  | .relative rel => specRenderRelWithFrag rel

private theorem specRenderPort_eq (p : ValidURLPort) : specRenderPort p = p.raw := by
  unfold specRenderPort
  split
  · next he => exact (beq_iff_eq.mp he).symm
  · rfl

private theorem list_intercalate_char_render (sep : Char) (segs : List ValidURLPathSegment) :
    (String.intercalate (String.singleton sep) (segs.map (·.render))).toList =
      List.intercalate [sep] (segs.map (·.renderList)) := by
  rw [String.toList_intercalate]
  simp only [String.toList_singleton, List.map_map]
  congr 1
  apply List.map_congr_left
  intro seg _
  simp [ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits]

private theorem specRenderPathAbs_eq (p : ValidPathAbsolute) : specRenderPathAbs p = p.render := by
  apply string_ext_list
  simp only [specRenderPathAbs, ValidPathAbsolute.render, ValidPathAbsolute.renderList,
    String.toList_append, String.toList_empty, List.append_nil,
    String.toList_singleton, String.toList_ofList, list_intercalate_char_render]
  rfl

private theorem specRenderPathRel_eq (p : ValidPathRelative) : specRenderPathRel p = p.render := by
  apply string_ext_list
  simp only [specRenderPathRel, ValidPathRelative.render, ValidPathRelative.renderList,
    String.toList_ofList, list_intercalate_char_render]

private theorem specRenderOptPair_port (p? : Option ValidURLPort) :
    specRenderOptPair ':' specRenderPort p? = (p?.map (fun p => ":" ++ p.raw) |>.getD "") := by
  cases p? with
  | none => rfl
  | some p => simp [specRenderOptPair, specRenderPort_eq]

private theorem specRenderOpt_pathAbs (p? : Option ValidPathAbsolute) :
    specRenderOpt specRenderPathAbs p? = (p?.map (·.render) |>.getD "") := by
  cases p? with
  | none => rfl
  | some p => simp [specRenderOpt, specRenderPathAbs_eq]

private theorem specRenderSchemeRelSpecial_eq {uts : UTS46} (d : ValidSchemeRelativeSpecial uts) :
    specRenderSchemeRelSpecial d = d.render := by
  simp only [specRenderSchemeRelSpecial, ValidSchemeRelativeSpecial.render,
    specRenderOptPair_port, specRenderOpt_pathAbs, String.append_empty, String.append_assoc]

private theorem specRenderOpaqueHostAndPort_eq (d : ValidOpaqueHostAndPort) :
    specRenderOpaqueHostAndPort d = d.render := by
  cases d with
  | empty => rfl
  | hostPort oh p? =>
      simp only [specRenderOpaqueHostAndPort, ValidOpaqueHostAndPort.render,
        specRenderOptPair_port, String.append_empty]

private theorem specRenderSchemeRel_eq (d : ValidSchemeRelative) :
    specRenderSchemeRel d = d.render := by
  simp only [specRenderSchemeRel, ValidSchemeRelative.render,
    specRenderOpaqueHostAndPort_eq, specRenderOpt_pathAbs, String.append_empty, String.append_assoc]

private theorem specRenderSchemeRelFile_eq {uts : UTS46} (d : ValidSchemeRelativeFile uts) :
    specRenderSchemeRelFile d = d.render := by
  cases hb : d.body <;>
    simp only [specRenderSchemeRelFile, ValidSchemeRelativeFile.render, hb,
      specRenderOpt_pathAbs, specRenderPathAbs_eq, String.append_empty]

private theorem specRenderAbs_eq {uts : UTS46} (d : ValidAbsoluteURL uts) :
    specRenderAbs d = d.render := by
  cases d with
  | special s hsp body q? =>
      simp only [specRenderAbs, specRenderAbsBody, ValidAbsoluteURL.render,
        specRenderSchemeRelSpecial_eq, String.append_empty, String.append_assoc]
      cases q? <;> simp
  | file s hf body q? =>
      simp only [specRenderAbs, specRenderAbsBody, ValidAbsoluteURL.render,
        specRenderSchemeRelFile_eq, String.append_empty, String.append_assoc]
      cases q? <;> simp
  | nonSpecial s hnsp body q? =>
      cases body <;>
        simp only [specRenderAbs, specRenderAbsBody, ValidAbsoluteURL.render,
          ValidNonSpecialBody.render, ValidPathAbsoluteNonAuthority.render,
          specRenderSchemeRel_eq, specRenderPathAbs_eq,
          ValidOpaquePath.render, String.append_empty, String.append_assoc] <;>
        (cases q? <;> simp)

private theorem specRenderURL_eq {uts : UTS46} {base : Option URLRecord}
    (d : ValidURLDerivation uts base) : specRenderURL d = renderURLGrammar d := by
  cases d with
  | absolute abs f? =>
      simp only [specRenderURL, renderURLGrammar, specRenderAbs_eq, specRenderOptPair,
        String.append_empty]
      cases f? <;> simp
  | relative rel =>
      have hfrag : String.singleton urlGrammarSpec.fragPrefix = "#" := rfl
      have hqry : String.singleton urlGrammarSpec.queryPrefix = "?" := rfl
      cases rel with
      | opaqueBaseFrag _ _ _ frag =>
          simp [specRenderURL, renderURLGrammar, specRenderRelWithFrag,
            ValidRelativeURLWithFragment.render, hfrag]
      | nonOpaque _ body q? f? =>
          have hrb : specRenderRelBody body = body.render := by
            cases body with
            | pathAbsoluteNonAuth pa => exact specRenderPathAbs_eq pa.path
            | pathRelativeSchemeLess pr => exact specRenderPathRel_eq pr.path
            | schemeRelativeSpecial _ _ _ b => exact specRenderSchemeRelSpecial_eq b
            | schemeRelativeFile _ _ _ b => exact specRenderSchemeRelFile_eq b
            | schemeRelative _ _ _ b => exact specRenderSchemeRel_eq b
          simp only [specRenderURL, renderURLGrammar, specRenderRelWithFrag,
            ValidRelativeURLWithFragment.render, hrb, specRenderOptPair,
            String.append_empty, hfrag, hqry, String.append_assoc]
          cases q? <;> cases f? <;> simp [String.append_assoc]

/-! ### Bottom-up conversion between `URLSpecTree` and `ValidURLDerivation` -/

private def urlUnitsExclList {uts : UTS46} {base : Option URLRecord} {excl : List Char} :
    {sBody : String} → URLSpecExprTree uts base (.urlUnitsExcluding 0 excl) sBody → List URLUnit
  | _, .urlUnitsExcl _ _ us _ _ => us

private theorem urlUnitsExclList_valid {uts : UTS46} {base : Option URLRecord} {excl : List Char} :
    {sBody : String} → (t : URLSpecExprTree uts base (.urlUnitsExcluding 0 excl) sBody) →
      ∀ u ∈ urlUnitsExclList t, u.valid (fun c => excl.contains c) = true
  | _, .urlUnitsExcl _ _ _ _ hvalid => hvalid

private theorem urlUnitsExclList_render {uts : UTS46} {base : Option URLRecord} {excl : List Char} :
    {sBody : String} → (t : URLSpecExprTree uts base (.urlUnitsExcluding 0 excl) sBody) →
      renderURLUnits (urlUnitsExclList t) = sBody
  | _, .urlUnitsExcl _ _ _ _ _ => rfl

private theorem urlUnitsExclList_spec {uts : UTS46} {base : Option URLRecord} {excl : List Char}
    {sBody : String} (t : URLSpecExprTree uts base (.urlUnitsExcluding 0 excl) sBody) :
    HEq
      (@URLSpecExprTree.urlUnitsExcl uts base 0 excl (urlUnitsExclList t) (Nat.zero_le _) (urlUnitsExclList_valid t))
      t := by
  cases t with
  | urlUnitsExcl _ _ _ _ _ => rfl

private def urlUnitsSpecToQuery {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlQueryString s) : ValidURLQuery :=
  ⟨urlUnitsExclList (viewRule t).hbody, fun u hu => by simpa using urlUnitsExclList_valid (viewRule t).hbody u hu⟩

private theorem urlUnitsSpecToQuery_units {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlQueryString s) :
    (urlUnitsSpecToQuery t).units = urlUnitsExclList (viewRule t).hbody := rfl

private def queryToUrlUnitsSpec (uts : UTS46) (base : Option URLRecord) (q : ValidURLQuery) :
    URLSpecTree uts base .urlQueryString q.render :=
  mkSpecRule .urlQueryString
    (.urlUnitsExcl 0 [] q.units (Nat.zero_le _) (fun u hu => q.valid u hu))
    (.noneCase _)

private theorem urlUnitsExcl_congr {uts : UTS46} {base : Option URLRecord}
    (n : Nat) (excl : List Char) {u1 u2 : List URLUnit}
    {hn1 : n ≤ u1.length} {hn2 : n ≤ u2.length}
    {hv1 : ∀ u ∈ u1, u.valid (fun c => excl.contains c) = true}
    {hv2 : ∀ u ∈ u2, u.valid (fun c => excl.contains c) = true}
    (hu : u1 = u2) :
    HEq (@URLSpecExprTree.urlUnitsExcl uts base n excl u1 hn1 hv1)
        (@URLSpecExprTree.urlUnitsExcl uts base n excl u2 hn2 hv2) := by
  subst hu; rfl

private theorem queryToUrlUnitsSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlQueryString s) :
    HEq (queryToUrlUnitsSpec uts base (urlUnitsSpecToQuery t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases ht with
    | noneCase =>
      have hu : (urlUnitsSpecToQuery t).units = urlUnitsExclList hb := by
        rw [urlUnitsSpecToQuery_units, hvr]
      have hrend : (urlUnitsSpecToQuery t).render = s := by
        simp only [ValidURLUnits.render, hu]
        exact urlUnitsExclList_render hb
      have hspec := urlUnitsExclList_spec hb
      have hbody : HEq
          (@URLSpecExprTree.urlUnitsExcl uts base 0 [] (urlUnitsSpecToQuery t).units
            (Nat.zero_le _) (fun u hu' => (urlUnitsSpecToQuery t).valid u hu')) hb :=
        (urlUnitsExcl_congr 0 [] hu).trans hspec
      dsimp only [queryToUrlUnitsSpec]
      refine (mkSpecRule_congr hrend hrend hbody (noneCase_heq hrend)).trans (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def urlUnitsSpecToFrag {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlFragmentString s) : ValidURLFragment :=
  ⟨urlUnitsExclList (viewRule t).hbody, fun u hu => by simpa using urlUnitsExclList_valid (viewRule t).hbody u hu⟩

private theorem urlUnitsSpecToFrag_units {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlFragmentString s) :
    (urlUnitsSpecToFrag t).units = urlUnitsExclList (viewRule t).hbody := rfl

private def fragToUrlUnitsSpec (uts : UTS46) (base : Option URLRecord) (f : ValidURLFragment) :
    URLSpecTree uts base .urlFragmentString f.render :=
  mkSpecRule .urlFragmentString
    (.urlUnitsExcl 0 [] f.units (Nat.zero_le _) (fun u hu => f.valid u hu))
    (.noneCase _)

private theorem fragToUrlUnitsSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlFragmentString s) :
    HEq (fragToUrlUnitsSpec uts base (urlUnitsSpecToFrag t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases ht with
    | noneCase =>
      have hu : (urlUnitsSpecToFrag t).units = urlUnitsExclList hb := by
        rw [urlUnitsSpecToFrag_units, hvr]
      have hrend : (urlUnitsSpecToFrag t).render = s := by
        simp only [ValidURLUnits.render, hu]
        exact urlUnitsExclList_render hb
      have hspec := urlUnitsExclList_spec hb
      have hbody : HEq
          (@URLSpecExprTree.urlUnitsExcl uts base 0 [] (urlUnitsSpecToFrag t).units
            (Nat.zero_le _) (fun u hu' => (urlUnitsSpecToFrag t).valid u hu')) hb :=
        (urlUnitsExcl_congr 0 [] hu).trans hspec
      dsimp only [fragToUrlUnitsSpec]
      refine (mkSpecRule_congr hrend hrend hbody (noneCase_heq hrend)).trans (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def urlPathSegSpecToSeg {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlPathSegmentString s) : ValidURLPathSegment :=
  match viewRule t with
  | ⟨_, .urlPathSeg seg, _⟩ => seg

private def segToUrlPathSegSpec (uts : UTS46) (base : Option URLRecord)
    (seg : ValidURLPathSegment) : URLSpecTree uts base .urlPathSegmentString seg.render :=
  mkSpecRule .urlPathSegmentString (.urlPathSeg seg) (.noneCase _)

private theorem segToUrlPathSegSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlPathSegmentString s) :
    HEq (segToUrlPathSegSpec uts base (urlPathSegSpecToSeg t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | urlPathSeg seg =>
      cases ht with
      | noneCase =>
        dsimp only [urlPathSegSpecToSeg, segToUrlPathSegSpec]
        rw [hvr]; dsimp only
        refine (mkSpecRule_congr rfl rfl HEq.rfl HEq.rfl).trans (by rw [mkSpecRule_of_viewRule hvr])

private theorem urlUnits_headNotSlash_of_not_startsWith {us : List URLUnit}
    (hn : !((renderURLUnits us).startsWith "/") = true) :
    us.head? ≠ some (.cp urlGrammarSpec.pathSep) := by
  intro hhead
  cases us with
  | nil => cases hhead
  | cons u rest =>
    cases u with
    | cp c =>
      simp only [List.head?_cons, Option.some.injEq, URLUnit.cp.injEq] at hhead
      subst hhead
      have hsw : (renderURLUnits (.cp urlGrammarSpec.pathSep :: rest)).startsWith "/" = true := by
        rw [String.startsWith_string_iff]
        refine ⟨renderURLUnitsList rest, ?_⟩
        simp only [renderURLUnits, renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
          String.toList_ofList]
        rfl
      rw [hsw] at hn; cases hn
    | pct _ _ => cases hhead

private theorem urlUnits_not_startsWith_of_headNotSlash {us : List URLUnit}
    (hhead : us.head? ≠ some (.cp urlGrammarSpec.pathSep)) :
    !((renderURLUnits us).startsWith "/") = true := by
  cases hsw : (renderURLUnits us).startsWith "/" with
  | false => rfl
  | true =>
    exfalso
    rw [String.startsWith_string_iff] at hsw
    cases us with
    | nil =>
      rcases hsw with ⟨t, ht⟩
      simp [renderURLUnits, renderURLUnitsList] at ht
    | cons u rest =>
      cases u with
      | cp c =>
        have hne : c ≠ '/' := fun he => by subst he; exact hhead rfl
        rcases hsw with ⟨t, ht⟩
        simp only [renderURLUnits, renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
          String.toList_ofList] at ht
        have hc0 : '/' = c := (List.cons.inj ht).1
        exact hne hc0.symm
      | pct _ _ =>
        rcases hsw with ⟨t, ht⟩
        simp only [renderURLUnits, renderURLUnitsList, List.flatMap_cons, URLUnit.renderList,
          String.toList_ofList] at ht
        cases (List.cons.inj ht).1

private def opaquePathSpecToOpaque {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .opaquePathURLString s) : ValidOpaquePath :=
  match viewRule t with
  | ⟨_, .headNotSlash (.urlUnitsExcl _ _ us _ hvalid) hn, _⟩ =>
      ⟨⟨us, hvalid⟩, by
        dsimp only [urlGrammarSpec]
        simp only [↓reduceIte]
        exact urlUnits_headNotSlash_of_not_startsWith hn⟩

private def opaqueToOpaquePathSpec (uts : UTS46) (base : Option URLRecord)
    (op : ValidOpaquePath) : URLSpecTree uts base .opaquePathURLString op.body.render :=
  mkSpecRule .opaquePathURLString
    (.headNotSlash
      (.urlUnitsExcl 0 urlGrammarSpec.opaquePathExcluded op.body.units (Nat.zero_le _) op.body.valid)
      (urlUnits_not_startsWith_of_headNotSlash (by
        have hh := op.headNotSlash
        dsimp only [urlGrammarSpec] at hh
        simp only [↓reduceIte] at hh
        exact hh)))
    (.noneCase _)

private theorem opaqueToOpaquePathSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .opaquePathURLString s) :
    HEq (opaqueToOpaquePathSpec uts base (opaquePathSpecToOpaque t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | headNotSlash d_in hn =>
      cases d_in with
      | urlUnitsExcl _ _ us _ hvalid =>
        cases ht with
        | noneCase =>
          dsimp only [opaquePathSpecToOpaque, opaqueToOpaquePathSpec]
          rw [hvr]; dsimp only
          exact (mkSpecRule_congr rfl rfl HEq.rfl HEq.rfl).trans (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def sepTreeToSegs {uts : UTS46} {base : Option URLRecord} :
    {parts : List String} → URLSpecSepTree uts base .urlPathSegmentString parts → List ValidURLPathSegment
  | _, .nil _ => []
  | _, .cons d drest => urlPathSegSpecToSeg d :: sepTreeToSegs drest

private theorem sepTreeToSegs_length {uts : UTS46} {base : Option URLRecord} :
    {parts : List String} → (t : URLSpecSepTree uts base .urlPathSegmentString parts) →
      (sepTreeToSegs t).length = parts.length
  | _, .nil _ => rfl
  | _, .cons _ drest => by simp [sepTreeToSegs, sepTreeToSegs_length drest]

private theorem urlPathSegSpecToSeg_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (d : URLSpecTree uts base .urlPathSegmentString s) : (urlPathSegSpecToSeg d).render = s := by
  cases hvr : viewRule d with
  | mk sBody hb ht =>
    cases hb with
    | urlPathSeg seg =>
      cases ht with
      | noneCase =>
        dsimp only [urlPathSegSpecToSeg]; rw [hvr]

private theorem sepTreeToSegs_render {uts : UTS46} {base : Option URLRecord} :
    {parts : List String} → (t : URLSpecSepTree uts base .urlPathSegmentString parts) →
      (sepTreeToSegs t).map (·.render) = parts
  | _, .nil _ => rfl
  | _, .cons d drest => by
      simp only [sepTreeToSegs, List.map_cons, urlPathSegSpecToSeg_render d, sepTreeToSegs_render drest]

private def segsToSepTree (uts : UTS46) (base : Option URLRecord) :
    (segs : List ValidURLPathSegment) → URLSpecSepTree uts base .urlPathSegmentString (segs.map (·.render))
  | [] => .nil .urlPathSegmentString
  | s :: rest => .cons (segToUrlPathSegSpec uts base s) (segsToSepTree uts base rest)

private theorem sepCons_heq {uts : UTS46} {base : Option URLRecord} {nt : URLNT}
    {s1 s2 : String} {r1 r2 : List String}
    {d1 : URLSpecTree uts base nt s1} {d2 : URLSpecTree uts base nt s2}
    {dr1 : URLSpecSepTree uts base nt r1} {dr2 : URLSpecSepTree uts base nt r2}
    (hs : s1 = s2) (hr : r1 = r2) (hd : HEq d1 d2) (hdr : HEq dr1 dr2) :
    HEq (URLSpecSepTree.cons d1 dr1) (URLSpecSepTree.cons d2 dr2) := by
  subst hs; subst hr; cases eq_of_heq hd; cases eq_of_heq hdr; rfl

private theorem segsToSepTree_inv {uts : UTS46} {base : Option URLRecord} :
    {parts : List String} → (t : URLSpecSepTree uts base .urlPathSegmentString parts) →
      HEq (segsToSepTree uts base (sepTreeToSegs t)) t
  | _, .nil _ => by dsimp only [sepTreeToSegs, segsToSepTree]; rfl
  | _, @URLSpecSepTree.cons _ _ _ s0 rest0 d drest => by
      dsimp only [sepTreeToSegs, segsToSepTree]
      exact sepCons_heq (urlPathSegSpecToSeg_render d) (sepTreeToSegs_render drest)
        (segToUrlPathSegSpec_inv d) (segsToSepTree_inv drest)

private def pathAbsSepToVal {uts : UTS46} {base : Option URLRecord} :
    {s : String} →
    URLSpecExprTree uts base
      (.sepByCount urlGrammarSpec.pathAbsoluteMinSegs .urlPathSegmentString urlGrammarSpec.pathSep "U+002F (/)") s →
    ValidPathAbsolute
  | _, .sepByCount _ _ _ _ _ hlen dsep =>
      ⟨sepTreeToSegs dsep, by rw [sepTreeToSegs_length]; exact hlen⟩

private def pathAbsSpecToPathAbs {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathAbsoluteURLString s) : ValidPathAbsolute :=
  pathAbsSepToVal (viewSeq2 (unwrapSeq (viewRule t).hbody)).d2

private theorem pathAbsSpecToPathAbs_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathAbsoluteURLString s) :
    specRenderPathAbs (pathAbsSpecToPathAbs t) = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | seq dseq =>
      cases hseq : viewSeq2 dseq with
      | mk s1 s2 d1 d2 hs =>
        have hr := (viewSeq2 dseq).hs
        rw [hseq] at hr; dsimp only at hr
        cases d1 with
        | charLit =>
          cases d2 with
          | sepByCount _ _ _ _ parts hlen dsep =>
            cases ht with
            | noneCase =>
              dsimp only [pathAbsSpecToPathAbs, specRenderPathAbs]
              rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; simp only [pathAbsSepToVal]
              rw [sepTreeToSegs_render dsep, ← hr]

private def pathAbsToSpec (uts : UTS46) (base : Option URLRecord) (p : ValidPathAbsolute) :
    URLSpecTree uts base .pathAbsoluteURLString (specRenderPathAbs p) :=
  mkSpecRule .pathAbsoluteURLString
    (.seq (.cons (.charLit urlGrammarSpec.pathSep "U+002F (/)")
      (.cons (.sepByCount urlGrammarSpec.pathAbsoluteMinSegs .urlPathSegmentString
          urlGrammarSpec.pathSep "U+002F (/)" (p.segs.map (·.render))
          (by simp [p.nonEmpty]) (segsToSepTree uts base p.segs))
        .nil)))
    (.noneCase _)

private theorem sepByCount_heq {uts : UTS46} {base : Option URLRecord}
    {n : Nat} {item : URLNT} {sep : Char} {desc : String}
    {p1 p2 : List String} {h1 : p1.length ≥ n} {h2 : p2.length ≥ n}
    {d1 : URLSpecSepTree uts base item p1} {d2 : URLSpecSepTree uts base item p2}
    (hp : p1 = p2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.sepByCount n item sep desc p1 h1 d1)
        (URLSpecExprTree.sepByCount n item sep desc p2 h2 d2) := by
  subst hp; cases eq_of_heq hd; rfl

private theorem pathAbsToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathAbsoluteURLString s) :
    HEq (pathAbsToSpec uts base (pathAbsSpecToPathAbs t)) t := by
  have hr := pathAbsSpecToPathAbs_render t
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | seq dseq =>
      cases hseq : viewSeq2 dseq with
      | mk s1 s2 d1 d2 hs =>
        have hr_seq := (viewSeq2 dseq).hs
        rw [hseq] at hr_seq; dsimp only at hr_seq
        cases d1 with
        | charLit =>
          cases d2 with
          | sepByCount _ _ _ _ parts hlen dsep =>
            cases ht with
            | noneCase =>
              have hrend : (sepTreeToSegs dsep).map (·.render) = parts := sepTreeToSegs_render dsep
              have hsep := segsToSepTree_inv dsep
              have hs2 : String.intercalate (String.singleton urlGrammarSpec.pathSep)
                  ((sepTreeToSegs dsep).map (·.render)) =
                  String.intercalate (String.singleton urlGrammarSpec.pathSep) parts := by rw [hrend]
              have hseq_heq : HEq
                  (URLSpecSeqTree.cons (.charLit urlGrammarSpec.pathSep "U+002F (/)")
                    (.cons (.sepByCount urlGrammarSpec.pathAbsoluteMinSegs .urlPathSegmentString
                        urlGrammarSpec.pathSep "U+002F (/)" ((sepTreeToSegs dsep).map (·.render))
                        (by simp [sepTreeToSegs_length, hlen]) (segsToSepTree uts base (sepTreeToSegs dsep)))
                      .nil))
                  dseq := by
                apply viewSeq2_congr dseq
                · rw [hseq]
                · rw [hseq]; dsimp only
                  exact sepByCount_heq hrend hsep
                · rw [hseq]
                · rw [hseq]; exact hs2
              have hp : pathAbsSpecToPathAbs t = ⟨sepTreeToSegs dsep, by rw [sepTreeToSegs_length]; exact hlen⟩ := by
                dsimp only [pathAbsSpecToPathAbs]; rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; rfl
              rw [hp] at hr ⊢
              dsimp only [pathAbsToSpec]
              exact (mkSpecRule_congr hr hr (seq_expr_heq hr hseq_heq) (noneCase_heq hr)).trans
                (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def segsHeadNotEmpty : List ValidURLPathSegment → Prop
  | s0 :: _ :: _ => s0.units ≠ []
  | _ => True

private theorem segs_intercalate_not_startsWith_iff (segs : List ValidURLPathSegment) (hne : segs ≠ []) :
    (String.intercalate (String.singleton '/') (segs.map (·.render))).startsWith "/" = false ↔
      segsHeadNotEmpty segs := by
  rw [String.startsWith_string_eq_false_iff, list_intercalate_char_render]
  cases segs with
  | nil => exact False.elim (hne rfl)
  | cons s0 rest =>
      cases rest with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.intercalate_singleton, segsHeadNotEmpty, iff_true]
          rintro ⟨tail, htail⟩
          cases hs0 : s0.renderList with
          | nil => rw [hs0] at htail; cases htail
          | cons c cs =>
              rw [hs0] at htail
              have hc : '/' = c := (List.cons.inj htail).1
              exact validURLPathSegment_no_slash s0 c (by rw [hs0]; simp) hc.symm
      | cons s1 rs =>
          simp only [List.map_cons, List.intercalate_cons_cons, segsHeadNotEmpty]
          constructor
          · intro hnp hem
            apply hnp
            have hrl : s0.renderList = [] := by
              simp [ValidURLUnits.renderList, renderURLUnitsList, hem]
            rw [hrl, List.nil_append]
            exact ⟨List.intercalate ['/'] (s1.renderList :: rs.map (·.renderList)), rfl⟩
          · intro hne_u hp
            rcases hp with ⟨tail, htail⟩
            have hrl_ne : s0.renderList ≠ [] := fun h =>
              hne_u (by
                cases hu : s0.units with
                | nil => rfl
                | cons u _ =>
                    cases u <;> simp [ValidURLUnits.renderList, renderURLUnitsList, URLUnit.renderList, hu] at h)
            cases hs0 : s0.renderList with
            | nil => exact hrl_ne hs0
            | cons c cs =>
                rw [hs0, List.cons_append] at htail
                have hc : '/' = c := (List.cons.inj htail).1
                exact validURLPathSegment_no_slash s0 c (by rw [hs0]; simp) hc.symm

private theorem specRenderPathAbs_not_doubleSlash_iff (p : ValidPathAbsolute) :
    (specRenderPathAbs p).startsWith "//" = false ↔
      match p.segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True := by
  have h1 : (specRenderPathAbs p).startsWith "//" = false ↔
      (String.intercalate (String.singleton '/') (p.segs.map (·.render))).startsWith "/" = false := by
    have hdbl : ("//".toList) = ['/', '/'] := by decide
    have hsgl : ("/".toList) = ['/'] := by decide
    simp only [String.startsWith_string_eq_false_iff, specRenderPathAbs, String.toList_append,
      String.toList_empty, List.append_nil, String.toList_singleton, urlGrammarSpec, hdbl, hsgl]
    constructor
    · intro h ⟨t, ht⟩
      apply h
      exact ⟨t, by simpa using congrArg ('/' :: ·) ht⟩
    · intro h ⟨t, ht⟩
      apply h
      exact ⟨t, by simpa using (List.cons.inj ht).2⟩
  have h2 := segs_intercalate_not_startsWith_iff p.segs p.segs_ne_nil
  have h3 : segsHeadNotEmpty p.segs ↔ match p.segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True := by
    cases p.segs with
    | nil => rfl
    | cons _ r => cases r <;> rfl
  exact h1.trans (h2.trans h3)

private def pathAbsNonAuthBodyToVal {uts : UTS46} {base : Option URLRecord} :
    {s : String} →
    URLSpecExprTree uts base (.notStartingWithDoubleSlash .pathAbsoluteURLString) s →
    ValidPathAbsoluteNonAuthority
  | _, .notDoubleSlash dpa hn =>
      let pa := pathAbsSpecToPathAbs dpa
      ⟨pa, by
        have hr : specRenderPathAbs pa = _ := pathAbsSpecToPathAbs_render dpa
        have hf : (specRenderPathAbs pa).startsWith "//" = false := by
          rw [hr]; exact Bool.eq_false_iff.mpr (by simpa using hn)
        exact (specRenderPathAbs_not_doubleSlash_iff pa).mp hf⟩

private def pathAbsNonAuthSpecToVal {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathAbsoluteNonAuthorityURLString s) : ValidPathAbsoluteNonAuthority :=
  pathAbsNonAuthBodyToVal (viewRule t).hbody

private theorem pathAbsNonAuthSpecToVal_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathAbsoluteNonAuthorityURLString s) :
    specRenderPathAbs (pathAbsNonAuthSpecToVal t).path = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | notDoubleSlash dpa hn =>
      cases ht with
      | noneCase =>
        dsimp only [pathAbsNonAuthSpecToVal]
        rw [hvr]; dsimp only [pathAbsNonAuthBodyToVal]
        exact pathAbsSpecToPathAbs_render dpa

private def pathAbsNonAuthToSpec (uts : UTS46) (base : Option URLRecord)
    (pa : ValidPathAbsoluteNonAuthority) :
    URLSpecTree uts base .pathAbsoluteNonAuthorityURLString (specRenderPathAbs pa.path) :=
  mkSpecRule .pathAbsoluteNonAuthorityURLString
    (.notDoubleSlash (pathAbsToSpec uts base pa.path) (by
      simp only [Bool.not_eq_true']
      exact (specRenderPathAbs_not_doubleSlash_iff pa.path).mpr pa.notDoubleSlash))
    (.noneCase _)

private theorem pathAbsNonAuthToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathAbsoluteNonAuthorityURLString s) :
    HEq (pathAbsNonAuthToSpec uts base (pathAbsNonAuthSpecToVal t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | notDoubleSlash dpa hn =>
      cases ht with
      | noneCase =>
        have hr : specRenderPathAbs (pathAbsSpecToPathAbs dpa) = _ := pathAbsSpecToPathAbs_render dpa
        have hpa := pathAbsToSpec_inv dpa
        dsimp only [pathAbsNonAuthSpecToVal, pathAbsNonAuthToSpec]
        rw [hvr]; dsimp only [pathAbsNonAuthBodyToVal]
        exact (mkSpecRule_congr hr hr (notDoubleSlash_heq hr hpa) (noneCase_heq hr)).trans
          (heq_of_eq (mkSpecRule_of_viewRule hvr))

private theorem pathRel_mk_headNotSlash (segs : List ValidURLPathSegment)
    (hne_len : segs.length ≥ urlGrammarSpec.pathRelativeMinSegs)
    (hhead : segsHeadNotEmpty segs) :
    match segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True := by
  cases segs with
  | nil => exact absurd hne_len (by decide)
  | cons _ r => cases r with | nil => trivial | cons _ _ => exact hhead

private theorem pathRel_segsHeadNotEmpty_of (pr : ValidPathRelative) :
    segsHeadNotEmpty pr.segs := by
  cases pr with
  | mk segs hne_len hhead =>
      cases segs with
      | nil => exact absurd hne_len (by decide)
      | cons _ r => cases r with | nil => trivial | cons _ _ => exact hhead

private def pathRelBodyToVal {uts : UTS46} {base : Option URLRecord} :
    {s : String} →
    URLSpecExprTree uts base
      (.notStartingWithSlash (.sepByCount urlGrammarSpec.pathRelativeMinSegs .urlPathSegmentString urlGrammarSpec.pathSep "U+002F (/)")) s →
    ValidPathRelative
  | _, .notSlash (.sepByCount _ _ _ _ parts hlen dsep) hn =>
      let segs := sepTreeToSegs dsep
      have hne_len : segs.length ≥ urlGrammarSpec.pathRelativeMinSegs := by
        rw [sepTreeToSegs_length]; exact hlen
      have hne : segs ≠ [] := List.ne_nil_of_length_pos hne_len
      have hhead : segsHeadNotEmpty segs := by
        have hrend : (segs.map (·.render)) = parts := sepTreeToSegs_render dsep
        have hsw : (String.intercalate (String.singleton '/') (segs.map (·.render))).startsWith "/" = false := by
          rw [hrend]; exact Bool.eq_false_iff.mpr (by simpa [urlGrammarSpec] using hn)
        exact (segs_intercalate_not_startsWith_iff segs hne).mp hsw
      ⟨segs, hne_len, by
        generalize hsegs : segs = xs at hne_len hhead ⊢
        cases xs with
        | nil => exact absurd hne_len (by decide)
        | cons _ r => cases r with | nil => trivial | cons _ _ => exact hhead⟩

private def pathRelSpecToPathRel {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathRelativeURLString s) : ValidPathRelative :=
  pathRelBodyToVal (viewRule t).hbody

private theorem pathRelSpecToPathRel_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathRelativeURLString s) :
    specRenderPathRel (pathRelSpecToPathRel t) = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | notSlash din hn =>
      cases din with
      | sepByCount _ _ _ _ parts hlen dsep =>
        cases ht with
        | noneCase =>
          dsimp only [pathRelSpecToPathRel, specRenderPathRel]
          rw [hvr]; dsimp only [pathRelBodyToVal]
          exact congrArg (String.intercalate (String.singleton urlGrammarSpec.pathSep))
            (sepTreeToSegs_render dsep)

private def pathRelToSpec (uts : UTS46) (base : Option URLRecord) (pr : ValidPathRelative) :
    URLSpecTree uts base .pathRelativeURLString (specRenderPathRel pr) :=
  mkSpecRule .pathRelativeURLString
    (.notSlash
      (.sepByCount urlGrammarSpec.pathRelativeMinSegs .urlPathSegmentString
        urlGrammarSpec.pathSep "U+002F (/)" (pr.segs.map (·.render))
        (by simp [pr.nonEmpty]) (segsToSepTree uts base pr.segs))
      (by
        simp only [Bool.not_eq_true']
        exact (segs_intercalate_not_startsWith_iff pr.segs pr.segs_ne_nil).mpr
          (pathRel_segsHeadNotEmpty_of pr)))
    (.noneCase _)

private theorem pathRelToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathRelativeURLString s) :
    HEq (pathRelToSpec uts base (pathRelSpecToPathRel t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | notSlash din hn =>
      cases din with
      | sepByCount _ _ _ _ parts hlen dsep =>
        cases ht with
        | noneCase =>
          have hrend : (sepTreeToSegs dsep).map (·.render) = parts := sepTreeToSegs_render dsep
          have hr : specRenderPathRel (pathRelSpecToPathRel t) = _ := pathRelSpecToPathRel_render t
          have hsep := segsToSepTree_inv dsep
          dsimp only [pathRelSpecToPathRel, pathRelToSpec] at hr ⊢
          rw [hvr] at hr ⊢; dsimp only [pathRelBodyToVal] at hr ⊢
          exact (mkSpecRule_congr hr hr (notSlash_heq hr (sepByCount_heq hrend hsep)) (noneCase_heq hr)).trans
            (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def pathRelSchemeLessBodyToVal {uts : UTS46} {base : Option URLRecord} :
    {s : String} →
    URLSpecExprTree uts base (.notStartingWithSchemeColon .pathRelativeURLString) s →
    ValidPathRelativeSchemeLess
  | _, .notSchemeColon dpr hn =>
      let pr := pathRelSpecToPathRel dpr
      ⟨pr, by
        have hr := pathRelSpecToPathRel_render dpr
        have hrl : pr.renderList = pr.render.toList := by
          simp [ValidPathRelative.render, String.toList_ofList]
        rw [hrl, ← specRenderPathRel_eq pr, hr]
        exact hn⟩

private def pathRelSchemeLessSpecToVal {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathRelativeSchemeLessURLString s) : ValidPathRelativeSchemeLess :=
  pathRelSchemeLessBodyToVal (viewRule t).hbody

private theorem pathRelSchemeLessSpecToVal_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathRelativeSchemeLessURLString s) :
    specRenderPathRel (pathRelSchemeLessSpecToVal t).path = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | notSchemeColon dpr hn =>
      cases ht with
      | noneCase =>
        dsimp only [pathRelSchemeLessSpecToVal]
        rw [hvr]; dsimp only [pathRelSchemeLessBodyToVal]
        exact pathRelSpecToPathRel_render dpr

private def pathRelSchemeLessToSpec (uts : UTS46) (base : Option URLRecord)
    (pr : ValidPathRelativeSchemeLess) :
    URLSpecTree uts base .pathRelativeSchemeLessURLString (specRenderPathRel pr.path) :=
  mkSpecRule .pathRelativeSchemeLessURLString
    (.notSchemeColon (pathRelToSpec uts base pr.path) (by
      rw [specRenderPathRel_eq]
      have h := pr.noSchemePrefix
      simpa [ValidPathRelative.render, String.toList_ofList] using h))
    (.noneCase _)

private theorem pathRelSchemeLessToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .pathRelativeSchemeLessURLString s) :
    HEq (pathRelSchemeLessToSpec uts base (pathRelSchemeLessSpecToVal t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | notSchemeColon dpr hn =>
      cases ht with
      | noneCase =>
        have hr : specRenderPathRel (pathRelSpecToPathRel dpr) = _ := pathRelSpecToPathRel_render dpr
        have hpr := pathRelToSpec_inv dpr
        dsimp only [pathRelSchemeLessSpecToVal, pathRelSchemeLessToSpec]
        rw [hvr]; dsimp only [pathRelSchemeLessBodyToVal]
        exact (mkSpecRule_congr hr hr (notSchemeColon_heq hr hpr) (noneCase_heq hr)).trans
          (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def urlPortBodyToVal {uts : UTS46} {base : Option URLRecord} :
    {s : String} →
    URLSpecExprTree uts base (.urlPortDef urlGrammarSpec.portAllowEmpty urlGrammarSpec.portMax) s →
    ValidURLPort
  | _, .urlPortEmpty _ _ _ => ⟨"", by simp⟩
  | _, .urlPortNum _ _ raw _ hdig hle => ⟨raw, by simp [hdig, hle]⟩

private theorem urlPortBodyToVal_empty {uts : UTS46} {base : Option URLRecord}
    (hallow : urlGrammarSpec.portAllowEmpty = true) :
    urlPortBodyToVal (.urlPortEmpty urlGrammarSpec.portAllowEmpty urlGrammarSpec.portMax hallow :
      URLSpecExprTree uts base (.urlPortDef urlGrammarSpec.portAllowEmpty urlGrammarSpec.portMax) "") =
    ⟨"", by simp⟩ := rfl

private theorem urlPortBodyToVal_num {uts : UTS46} {base : Option URLRecord}
    (raw : String) (hne : raw ≠ "") (hdig : raw.toList.all isASCIIDigit = true)
    (hle : parseDecNatList raw.toList ≤ urlGrammarSpec.portMax) :
    urlPortBodyToVal (.urlPortNum urlGrammarSpec.portAllowEmpty urlGrammarSpec.portMax raw hne hdig hle :
      URLSpecExprTree uts base (.urlPortDef urlGrammarSpec.portAllowEmpty urlGrammarSpec.portMax) raw) =
    ⟨raw, by simp [hdig, hle]⟩ := rfl

private def urlPortSpecToPort {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlPortString s) : ValidURLPort :=
  urlPortBodyToVal (viewRule t).hbody

private theorem urlPortSpecToPort_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlPortString s) :
    specRenderPort (urlPortSpecToPort t) = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | urlPortEmpty _ _ hallow =>
      cases ht with
      | noneCase =>
        dsimp only [urlPortSpecToPort, specRenderPort]
        rw [hvr]; simp only [urlPortBodyToVal]; rfl
    | urlPortNum _ _ _ hne hdig hle =>
      cases ht with
      | noneCase =>
        dsimp only [urlPortSpecToPort, specRenderPort]
        rw [hvr]; simp only [urlPortBodyToVal]
        have hf : (s == "") = false := beq_false_of_ne hne
        simp [hf]

private def urlPortToSpec (uts : UTS46) (base : Option URLRecord) (p : ValidURLPort) :
    URLSpecTree uts base .urlPortString (specRenderPort p) :=
  match hbeq : p.raw == "" with
  | true =>
      have hspec : specRenderPort p = "" := by simp [specRenderPort, hbeq]
      hspec ▸ mkSpecRule .urlPortString
        (.urlPortEmpty urlGrammarSpec.portAllowEmpty urlGrammarSpec.portMax rfl) (.noneCase _)
  | false =>
      have hne : p.raw ≠ "" := fun he => by rw [he] at hbeq; cases hbeq
      have hv := p.valid
      have hboth : p.raw.toList.all isASCIIDigit = true ∧
          parseDecNatList p.raw.toList ≤ urlGrammarSpec.portMax := by
        dsimp only [urlGrammarSpec] at hv ⊢
        simp only [↓reduceIte, hbeq, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact hv
      have hspec : specRenderPort p = p.raw := by simp [specRenderPort, hbeq]
      hspec ▸ mkSpecRule .urlPortString
        (.urlPortNum urlGrammarSpec.portAllowEmpty urlGrammarSpec.portMax p.raw hne hboth.1 hboth.2)
        (.noneCase _)

private theorem urlPortToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlPortString s) :
    HEq (urlPortToSpec uts base (urlPortSpecToPort t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | urlPortEmpty _ _ hallow =>
      cases ht with
      | noneCase =>
        have hp : urlPortSpecToPort t = ⟨"", by simp⟩ := by
          dsimp only [urlPortSpecToPort]; rw [hvr]; rfl
        rw [hp]; dsimp only [urlPortToSpec]
        split
        · exact heq_of_eq (mkSpecRule_of_viewRule hvr)
        · next hf => simp at hf
    | urlPortNum _ _ _ hne hdig hle =>
      cases ht with
      | noneCase =>
        have hbeq : (s == "") = false := beq_false_of_ne hne
        have hp : urlPortSpecToPort t = ⟨s, by simp [hdig, hle]⟩ := by
          dsimp only [urlPortSpecToPort]; rw [hvr]; rfl
        rw [hp]; dsimp only [urlPortToSpec]
        split
        · next he => rw [hbeq] at he; cases he
        · next hf =>
          exact (eqRec_heq' _ _).trans (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def optPortSpecToOpt {uts : UTS46} {base : Option URLRecord} :
    {s : String} → URLSpecExprTree uts base (.optPrefixPair ':' "U+003A (:)" .urlPortString) s →
    Option ValidURLPort
  | _, .optPrefixNone _ _ _ => none
  | _, .optPrefixSome _ _ dt => some (urlPortSpecToPort dt)

private theorem optPortSpecToOpt_none {uts : UTS46} {base : Option URLRecord} :
    optPortSpecToOpt (.optPrefixNone ':' "U+003A (:)" .urlPortString :
      URLSpecExprTree uts base (.optPrefixPair ':' "U+003A (:)" .urlPortString) "") = none := rfl

private theorem optPortSpecToOpt_some {uts : UTS46} {base : Option URLRecord} {sTail : String}
    (dt : URLSpecTree uts base .urlPortString sTail) :
    optPortSpecToOpt (.optPrefixSome ':' "U+003A (:)" dt) = some (urlPortSpecToPort dt) := rfl

private theorem optPortSpecToOpt_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecExprTree uts base (.optPrefixPair ':' "U+003A (:)" .urlPortString) s) :
    specRenderOptPair ':' specRenderPort (optPortSpecToOpt t) = s := by
  cases t with
  | optPrefixNone => rw [optPortSpecToOpt_none]; rfl
  | optPrefixSome _ _ dt =>
    rw [optPortSpecToOpt_some]
    simp [specRenderOptPair, urlPortSpecToPort_render dt]

private def optPortToSpec (uts : UTS46) (base : Option URLRecord) (p? : Option ValidURLPort) :
    URLSpecExprTree uts base (.optPrefixPair ':' "U+003A (:)" .urlPortString)
      (specRenderOptPair ':' specRenderPort p?) :=
  match p? with
  | none => .optPrefixNone ':' "U+003A (:)" .urlPortString
  | some p => .optPrefixSome ':' "U+003A (:)" (urlPortToSpec uts base p)

private theorem nt_expr_heq {uts : UTS46} {base : Option URLRecord} (nt : URLNT)
    {s1 s2 : String} {d1 : URLSpecTree uts base nt s1} {d2 : URLSpecTree uts base nt s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.nt d1) (URLSpecExprTree.nt d2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem hostNT_expr_heq {uts : UTS46} {base : Option URLRecord} (nt : HostNT)
    {s1 s2 : String} {d1 : HostSpecTree uts nt s1} {d2 : HostSpecTree uts nt s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (@URLSpecExprTree.hostNT uts base nt s1 d1) (@URLSpecExprTree.hostNT uts base nt s2 d2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem optPrefixSome_heq {uts : UTS46} {base : Option URLRecord}
    (sep : Char) (desc : String) (tail : URLNT)
    {s1 s2 : String} {d1 : URLSpecTree uts base tail s1} {d2 : URLSpecTree uts base tail s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (@URLSpecExprTree.optPrefixSome uts base sep desc tail s1 d1)
        (@URLSpecExprTree.optPrefixSome uts base sep desc tail s2 d2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem optSome_nt_heq {uts : UTS46} {base : Option URLRecord} (nt : URLNT)
    {s1 s2 : String} {d1 : URLSpecTree uts base nt s1} {d2 : URLSpecTree uts base nt s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLSpecExprTree.optSome (URLSpecExprTree.nt d1))
        (URLSpecExprTree.optSome (URLSpecExprTree.nt d2)) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem withTrailing_heq {uts : UTS46} {base : Option URLRecord}
    (sep : Char) (desc : String) (tail : URLNT) (sBody : String)
    {s1 s2 : String} {d1 : URLSpecTree uts base tail s1} {d2 : URLSpecTree uts base tail s2}
    (hs : s1 = s2) (hd : HEq d1 d2) :
    HEq (URLTrailingSpec.withTrailing sep desc tail sBody s1 d1)
        (URLTrailingSpec.withTrailing sep desc tail sBody s2 d2) := by
  subst hs; cases eq_of_heq hd; rfl

private theorem optPortToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecExprTree uts base (.optPrefixPair ':' "U+003A (:)" .urlPortString) s) :
    HEq (optPortToSpec uts base (optPortSpecToOpt t)) t := by
  cases t with
  | optPrefixNone => rw [optPortSpecToOpt_none]; rfl
  | optPrefixSome _ _ dt =>
    rw [optPortSpecToOpt_some]; dsimp only [optPortToSpec]
    exact optPrefixSome_heq ':' "U+003A (:)" .urlPortString
      (urlPortSpecToPort_render dt) (urlPortToSpec_inv dt)

private def optFragExprToOpt {uts : UTS46} {base : Option URLRecord} :
    {s : String} → URLSpecExprTree uts base (.optPrefixPair urlGrammarSpec.fragPrefix "U+0023 (#)" .urlFragmentString) s →
    Option ValidURLFragment
  | _, .optPrefixNone _ _ _ => none
  | _, .optPrefixSome _ _ dt => some (urlUnitsSpecToFrag dt)

private theorem optFragExprToOpt_none {uts : UTS46} {base : Option URLRecord} :
    optFragExprToOpt (.optPrefixNone urlGrammarSpec.fragPrefix "U+0023 (#)" .urlFragmentString :
      URLSpecExprTree uts base (.optPrefixPair urlGrammarSpec.fragPrefix "U+0023 (#)" .urlFragmentString) "") = none := rfl

private theorem optFragExprToOpt_some {uts : UTS46} {base : Option URLRecord} {sTail : String}
    (dt : URLSpecTree uts base .urlFragmentString sTail) :
    optFragExprToOpt (.optPrefixSome urlGrammarSpec.fragPrefix "U+0023 (#)" dt) = some (urlUnitsSpecToFrag dt) := rfl

private theorem urlUnitsSpecToFrag_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlFragmentString s) : (urlUnitsSpecToFrag t).render = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases ht with
    | noneCase =>
      dsimp only [urlUnitsSpecToFrag, ValidURLUnits.render]
      rw [hvr]; dsimp only
      exact urlUnitsExclList_render hb

private theorem urlUnitsSpecToQuery_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .urlQueryString s) : (urlUnitsSpecToQuery t).render = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases ht with
    | noneCase =>
      dsimp only [urlUnitsSpecToQuery, ValidURLUnits.render]
      rw [hvr]; dsimp only
      exact urlUnitsExclList_render hb

private theorem optFragExprToOpt_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecExprTree uts base (.optPrefixPair urlGrammarSpec.fragPrefix "U+0023 (#)" .urlFragmentString) s) :
    specRenderOptPair urlGrammarSpec.fragPrefix (·.render) (optFragExprToOpt t) = s := by
  cases t with
  | optPrefixNone => rw [optFragExprToOpt_none]; rfl
  | optPrefixSome _ _ dt =>
    rw [optFragExprToOpt_some]
    simp [specRenderOptPair, urlUnitsSpecToFrag_render dt]

private def optFragToSpec (uts : UTS46) (base : Option URLRecord) (f? : Option ValidURLFragment) :
    URLSpecExprTree uts base (.optPrefixPair urlGrammarSpec.fragPrefix "U+0023 (#)" .urlFragmentString)
      (specRenderOptPair urlGrammarSpec.fragPrefix (·.render) f?) :=
  match f? with
  | none => .optPrefixNone urlGrammarSpec.fragPrefix "U+0023 (#)" .urlFragmentString
  | some f => .optPrefixSome urlGrammarSpec.fragPrefix "U+0023 (#)" (fragToUrlUnitsSpec uts base f)

private theorem optFragToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecExprTree uts base (.optPrefixPair urlGrammarSpec.fragPrefix "U+0023 (#)" .urlFragmentString) s) :
    HEq (optFragToSpec uts base (optFragExprToOpt t)) t := by
  cases t with
  | optPrefixNone => rw [optFragExprToOpt_none]; rfl
  | optPrefixSome _ _ dt =>
    rw [optFragExprToOpt_some]; dsimp only [optFragToSpec]
    exact optPrefixSome_heq urlGrammarSpec.fragPrefix "U+0023 (#)" .urlFragmentString
      (urlUnitsSpecToFrag_render dt) (fragToUrlUnitsSpec_inv dt)

private def optPathExprToOpt {uts : UTS46} {base : Option URLRecord} :
    {s : String} → URLSpecExprTree uts base (.opt (.nt .pathAbsoluteURLString)) s → Option ValidPathAbsolute
  | _, .optNone _ => none
  | _, .optSome d => match d with | .nt dt => some (pathAbsSpecToPathAbs dt)

private theorem optPathExprToOpt_none {uts : UTS46} {base : Option URLRecord} :
    optPathExprToOpt (.optNone (.nt .pathAbsoluteURLString) :
      URLSpecExprTree uts base (.opt (.nt .pathAbsoluteURLString)) "") = none := rfl

private theorem optPathExprToOpt_some {uts : UTS46} {base : Option URLRecord} {s : String}
    (dt : URLSpecTree uts base .pathAbsoluteURLString s) :
    optPathExprToOpt (.optSome (.nt dt)) = some (pathAbsSpecToPathAbs dt) := rfl

private theorem optPathExprToOpt_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecExprTree uts base (.opt (.nt .pathAbsoluteURLString)) s) :
    specRenderOpt specRenderPathAbs (optPathExprToOpt t) = s := by
  cases t with
  | optNone => rw [optPathExprToOpt_none]; rfl
  | optSome d =>
    cases d with
    | nt dt =>
      rw [optPathExprToOpt_some]
      simp [specRenderOpt, pathAbsSpecToPathAbs_render dt]

private def optPathToSpec (uts : UTS46) (base : Option URLRecord) (p? : Option ValidPathAbsolute) :
    URLSpecExprTree uts base (.opt (.nt .pathAbsoluteURLString))
      (specRenderOpt specRenderPathAbs p?) :=
  match p? with
  | none => .optNone (.nt .pathAbsoluteURLString)
  | some p => .optSome (.nt (pathAbsToSpec uts base p))

private theorem optPathToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecExprTree uts base (.opt (.nt .pathAbsoluteURLString)) s) :
    HEq (optPathToSpec uts base (optPathExprToOpt t)) t := by
  cases t with
  | optNone => rw [optPathExprToOpt_none]; rfl
  | optSome d =>
    cases d with
    | nt dt =>
      rw [optPathExprToOpt_some]; dsimp only [optPathToSpec]
      exact optSome_nt_heq .pathAbsoluteURLString
        (pathAbsSpecToPathAbs_render dt) (pathAbsToSpec_inv dt)

private def castExprTree {uts : UTS46} {base : Option URLRecord} {e1 e2 : URLGExpr} {s : String}
    (h : e1 = e2) (t : URLSpecExprTree uts base e1 s) : URLSpecExprTree uts base e2 s :=
  h ▸ t

private def opaqueHostAndPortBodyToVal {uts : UTS46} {base : Option URLRecord} :
    {s : String} →
    URLSpecExprTree uts base (expectedURLRule .opaqueHostAndPortString).rhs s →
    ValidOpaqueHostAndPort
  | _, @URLSpecExprTree.alt _ _ _ e he _ d =>
      match e with
      | .lit s' =>
          if hs : s' = "" then .empty
          else False.elim (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h <;> cases h
            exact hs rfl)
      | .seq items =>
          have hitems : items = [.hostNT .validOpaqueHostString, .optPrefixPair ':' "U+003A (:)" .urlPortString] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h <;> cases h; rfl
          let v := viewSeq2 (unwrapSeq (castExprTree (congrArg URLGExpr.seq hitems) d))
          .hostPort (hostSpecTree_to_opaque (unwrapHostNT v.d1)) (optPortSpecToOpt v.d2)
      | .nt .. | .hostNT .. | .charLit .. | .alt .. | .opt .. | .optPrefixPair ..
      | .whenNonNullBase .. | .ifBaseOpaquePath .. | .switchOnBaseScheme ..
      | .urlSchemeDef | .urlPortDef .. | .sepByCount .. | .urlUnitsExcluding ..
      | .notStartingWithDoubleSlash .. | .notStartingWithSlash ..
      | .notStartingWithSchemeColon .. | .headNotSlash ..
      | .urlPathSegCases | .urlUnitsDef =>
          False.elim (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h <;> cases h)

private theorem opaqueHostAndPortBodyToVal_seq {uts : UTS46} {base : Option URLRecord} {s : String}
    (he : URLGExpr.seq [.hostNT .validOpaqueHostString, .optPrefixPair ':' "U+003A (:)" .urlPortString] ∈
      (match (expectedURLRule .opaqueHostAndPortString).rhs with | .alt alts => alts | _ => []))
    (dseq : URLSpecSeqTree uts base [.hostNT .validOpaqueHostString, .optPrefixPair ':' "U+003A (:)" .urlPortString] s) :
    opaqueHostAndPortBodyToVal (.alt he (.seq dseq)) =
      let v := viewSeq2 dseq
      .hostPort (hostSpecTree_to_opaque (unwrapHostNT v.d1)) (optPortSpecToOpt v.d2) := rfl

private def opaqueHostAndPortSpecToVal {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .opaqueHostAndPortString s) : ValidOpaqueHostAndPort :=
  opaqueHostAndPortBodyToVal (viewRule t).hbody

private theorem opaqueHostAndPortSpecToVal_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .opaqueHostAndPortString s) :
    specRenderOpaqueHostAndPort (opaqueHostAndPortSpecToVal t) = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | alt he d =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · cases d with
        | litScheme _ _ hk => simp at hk
        | litExact =>
          cases ht with
          | noneCase =>
            dsimp only [opaqueHostAndPortSpecToVal, specRenderOpaqueHostAndPort]
            rw [hvr]; rfl
      · cases d with
        | seq dseq =>
          cases hseq : viewSeq2 dseq with
          | mk s1 s2 d1 d2 hs =>
            cases d1 with
            | hostNT doh =>
              cases ht with
              | noneCase =>
                dsimp only [opaqueHostAndPortSpecToVal, specRenderOpaqueHostAndPort]
                rw [hvr]; rw [opaqueHostAndPortBodyToVal_seq]
                rw [hseq]; simp only [unwrapHostNT_hostNT]
                rw [hostSpecTree_to_opaque_render uts doh, optPortSpecToOpt_render d2, ← hs]

private def opaqueHostAndPortToSpec (uts : UTS46) (base : Option URLRecord) :
    (d : ValidOpaqueHostAndPort) →
    URLSpecTree uts base .opaqueHostAndPortString (specRenderOpaqueHostAndPort d)
  | .empty =>
      mkSpecRule .opaqueHostAndPortString
        (.alt List.mem_cons_self (.litExact "" (by decide))) (.noneCase _)
  | .hostPort oh p? =>
      mkSpecRule .opaqueHostAndPortString
        (.alt (List.mem_cons_of_mem _ List.mem_cons_self)
          (.seq (.cons (.hostNT (opaque_to_hostSpecTree uts oh))
            (.cons (optPortToSpec uts base p?) .nil)))) (.noneCase _)

private theorem opaqueHostAndPortToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .opaqueHostAndPortString s) :
    HEq (opaqueHostAndPortToSpec uts base (opaqueHostAndPortSpecToVal t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | alt he d =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · cases d with
        | litScheme _ _ hk => simp at hk
        | litExact =>
          cases ht with
          | noneCase =>
            dsimp only [opaqueHostAndPortSpecToVal, opaqueHostAndPortToSpec]
            rw [hvr]; dsimp only [opaqueHostAndPortBodyToVal]
            exact heq_of_eq (mkSpecRule_of_viewRule hvr)
      · cases d with
        | seq dseq =>
          cases hseq : viewSeq2 dseq with
          | mk s1 s2 d1 d2 hs =>
            cases d1 with
            | hostNT doh =>
              cases ht with
              | noneCase =>
                have hr := opaqueHostAndPortSpecToVal_render t
                dsimp only [opaqueHostAndPortSpecToVal] at hr
                rw [hvr] at hr; rw [opaqueHostAndPortBodyToVal_seq] at hr
                rw [hseq] at hr; simp only [unwrapHostNT_hostNT] at hr
                have h_oh := opaque_to_hostSpecTree_inv' uts doh
                have hr_oh := hostSpecTree_to_opaque_render uts doh
                have h_pt := optPortToSpec_inv d2
                have hr_pt := optPortSpecToOpt_render d2
                have hseq_heq : HEq
                    (URLSpecSeqTree.cons (.hostNT (opaque_to_hostSpecTree uts (hostSpecTree_to_opaque doh)))
                      (.cons (optPortToSpec uts base (optPortSpecToOpt d2)) .nil))
                    dseq := by
                  apply viewSeq2_congr dseq
                  · rw [hseq]; exact hostNT_expr_heq .validOpaqueHostString hr_oh h_oh
                  · rw [hseq]; exact h_pt
                  · rw [hseq]; exact hr_oh
                  · rw [hseq]; exact hr_pt
                dsimp only [opaqueHostAndPortSpecToVal, opaqueHostAndPortToSpec]
                rw [hvr]; rw [opaqueHostAndPortBodyToVal_seq]
                rw [hseq]; simp only [unwrapHostNT_hostNT]
                exact (mkSpecRule_congr hr hr (alt_expr_heq hr (seq_expr_heq hr hseq_heq)) (noneCase_heq hr)).trans
                  (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def schemeRelFileOptToVal {uts : UTS46} {base : Option URLRecord} :
    {s : String} →
    URLSpecExprTree uts base
      (.opt (.alt
        [ .seq [.hostNT .validHostString, .opt (.nt .pathAbsoluteURLString)]
        , .nt .pathAbsoluteURLString ])) s →
    ValidSchemeRelativeFile uts
  | _, .optNone _ => ⟨.empty⟩
  | _, .optSome (@URLSpecExprTree.alt _ _ _ e he _ dalt) =>
      match e with
      | .seq items =>
          have hitems : items = [.hostNT .validHostString, .opt (.nt .pathAbsoluteURLString)] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h <;> cases h; rfl
          let dsub := unwrapSeq (castExprTree (congrArg URLGExpr.seq hitems) dalt)
          let v := viewSeq2 dsub
          ⟨.hostAndPath (hostSpecTree_to_host uts (unwrapHostNT v.d1)) (optPathExprToOpt v.d2)⟩
      | .nt target =>
          have htar : target = .pathAbsoluteURLString := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h <;> cases h; rfl
          ⟨.pathOnly (pathAbsSpecToPathAbs (unwrapNT (castExprTree (congrArg URLGExpr.nt htar) dalt)))⟩
      | .lit .. | .hostNT .. | .charLit .. | .alt .. | .opt .. | .optPrefixPair ..
      | .whenNonNullBase .. | .ifBaseOpaquePath .. | .switchOnBaseScheme ..
      | .urlSchemeDef | .urlPortDef .. | .sepByCount .. | .urlUnitsExcluding ..
      | .notStartingWithDoubleSlash .. | .notStartingWithSlash ..
      | .notStartingWithSchemeColon .. | .headNotSlash ..
      | .urlPathSegCases | .urlUnitsDef =>
          False.elim (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h <;> cases h)

private def schemeRelFileSpecToVal {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .schemeRelativeFileURLString s) : ValidSchemeRelativeFile uts :=
  schemeRelFileOptToVal (viewSeq2 (unwrapSeq (viewRule t).hbody)).d2

private theorem schemeRelFileSpecToVal_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .schemeRelativeFileURLString s) :
    specRenderSchemeRelFile (schemeRelFileSpecToVal t) = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | seq dseq =>
      cases hseq : viewSeq2 dseq with
      | mk s1 s2 d1 d2 hs =>
        cases d1 with
        | litScheme _ _ hk => simp at hk
        | litExact =>
          cases ht with
          | noneCase =>
            cases d2 with
            | optNone =>
              dsimp only [schemeRelFileSpecToVal, specRenderSchemeRelFile]
              rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; simp only [schemeRelFileOptToVal]; rw [← hs]
            | optSome d_alt =>
              cases d_alt with
              | alt he dalt =>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl
                · cases dalt with
                  | seq dsub =>
                    cases hsub : viewSeq2 dsub with
                    | mk sb1 sb2 db1 db2 hsb =>
                      cases db1 with
                      | hostNT dh =>
                        dsimp only [schemeRelFileSpecToVal, specRenderSchemeRelFile]
                        rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; simp only [schemeRelFileOptToVal, castExprTree, unwrapSeq_seq]
                        rw [hsub]; simp only [unwrapHostNT_hostNT]
                        rw [hostSpecTree_to_host_render uts dh, optPathExprToOpt_render db2, ← hsb, ← hs]
                · cases dalt with
                  | nt dp =>
                    dsimp only [schemeRelFileSpecToVal, specRenderSchemeRelFile]
                    rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; simp only [schemeRelFileOptToVal, castExprTree, unwrapNT_nt]
                    rw [pathAbsSpecToPathAbs_render dp, ← hs]

private def schemeRelFileToSpecBody (uts : UTS46) (base : Option URLRecord) :
    (b : ValidFileRelativeBody uts) →
    URLSpecTree uts base .schemeRelativeFileURLString (specRenderSchemeRelFile ⟨b⟩)
  | .empty =>
      mkSpecRule .schemeRelativeFileURLString
        (.seq (.cons (.litExact urlGrammarSpec.authorityPrefix (by decide))
          (.cons (.optNone _) .nil))) (.noneCase _)
  | .hostAndPath h p? =>
      mkSpecRule .schemeRelativeFileURLString
        (.seq (.cons (.litExact urlGrammarSpec.authorityPrefix (by decide))
          (.cons (.optSome (.alt List.mem_cons_self
            (.seq (.cons (.hostNT (host_to_hostSpecTree uts h)) (.cons (optPathToSpec uts base p?) .nil)))))
            .nil))) (.noneCase _)
  | .pathOnly p =>
      mkSpecRule .schemeRelativeFileURLString
        (.seq (.cons (.litExact urlGrammarSpec.authorityPrefix (by decide))
          (.cons (.optSome (.alt (List.mem_cons_of_mem _ List.mem_cons_self) (.nt (pathAbsToSpec uts base p))))
            .nil))) (.noneCase _)

private def schemeRelFileToSpec (uts : UTS46) (base : Option URLRecord)
    (d : ValidSchemeRelativeFile uts) :
    URLSpecTree uts base .schemeRelativeFileURLString (specRenderSchemeRelFile d) :=
  schemeRelFileToSpecBody uts base d.body

private theorem schemeRelFileToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .schemeRelativeFileURLString s) :
    HEq (schemeRelFileToSpec uts base (schemeRelFileSpecToVal t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | seq dseq =>
      cases hseq : viewSeq2 dseq with
      | mk s1 s2 d1 d2 hs =>
        cases d1 with
        | litScheme _ _ hk => simp at hk
        | litExact =>
          cases ht with
          | noneCase =>
            have hr := schemeRelFileSpecToVal_render t
            dsimp only [schemeRelFileSpecToVal] at hr
            rw [hvr] at hr; simp only [unwrapSeq_seq] at hr; rw [hseq] at hr; simp only [schemeRelFileOptToVal] at hr
            cases d2 with
            | optNone =>
              have hseq_heq : HEq
                  (URLSpecSeqTree.cons (.litExact urlGrammarSpec.authorityPrefix (by decide))
                    (.cons (.optNone (.alt [.seq [.hostNT .validHostString, .opt (.nt .pathAbsoluteURLString)], .nt .pathAbsoluteURLString])) .nil) :
                    URLSpecSeqTree uts base _ _) dseq := by
                apply viewSeq2_congr dseq <;> rw [hseq]
              dsimp only [schemeRelFileSpecToVal, schemeRelFileToSpec, schemeRelFileToSpecBody]
              rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; simp only [schemeRelFileOptToVal]
              exact (mkSpecRule_congr hr hr (seq_expr_heq hr hseq_heq) (noneCase_heq hr)).trans
                (heq_of_eq (mkSpecRule_of_viewRule hvr))
            | optSome d_alt =>
              cases d_alt with
              | alt he dalt =>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl
                · cases dalt with
                  | seq dsub =>
                    cases hsub : viewSeq2 dsub with
                    | mk sb1 sb2 db1 db2 hsb =>
                      cases db1 with
                      | hostNT dh =>
                        have h_h := host_to_hostSpecTree_inv' uts dh
                        have hr_h := hostSpecTree_to_host_render uts dh
                        have h_p := optPathToSpec_inv db2
                        have hr_p := optPathExprToOpt_render db2
                        have hsub_heq : HEq
                            (URLSpecSeqTree.cons (.hostNT (host_to_hostSpecTree uts (hostSpecTree_to_host uts dh)))
                              (.cons (optPathToSpec uts base (optPathExprToOpt db2)) .nil)) dsub := by
                          apply viewSeq2_congr dsub
                          · rw [hsub]; exact hostNT_expr_heq .validHostString hr_h h_h
                          · rw [hsub]; exact h_p
                          · rw [hsub]; exact hr_h
                          · rw [hsub]; exact hr_p
                        have hs_eq : renderHost (hostSpecTree_to_host uts dh) ++
                            (specRenderOpt specRenderPathAbs (optPathExprToOpt db2) ++ "") = s2 := by
                          rw [hr_h, hr_p, ← hsb]
                        have hseq_heq : HEq
                            (URLSpecSeqTree.cons (.litExact urlGrammarSpec.authorityPrefix (by decide))
                              (.cons (.optSome (.alt (alts := [.seq [.hostNT .validHostString, .opt (.nt .pathAbsoluteURLString)], .nt .pathAbsoluteURLString]) List.mem_cons_self
                                (.seq (.cons (.hostNT (host_to_hostSpecTree uts (hostSpecTree_to_host uts dh)))
                                  (.cons (optPathToSpec uts base (optPathExprToOpt db2)) .nil))))) .nil) :
                              URLSpecSeqTree uts base _ _)
                            dseq := by
                          apply viewSeq2_congr dseq
                          · rw [hseq]
                          · rw [hseq]; dsimp only
                            have halt := alt_expr_heq (he1 := List.mem_cons_self) (he2 := he) hs_eq (seq_expr_heq hs_eq hsub_heq)
                            subst hs_eq; cases eq_of_heq halt; rfl
                          · rw [hseq]
                          · rw [hseq]; exact hs_eq
                        have hval : schemeRelFileSpecToVal t = ⟨.hostAndPath (hostSpecTree_to_host uts dh) (optPathExprToOpt db2)⟩ := by
                          dsimp only [schemeRelFileSpecToVal]; rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]
                          change ValidSchemeRelativeFile.mk (.hostAndPath (hostSpecTree_to_host uts (unwrapHostNT (viewSeq2 dsub).d1)) (optPathExprToOpt (viewSeq2 dsub).d2)) = _
                          rw [hsub]; rfl
                        have hr' : specRenderSchemeRelFile ⟨.hostAndPath (hostSpecTree_to_host uts dh) (optPathExprToOpt db2)⟩ = s := by
                          rw [← hval]; exact schemeRelFileSpecToVal_render t
                        rw [hval]
                        dsimp only [schemeRelFileToSpec, schemeRelFileToSpecBody]
                        exact (mkSpecRule_congr hr' hr' (seq_expr_heq hr' hseq_heq) (noneCase_heq hr')).trans
                          (heq_of_eq (mkSpecRule_of_viewRule hvr))
                · cases dalt with
                  | nt dp =>
                    have h_p := pathAbsToSpec_inv dp
                    have hr_p := pathAbsSpecToPathAbs_render dp
                    have hseq_heq : HEq
                        (URLSpecSeqTree.cons (.litExact urlGrammarSpec.authorityPrefix (by decide))
                          (.cons (.optSome (.alt (alts := [.seq [.hostNT .validHostString, .opt (.nt .pathAbsoluteURLString)], .nt .pathAbsoluteURLString]) (List.mem_cons_of_mem _ List.mem_cons_self)
                            (.nt (pathAbsToSpec uts base (pathAbsSpecToPathAbs dp))))) .nil) :
                          URLSpecSeqTree uts base _ _)
                        dseq := by
                      apply viewSeq2_congr dseq
                      · rw [hseq]
                      · rw [hseq]; dsimp only
                        exact optSome_heq hr_p (alt_expr_heq (he1 := List.mem_cons_of_mem _ List.mem_cons_self) (he2 := he) hr_p (nt_expr_heq .pathAbsoluteURLString hr_p h_p))
                      · rw [hseq]
                      · rw [hseq]; exact hr_p
                    have hval : schemeRelFileSpecToVal t = ⟨.pathOnly (pathAbsSpecToPathAbs dp)⟩ := by
                      dsimp only [schemeRelFileSpecToVal]; rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; rfl
                    have hr' : specRenderSchemeRelFile (⟨@ValidFileRelativeBody.pathOnly uts (pathAbsSpecToPathAbs dp)⟩ : ValidSchemeRelativeFile uts) = s := by
                      rw [← hval]; exact schemeRelFileSpecToVal_render t
                    rw [hval]
                    dsimp only [schemeRelFileToSpec, schemeRelFileToSpecBody]
                    exact (mkSpecRule_congr hr' hr' (seq_expr_heq hr' hseq_heq) (noneCase_heq hr')).trans
                      (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def schemeRelSpecToVal {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .schemeRelativeURLString s) : ValidSchemeRelative :=
  let v := viewSeq3 (unwrapSeq (viewRule t).hbody)
  ⟨opaqueHostAndPortSpecToVal (unwrapNT v.d2), optPathExprToOpt v.d3⟩

private theorem schemeRelSpecToVal_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .schemeRelativeURLString s) :
    specRenderSchemeRel (schemeRelSpecToVal t) = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | seq dseq =>
      cases hseq : viewSeq3 dseq with
      | mk s1 s2 s3 d1 d2 d3 hs =>
        cases d1 with
        | litScheme _ _ hk => simp at hk
        | litExact =>
          cases d2 with
          | nt dah =>
            cases ht with
            | noneCase =>
              dsimp only [schemeRelSpecToVal, specRenderSchemeRel]
              rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; simp only [unwrapNT_nt]
              rw [opaqueHostAndPortSpecToVal_render dah, optPathExprToOpt_render d3, ← hs]

private def schemeRelToSpec (uts : UTS46) (base : Option URLRecord)
    (d : ValidSchemeRelative) :
    URLSpecTree uts base .schemeRelativeURLString (specRenderSchemeRel d) :=
  mkSpecRule .schemeRelativeURLString
    (.seq (.cons (.litExact urlGrammarSpec.authorityPrefix (by decide))
      (.cons (.nt (opaqueHostAndPortToSpec uts base d.auth))
        (.cons (optPathToSpec uts base d.path?) .nil))))
    (.noneCase _)

private theorem schemeRelToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .schemeRelativeURLString s) :
    HEq (schemeRelToSpec uts base (schemeRelSpecToVal t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | seq dseq =>
      cases hseq : viewSeq3 dseq with
      | mk s1 s2 s3 d1 d2 d3 hs =>
        cases d1 with
        | litScheme _ _ hk => simp at hk
        | litExact =>
          cases d2 with
          | nt dah =>
            cases ht with
            | noneCase =>
              have hr := schemeRelSpecToVal_render t
              dsimp only [schemeRelSpecToVal] at hr
              rw [hvr] at hr; simp only [unwrapSeq_seq] at hr; rw [hseq] at hr; simp only [unwrapNT_nt] at hr
              have h_ah := opaqueHostAndPortToSpec_inv dah
              have hr_ah := opaqueHostAndPortSpecToVal_render dah
              have h_pt := optPathToSpec_inv d3
              have hr_pt := optPathExprToOpt_render d3
              have hseq_heq : HEq
                  (URLSpecSeqTree.cons (.litExact urlGrammarSpec.authorityPrefix (by decide))
                    (.cons (.nt (opaqueHostAndPortToSpec uts base (opaqueHostAndPortSpecToVal dah)))
                      (.cons (optPathToSpec uts base (optPathExprToOpt d3)) .nil))) dseq := by
                apply viewSeq3_congr dseq
                · rw [hseq]
                · rw [hseq]; exact nt_expr_heq .opaqueHostAndPortString hr_ah h_ah
                · rw [hseq]; exact h_pt
                · rw [hseq]
                · rw [hseq]; exact hr_ah
                · rw [hseq]; exact hr_pt
              dsimp only [schemeRelSpecToVal, schemeRelToSpec]
              rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; simp only [unwrapNT_nt]
              exact (mkSpecRule_congr hr hr (seq_expr_heq hr hseq_heq) (noneCase_heq hr)).trans
                (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def schemeRelSpecialSpecToVal {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .schemeRelativeSpecialURLString s) : ValidSchemeRelativeSpecial uts :=
  let v := viewSeq4 (unwrapSeq (viewRule t).hbody)
  ⟨hostSpecTree_to_host uts (unwrapHostNT v.d2), optPortSpecToOpt v.d3, optPathExprToOpt v.d4⟩

private theorem schemeRelSpecialSpecToVal_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .schemeRelativeSpecialURLString s) :
    specRenderSchemeRelSpecial (schemeRelSpecialSpecToVal t) = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | seq dseq =>
      cases hseq : viewSeq4 dseq with
      | mk s1 s2 s3 s4 d1 d2 d3 d4 hs =>
        cases d1 with
        | litScheme _ _ hk => simp at hk
        | litExact =>
          cases d2 with
          | hostNT dh =>
            cases ht with
            | noneCase =>
              dsimp only [schemeRelSpecialSpecToVal, specRenderSchemeRelSpecial]
              rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; simp only [unwrapHostNT_hostNT]
              rw [hostSpecTree_to_host_render uts dh, optPortSpecToOpt_render d3,
                optPathExprToOpt_render d4, ← hs]

private def schemeRelSpecialToSpec (uts : UTS46) (base : Option URLRecord)
    (d : ValidSchemeRelativeSpecial uts) :
    URLSpecTree uts base .schemeRelativeSpecialURLString (specRenderSchemeRelSpecial d) :=
  mkSpecRule .schemeRelativeSpecialURLString
    (.seq (.cons (.litExact urlGrammarSpec.authorityPrefix (by decide))
      (.cons (.hostNT (host_to_hostSpecTree uts d.host))
        (.cons (optPortToSpec uts base d.port?)
          (.cons (optPathToSpec uts base d.path?) .nil)))))
    (.noneCase _)

private theorem schemeRelSpecialToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .schemeRelativeSpecialURLString s) :
    HEq (schemeRelSpecialToSpec uts base (schemeRelSpecialSpecToVal t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | seq dseq =>
      cases hseq : viewSeq4 dseq with
      | mk s1 s2 s3 s4 d1 d2 d3 d4 hs =>
        cases d1 with
        | litScheme _ _ hk => simp at hk
        | litExact =>
          cases d2 with
          | hostNT dh =>
            cases ht with
            | noneCase =>
              have hr := schemeRelSpecialSpecToVal_render t
              dsimp only [schemeRelSpecialSpecToVal] at hr
              rw [hvr] at hr; simp only [unwrapSeq_seq] at hr; rw [hseq] at hr; simp only [unwrapHostNT_hostNT] at hr
              have h_h := host_to_hostSpecTree_inv' uts dh
              have hr_h := hostSpecTree_to_host_render uts dh
              have h_pt := optPortToSpec_inv d3
              have hr_pt := optPortSpecToOpt_render d3
              have h_pa := optPathToSpec_inv d4
              have hr_pa := optPathExprToOpt_render d4
              have hseq_heq : HEq
                  (URLSpecSeqTree.cons (.litExact urlGrammarSpec.authorityPrefix (by decide))
                    (.cons (.hostNT (host_to_hostSpecTree uts (hostSpecTree_to_host uts dh)))
                      (.cons (optPortToSpec uts base (optPortSpecToOpt d3))
                        (.cons (optPathToSpec uts base (optPathExprToOpt d4)) .nil)))) dseq := by
                apply viewSeq4_congr dseq
                · rw [hseq]
                · rw [hseq]; exact hostNT_expr_heq .validHostString hr_h h_h
                · rw [hseq]; exact h_pt
                · rw [hseq]; exact h_pa
                · rw [hseq]
                · rw [hseq]; exact hr_h
                · rw [hseq]; exact hr_pt
                · rw [hseq]; exact hr_pa
              dsimp only [schemeRelSpecialSpecToVal, schemeRelSpecialToSpec]
              rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; simp only [unwrapHostNT_hostNT]
              exact (mkSpecRule_congr hr hr (seq_expr_heq hr hseq_heq) (noneCase_heq hr)).trans
                (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def trailingQuerySpecToOpt {uts : UTS46} {base : Option URLRecord} {sBody : String} :
    {s : String} → URLTrailingSpec uts base (some (urlGrammarSpec.queryPrefix, "U+003F (?)", .urlQueryString)) sBody s →
    Option ValidURLQuery
  | _, .skipTrailing _ _ _ _ => none
  | _, .withTrailing _ _ _ _ _ dq => some (urlUnitsSpecToQuery dq)

private theorem trailingQuerySpecToOpt_skip {uts : UTS46} {base : Option URLRecord} {sBody : String} :
    trailingQuerySpecToOpt (.skipTrailing urlGrammarSpec.queryPrefix "U+003F (?)" .urlQueryString sBody :
      URLTrailingSpec uts base (some (urlGrammarSpec.queryPrefix, "U+003F (?)", .urlQueryString)) sBody sBody) = none := rfl

private theorem trailingQuerySpecToOpt_with {uts : UTS46} {base : Option URLRecord} {sBody sTail : String}
    (dq : URLSpecTree uts base .urlQueryString sTail) :
    trailingQuerySpecToOpt (.withTrailing urlGrammarSpec.queryPrefix "U+003F (?)" .urlQueryString sBody sTail dq) =
      some (urlUnitsSpecToQuery dq) := rfl

private theorem trailingQuerySpecToOpt_render {uts : UTS46} {base : Option URLRecord} {sBody s : String}
    (t : URLTrailingSpec uts base (some (urlGrammarSpec.queryPrefix, "U+003F (?)", .urlQueryString)) sBody s) :
    (match trailingQuerySpecToOpt t with
      | none => sBody
      | some q => sBody ++ String.singleton urlGrammarSpec.queryPrefix ++ q.render) = s := by
  cases t with
  | skipTrailing => rw [trailingQuerySpecToOpt_skip]
  | withTrailing _ _ _ _ _ dq =>
    rw [trailingQuerySpecToOpt_with]
    simp [urlUnitsSpecToQuery_render dq]

private def optQueryToTrailingSpec (uts : UTS46) (base : Option URLRecord)
    (sBody : String) : (q? : Option ValidURLQuery) →
    URLTrailingSpec uts base (some (urlGrammarSpec.queryPrefix, "U+003F (?)", .urlQueryString)) sBody
      (match q? with | none => sBody | some q => sBody ++ String.singleton urlGrammarSpec.queryPrefix ++ q.render)
  | none => .skipTrailing urlGrammarSpec.queryPrefix "U+003F (?)" .urlQueryString sBody
  | some q => .withTrailing urlGrammarSpec.queryPrefix "U+003F (?)" .urlQueryString sBody q.render
      (queryToUrlUnitsSpec uts base q)

private theorem optQueryToTrailingSpec_inv {uts : UTS46} {base : Option URLRecord} {sBody1 sBody2 s : String}
    (hsb : sBody1 = sBody2)
    (t : URLTrailingSpec uts base (some (urlGrammarSpec.queryPrefix, "U+003F (?)", .urlQueryString)) sBody2 s) :
    HEq (optQueryToTrailingSpec uts base sBody1 (trailingQuerySpecToOpt t)) t := by
  subst hsb
  cases t with
  | skipTrailing => rw [trailingQuerySpecToOpt_skip]; rfl
  | withTrailing _ _ _ _ _ dq =>
    rw [trailingQuerySpecToOpt_with]
    dsimp only [optQueryToTrailingSpec]
    exact withTrailing_heq urlGrammarSpec.queryPrefix "U+003F (?)" .urlQueryString sBody1
      (urlUnitsSpecToQuery_render dq) (queryToUrlUnitsSpec_inv dq)

private def relBodyToVal {uts : UTS46} {base : Option URLRecord} :
    {s : String} →
    URLSpecExprTree uts base (expectedURLRule .relativeURLString).rhs s →
    ValidRelativeBody uts base
  | _, @URLSpecExprTree.alt _ _ _ e he _ d =>
      match e with
      | .nt target =>
          if h1 : target = .pathAbsoluteNonAuthorityURLString then
            .pathAbsoluteNonAuth (pathAbsNonAuthSpecToVal (unwrapNT (castExprTree (congrArg URLGExpr.nt h1) d)))
          else if h2 : target = .pathRelativeSchemeLessURLString then
            .pathRelativeSchemeLess (pathRelSchemeLessSpecToVal (unwrapNT (castExprTree (congrArg URLGExpr.nt h2) d)))
          else False.elim (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h | h <;> cases h
            · exact h1 rfl
            · exact h2 rfl)
      | .switchOnBaseScheme a b c =>
          have habc : a = .nt .schemeRelativeSpecialURLString ∧ b = .nt .schemeRelativeFileURLString ∧ c = .nt .schemeRelativeURLString := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h | h <;> cases h; exact ⟨rfl, rfl, rfl⟩
          have hsw : URLGExpr.switchOnBaseScheme a b c = URLGExpr.switchOnBaseScheme
              (.nt .schemeRelativeSpecialURLString) (.nt .schemeRelativeFileURLString) (.nt .schemeRelativeURLString) := by
            rw [habc.1, habc.2.1, habc.2.2]
          match castExprTree hsw d with
          | .switchSpecial hb (.nt dsp) =>
              match hbase : base with
              | none => False.elim (by rcases hb with ⟨b', heq, _⟩; cases heq)
              | some b' => .schemeRelativeSpecial b' rfl
                  (by rcases hb with ⟨b'', heq, hsp⟩; cases heq; exact hsp)
                  (schemeRelSpecialSpecToVal dsp)
          | .switchFile hb (.nt df) =>
              match hbase : base with
              | none => False.elim (by rcases hb with ⟨b', heq, _⟩; cases heq)
              | some b' => .schemeRelativeFile b' rfl
                  (by rcases hb with ⟨b'', heq, hf⟩; cases heq; exact hf)
                  (schemeRelFileSpecToVal df)
          | .switchOther hb (.nt dsr) =>
              match hbase : base with
              | none => False.elim (by rcases hb with ⟨b', heq, _⟩; cases heq)
              | some b' => .schemeRelative b' rfl
                  (by rcases hb with ⟨b'', heq, hns⟩; cases heq; exact hns)
                  (schemeRelSpecToVal dsr)
      | .lit .. | .hostNT .. | .charLit .. | .seq .. | .alt .. | .opt .. | .optPrefixPair ..
      | .whenNonNullBase .. | .ifBaseOpaquePath ..
      | .urlSchemeDef | .urlPortDef .. | .sepByCount .. | .urlUnitsExcluding ..
      | .notStartingWithDoubleSlash .. | .notStartingWithSlash ..
      | .notStartingWithSchemeColon .. | .headNotSlash ..
      | .urlPathSegCases | .urlUnitsDef =>
          False.elim (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h | h <;> cases h)

private def relSpecToVal {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .relativeURLString s) : ValidRelativeBody uts base × Option ValidURLQuery :=
  (relBodyToVal (viewRule t).hbody, trailingQuerySpecToOpt (viewRule t).htail)

private theorem relSpecToVal_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .relativeURLString s) :
    (let p := relSpecToVal t
     match p.2 with
     | none => specRenderRelBody p.1
     | some q => specRenderRelBody p.1 ++ String.singleton urlGrammarSpec.queryPrefix ++ q.render) = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    have hqt := trailingQuerySpecToOpt_render ht
    have hbody : specRenderRelBody (relBodyToVal hb) = sBody := by
      cases hb with
      | alt he d =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · cases d with | nt dpa =>
            dsimp only [relBodyToVal, castExprTree, unwrapNT_nt, specRenderRelBody]
            exact pathAbsNonAuthSpecToVal_render dpa
        · cases d with | nt dpr =>
            dsimp only [relBodyToVal, castExprTree, unwrapNT_nt, specRenderRelBody]
            exact pathRelSchemeLessSpecToVal_render dpr
        · cases d with
          | switchSpecial hb' din =>
            cases din with | nt dsp =>
              rcases hb' with ⟨b, hbase, _⟩
              subst hbase
              simp only [relBodyToVal, castExprTree, specRenderRelBody]
              exact schemeRelSpecialSpecToVal_render dsp
          | switchFile hb' din =>
            cases din with | nt df =>
              rcases hb' with ⟨b, hbase, _⟩
              subst hbase
              simp only [relBodyToVal, castExprTree, specRenderRelBody]
              exact schemeRelFileSpecToVal_render df
          | switchOther hb' din =>
            cases din with | nt dsr =>
              rcases hb' with ⟨b, hbase, _⟩
              subst hbase
              simp only [relBodyToVal, castExprTree, specRenderRelBody]
              exact schemeRelSpecToVal_render dsr
    dsimp only [relSpecToVal]
    rw [hvr]; dsimp only
    rw [hbody, hqt]

private def relToSpec (uts : UTS46) (base : Option URLRecord)
    (body : ValidRelativeBody uts base) (q? : Option ValidURLQuery) :
    URLSpecTree uts base .relativeURLString
      (match q? with
       | none => specRenderRelBody body
       | some q => specRenderRelBody body ++ String.singleton urlGrammarSpec.queryPrefix ++ q.render) :=
  let bodyTree : URLSpecExprTree uts base (expectedURLRule .relativeURLString).rhs (specRenderRelBody body) :=
    match body with
    | .pathAbsoluteNonAuth pa =>
        .alt List.mem_cons_self (.nt (pathAbsNonAuthToSpec uts base pa))
    | .pathRelativeSchemeLess pr =>
        .alt (List.mem_cons_of_mem _ List.mem_cons_self) (.nt (pathRelSchemeLessToSpec uts base pr))
    | .schemeRelativeSpecial b hb hsp dsp =>
        .alt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (.switchSpecial ⟨b, hb, hsp⟩ (.nt (schemeRelSpecialToSpec uts base dsp)))
    | .schemeRelativeFile b hb hf df =>
        .alt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (.switchFile ⟨b, hb, hf⟩ (.nt (schemeRelFileToSpec uts base df)))
    | .schemeRelative b hb hnsp dsr =>
        .alt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (.switchOther ⟨b, hb, hnsp⟩ (.nt (schemeRelToSpec uts base dsr)))
  mkSpecRule .relativeURLString bodyTree (optQueryToTrailingSpec uts base (specRenderRelBody body) q?)

private theorem relToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .relativeURLString s) :
    HEq (relToSpec uts base (relSpecToVal t).1 (relSpecToVal t).2) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    have hr := relSpecToVal_render t
    dsimp only [relSpecToVal] at hr
    rw [hvr] at hr
    cases hb with
    | alt he d =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · cases d with | nt dpa =>
          have h_p := pathAbsNonAuthToSpec_inv dpa
          have hr_p := pathAbsNonAuthSpecToVal_render dpa
          have h_t := optQueryToTrailingSpec_inv hr_p ht
          dsimp only [relSpecToVal, relToSpec] at hr ⊢
          rw [hvr]; dsimp only [relBodyToVal, castExprTree, unwrapNT_nt] at hr ⊢
          exact (mkSpecRule_congr hr_p hr (alt_expr_heq hr_p (nt_expr_heq .pathAbsoluteNonAuthorityURLString hr_p h_p)) h_t).trans
            (heq_of_eq (mkSpecRule_of_viewRule hvr))
      · cases d with | nt dpr =>
          have h_p := pathRelSchemeLessToSpec_inv dpr
          have hr_p := pathRelSchemeLessSpecToVal_render dpr
          have h_t := optQueryToTrailingSpec_inv hr_p ht
          dsimp only [relSpecToVal, relToSpec] at hr ⊢
          rw [hvr]; dsimp only [relBodyToVal, castExprTree, unwrapNT_nt] at hr ⊢
          exact (mkSpecRule_congr hr_p hr (alt_expr_heq hr_p (nt_expr_heq .pathRelativeSchemeLessURLString hr_p h_p)) h_t).trans
            (heq_of_eq (mkSpecRule_of_viewRule hvr))
      · cases d with
        | switchSpecial hb' din =>
          cases din with | nt dsp =>
            rcases hb' with ⟨b, hbase, _⟩
            subst hbase
            have h_sp := schemeRelSpecialToSpec_inv dsp
            have hr_sp := schemeRelSpecialSpecToVal_render dsp
            have h_t := optQueryToTrailingSpec_inv hr_sp ht
            dsimp only [relSpecToVal, relToSpec] at hr ⊢
            rw [hvr]; simp only [relBodyToVal, castExprTree] at hr ⊢
            exact (mkSpecRule_congr hr_sp hr (alt_expr_heq hr_sp (switchSpecial_heq hr_sp (nt_expr_heq .schemeRelativeSpecialURLString hr_sp h_sp))) h_t).trans
              (heq_of_eq (mkSpecRule_of_viewRule hvr))
        | switchFile hb' din =>
          cases din with | nt df =>
            rcases hb' with ⟨b, hbase, _⟩
            subst hbase
            have h_f := schemeRelFileToSpec_inv df
            have hr_f := schemeRelFileSpecToVal_render df
            have h_t := optQueryToTrailingSpec_inv hr_f ht
            dsimp only [relSpecToVal, relToSpec] at hr ⊢
            rw [hvr]; simp only [relBodyToVal, castExprTree] at hr ⊢
            exact (mkSpecRule_congr hr_f hr (alt_expr_heq hr_f (switchFile_heq hr_f (nt_expr_heq .schemeRelativeFileURLString hr_f h_f))) h_t).trans
              (heq_of_eq (mkSpecRule_of_viewRule hvr))
        | switchOther hb' din =>
          cases din with | nt dsr =>
            rcases hb' with ⟨b, hbase, _⟩
            subst hbase
            have h_sr := schemeRelToSpec_inv dsr
            have hr_sr := schemeRelSpecToVal_render dsr
            have h_t := optQueryToTrailingSpec_inv hr_sr ht
            dsimp only [relSpecToVal, relToSpec] at hr ⊢
            rw [hvr]; simp only [relBodyToVal, castExprTree] at hr ⊢
            exact (mkSpecRule_congr hr_sr hr (alt_expr_heq hr_sr (switchOther_heq hr_sr (nt_expr_heq .schemeRelativeURLString hr_sr h_sr))) h_t).trans
              (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def relWithFragBodyToVal {uts : UTS46} {base : Option URLRecord}
    (hbReq : if urlGrammarSpec.requireBaseForRelative then base.isSome = true else True) :
    {s : String} →
    URLSpecExprTree uts base (expectedURLRule .relativeURLWithFragmentString).rhs s →
    ValidRelativeURLWithFragment urlGrammarSpec.requireBaseForRelative uts base
  | _, .ifBaseOpaqueTrue hop (.seq dseq) =>
      let v := viewSeq2 dseq
      match hbase : base with
      | none => False.elim (by rcases hop with ⟨b, heq, _⟩; cases heq)
      | some b => .opaqueBaseFrag b rfl
          (by rcases hop with ⟨b', heq, hhop⟩; cases heq; exact hhop)
          (urlUnitsSpecToFrag (unwrapNT v.d2))
  | _, .ifBaseOpaqueFalse hno (.seq dseq) =>
      let v := viewSeq2 dseq
      let (body, q?) := relSpecToVal (unwrapNT v.d1)
      let f? := optFragExprToOpt v.d2
      .nonOpaque
        (by
          dsimp only [urlGrammarSpec] at hbReq ⊢
          simp only [↓reduceIte] at hbReq ⊢
          exact ⟨hbReq, fun b hb => by intro he; rw [hno b hb] at he; cases he⟩)
        body q? f?

private theorem relWithFragBodyToVal_true {uts : UTS46} {base : Option URLRecord}
    (hbReq : if urlGrammarSpec.requireBaseForRelative then base.isSome = true else True)
    {s : String} (b : URLRecord) (hb : base = some b) (hop : ∃ b', base = some b' ∧ b'.opaquePath = true)
    (dseq : URLSpecSeqTree uts base [.charLit urlGrammarSpec.fragPrefix "U+0023 (#)", .nt .urlFragmentString] s) :
    relWithFragBodyToVal hbReq (.ifBaseOpaqueTrue hop (.seq dseq)) =
      hb ▸ .opaqueBaseFrag b rfl
        (by rcases hop with ⟨b', heq, hhop⟩; rw [hb] at heq; cases heq; exact hhop)
        (urlUnitsSpecToFrag (unwrapNT (viewSeq2 dseq).d2)) := by
  subst hb; rfl

private theorem relWithFragBodyToVal_false {uts : UTS46} {base : Option URLRecord}
    (hbReq : if urlGrammarSpec.requireBaseForRelative then base.isSome = true else True)
    {s : String} (hno : ∀ b, base = some b → b.opaquePath = false)
    (dseq : URLSpecSeqTree uts base [.nt .relativeURLString, .optPrefixPair urlGrammarSpec.fragPrefix "U+0023 (#)" .urlFragmentString] s) :
    relWithFragBodyToVal hbReq (.ifBaseOpaqueFalse hno (.seq dseq)) =
      let v := viewSeq2 dseq
      let (body, q?) := relSpecToVal (unwrapNT v.d1)
      let f? := optFragExprToOpt v.d2
      .nonOpaque
        (by
          dsimp only [urlGrammarSpec] at hbReq ⊢
          simp only [↓reduceIte] at hbReq ⊢
          exact ⟨hbReq, fun b hb => by intro he; rw [hno b hb] at he; cases he⟩)
        body q? f? := rfl

private def relWithFragSpecToVal {uts : UTS46} {base : Option URLRecord} {s : String}
    (hbReq : if urlGrammarSpec.requireBaseForRelative then base.isSome = true else True)
    (t : URLSpecTree uts base .relativeURLWithFragmentString s) :
    ValidRelativeURLWithFragment urlGrammarSpec.requireBaseForRelative uts base :=
  relWithFragBodyToVal hbReq (viewRule t).hbody

private theorem relWithFragSpecToVal_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (hbReq : if urlGrammarSpec.requireBaseForRelative then base.isSome = true else True)
    (t : URLSpecTree uts base .relativeURLWithFragmentString s) :
    specRenderRelWithFrag (relWithFragSpecToVal hbReq t) = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | ifBaseOpaqueTrue hop din =>
      cases din with | seq dseq =>
        cases hseq : viewSeq2 dseq with
        | mk s1 s2 d1 d2 hs =>
          cases d1 with | charLit =>
            cases d2 with | nt dfrag =>
              cases ht with | noneCase =>
                rcases hop with ⟨b, hbase, _⟩
                subst hbase
                dsimp only [relWithFragSpecToVal]; rw [hvr]; simp only [relWithFragBodyToVal]
                rw [hseq]; simp only [unwrapNT_nt, specRenderRelWithFrag]
                rw [urlUnitsSpecToFrag_render dfrag, ← hs]
    | ifBaseOpaqueFalse hno din =>
      cases din with | seq dseq =>
        cases hseq : viewSeq2 dseq with
        | mk s1 s2 d1 d2 hs =>
          cases d1 with | nt drel =>
            cases ht with | noneCase =>
              dsimp only [relWithFragSpecToVal, specRenderRelWithFrag]
              rw [hvr]; simp only [relWithFragBodyToVal]; rw [hseq]; simp only [unwrapNT_nt]
              rw [relSpecToVal_render drel, optFragExprToOpt_render d2, ← hs]

private def relWithFragToSpec (uts : UTS46) (base : Option URLRecord)
    (rel : ValidRelativeURLWithFragment urlGrammarSpec.requireBaseForRelative uts base) :
    URLSpecTree uts base .relativeURLWithFragmentString (specRenderRelWithFrag rel) :=
  match rel with
  | .opaqueBaseFrag b hb hop frag =>
      mkSpecRule .relativeURLWithFragmentString
        (.ifBaseOpaqueTrue ⟨b, hb, hop⟩
          (.seq (.cons (.charLit urlGrammarSpec.fragPrefix "U+0023 (#)")
            (.cons (.nt (fragToUrlUnitsSpec uts base frag)) .nil))))
        (.noneCase _)
  | .nonOpaque hbase body q? f? =>
      mkSpecRule .relativeURLWithFragmentString
        (.ifBaseOpaqueFalse
          (by
            intro b hb
            have hnb : ∀ b, base = some b → ¬ b.opaquePath := by
              dsimp only [urlGrammarSpec] at hbase
              simp only [↓reduceIte] at hbase
              exact hbase.2
            exact Bool.eq_false_iff.mpr (hnb b hb))
          (.seq (.cons (.nt (relToSpec uts base body q?)) (.cons (optFragToSpec uts base f?) .nil))))
        (.noneCase _)

private theorem relWithFragToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (hbReq : if urlGrammarSpec.requireBaseForRelative then base.isSome = true else True)
    (t : URLSpecTree uts base .relativeURLWithFragmentString s) :
    HEq (relWithFragToSpec uts base (relWithFragSpecToVal hbReq t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    have hr := relWithFragSpecToVal_render hbReq t
    dsimp only [relWithFragSpecToVal] at hr
    rw [hvr] at hr
    cases hb with
    | ifBaseOpaqueTrue hop din =>
      cases din with | seq dseq =>
        cases hseq : viewSeq2 dseq with
        | mk s1 s2 d1 d2 hs =>
          cases d1 with | charLit =>
            cases d2 with | nt dfrag =>
              cases ht with | noneCase =>
                rcases hop with ⟨b, hbase, _⟩
                subst hbase
                have h_f := fragToUrlUnitsSpec_inv dfrag
                have hr_f := urlUnitsSpecToFrag_render dfrag
                have hseq_heq : HEq
                    (URLSpecSeqTree.cons (.charLit urlGrammarSpec.fragPrefix "U+0023 (#)")
                      (.cons (.nt (fragToUrlUnitsSpec uts (some b) (urlUnitsSpecToFrag dfrag))) .nil)) dseq := by
                  apply viewSeq2_congr dseq
                  · rw [hseq]
                  · rw [hseq]; exact nt_expr_heq .urlFragmentString hr_f h_f
                  · rw [hseq]
                  · rw [hseq]; exact hr_f
                dsimp only [relWithFragSpecToVal] at hr ⊢
                rw [hvr]; rw [relWithFragBodyToVal_true _ b rfl] at hr ⊢; dsimp only at hr ⊢
                rw [hseq] at hr ⊢; simp only [unwrapNT_nt] at hr ⊢
                dsimp only [relWithFragToSpec]
                exact (mkSpecRule_congr hr hr (ifBaseOpaqueTrue_heq hr (seq_expr_heq hr hseq_heq)) (noneCase_heq hr)).trans
                  (heq_of_eq (mkSpecRule_of_viewRule hvr))
    | ifBaseOpaqueFalse hno din =>
      cases din with | seq dseq =>
        cases hseq : viewSeq2 dseq with
        | mk s1 s2 d1 d2 hs =>
          cases d1 with | nt drel =>
            cases ht with | noneCase =>
              have h_r := relToSpec_inv drel
              have hr_r := relSpecToVal_render drel
              have h_f := optFragToSpec_inv d2
              have hr_f := optFragExprToOpt_render d2
              have hseq_heq : HEq
                  (URLSpecSeqTree.cons (.nt (relToSpec uts base (relSpecToVal drel).1 (relSpecToVal drel).2))
                    (.cons (optFragToSpec uts base (optFragExprToOpt d2)) .nil)) dseq := by
                apply viewSeq2_congr dseq
                · rw [hseq]; exact nt_expr_heq .relativeURLString hr_r h_r
                · rw [hseq]; exact h_f
                · rw [hseq]; exact hr_r
                · rw [hseq]; exact hr_f
              dsimp only [relWithFragSpecToVal] at hr ⊢
              rw [hvr]; rw [relWithFragBodyToVal_false] at hr ⊢; dsimp only at hr ⊢
              rw [hseq] at hr ⊢; simp only [unwrapNT_nt] at hr ⊢
              dsimp only [relWithFragToSpec]
              exact (mkSpecRule_congr hr hr (ifBaseOpaqueFalse_heq hr (seq_expr_heq hr hseq_heq)) (noneCase_heq hr)).trans
                (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def absBodyToVal {uts : UTS46} {base : Option URLRecord}
    (q? : Option ValidURLQuery) :
    {s : String} →
    URLSpecExprTree uts base (expectedURLRule .absoluteURLString).rhs s →
    ValidAbsoluteURL uts
  | _, @URLSpecExprTree.alt _ _ _ e he _ d =>
      match e with
      | .seq items =>
          match items with
          | [a, b, c] =>
              match a with
              | .lit tag =>
                  if h1 : tag = "special-not-file-scheme" then
                    have hitems : [.lit tag, b, c] =
                        [.lit "special-not-file-scheme", .charLit ':' "U+003A (:)", .nt .schemeRelativeSpecialURLString] := by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with h | h | h <;> cases h
                      · rfl
                      · exact absurd h1 (by decide)
                      · exact absurd h1 (by decide)
                    match viewSeq3 (unwrapSeq (@castExprTree uts base (.seq [.lit tag, b, c]) _ _ (congrArg URLGExpr.seq hitems) d)) with
                    | ⟨_, _, _, .litScheme _ sch hk, _, d3, _⟩ =>
                        .special sch
                          (by rcases hk with ⟨_, h⟩ | ⟨hs, _⟩ | ⟨hs, _⟩; exact h; exact absurd hs (by decide); exact absurd hs (by decide))
                          (schemeRelSpecialSpecToVal (unwrapNT d3)) q?
                    | ⟨_, _, _, .litExact _ hne, _, _, _⟩ => False.elim (hne.1 rfl)
                  else if h2 : tag = "non-special-scheme" then
                    have hitems : [.lit tag, b, c] =
                        [.lit "non-special-scheme", .charLit ':' "U+003A (:)",
                          .alt [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString]] := by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with h | h | h <;> cases h
                      · exact absurd rfl h1
                      · rfl
                      · exact absurd h2 (by decide)
                    match viewSeq3 (unwrapSeq (@castExprTree uts base (.seq [.lit tag, b, c]) _ _ (congrArg URLGExpr.seq hitems) d)) with
                    | ⟨_, _, _, .litScheme _ sch hk, _, @URLSpecExprTree.alt _ _ _ e2 he2 _ d2, _⟩ =>
                        let body : ValidNonSpecialBody :=
                          match e2 with
                          | .nt target =>
                              if ht1 : target = URLNT.schemeRelativeURLString then
                                ValidNonSpecialBody.schemeRelative (schemeRelSpecToVal (unwrapNT (castExprTree (congrArg URLGExpr.nt ht1) d2)))
                              else if ht2 : target = URLNT.pathAbsoluteNonAuthorityURLString then
                                ValidNonSpecialBody.pathAbsoluteNonAuth (pathAbsNonAuthSpecToVal (unwrapNT (castExprTree (congrArg URLGExpr.nt ht2) d2)))
                              else if ht3 : target = URLNT.opaquePathURLString then
                                ValidNonSpecialBody.opaquePath (opaquePathSpecToOpaque (unwrapNT (castExprTree (congrArg URLGExpr.nt ht3) d2)))
                              else False.elim (by
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
                                rcases he2 with h | h | h <;> cases h
                                · exact absurd rfl ht1
                                · exact absurd rfl ht2
                                · exact absurd rfl ht3)
                          | .lit .. | .hostNT .. | .charLit .. | .seq .. | .alt .. | .opt .. | .optPrefixPair ..
                          | .whenNonNullBase .. | .ifBaseOpaquePath .. | .switchOnBaseScheme ..
                          | .urlSchemeDef | .urlPortDef .. | .sepByCount .. | .urlUnitsExcluding ..
                          | .notStartingWithDoubleSlash .. | .notStartingWithSlash ..
                          | .notStartingWithSchemeColon .. | .headNotSlash ..
                          | .urlPathSegCases | .urlUnitsDef =>
                              False.elim (by
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
                                rcases he2 with h | h | h <;> cases h)
                        .nonSpecial sch
                          (by rcases hk with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨_, h⟩; exact absurd hs (by decide); exact absurd hs (by decide); exact h)
                          body q?
                    | ⟨_, _, _, .litExact _ hne, _, _, _⟩ => False.elim (hne.2.2 rfl)
                  else if h3 : tag = "file-scheme" then
                    have hitems : [.lit tag, b, c] =
                        [.lit "file-scheme", .charLit ':' "U+003A (:)", .nt .schemeRelativeFileURLString] := by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with h | h | h <;> cases h
                      · exact absurd rfl h1
                      · exact absurd rfl h2
                      · rfl
                    match viewSeq3 (unwrapSeq (@castExprTree uts base (.seq [.lit tag, b, c]) _ _ (congrArg URLGExpr.seq hitems) d)) with
                    | ⟨_, _, _, .litScheme _ sch hk, _, d3, _⟩ =>
                        .file sch
                          (by rcases hk with ⟨hs, _⟩ | ⟨_, h⟩ | ⟨hs, _⟩; exact absurd hs (by decide); exact h; exact absurd hs (by decide))
                          (schemeRelFileSpecToVal (unwrapNT d3)) q?
                    | ⟨_, _, _, .litExact _ hne, _, _, _⟩ => False.elim (hne.2.1 rfl)
                  else False.elim (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with h | h | h <;> cases h
                    · exact h1 rfl
                    · exact h2 rfl
                    · exact h3 rfl)
              | .nt .. | .hostNT .. | .charLit .. | .seq .. | .alt .. | .opt .. | .optPrefixPair ..
              | .whenNonNullBase .. | .ifBaseOpaquePath .. | .switchOnBaseScheme ..
              | .urlSchemeDef | .urlPortDef .. | .sepByCount .. | .urlUnitsExcluding ..
              | .notStartingWithDoubleSlash .. | .notStartingWithSlash ..
              | .notStartingWithSchemeColon .. | .headNotSlash ..
              | .urlPathSegCases | .urlUnitsDef =>
                  False.elim (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with h | h | h <;> cases h)
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
              False.elim (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with h | h | h <;> cases h)
      | .lit .. | .nt .. | .hostNT .. | .charLit .. | .alt .. | .opt .. | .optPrefixPair ..
      | .whenNonNullBase .. | .ifBaseOpaquePath .. | .switchOnBaseScheme ..
      | .urlSchemeDef | .urlPortDef .. | .sepByCount .. | .urlUnitsExcluding ..
      | .notStartingWithDoubleSlash .. | .notStartingWithSlash ..
      | .notStartingWithSchemeColon .. | .headNotSlash ..
      | .urlPathSegCases | .urlUnitsDef =>
          False.elim (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h | h <;> cases h)

private theorem absBodyToVal_special {uts : UTS46} {base : Option URLRecord}
    (q? : Option ValidURLQuery) {s s3 : String}
    (he : URLGExpr.seq [.lit "special-not-file-scheme", .charLit ':' "U+003A (:)", .nt .schemeRelativeSpecialURLString] ∈
      (match (expectedURLRule .absoluteURLString).rhs with | .alt alts => alts | _ => []))
    (dseq : URLSpecSeqTree uts base [.lit "special-not-file-scheme", .charLit ':' "U+003A (:)", .nt .schemeRelativeSpecialURLString] s)
    (sch : ValidURLScheme) (hk : ("special-not-file-scheme" = "special-not-file-scheme" ∧ sch.kind = .special) ∨
      ("special-not-file-scheme" = "file-scheme" ∧ sch.kind = .file) ∨
      ("special-not-file-scheme" = "non-special-scheme" ∧ sch.kind = .nonSpecial))
    (dsp : URLSpecTree uts base .schemeRelativeSpecialURLString s3)
    (hs : s = sch.raw ++ (String.singleton urlGrammarSpec.schemeSep ++ (s3 ++ "")))
    (hseq : viewSeq3 dseq = ⟨sch.raw, String.singleton urlGrammarSpec.schemeSep, s3,
      .litScheme "special-not-file-scheme" sch hk, .charLit ':' "U+003A (:)", .nt dsp, hs⟩) :
    absBodyToVal q? (.alt he (.seq dseq)) =
      .special sch
        (by rcases hk with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; exact absurd h (by decide); exact absurd h (by decide))
        (schemeRelSpecialSpecToVal dsp) q? := by
  cases dseq with | cons d1 r1 => cases r1 with | cons d2 r2 => cases r2 with | cons d3 r3 => cases r3 with | nil =>
    cases hseq; rfl

private theorem absBodyToVal_nonSpecial_sr {uts : UTS46} {base : Option URLRecord}
    (q? : Option ValidURLQuery) {s s3 : String}
    (he : URLGExpr.seq [.lit "non-special-scheme", .charLit ':' "U+003A (:)",
      .alt [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString]] ∈
      (match (expectedURLRule .absoluteURLString).rhs with | .alt alts => alts | _ => []))
    (dseq : URLSpecSeqTree uts base [.lit "non-special-scheme", .charLit ':' "U+003A (:)",
      .alt [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString]] s)
    (sch : ValidURLScheme) (hk : ("non-special-scheme" = "special-not-file-scheme" ∧ sch.kind = .special) ∨
      ("non-special-scheme" = "file-scheme" ∧ sch.kind = .file) ∨
      ("non-special-scheme" = "non-special-scheme" ∧ sch.kind = .nonSpecial))
    (he2 : URLGExpr.nt .schemeRelativeURLString ∈
      [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString])
    (dsr : URLSpecTree uts base .schemeRelativeURLString s3)
    (hs : s = sch.raw ++ (String.singleton urlGrammarSpec.schemeSep ++ (s3 ++ "")))
    (hseq : viewSeq3 dseq = ⟨sch.raw, String.singleton urlGrammarSpec.schemeSep, s3,
      .litScheme "non-special-scheme" sch hk, .charLit ':' "U+003A (:)", .alt he2 (.nt dsr), hs⟩) :
    absBodyToVal q? (.alt he (.seq dseq)) =
      .nonSpecial sch
        (by rcases hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩; exact absurd h (by decide); exact absurd h (by decide); exact h)
        (.schemeRelative (schemeRelSpecToVal dsr)) q? := by
  cases dseq with | cons d1 r1 => cases r1 with | cons d2 r2 => cases r2 with | cons d3 r3 => cases r3 with | nil =>
    cases hseq; rfl

private theorem absBodyToVal_nonSpecial_pa {uts : UTS46} {base : Option URLRecord}
    (q? : Option ValidURLQuery) {s s3 : String}
    (he : URLGExpr.seq [.lit "non-special-scheme", .charLit ':' "U+003A (:)",
      .alt [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString]] ∈
      (match (expectedURLRule .absoluteURLString).rhs with | .alt alts => alts | _ => []))
    (dseq : URLSpecSeqTree uts base [.lit "non-special-scheme", .charLit ':' "U+003A (:)",
      .alt [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString]] s)
    (sch : ValidURLScheme) (hk : ("non-special-scheme" = "special-not-file-scheme" ∧ sch.kind = .special) ∨
      ("non-special-scheme" = "file-scheme" ∧ sch.kind = .file) ∨
      ("non-special-scheme" = "non-special-scheme" ∧ sch.kind = .nonSpecial))
    (he2 : URLGExpr.nt .pathAbsoluteNonAuthorityURLString ∈
      [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString])
    (dpa : URLSpecTree uts base .pathAbsoluteNonAuthorityURLString s3)
    (hs : s = sch.raw ++ (String.singleton urlGrammarSpec.schemeSep ++ (s3 ++ "")))
    (hseq : viewSeq3 dseq = ⟨sch.raw, String.singleton urlGrammarSpec.schemeSep, s3,
      .litScheme "non-special-scheme" sch hk, .charLit ':' "U+003A (:)", .alt he2 (.nt dpa), hs⟩) :
    absBodyToVal q? (.alt he (.seq dseq)) =
      .nonSpecial sch
        (by rcases hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩; exact absurd h (by decide); exact absurd h (by decide); exact h)
        (.pathAbsoluteNonAuth (pathAbsNonAuthSpecToVal dpa)) q? := by
  cases dseq with | cons d1 r1 => cases r1 with | cons d2 r2 => cases r2 with | cons d3 r3 => cases r3 with | nil =>
    cases hseq; rfl

private theorem absBodyToVal_nonSpecial_op {uts : UTS46} {base : Option URLRecord}
    (q? : Option ValidURLQuery) {s s3 : String}
    (he : URLGExpr.seq [.lit "non-special-scheme", .charLit ':' "U+003A (:)",
      .alt [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString]] ∈
      (match (expectedURLRule .absoluteURLString).rhs with | .alt alts => alts | _ => []))
    (dseq : URLSpecSeqTree uts base [.lit "non-special-scheme", .charLit ':' "U+003A (:)",
      .alt [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString]] s)
    (sch : ValidURLScheme) (hk : ("non-special-scheme" = "special-not-file-scheme" ∧ sch.kind = .special) ∨
      ("non-special-scheme" = "file-scheme" ∧ sch.kind = .file) ∨
      ("non-special-scheme" = "non-special-scheme" ∧ sch.kind = .nonSpecial))
    (he2 : URLGExpr.nt .opaquePathURLString ∈
      [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString])
    (dop : URLSpecTree uts base .opaquePathURLString s3)
    (hs : s = sch.raw ++ (String.singleton urlGrammarSpec.schemeSep ++ (s3 ++ "")))
    (hseq : viewSeq3 dseq = ⟨sch.raw, String.singleton urlGrammarSpec.schemeSep, s3,
      .litScheme "non-special-scheme" sch hk, .charLit ':' "U+003A (:)", .alt he2 (.nt dop), hs⟩) :
    absBodyToVal q? (.alt he (.seq dseq)) =
      .nonSpecial sch
        (by rcases hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩; exact absurd h (by decide); exact absurd h (by decide); exact h)
        (.opaquePath (opaquePathSpecToOpaque dop)) q? := by
  cases dseq with | cons d1 r1 => cases r1 with | cons d2 r2 => cases r2 with | cons d3 r3 => cases r3 with | nil =>
    cases hseq; rfl

private theorem absBodyToVal_file {uts : UTS46} {base : Option URLRecord}
    (q? : Option ValidURLQuery) {s s3 : String}
    (he : URLGExpr.seq [.lit "file-scheme", .charLit ':' "U+003A (:)", .nt .schemeRelativeFileURLString] ∈
      (match (expectedURLRule .absoluteURLString).rhs with | .alt alts => alts | _ => []))
    (dseq : URLSpecSeqTree uts base [.lit "file-scheme", .charLit ':' "U+003A (:)", .nt .schemeRelativeFileURLString] s)
    (sch : ValidURLScheme) (hk : ("file-scheme" = "special-not-file-scheme" ∧ sch.kind = .special) ∨
      ("file-scheme" = "file-scheme" ∧ sch.kind = .file) ∨
      ("file-scheme" = "non-special-scheme" ∧ sch.kind = .nonSpecial))
    (df : URLSpecTree uts base .schemeRelativeFileURLString s3)
    (hs : s = sch.raw ++ (String.singleton urlGrammarSpec.schemeSep ++ (s3 ++ "")))
    (hseq : viewSeq3 dseq = ⟨sch.raw, String.singleton urlGrammarSpec.schemeSep, s3,
      .litScheme "file-scheme" sch hk, .charLit ':' "U+003A (:)", .nt df, hs⟩) :
    absBodyToVal q? (.alt he (.seq dseq)) =
      .file sch
        (by rcases hk with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩; exact absurd h (by decide); exact h; exact absurd h (by decide))
        (schemeRelFileSpecToVal df) q? := by
  cases dseq with | cons d1 r1 => cases r1 with | cons d2 r2 => cases r2 with | cons d3 r3 => cases r3 with | nil =>
    cases hseq; rfl

private def absSpecToVal {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .absoluteURLString s) : ValidAbsoluteURL uts :=
  absBodyToVal (trailingQuerySpecToOpt (viewRule t).htail) (viewRule t).hbody

private theorem absSpecToVal_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .absoluteURLString s) :
    specRenderAbs (absSpecToVal t) = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    have hqt := trailingQuerySpecToOpt_render ht
    have hbody : specRenderAbsBody (absBodyToVal (trailingQuerySpecToOpt ht) hb) = sBody := by
      cases hb with
      | alt he d =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · cases d with | seq dseq =>
            cases hseq : viewSeq3 dseq with | mk s1 s2 s3 d1 d2 d3 hs =>
              cases d1 with
              | litScheme _ sch hk =>
                cases d2 with | charLit =>
                  cases d3 with | nt dsp =>
                    rw [absBodyToVal_special _ he dseq sch hk dsp hs hseq]
                    dsimp only [specRenderAbsBody]
                    rw [schemeRelSpecialSpecToVal_render dsp, ← hs]
              | litExact _ hne => exfalso; exact hne.1 rfl
        · cases d with | seq dseq =>
            cases hseq : viewSeq3 dseq with | mk s1 s2 s3 d1 d2 d3 hs =>
              cases d1 with
              | litScheme _ sch hk =>
                cases d2 with | charLit =>
                  cases d3 with | alt he2 d2' =>
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
                    rcases he2 with rfl | rfl | rfl
                    · cases d2' with | nt dsr =>
                        rw [absBodyToVal_nonSpecial_sr _ he dseq sch hk he2 dsr hs hseq]
                        dsimp only [specRenderAbsBody]
                        rw [schemeRelSpecToVal_render dsr, ← hs]
                    · cases d2' with | nt dpa =>
                        rw [absBodyToVal_nonSpecial_pa _ he dseq sch hk he2 dpa hs hseq]
                        dsimp only [specRenderAbsBody]
                        rw [pathAbsNonAuthSpecToVal_render dpa, ← hs]
                    · cases d2' with | nt dop =>
                        rw [absBodyToVal_nonSpecial_op _ he dseq sch hk he2 dop hs hseq]
                        dsimp only [specRenderAbsBody]
                        have hop : (opaquePathSpecToOpaque dop).body.render = s3 := by
                          cases hvop : viewRule dop with | mk sbop hbop htop =>
                            cases hbop with | headNotSlash din _ =>
                              cases din with | urlUnitsExcl =>
                                cases htop with | noneCase =>
                                  dsimp only [opaquePathSpecToOpaque]; rw [hvop]; rfl
                        rw [hop, ← hs]
              | litExact _ hne => exfalso; exact hne.2.2 rfl
        · cases d with | seq dseq =>
            cases hseq : viewSeq3 dseq with | mk s1 s2 s3 d1 d2 d3 hs =>
              cases d1 with
              | litScheme _ sch hk =>
                cases d2 with | charLit =>
                  cases d3 with | nt df =>
                    rw [absBodyToVal_file _ he dseq sch hk df hs hseq]
                    dsimp only [specRenderAbsBody]
                    rw [schemeRelFileSpecToVal_render df, ← hs]
              | litExact _ hne => exfalso; exact hne.2.1 rfl
    dsimp only [absSpecToVal]
    rw [hvr]; dsimp only
    cases hval : absBodyToVal (trailingQuerySpecToOpt ht) hb with
    | special sch hsp body q? =>
        have hq : q? = trailingQuerySpecToOpt ht := by
          cases hb with | alt he d =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl
            · cases d with | seq dseq =>
                cases hseq : viewSeq3 dseq with | mk _ _ _ d1 _ d3 _ =>
                  cases d1 with
                  | litScheme => cases d3 with | nt => simp only [absBodyToVal, castExprTree, unwrapSeq_seq] at hval; rw [hseq] at hval; cases hval; rfl
                  | litExact _ hne => exfalso; exact hne.1 rfl
            · cases d with | seq dseq =>
                cases hseq : viewSeq3 dseq with | mk _ _ _ d1 _ d3 _ =>
                  cases d1 with
                  | litScheme => cases d3 with | alt => simp only [absBodyToVal, castExprTree, unwrapSeq_seq] at hval; rw [hseq] at hval; cases hval
                  | litExact _ hne => exfalso; exact hne.2.2 rfl
            · cases d with | seq dseq =>
                cases hseq : viewSeq3 dseq with | mk _ _ _ d1 _ d3 _ =>
                  cases d1 with
                  | litScheme => cases d3 with | nt => simp only [absBodyToVal, castExprTree, unwrapSeq_seq] at hval; rw [hseq] at hval; cases hval
                  | litExact _ hne => exfalso; exact hne.2.1 rfl
        rw [hval] at hbody; subst hq; dsimp only [specRenderAbs]; rw [hbody, hqt]
    | nonSpecial sch hnsp body q? =>
        have hq : q? = trailingQuerySpecToOpt ht := by
          cases hb with | alt he d =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl
            · cases d with | seq dseq =>
                cases hseq : viewSeq3 dseq with | mk _ _ _ d1 _ d3 _ =>
                  cases d1 with
                  | litScheme => cases d3 with | nt => simp only [absBodyToVal, castExprTree, unwrapSeq_seq] at hval; rw [hseq] at hval; cases hval
                  | litExact _ hne => exfalso; exact hne.1 rfl
            · cases d with | seq dseq =>
                cases hseq : viewSeq3 dseq with | mk _ _ _ d1 _ d3 _ =>
                  cases d1 with
                  | litScheme => cases d3 with | alt => simp only [absBodyToVal, castExprTree, unwrapSeq_seq] at hval; rw [hseq] at hval; cases hval; rfl
                  | litExact _ hne => exfalso; exact hne.2.2 rfl
            · cases d with | seq dseq =>
                cases hseq : viewSeq3 dseq with | mk _ _ _ d1 _ d3 _ =>
                  cases d1 with
                  | litScheme => cases d3 with | nt => simp only [absBodyToVal, castExprTree, unwrapSeq_seq] at hval; rw [hseq] at hval; cases hval
                  | litExact _ hne => exfalso; exact hne.2.1 rfl
        rw [hval] at hbody; subst hq; dsimp only [specRenderAbs]; rw [hbody, hqt]
    | file sch hf body q? =>
        have hq : q? = trailingQuerySpecToOpt ht := by
          cases hb with | alt he d =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl
            · cases d with | seq dseq =>
                cases hseq : viewSeq3 dseq with | mk _ _ _ d1 _ d3 _ =>
                  cases d1 with
                  | litScheme => cases d3 with | nt => simp only [absBodyToVal, castExprTree, unwrapSeq_seq] at hval; rw [hseq] at hval; cases hval
                  | litExact _ hne => exfalso; exact hne.1 rfl
            · cases d with | seq dseq =>
                cases hseq : viewSeq3 dseq with | mk _ _ _ d1 _ d3 _ =>
                  cases d1 with
                  | litScheme => cases d3 with | alt => simp only [absBodyToVal, castExprTree, unwrapSeq_seq] at hval; rw [hseq] at hval; cases hval
                  | litExact _ hne => exfalso; exact hne.2.2 rfl
            · cases d with | seq dseq =>
                cases hseq : viewSeq3 dseq with | mk _ _ _ d1 _ d3 _ =>
                  cases d1 with
                  | litScheme => cases d3 with | nt => simp only [absBodyToVal, castExprTree, unwrapSeq_seq] at hval; rw [hseq] at hval; cases hval; rfl
                  | litExact _ hne => exfalso; exact hne.2.1 rfl
        rw [hval] at hbody; subst hq; dsimp only [specRenderAbs]; rw [hbody, hqt]

private def absToSpec (uts : UTS46) (base : Option URLRecord) (abs : ValidAbsoluteURL uts) :
    URLSpecTree uts base .absoluteURLString (specRenderAbs abs) :=
  match abs with
  | .special sch hsp body q? =>
      mkSpecRule .absoluteURLString
        (.alt List.mem_cons_self
          (.seq (.cons (.litScheme "special-not-file-scheme" sch (Or.inl ⟨rfl, hsp⟩))
            (.cons (.charLit urlGrammarSpec.schemeSep "U+003A (:)")
              (.cons (.nt (schemeRelSpecialToSpec uts base body)) .nil)))))
        (optQueryToTrailingSpec uts base (specRenderAbsBody (.special sch hsp body q?)) q?)
  | .nonSpecial sch hnsp body q? =>
      match body with
      | .schemeRelative sr =>
          mkSpecRule .absoluteURLString
            (.alt (List.mem_cons_of_mem _ List.mem_cons_self)
              (.seq (.cons (.litScheme "non-special-scheme" sch (Or.inr (Or.inr ⟨rfl, hnsp⟩)))
                (.cons (.charLit urlGrammarSpec.schemeSep "U+003A (:)")
                  (.cons (.alt List.mem_cons_self (.nt (schemeRelToSpec uts base sr))) .nil)))))
            (optQueryToTrailingSpec uts base (specRenderAbsBody (.nonSpecial sch hnsp (.schemeRelative sr) q?)) q?)
      | .pathAbsoluteNonAuth pa =>
          mkSpecRule .absoluteURLString
            (.alt (List.mem_cons_of_mem _ List.mem_cons_self)
              (.seq (.cons (.litScheme "non-special-scheme" sch (Or.inr (Or.inr ⟨rfl, hnsp⟩)))
                (.cons (.charLit urlGrammarSpec.schemeSep "U+003A (:)")
                  (.cons (.alt (List.mem_cons_of_mem _ List.mem_cons_self) (.nt (pathAbsNonAuthToSpec uts base pa))) .nil)))))
            (optQueryToTrailingSpec uts base (specRenderAbsBody (.nonSpecial sch hnsp (.pathAbsoluteNonAuth pa) q?)) q?)
      | .opaquePath op =>
          mkSpecRule .absoluteURLString
            (.alt (List.mem_cons_of_mem _ List.mem_cons_self)
              (.seq (.cons (.litScheme "non-special-scheme" sch (Or.inr (Or.inr ⟨rfl, hnsp⟩)))
                (.cons (.charLit urlGrammarSpec.schemeSep "U+003A (:)")
                  (.cons (.alt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (.nt (opaqueToOpaquePathSpec uts base op))) .nil)))))
            (optQueryToTrailingSpec uts base (specRenderAbsBody (.nonSpecial sch hnsp (.opaquePath op) q?)) q?)
  | .file sch hf body q? =>
      mkSpecRule .absoluteURLString
        (.alt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (.seq (.cons (.litScheme "file-scheme" sch (Or.inr (Or.inl ⟨rfl, hf⟩)))
            (.cons (.charLit urlGrammarSpec.schemeSep "U+003A (:)")
              (.cons (.nt (schemeRelFileToSpec uts base body)) .nil)))))
        (optQueryToTrailingSpec uts base (specRenderAbsBody (.file sch hf body q?)) q?)

private theorem absToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .absoluteURLString s) :
    HEq (absToSpec uts base (absSpecToVal t)) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    have hr := absSpecToVal_render t
    dsimp only [absSpecToVal] at hr
    rw [hvr] at hr
    cases hb with
    | alt he d =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · cases d with | seq dseq =>
          cases hseq : viewSeq3 dseq with | mk s1 s2 s3 d1 d2 d3 hs =>
            cases d1 with
            | litScheme _ sch hk =>
              have hsp : sch.kind = .special := by
                rcases hk with ⟨_, h⟩ | ⟨hs, _⟩ | ⟨hs, _⟩; exact h; exact absurd hs (by decide); exact absurd hs (by decide)
              cases d2 with | charLit =>
                cases d3 with | nt dsp =>
                  have h_sp := schemeRelSpecialToSpec_inv dsp
                  have hr_sp := schemeRelSpecialSpecToVal_render dsp
                  have hr_b : specRenderAbsBody (.special sch hsp (schemeRelSpecialSpecToVal dsp) (trailingQuerySpecToOpt ht)) = sBody := by
                    dsimp only [specRenderAbsBody]; rw [hr_sp, ← hs]
                  have h_t := optQueryToTrailingSpec_inv hr_b ht
                  have hseq_heq : HEq
                      (URLSpecSeqTree.cons (.litScheme "special-not-file-scheme" sch (Or.inl ⟨rfl, hsp⟩))
                        (.cons (.charLit urlGrammarSpec.schemeSep "U+003A (:)")
                          (.cons (.nt (schemeRelSpecialToSpec uts base (schemeRelSpecialSpecToVal dsp))) .nil))) dseq := by
                    apply viewSeq3_congr dseq
                    · rw [hseq]
                    · rw [hseq]
                    · rw [hseq]; exact nt_expr_heq .schemeRelativeSpecialURLString hr_sp h_sp
                    · rw [hseq]
                    · rw [hseq]
                    · rw [hseq]; exact hr_sp
                  dsimp only [absSpecToVal] at hr ⊢
                  rw [hvr]; dsimp only at hr ⊢
                  rw [absBodyToVal_special _ he dseq sch hk dsp hs hseq] at hr ⊢
                  dsimp only [absToSpec]
                  exact (mkSpecRule_congr hr_b hr (alt_expr_heq hr_b (seq_expr_heq hr_b hseq_heq)) h_t).trans
                    (heq_of_eq (mkSpecRule_of_viewRule hvr))
            | litExact _ hne => exfalso; exact hne.1 rfl
      · cases d with | seq dseq =>
          cases hseq : viewSeq3 dseq with | mk s1 s2 s3 d1 d2 d3 hs =>
            cases d1 with
            | litScheme _ sch hk =>
              have hnsp : sch.kind = .nonSpecial := by
                rcases hk with ⟨hs, _⟩ | ⟨hs, _⟩ | ⟨_, h⟩; exact absurd hs (by decide); exact absurd hs (by decide); exact h
              cases d2 with | charLit =>
                cases d3 with | alt he2 d2' =>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
                  rcases he2 with rfl | rfl | rfl
                  · cases d2' with | nt dsr =>
                      have h_sr := schemeRelToSpec_inv dsr
                      have hr_sr := schemeRelSpecToVal_render dsr
                      have hr_b : sch.raw ++ (String.singleton urlGrammarSpec.schemeSep ++
                          (specRenderSchemeRel (schemeRelSpecToVal dsr) ++ "")) = sBody := by
                        rw [hr_sr, ← hs]
                      have h_t := optQueryToTrailingSpec_inv hr_b ht
                      have hseq_heq : HEq
                          (URLSpecSeqTree.cons (.litScheme "non-special-scheme" sch (Or.inr (Or.inr ⟨rfl, hnsp⟩)))
                            (.cons (.charLit urlGrammarSpec.schemeSep "U+003A (:)")
                              (.cons (.alt (alts := [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString]) List.mem_cons_self (.nt (schemeRelToSpec uts base (schemeRelSpecToVal dsr)))) .nil)) :
                            URLSpecSeqTree uts base _ _) dseq := by
                        apply viewSeq3_congr dseq
                        · rw [hseq]
                        · rw [hseq]
                        · rw [hseq]; exact alt_expr_heq hr_sr (nt_expr_heq .schemeRelativeURLString hr_sr h_sr)
                        · rw [hseq]
                        · rw [hseq]
                        · rw [hseq]; exact hr_sr
                      dsimp only [absSpecToVal] at hr ⊢
                      rw [hvr]; dsimp only at hr ⊢
                      rw [absBodyToVal_nonSpecial_sr _ he dseq sch hk he2 dsr hs hseq] at hr ⊢
                      dsimp only [absToSpec]
                      exact (mkSpecRule_congr hr_b hr (alt_expr_heq hr_b (seq_expr_heq hr_b hseq_heq)) h_t).trans
                        (heq_of_eq (mkSpecRule_of_viewRule hvr))
                  · cases d2' with | nt dpa =>
                      have h_pa := pathAbsNonAuthToSpec_inv dpa
                      have hr_pa := pathAbsNonAuthSpecToVal_render dpa
                      have hr_b : sch.raw ++ (String.singleton urlGrammarSpec.schemeSep ++
                          (specRenderPathAbs (pathAbsNonAuthSpecToVal dpa).path ++ "")) = sBody := by
                        rw [hr_pa, ← hs]
                      have h_t := optQueryToTrailingSpec_inv hr_b ht
                      have hseq_heq : HEq
                          (URLSpecSeqTree.cons (.litScheme "non-special-scheme" sch (Or.inr (Or.inr ⟨rfl, hnsp⟩)))
                            (.cons (.charLit urlGrammarSpec.schemeSep "U+003A (:)")
                              (.cons (.alt (alts := [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString]) (List.mem_cons_of_mem _ List.mem_cons_self) (.nt (pathAbsNonAuthToSpec uts base (pathAbsNonAuthSpecToVal dpa)))) .nil)) :
                            URLSpecSeqTree uts base _ _) dseq := by
                        apply viewSeq3_congr dseq
                        · rw [hseq]
                        · rw [hseq]
                        · rw [hseq]; exact alt_expr_heq hr_pa (nt_expr_heq .pathAbsoluteNonAuthorityURLString hr_pa h_pa)
                        · rw [hseq]
                        · rw [hseq]
                        · rw [hseq]; exact hr_pa
                      dsimp only [absSpecToVal] at hr ⊢
                      rw [hvr]; dsimp only at hr ⊢
                      rw [absBodyToVal_nonSpecial_pa _ he dseq sch hk he2 dpa hs hseq] at hr ⊢
                      dsimp only [absToSpec]
                      exact (mkSpecRule_congr hr_b hr (alt_expr_heq hr_b (seq_expr_heq hr_b hseq_heq)) h_t).trans
                        (heq_of_eq (mkSpecRule_of_viewRule hvr))
                  · cases d2' with | nt dop =>
                      have h_op := opaqueToOpaquePathSpec_inv dop
                      have hr_op : (opaquePathSpecToOpaque dop).body.render = s3 := by
                        cases hvop : viewRule dop with | mk sbop hbop htop =>
                          cases hbop with | headNotSlash din _ =>
                            cases din with | urlUnitsExcl =>
                              cases htop with | noneCase =>
                                dsimp only [opaquePathSpecToOpaque]; rw [hvop]; rfl
                      have hr_b : sch.raw ++ (String.singleton urlGrammarSpec.schemeSep ++
                          ((opaquePathSpecToOpaque dop).body.render ++ "")) = sBody := by
                        rw [hr_op, ← hs]
                      have h_t := optQueryToTrailingSpec_inv hr_b ht
                      have hseq_heq : HEq
                          (URLSpecSeqTree.cons (.litScheme "non-special-scheme" sch (Or.inr (Or.inr ⟨rfl, hnsp⟩)))
                            (.cons (.charLit urlGrammarSpec.schemeSep "U+003A (:)")
                              (.cons (.alt (alts := [.nt .schemeRelativeURLString, .nt .pathAbsoluteNonAuthorityURLString, .nt .opaquePathURLString]) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (.nt (opaqueToOpaquePathSpec uts base (opaquePathSpecToOpaque dop)))) .nil)) :
                            URLSpecSeqTree uts base _ _) dseq := by
                        apply viewSeq3_congr dseq
                        · rw [hseq]
                        · rw [hseq]
                        · rw [hseq]; exact alt_expr_heq hr_op (nt_expr_heq .opaquePathURLString hr_op h_op)
                        · rw [hseq]
                        · rw [hseq]
                        · rw [hseq]; exact hr_op
                      dsimp only [absSpecToVal] at hr ⊢
                      rw [hvr]; dsimp only at hr ⊢
                      rw [absBodyToVal_nonSpecial_op _ he dseq sch hk he2 dop hs hseq] at hr ⊢
                      dsimp only [absToSpec]
                      exact (mkSpecRule_congr hr_b hr (alt_expr_heq hr_b (seq_expr_heq hr_b hseq_heq)) h_t).trans
                        (heq_of_eq (mkSpecRule_of_viewRule hvr))
            | litExact _ hne => exfalso; exact hne.2.2 rfl
      · cases d with | seq dseq =>
          cases hseq : viewSeq3 dseq with | mk s1 s2 s3 d1 d2 d3 hs =>
            cases d1 with
            | litScheme _ sch hk =>
              have hf : sch.kind = .file := by
                rcases hk with ⟨hs, _⟩ | ⟨_, h⟩ | ⟨hs, _⟩; exact absurd hs (by decide); exact h; exact absurd hs (by decide)
              cases d2 with | charLit =>
                cases d3 with | nt df =>
                  have h_f := schemeRelFileToSpec_inv df
                  have hr_f := schemeRelFileSpecToVal_render df
                  have hr_b : sch.raw ++ (String.singleton urlGrammarSpec.schemeSep ++
                      (specRenderSchemeRelFile (schemeRelFileSpecToVal df) ++ "")) = sBody := by
                    rw [hr_f, ← hs]
                  have h_t := optQueryToTrailingSpec_inv hr_b ht
                  have hseq_heq : HEq
                      (URLSpecSeqTree.cons (.litScheme "file-scheme" sch (Or.inr (Or.inl ⟨rfl, hf⟩)))
                        (.cons (.charLit urlGrammarSpec.schemeSep "U+003A (:)")
                          (.cons (.nt (schemeRelFileToSpec uts base (schemeRelFileSpecToVal df))) .nil))) dseq := by
                    apply viewSeq3_congr dseq
                    · rw [hseq]
                    · rw [hseq]
                    · rw [hseq]; exact nt_expr_heq .schemeRelativeFileURLString hr_f h_f
                    · rw [hseq]
                    · rw [hseq]
                    · rw [hseq]; exact hr_f
                  dsimp only [absSpecToVal] at hr ⊢
                  rw [hvr]; dsimp only at hr ⊢
                  rw [absBodyToVal_file _ he dseq sch hk df hs hseq] at hr ⊢
                  dsimp only [absToSpec]
                  exact (mkSpecRule_congr hr_b hr (alt_expr_heq hr_b (seq_expr_heq hr_b hseq_heq)) h_t).trans
                    (heq_of_eq (mkSpecRule_of_viewRule hvr))
            | litExact _ hne => exfalso; exact hne.2.1 rfl

private def absWithFragSpecToVal {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .absoluteURLWithFragmentString s) :
    ValidAbsoluteURL uts × Option ValidURLFragment :=
  let v := viewSeq2 (unwrapSeq (viewRule t).hbody)
  (absSpecToVal (unwrapNT v.d1), optFragExprToOpt v.d2)

private theorem absWithFragSpecToVal_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .absoluteURLWithFragmentString s) :
    (let p := absWithFragSpecToVal t
     specRenderAbs p.1 ++ (specRenderOptPair urlGrammarSpec.fragPrefix (·.render) p.2 ++ "")) = s := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with | seq dseq =>
      cases hseq : viewSeq2 dseq with | mk s1 s2 d1 d2 hs =>
        cases d1 with | nt dabs =>
          cases ht with | noneCase =>
            dsimp only [absWithFragSpecToVal]; rw [hvr]; simp only [unwrapSeq_seq]; rw [hseq]; simp only [unwrapNT_nt]
            rw [absSpecToVal_render dabs, optFragExprToOpt_render d2, ← hs]

private def absWithFragToSpec (uts : UTS46) (base : Option URLRecord)
    (abs : ValidAbsoluteURL uts) (f? : Option ValidURLFragment) :
    URLSpecTree uts base .absoluteURLWithFragmentString
      (specRenderAbs abs ++ (specRenderOptPair urlGrammarSpec.fragPrefix (·.render) f? ++ "")) :=
  mkSpecRule .absoluteURLWithFragmentString
    (.seq (.cons (.nt (absToSpec uts base abs)) (.cons (optFragToSpec uts base f?) .nil)))
    (.noneCase _)

private theorem absWithFragToSpec_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .absoluteURLWithFragmentString s) :
    HEq (absWithFragToSpec uts base (absWithFragSpecToVal t).1 (absWithFragSpecToVal t).2) t := by
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    have hr := absWithFragSpecToVal_render t
    dsimp only [absWithFragSpecToVal] at hr
    rw [hvr] at hr
    cases hb with | seq dseq =>
      cases hseq : viewSeq2 dseq with | mk s1 s2 d1 d2 hs =>
        cases d1 with | nt dabs =>
          cases ht with | noneCase =>
            have h_a := absToSpec_inv dabs
            have hr_a := absSpecToVal_render dabs
            have h_f := optFragToSpec_inv d2
            have hr_f := optFragExprToOpt_render d2
            have hseq_heq : HEq
                (URLSpecSeqTree.cons (.nt (absToSpec uts base (absSpecToVal dabs)))
                  (.cons (optFragToSpec uts base (optFragExprToOpt d2)) .nil)) dseq := by
              apply viewSeq2_congr dseq
              · rw [hseq]; exact nt_expr_heq .absoluteURLString hr_a h_a
              · rw [hseq]; exact h_f
              · rw [hseq]; exact hr_a
              · rw [hseq]; exact hr_f
            dsimp only [absWithFragSpecToVal, absWithFragToSpec] at hr ⊢
            simp only [unwrapSeq_seq] at hr
            rw [hseq] at hr; simp only [unwrapNT_nt] at hr
            rw [hvr]; simp only [unwrapSeq_seq]
            rw [hseq]; simp only [unwrapNT_nt]
            exact (mkSpecRule_congr hr hr (seq_expr_heq hr hseq_heq) (noneCase_heq hr)).trans
              (heq_of_eq (mkSpecRule_of_viewRule hvr))

private def urlSpecBodyToDerivation {uts : UTS46} {base : Option URLRecord} :
    {s : String} →
    URLSpecExprTree uts base (expectedURLRule .validURLString).rhs s →
    ValidURLDerivation uts base
  | _, @URLSpecExprTree.alt _ _ _ e he _ d =>
      match e with
      | .nt target =>
          if ht : target = .absoluteURLWithFragmentString then
            let (abs, f?) := absWithFragSpecToVal (unwrapNT (castExprTree (congrArg URLGExpr.nt ht) d))
            .absolute abs f?
          else False.elim (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h <;> cases h
            exact ht rfl)
      | .whenNonNullBase inner =>
          have hinner : inner = .nt .relativeURLWithFragmentString := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h <;> cases h
            rfl
          let p := unwrapWhenNonNullBase (castExprTree (congrArg URLGExpr.whenNonNullBase hinner) d)
          .relative (relWithFragSpecToVal (by simpa [urlGrammarSpec] using p.1) (unwrapNT p.2))
      | .lit .. | .hostNT .. | .charLit .. | .seq .. | .alt .. | .opt .. | .optPrefixPair ..
      | .ifBaseOpaquePath .. | .switchOnBaseScheme ..
      | .urlSchemeDef | .urlPortDef .. | .sepByCount .. | .urlUnitsExcluding ..
      | .notStartingWithDoubleSlash .. | .notStartingWithSlash ..
      | .notStartingWithSchemeColon .. | .headNotSlash ..
      | .urlPathSegCases | .urlUnitsDef =>
          False.elim (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h <;> cases h)

def urlSpecTree_to_derivation {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .validURLString s) : ValidURLDerivation uts base :=
  urlSpecBodyToDerivation (viewRule t).hbody

theorem urlSpecTree_to_derivation_render {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .validURLString s) :
    renderURLGrammar (urlSpecTree_to_derivation t) = s := by
  rw [← specRenderURL_eq]
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    cases hb with
    | alt he d =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · cases d with | nt dabs =>
          cases ht with | noneCase =>
            dsimp only [urlSpecTree_to_derivation, specRenderURL]; rw [hvr]
            dsimp only [urlSpecBodyToDerivation, castExprTree, unwrapNT_nt]
            exact absWithFragSpecToVal_render dabs
      · cases d with | whenNonNullBase hb' din =>
          cases din with | nt drel =>
            cases ht with | noneCase =>
              dsimp only [urlSpecTree_to_derivation, specRenderURL]; rw [hvr]
              dsimp only [urlSpecBodyToDerivation, castExprTree, unwrapWhenNonNullBase_mk, unwrapNT_nt]
              exact relWithFragSpecToVal_render (by simpa [urlGrammarSpec] using hb') drel

private def derivation_to_urlSpecTree_raw (uts : UTS46) (base : Option URLRecord) :
    (d : ValidURLDerivation uts base) → URLSpecTree uts base .validURLString (specRenderURL d)
  | .absolute abs f? =>
      mkSpecRule .validURLString
        (.alt List.mem_cons_self (.nt (absWithFragToSpec uts base abs f?))) (.noneCase _)
  | .relative rel =>
      have hb : base.isSome = true := by
        cases rel with
        | opaqueBaseFrag b hbp _ _ => simp [hbp]
        | nonOpaque hbase _ _ _ =>
            dsimp only [urlGrammarSpec] at hbase
            simp only [↓reduceIte] at hbase
            exact hbase.1
      mkSpecRule .validURLString
        (.alt (List.mem_cons_of_mem _ List.mem_cons_self)
          (.whenNonNullBase hb (.nt (relWithFragToSpec uts base rel)))) (.noneCase _)

def derivation_to_urlSpecTree {uts : UTS46} {base : Option URLRecord}
    (d : ValidURLDerivation uts base) :
    URLSpecTree uts base .validURLString (renderURLGrammar d) :=
  (specRenderURL_eq d) ▸ derivation_to_urlSpecTree_raw uts base d

private theorem derivation_to_urlSpecTree_inv {uts : UTS46} {base : Option URLRecord} {s : String}
    (t : URLSpecTree uts base .validURLString s) :
    HEq (derivation_to_urlSpecTree (urlSpecTree_to_derivation t)) t := by
  refine (eqRec_heq' (specRenderURL_eq (urlSpecTree_to_derivation t)) _).trans ?_
  cases hvr : viewRule t with
  | mk sBody hb ht =>
    have hr := urlSpecTree_to_derivation_render t
    rw [← specRenderURL_eq] at hr
    dsimp only [urlSpecTree_to_derivation] at hr
    rw [hvr] at hr
    cases hb with
    | alt he d =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · cases d with | nt dabs =>
          cases ht with | noneCase =>
            have h_a := absWithFragToSpec_inv dabs
            have hr_a := absWithFragSpecToVal_render dabs
            dsimp only [urlSpecTree_to_derivation, derivation_to_urlSpecTree_raw] at hr ⊢
            rw [hvr]; dsimp only [urlSpecBodyToDerivation, castExprTree, unwrapNT_nt] at hr ⊢
            exact (mkSpecRule_congr hr_a hr (alt_expr_heq hr_a (nt_expr_heq .absoluteURLWithFragmentString hr_a h_a)) (noneCase_heq hr_a)).trans
              (heq_of_eq (mkSpecRule_of_viewRule hvr))
      · cases d with | whenNonNullBase hb' din =>
          cases din with | nt drel =>
            cases ht with | noneCase =>
              have hbReq : if urlGrammarSpec.requireBaseForRelative then base.isSome = true else True := by
                simpa [urlGrammarSpec] using hb'
              have h_r := relWithFragToSpec_inv hbReq drel
              have hr_r := relWithFragSpecToVal_render hbReq drel
              dsimp only [urlSpecTree_to_derivation, derivation_to_urlSpecTree_raw] at hr ⊢
              rw [hvr]; dsimp only [urlSpecBodyToDerivation, castExprTree, unwrapWhenNonNullBase_mk, unwrapNT_nt] at hr ⊢
              exact (mkSpecRule_congr hr_r hr (alt_expr_heq hr_r (whenNonNullBase_heq hr_r (nt_expr_heq .relativeURLWithFragmentString hr_r h_r))) (noneCase_heq hr_r)).trans
                (heq_of_eq (mkSpecRule_of_viewRule hvr))

/-- **Direct `#url-writing` Spec AST Equivalence**: `basicURLParser_patched` accepts `input`
    with zero validation errors iff there is a `URLSpecTree uts base .validURLString input`
    directly interpreting `urlWritingRules`, and evaluating it yields the exact `URLRecord`. -/
theorem basicURLParser_patched_specTree_iff
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord := none)
    (hbase : ∀ b, base = some b → URLInvariant b) (u : URLRecord) :
    basicURLParser_patched uts enc input base = ⟨some u, []⟩ ↔
      ∃ t : URLSpecTree uts base .validURLString input,
        evalURLGrammar (urlSpecTree_to_derivation t) enc = u := by
  constructor
  · intro hp
    rcases basicURLParser_patched_sound uts enc input base hbase hp with ⟨d, hrend, heval⟩
    have hdt : derivation_to_urlSpecTree d = hrend ▸ derivation_to_urlSpecTree d := by
      subst hrend; rfl
    refine ⟨hrend ▸ derivation_to_urlSpecTree d, ?_⟩
    have hinv_d : urlSpecTree_to_derivation (hrend ▸ derivation_to_urlSpecTree d) = d := by
      apply ValidURLDerivation.unambiguous
      rw [urlSpecTree_to_derivation_render, hrend]
    rw [hinv_d, heval]
  · rintro ⟨t, hev⟩
    have hcomp := basicURLParser_patched_complete uts enc hbase (urlSpecTree_to_derivation t)
    rwa [urlSpecTree_to_derivation_render, hev] at hcomp

/-- **Direct `#url-writing` Spec Tree Uniqueness**: any two `URLSpecTree` derivations for the
    same string are equal. -/
theorem urlSpecTree_unique {uts : UTS46} {base : Option URLRecord} {s : String}
    (t₁ t₂ : URLSpecTree uts base .validURLString s) : t₁ = t₂ := by
  have hd : urlSpecTree_to_derivation t₁ = urlSpecTree_to_derivation t₂ := by
    apply ValidURLDerivation.unambiguous
    rw [urlSpecTree_to_derivation_render, urlSpecTree_to_derivation_render]
  have h1 := derivation_to_urlSpecTree_inv t₁
  have h2 := derivation_to_urlSpecTree_inv t₂
  have hc : HEq (derivation_to_urlSpecTree (urlSpecTree_to_derivation t₁))
      (derivation_to_urlSpecTree (urlSpecTree_to_derivation t₂)) := by
    rw [hd]
  exact eq_of_heq (h1.symm.trans (hc.trans h2))

end URL

