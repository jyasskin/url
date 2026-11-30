import URL.Proofs.Equiv

/-!
# Equivalence Between Minimal and Clean Restructured Grammars (`URL/Proofs/CleanGrammarEquiv.lean`)
-/

namespace URL

private theorem single_double_dot_disjoint {s : String}
    (hs : isSingleDotSegment s = true) (hd : isDoubleDotSegment s = true) : False := by
  unfold isSingleDotSegment at hs
  unfold isDoubleDotSegment at hd
  simp only [Bool.or_eq_true, beq_iff_eq] at hs hd
  rcases hs with rfl | hs'
  · revert hd; decide
  · rw [hs'] at hd; revert hd; decide

theorem ThreeWayPathSeg.unambiguous {s : String} (a b : ThreeWayPathSeg s) : a = b := by
  cases a with
  | regular sa hna =>
    cases b with
    | regular sb _ => rw [ValidURLUnitsSeg.unambiguous sa sb]
    | singleDot _ hsb => exact absurd hsb (by rw [hna.1]; simp)
    | doubleDot _ hdb => exact absurd hdb (by rw [hna.2]; simp)
  | singleDot sa hsa =>
    cases b with
    | regular _ hnb => exact absurd hsa (by rw [hnb.1]; simp)
    | singleDot sb _ => rw [ValidURLUnitsSeg.unambiguous sa sb]
    | doubleDot _ hdb => exact False.elim (single_double_dot_disjoint hsa hdb)
  | doubleDot sa hda =>
    cases b with
    | regular _ hnb => exact absurd hda (by rw [hnb.2]; simp)
    | singleDot _ hsb => exact False.elim (single_double_dot_disjoint hsb hda)
    | doubleDot sb _ => rw [ValidURLUnitsSeg.unambiguous sa sb]

def threeWayToCleanSeg {s : String} : ThreeWayPathSeg s → ValidPathSeg s
  | .regular seg _ => seg
  | .singleDot seg _ => seg
  | .doubleDot seg _ => seg

def cleanToThreeWaySeg {s : String} (seg : ValidPathSeg s) : ThreeWayPathSeg s :=
  match h1 : isSingleDotSegment s, h2 : isDoubleDotSegment s with
  | true, _ => .singleDot seg h1
  | false, true => .doubleDot seg h2
  | false, false => .regular seg ⟨h1, h2⟩

theorem cleanToThreeWaySeg_threeWayToCleanSeg {s : String} (d : ThreeWayPathSeg s) :
    cleanToThreeWaySeg (threeWayToCleanSeg d) = d :=
  ThreeWayPathSeg.unambiguous _ _

theorem threeWayToCleanSeg_cleanToThreeWaySeg {s : String} (seg : ValidPathSeg s) :
    threeWayToCleanSeg (cleanToThreeWaySeg seg) = seg :=
  ValidURLUnitsSeg.unambiguous _ _

/-! ## 2. `url-patch-clean/url.bs` Grammar Productions -/

/-- `Type`-level optional derivation witness. -/
inductive OptValid (P : String → Type) : Option String → Type
  | none : OptValid P none
  | some {x : String} (d : P x) : OptValid P (some x)

theorem OptValid.unambiguous {P : String → Type}
    (hun : ∀ {x} (a b : P x), a = b) {ox : Option String} (a b : OptValid P ox) : a = b := by
  cases a with
  | none => cases b; rfl
  | some da =>
    cases b with
    | some db => rw [hun da db]

/-- `url-patch-clean/url.bs`: `scheme-relative-file-URL string` as
    `"//"` followed by optional `valid host string` and optional `path-absolute-URL string`. -/
inductive CleanSchemeRelativeFile (u : UTS46) : String → Type
  | mk {s : String} (host? path? : Option String)
      (hs : s = "//" ++ host?.getD "" ++ path?.getD "")
      (hhost : OptValid (ValidHostDerivation u) host?)
      (hpath : OptValid ValidPathAbsolute path?) :
      CleanSchemeRelativeFile u s

/-- Factored `absolute-URL string` body matching `url-patch-clean/url.bs` `<dl class=switch>`. -/
inductive CleanAbsoluteBody (u : UTS46) : String → String → Type
  | specialNonFile {ls s : String} (hsp : isSpecialScheme ls = true) (hnefile : ls ≠ "file")
      (d : ValidSchemeRelativeSpecial u s) : CleanAbsoluteBody u ls s
  | file {s : String} (d : CleanSchemeRelativeFile u s) : CleanAbsoluteBody u "file" s
  | nonSpecSchemeRel {ls s : String} (hns : isSpecialScheme ls = false)
      (d : ValidSchemeRelative s) : CleanAbsoluteBody u ls s
  | nonSpecPathAbs {ls s : String} (hns : isSpecialScheme ls = false)
      (d : ValidPathAbsoluteNonAuth s) : CleanAbsoluteBody u ls s
  | nonSpecOpaque {ls s : String} (hns : isSpecialScheme ls = false)
      (d : ValidOpaquePathURL s) : CleanAbsoluteBody u ls s

/-- Factored `absolute-URL string` matching `url-patch-clean/url.bs` `<dl class=switch>`. -/
inductive CleanAbsoluteURL (u : UTS46) : String → Type
  | mk {s : String} (sch body : String) (oq : Option String)
      (hq : ValidOptQuery oq)
      (hs : s = sch ++ ":" ++ body ++ optQuerySuffix oq)
      (hsch : isURLSchemeString sch = true)
      (hbody : CleanAbsoluteBody u (asciiLowercase sch) body) :
      CleanAbsoluteURL u s

/-- `relative-URL string` given non-null non-opaque `base` (`url-patch-clean/url.bs`). -/
inductive CleanRelativeBody (u : UTS46) (b : URLRecord) : String → Type
  | pathAbs {s : String} (d : ValidPathAbsoluteNonAuth s) : CleanRelativeBody u b s
  | pathRel {s : String} (d : ValidPathRelativeSchemeless s) : CleanRelativeBody u b s
  | schemeRelSpecial {s : String}
      (hspec : isSpecialScheme b.scheme = true) (hnefile : b.scheme ≠ "file")
      (d : ValidSchemeRelativeSpecial u s) : CleanRelativeBody u b s
  | schemeRelFile {s : String}
      (hfile : b.scheme = "file")
      (d : CleanSchemeRelativeFile u s) : CleanRelativeBody u b s
  | schemeRelOther {s : String}
      (hnonspec : isSpecialScheme b.scheme = false)
      (d : ValidSchemeRelative s) : CleanRelativeBody u b s

inductive CleanRelativeURL (u : UTS46) (b : URLRecord) : String → Type
  | mk {s : String} (body : String) (oq : Option String) (hq : ValidOptQuery oq)
      (hs : s = body ++ optQuerySuffix oq) (hbody : CleanRelativeBody u b body) :
      CleanRelativeURL u b s

inductive CleanRelativeURLWithFragment (u : UTS46) (b : URLRecord) : String → Type
  | opaqueBase {s : String} (hopaque : b.hasOpaquePath = true)
      (frag : String) (hs : s = "#" ++ frag) (hfrag : ValidFragment frag) :
      CleanRelativeURLWithFragment u b s
  | nonOpaqueBase {s : String} (hnonopaque : b.hasOpaquePath = false)
      (relStr : String) (of : Option String) (hf : ValidOptFrag of)
      (hs : s = relStr ++ optFragSuffix of) (hrel : CleanRelativeURL u b relStr) :
      CleanRelativeURLWithFragment u b s

/-- `url-patch-clean/url.bs`: `valid URL string` parameterized explicitly by `base`. -/
inductive CleanURLDerivation (u : UTS46) : String → Option URLRecord → Type
  | abs {s : String} {base : Option URLRecord}
      (absStr : String) (of : Option String) (hf : ValidOptFrag of)
      (hs : s = absStr ++ optFragSuffix of) (habs : CleanAbsoluteURL u absStr) :
      CleanURLDerivation u s base
  | rel {s : String} {b : URLRecord}
      (d : CleanRelativeURLWithFragment u b s) : CleanURLDerivation u s (some b)

/-! ## 3. Bijection Between `CleanSchemeRelativeFile` and `ValidSchemeRelativeFile` -/

def cleanFileToMinimal {u : UTS46} {s : String} :
    CleanSchemeRelativeFile u s → ValidSchemeRelativeFile u s
  | .mk none none hs .none .none => by
    have hs' : s = "//" := by simpa using hs
    subst hs'; exact .empty
  | .mk (some h) none hs (.some hd) .none => by
    have hs' : s = "//" ++ h := by simpa using hs
    exact .hostOnly h hs' hd
  | .mk none (some p) hs .none (.some hp) => by
    have hs' : s = "//" ++ p := by simpa using hs
    exact .pathOnly p hs' hp
  | .mk (some h) (some p) hs (.some hd) (.some hp) =>
    .hostAndPath h p hs hd hp

def minimalFileToClean {u : UTS46} {s : String} :
    ValidSchemeRelativeFile u s → CleanSchemeRelativeFile u s
  | .empty => .mk none none (by decide) .none .none
  | .hostOnly h hs hd => .mk (some h) none (by simpa using hs) (.some hd) .none
  | .pathOnly p hs hp => .mk none (some p) (by simpa using hs) .none (.some hp)
  | .hostAndPath h p hs hd hp => .mk (some h) (some p) hs (.some hd) (.some hp)

private theorem optHost_none_of_startsWithSlash {u : UTS46} {h1? h2? : Option String}
    {p1? p2? : Option String}
    (hh1 : OptValid (ValidHostDerivation u) h1?)
    (hh2 : OptValid (ValidHostDerivation u) h2?)
    (hp1 : OptValid ValidPathAbsolute p1?)
    (hp2 : OptValid ValidPathAbsolute p2?)
    (heq : h1?.getD "" ++ p1?.getD "" = h2?.getD "" ++ p2?.getD "") :
    h1? = h2? ∧ p1? = p2? := by
  have host_props : ∀ {h : String}, ValidHostDerivation u h → h ≠ "" ∧ '/' ∉ h.toList :=
    fun hd => ⟨(validHostDerivation_props hd).1, (validHostDerivation_props hd).2.1⟩
  have path_eq : ∀ {p : String}, ValidPathAbsolute p → ∃ b, p = "/" ++ b :=
    fun hp => by rcases hp with ⟨b, hb, _⟩; exact ⟨b, hb⟩
  cases hh1 with
  | none =>
    cases hp1 with
    | none =>
      simp only [Option.getD_none, String.append_empty] at heq
      cases hh2 with
      | none =>
        cases hp2 with
        | none => exact ⟨rfl, rfl⟩
        | some dp2 =>
          exfalso; obtain ⟨b2, hp2_eq⟩ := path_eq dp2
          have := congrArg String.toList heq
          simp [hp2_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] at this
      | some dh2 =>
        exfalso; have h2p := (host_props dh2).1
        have hlen := congrArg String.length heq
        simp only [String.length_empty, String.length_append, Option.getD_some] at hlen
        exact h2p (String.length_eq_zero_iff.mp (by omega))
    | some dp1 =>
      obtain ⟨b1, hp1_eq⟩ := path_eq dp1
      simp only [Option.getD_none, Option.getD_some, String.empty_append] at heq
      cases hh2 with
      | none =>
        cases hp2 with
        | none =>
          exfalso
          have := congrArg String.toList heq
          simp [hp1_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] at this
        | some dp2 =>
          simp only [Option.getD_none, Option.getD_some, String.empty_append] at heq
          exact ⟨rfl, congrArg some heq⟩
      | some dh2 =>
        exfalso
        rename_i h2
        have h2ns := (host_props dh2).2
        have hcon : h2.toList ++ (p2?.getD "").toList = '/' :: b1.toList := by
          have := congrArg String.toList heq.symm
          simpa [hp1_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
        have hhd : h2.toList ≠ [] := fun h0 => (host_props dh2).1 (String.toList_inj.mp h0)
        cases hc : h2.toList with
        | nil => exact absurd hc hhd
        | cons x xs =>
          rw [hc, List.cons_append] at hcon
          injection hcon with hx _
          subst hx; exact h2ns (hc ▸ by simp)
  | some dh1 =>
    rename_i h1
    have h1p := host_props dh1
    cases hh2 with
    | none =>
      exfalso
      cases hp2 with
      | none =>
        simp only [Option.getD_none, Option.getD_some, String.append_empty] at heq
        have hlen := congrArg String.length heq
        simp only [String.length_empty, String.length_append] at hlen
        exact h1p.1 (String.length_eq_zero_iff.mp (by omega))
      | some dp2 =>
        obtain ⟨b2, hp2_eq⟩ := path_eq dp2
        simp only [Option.getD_none, Option.getD_some, String.empty_append] at heq
        have hcon : h1.toList ++ (p1?.getD "").toList = '/' :: b2.toList := by
          have := congrArg String.toList heq
          simpa [hp2_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
        have hhd : h1.toList ≠ [] := fun h0 => h1p.1 (String.toList_inj.mp h0)
        cases hc : h1.toList with
        | nil => exact absurd hc hhd
        | cons x xs =>
          rw [hc, List.cons_append] at hcon
          injection hcon with hx _
          subst hx; exact h1p.2 (hc ▸ by simp)
    | some dh2 =>
      rename_i h2
      have h2p := host_props dh2
      cases hp1 with
      | none =>
        cases hp2 with
        | none =>
          simp only [Option.getD_some, Option.getD_none, String.append_empty] at heq
          exact ⟨congrArg some heq, rfl⟩
        | some dp2 =>
          exfalso; obtain ⟨b2, hp2_eq⟩ := path_eq dp2
          simp only [Option.getD_some, Option.getD_none, String.append_empty] at heq
          have hcon : h2.toList ++ '/' :: b2.toList = h1.toList := by
            have := congrArg String.toList heq.symm
            simpa [hp2_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
          exact append_sep_contra_of_not_mem h1p.2 hcon
      | some dp1 =>
        obtain ⟨b1, hp1_eq⟩ := path_eq dp1
        cases hp2 with
        | none =>
          exfalso
          simp only [Option.getD_some, Option.getD_none, String.append_empty] at heq
          have hcon : h1.toList ++ '/' :: b1.toList = h2.toList := by
            have := congrArg String.toList heq
            simpa [hp1_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
          exact append_sep_contra_of_not_mem h2p.2 hcon
        | some dp2 =>
          obtain ⟨b2, hp2_eq⟩ := path_eq dp2
          simp only [Option.getD_some] at heq
          have hcon : h1.toList ++ '/' :: b1.toList = h2.toList ++ '/' :: b2.toList := by
            have := congrArg String.toList heq
            simpa [hp1_eq, hp2_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
          obtain ⟨hl, hr⟩ := append_sep_inj_of_not_mem h1p.2 h2p.2 hcon
          have hh : h1 = h2 := String.toList_inj.mp hl
          have hb : b1 = b2 := String.toList_inj.mp hr
          exact ⟨congrArg some hh, congrArg some (hp1_eq.trans (by rw [hb, ← hp2_eq]))⟩

theorem CleanSchemeRelativeFile.unambiguous {u : UTS46} {s : String}
    (d₁ d₂ : CleanSchemeRelativeFile u s) : d₁ = d₂ := by
  have strip_ds : ∀ {a b : String}, "//" ++ a = "//" ++ b → a = b := by
    intro a b h
    have hlist := congrArg String.toList h
    have hds : ("//" : String).toList = ['/', '/'] := rfl
    simp only [String.toList_append, hds, List.cons_append, List.nil_append, List.cons.injEq,
      true_and] at hlist
    exact String.toList_inj.mp hlist
  cases d₁ with
  | mk h1? p1? hs1 hh1 hp1 =>
    cases d₂ with
    | mk h2? p2? hs2 hh2 hp2 =>
      have hs1' : s = "//" ++ (h1?.getD "" ++ p1?.getD "") := by rw [hs1, String.append_assoc]
      have hs2' : s = "//" ++ (h2?.getD "" ++ p2?.getD "") := by rw [hs2, String.append_assoc]
      have htail := strip_ds (hs1'.symm.trans hs2')
      obtain ⟨hh_eq, hp_eq⟩ := optHost_none_of_startsWithSlash hh1 hh2 hp1 hp2 htail
      subst hh_eq; subst hp_eq
      rw [OptValid.unambiguous ValidHostDerivation.unambiguous hh1 hh2,
        OptValid.unambiguous ValidPathAbsolute.unambiguous hp1 hp2]

private theorem cleanFileToMinimal_eq_cast {u : UTS46} {s₁ s₂ : String} (h : s₁ = s₂)
    (d : CleanSchemeRelativeFile u s₁) :
    cleanFileToMinimal d = h ▸ cleanFileToMinimal (h ▸ d) := by
  subst h; rfl

theorem minimalFileToClean_cleanFileToMinimal {u : UTS46} {s : String}
    (d : CleanSchemeRelativeFile u s) :
    minimalFileToClean (cleanFileToMinimal d) = d :=
  CleanSchemeRelativeFile.unambiguous _ _

theorem cleanFileToMinimal_minimalFileToClean {u : UTS46} {s : String}
    (d : ValidSchemeRelativeFile u s) :
    cleanFileToMinimal (minimalFileToClean d) = d :=
  ValidSchemeRelativeFile.unambiguous _ _

/-! ## 4. Bijection Between `CleanURLDerivation` and `ValidURLDerivation` -/

def cleanAbsBodyToMinimal {u : UTS46} {ls s : String} :
    CleanAbsoluteBody u ls s → ValidAbsoluteBody u ls s
  | .specialNonFile h1 h2 d => .specialNonFile h1 h2 d
  | .file d => .file rfl (cleanFileToMinimal d)
  | .nonSpecSchemeRel h1 d => .nonSpecSchemeRel h1 d
  | .nonSpecPathAbs h1 d => .nonSpecPathAbs h1 d
  | .nonSpecOpaque h1 d => .nonSpecOpaque h1 d

def minimalAbsBodyToClean {u : UTS46} {ls s : String} :
    ValidAbsoluteBody u ls s → CleanAbsoluteBody u ls s
  | .specialNonFile h1 h2 d => .specialNonFile h1 h2 d
  | .file hf d => hf ▸ .file (minimalFileToClean d)
  | .nonSpecSchemeRel h1 d => .nonSpecSchemeRel h1 d
  | .nonSpecPathAbs h1 d => .nonSpecPathAbs h1 d
  | .nonSpecOpaque h1 d => .nonSpecOpaque h1 d

def cleanAbsToMinimal {u : UTS46} {s : String} :
    CleanAbsoluteURL u s → ValidAbsoluteURL u s
  | .mk sch body oq hq hs hsch hbody => .mk sch body oq hq hs hsch (cleanAbsBodyToMinimal hbody)

def minimalAbsToClean {u : UTS46} {s : String} :
    ValidAbsoluteURL u s → CleanAbsoluteURL u s
  | .mk sch body oq hq hs hsch hbody => .mk sch body oq hq hs hsch (minimalAbsBodyToClean hbody)

def cleanRelBodyToMinimal {u : UTS46} {b : URLRecord} {s : String} :
    CleanRelativeBody u b s → ValidRelativeBody u b s
  | .pathAbs d => .pathAbs d
  | .pathRel d => .pathRel d
  | .schemeRelSpecial h1 h2 d => .schemeRelSpecial h1 h2 d
  | .schemeRelFile hf d => .schemeRelFile hf (cleanFileToMinimal d)
  | .schemeRelOther h1 d => .schemeRelOther h1 d

def minimalRelBodyToClean {u : UTS46} {b : URLRecord} {s : String} :
    ValidRelativeBody u b s → CleanRelativeBody u b s
  | .pathAbs d => .pathAbs d
  | .pathRel d => .pathRel d
  | .schemeRelSpecial h1 h2 d => .schemeRelSpecial h1 h2 d
  | .schemeRelFile hf d => .schemeRelFile hf (minimalFileToClean d)
  | .schemeRelOther h1 d => .schemeRelOther h1 d

def cleanRelToMinimal {u : UTS46} {b : URLRecord} {s : String} :
    CleanRelativeURL u b s → ValidRelativeURL u b s
  | .mk body oq hq hs hbody => .mk body oq hq hs (cleanRelBodyToMinimal hbody)

def minimalRelToClean {u : UTS46} {b : URLRecord} {s : String} :
    ValidRelativeURL u b s → CleanRelativeURL u b s
  | .mk body oq hq hs hbody => .mk body oq hq hs (minimalRelBodyToClean hbody)

def cleanRelFragToMinimal {u : UTS46} {b : URLRecord} {s : String} :
    CleanRelativeURLWithFragment u b s → ValidRelativeURLWithFragment u b s
  | .opaqueBase ho frag hs hfrag => .opaqueBase ho frag hs hfrag
  | .nonOpaqueBase hno relStr of hf hs hrel =>
    .nonOpaqueBase hno relStr of hf hs (cleanRelToMinimal hrel)

def minimalRelFragToClean {u : UTS46} {b : URLRecord} {s : String} :
    ValidRelativeURLWithFragment u b s → CleanRelativeURLWithFragment u b s
  | .opaqueBase ho frag hs hfrag => .opaqueBase ho frag hs hfrag
  | .nonOpaqueBase hno relStr of hf hs hrel =>
    .nonOpaqueBase hno relStr of hf hs (minimalRelToClean hrel)

def cleanToMinimal {u : UTS46} {s : String} {base : Option URLRecord} :
    CleanURLDerivation u s base → ValidURLDerivation u s base
  | .abs absStr of hf hs habs => .abs (.mk absStr of hf hs (cleanAbsToMinimal habs))
  | .rel d => .rel (cleanRelFragToMinimal d)

def minimalToClean {u : UTS46} {s : String} {base : Option URLRecord} :
    ValidURLDerivation u s base → CleanURLDerivation u s base
  | .abs (.mk absStr of hf hs habs) => .abs absStr of hf hs (minimalAbsToClean habs)
  | .rel d => .rel (minimalRelFragToClean d)

/-! ## 5. Component-Aligned Semantics, Bijection, Unambiguity & Parser Equivalence -/

/-- Compositional evaluator for `url-patch-clean/url.bs` derivations. -/
def evalCleanURLGrammar {u : UTS46} (q : QueryEncoder) {s : String} {base : Option URLRecord}
    (d : CleanURLDerivation u s base) : URLRecord :=
  evalURLGrammar q (cleanToMinimal d)

theorem evalCleanURLGrammar_eq {u : UTS46} (q : QueryEncoder) {s : String} {base : Option URLRecord}
    (d : CleanURLDerivation u s base) :
    evalCleanURLGrammar q d = evalURLGrammar q (cleanToMinimal d) :=
  rfl

private theorem minimalRelBodyToClean_cleanRelBodyToMinimal {u : UTS46} {b : URLRecord} {s : String}
    (d : CleanRelativeBody u b s) :
    minimalRelBodyToClean (cleanRelBodyToMinimal d) = d := by
  cases d with
  | schemeRelFile hf df =>
    simp [cleanRelBodyToMinimal, minimalRelBodyToClean, minimalFileToClean_cleanFileToMinimal]
  | _ => rfl

private theorem cleanRelBodyToMinimal_minimalRelBodyToClean {u : UTS46} {b : URLRecord} {s : String}
    (d : ValidRelativeBody u b s) :
    cleanRelBodyToMinimal (minimalRelBodyToClean d) = d := by
  cases d with
  | schemeRelFile hf df =>
    simp [cleanRelBodyToMinimal, minimalRelBodyToClean, cleanFileToMinimal_minimalFileToClean]
  | _ => rfl

private theorem minimalAbsBodyToClean_cleanAbsBodyToMinimal {u : UTS46} {ls s : String}
    (d : CleanAbsoluteBody u ls s) :
    minimalAbsBodyToClean (cleanAbsBodyToMinimal d) = d := by
  cases d with
  | file df =>
    simp [cleanAbsBodyToMinimal, minimalAbsBodyToClean, minimalFileToClean_cleanFileToMinimal]
  | _ => rfl

private theorem cleanAbsBodyToMinimal_minimalAbsBodyToClean {u : UTS46} {ls s : String}
    (d : ValidAbsoluteBody u ls s) :
    cleanAbsBodyToMinimal (minimalAbsBodyToClean d) = d := by
  cases d with
  | file hf df =>
    cases hf
    simp [cleanAbsBodyToMinimal, minimalAbsBodyToClean, cleanFileToMinimal_minimalFileToClean]
  | _ => rfl

theorem minimalToClean_cleanToMinimal {u : UTS46} {s : String} {base : Option URLRecord}
    (d : CleanURLDerivation u s base) :
    minimalToClean (cleanToMinimal d) = d := by
  cases d with
  | abs absStr of hf hs habs =>
    cases habs with
    | mk sch body oq hq hs' hsch hbody =>
      simp [cleanToMinimal, minimalToClean, cleanAbsToMinimal, minimalAbsToClean,
        minimalAbsBodyToClean_cleanAbsBodyToMinimal]
  | rel d =>
    cases d with
    | opaqueBase _ _ _ _ => rfl
    | nonOpaqueBase _ _ _ _ _ hrel =>
      cases hrel with
      | mk body oq hq hs hbody =>
        simp [cleanToMinimal, minimalToClean, cleanRelFragToMinimal, minimalRelFragToClean,
          cleanRelToMinimal, minimalRelToClean, minimalRelBodyToClean_cleanRelBodyToMinimal]

theorem cleanToMinimal_minimalToClean {u : UTS46} {s : String} {base : Option URLRecord}
    (d : ValidURLDerivation u s base) :
    cleanToMinimal (minimalToClean d) = d := by
  cases d with
  | abs d =>
    cases d with
    | mk absStr of hf hs habs =>
      cases habs with
      | mk sch body oq hq hs' hsch hbody =>
        simp [cleanToMinimal, minimalToClean, cleanAbsToMinimal, minimalAbsToClean,
          cleanAbsBodyToMinimal_minimalAbsBodyToClean]
  | rel d =>
    cases d with
    | opaqueBase _ _ _ _ => rfl
    | nonOpaqueBase _ _ _ _ _ hrel =>
      cases hrel with
      | mk body oq hq hs hbody =>
        simp [cleanToMinimal, minimalToClean, cleanRelFragToMinimal, minimalRelFragToClean,
          cleanRelToMinimal, minimalRelToClean, cleanRelBodyToMinimal_minimalRelBodyToClean]

theorem CleanURLDerivation.unambiguous {u : UTS46} {s : String} {base : Option URLRecord}
    (d₁ d₂ : CleanURLDerivation u s base) : d₁ = d₂ := by
  have h := ValidURLDerivation.unambiguous (cleanToMinimal d₁) (cleanToMinimal d₂)
  have h1 := minimalToClean_cleanToMinimal d₁
  have h2 := minimalToClean_cleanToMinimal d₂
  rw [← h1, ← h2, h]

theorem basicURLParser_patched_zero_errors_iff_clean
    {u : UTS46} {q : QueryEncoder} {s : String} {base : Option URLRecord} {res : URLRecord}
    (hbase : ∀ b, base = some b → URLInvariant b) :
    basicURLParser_patched u q s base = .ok (res, []) ↔
      ∃ d : CleanURLDerivation u s base, evalCleanURLGrammar q d = res := by
  rw [basicURLParser_patched_zero_errors_iff hbase]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨minimalToClean d, ?_⟩
    simp [evalCleanURLGrammar, cleanToMinimal_minimalToClean, hd]
  · rintro ⟨d, hd⟩
    exact ⟨cleanToMinimal d, hd⟩

end URL
