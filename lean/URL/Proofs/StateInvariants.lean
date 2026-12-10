module

public import URL.Spec

/-!
# State-Indexed Invariant Preservation Proofs (`InvWitness`) for `basicURLParserFullWith`

Proves `urlMachineInvWitness : basicURLParserFullWith_Invariants hostFn` over the
Bikeshed-compiled state-machine handlers in `URL.Generated` without duplicating any
specification algorithm logic, and defines the unparameterized `basicURLParserFull`,
`basicURLParserFull_special_url_never_opaque`, and URL attribute setters (`setHref`..`setHash`).
-/

namespace URL.Proofs

open URL

@[expose] public section

private abbrev SMState := Bikeshed2Lean.StateMachineState URLParserState ValidationError URLParserEnv

/-! ## Small ASCII & Struct-Invariant Helper Lemmas -/

private theorem isASCII_of_schemeCont {c : Char}
    (h : (Infra.isASCIIAlphanumeric c || c == '+' || c == '-' || c == '.') = true) :
    Infra.isASCIICodePoint c = true := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((ha | rfl) | rfl) | rfl
  · exact Infra.isASCIICodePoint_of_isASCIIAlphanumeric c ha
  · decide
  · decide
  · decide

private theorem isASCIIString_of_isWindowsDriveLetter {s : String}
    (h : isWindowsDriveLetter s = true) :
    Infra.isASCIIString s = true := by
  unfold isWindowsDriveLetter at h
  cases hcs : s.toList with
  | nil => simp [hcs] at h
  | cons c0 t0 =>
      cases t0 with
      | nil => simp [hcs] at h
      | cons c1 t1 =>
          cases t1 with
          | nil =>
              simp only [hcs, List.length_cons, List.length_nil, Bikeshed2Lean.isIdentical,
                beq_self_eq_true, Bool.true_and, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.some.injEq] at h
              simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
                hcs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
              refine ⟨Infra.isASCIICodePoint_of_isASCIIAlpha c0 h.1, ?_⟩
              rcases h.2 with rfl | rfl <;> decide
          | cons _ _ => simp [hcs] at h

/-- Weak mid-parse parser invariant (`a special URL's path is always a list`). -/
def URLSpecialNonOpaque (u : URLRecord) : Prop :=
  URLRecord.isSpecial u = true → URLPath.isList u.path = true

private theorem urlSpecialNonOpaque_of_invariant {u : URLRecord} (h : URLRecord.Invariant u) :
    URLSpecialNonOpaque u :=
  h.2.2.2.2.2.2.2.1

private theorem urlInvariant_of_not_opaque {u : URLRecord} (h : u.opaquePath = false) :
    URLSpecialNonOpaque u := by
  intro _
  simp only [URLRecord.opaquePath] at h
  simp [URLPath.isList_eq_not_isOpaque, h]

private theorem urlInvariant_of_not_special {u : URLRecord} (h : u.isSpecial = false) :
    URLSpecialNonOpaque u := by
  intro hs
  rw [h] at hs
  cases hs

private theorem urlInvariant_of_same_scheme_path {u1 u2 : URLRecord}
    (h1 : URLSpecialNonOpaque u1) (hs : u2.scheme = u1.scheme) (hp : u2.path = u1.path) :
    URLSpecialNonOpaque u2 := by
  intro hsp
  simp only [URLRecord.isSpecial, hs] at hsp
  have hlist := h1 hsp
  rwa [hp]

private theorem not_opaque_of_special_inv {u : URLRecord}
    (hinv : URLRecord.Invariant u) (hsp : u.isSpecial = true) :
    u.opaquePath = false := by
  have hlist := urlSpecialNonOpaque_of_invariant hinv hsp
  simp only [URLPath.isList_eq_not_isOpaque, Bool.not_eq_true'] at hlist
  exact hlist

private theorem not_opaque_of_file_inv {u : URLRecord}
    (hinv : URLRecord.Invariant u) (hf : u.scheme.val = "file") :
    u.opaquePath = false :=
  not_opaque_of_special_inv hinv (by simp [URLRecord.isSpecial, isSpecialScheme, hf])

/-! ## Inductive Machine Invariant (`URLMachineStrongInv`) -/

/-- Strong state-indexed inductive invariant preserved across every step of
    `basicURLParserFullWith_dispatch`. -/
def URLMachineStrongInv (base : Option URLRecord) (stateOverride : Option URLParserState)
    (st : URLParserState) (env : URLParserEnv) : Prop :=
  URLSpecialNonOpaque env.url ∧
  Option.elim base True URLRecord.Invariant ∧
  match st with
  | .schemeStart =>
      env.buffer = "" ∧ (stateOverride = none → env.url.opaquePath = false)
  | .scheme =>
      Infra.isASCIIString env.buffer = true ∧ (stateOverride = none → env.url.opaquePath = false)
  | .noScheme =>
      env.buffer = "" ∧ env.url.opaquePath = false
  | .specialRelativeOrAuthority =>
      env.buffer = "" ∧ env.url.opaquePath = false ∧
      base.isSome = true ∧ (base.getD default).scheme.val ≠ "file" ∧
      URLRecord.opaquePath (base.getD default) = false
  | .pathOrAuthority =>
      env.buffer = "" ∧ env.url.opaquePath = false
  | .relative =>
      env.buffer = "" ∧ env.url.opaquePath = false ∧
      base.isSome = true ∧ (base.getD default).scheme.val ≠ "file" ∧
      URLRecord.opaquePath (base.getD default) = false
  | .relativeSlash =>
      env.buffer = "" ∧ env.url.opaquePath = false
  | .specialAuthoritySlashes =>
      env.buffer = "" ∧ env.url.opaquePath = false
  | .specialAuthorityIgnoreSlashes =>
      env.buffer = "" ∧ env.url.opaquePath = false
  | .authority =>
      env.url.opaquePath = false
  | .host =>
      env.url.opaquePath = false
  | .hostname =>
      env.url.opaquePath = false
  | .port =>
      stateOverride = none → env.url.opaquePath = false
  | .file =>
      env.buffer = "" ∧ env.url.opaquePath = false
  | .fileSlash =>
      env.buffer = "" ∧ env.url.opaquePath = false
  | .fileHost =>
      env.url.opaquePath = false
  | .pathStart =>
      env.buffer = "" ∧ env.url.opaquePath = false
  | .path =>
      env.url.opaquePath = false ∧ Infra.isASCIIString env.buffer = true
  | .opaquePath =>
      env.url.opaquePath = true
  | .query =>
      True
  | .fragment =>
      True

theorem strongInv_weaken (base : Option URLRecord) (stateOverride : Option URLParserState)
    (st : URLParserState) (env : URLParserEnv)
    (hs : URLMachineStrongInv base stateOverride st env) :
    basicURLParserFullWith_inv base st env := by
  rcases hs with ⟨_, hbase, hst⟩
  refine ⟨hbase, ?_⟩
  cases st <;> simp only [basicURLParserFullWith_stateAssert] at *
  · exact hst.1
  · exact ⟨hst.2.2.1, by simpa [Bikeshed2Lean.isIdentical] using hst.2.2.2.1, hst.2.2.2.2⟩
  · exact hst
  · exact hst
  · exact hst.2
  · exact hst.2
  · exact hst
  · exact hst

theorem strongInv_init (base : Option URLRecord) (url : Option URLRecord)
    (stateOverride : Option URLParserState) (st : URLParserState) (env : URLParserEnv)
    (hinit : basicURLParserFullWith_initPre base url stateOverride st env) :
    URLMachineStrongInv base stateOverride st env := by
  rcases hinit with ⟨⟨hbase, hsa⟩, hurl_opt, hov, hnone, hst, henvurl, hbuf, _, _, _⟩
  have hurl : URLSpecialNonOpaque env.url := by
    cases url with
    | none =>
        simp only [Option.getD_none] at henvurl
        rw [henvurl]
        exact urlInvariant_of_not_special (by decide)
    | some u =>
        simp only [Option.getD_some] at henvurl
        simp only [Option.elim_some] at hurl_opt
        rw [henvurl]
        exact urlSpecialNonOpaque_of_invariant hurl_opt
  refine ⟨hurl, hbase, ?_⟩
  simp only [Bikeshed2Lean.isIdentical, beq_iff_eq] at hov
  rcases hov with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hu : url = none := hnone rfl
    subst hu
    simp only [Option.getD_none] at hst henvurl
    subst hst
    refine ⟨hbuf, fun _ => ?_⟩
    simp [henvurl, URLRecord.opaquePath]
  · simp only [Option.getD_some] at hst
    subst hst
    exact ⟨hbuf, fun h => by cases h⟩
  · simp only [Option.getD_some] at hst
    subst hst
    simpa [basicURLParserFullWith_stateAssert] using hsa
  · simp only [Option.getD_some] at hst
    subst hst
    simpa [basicURLParserFullWith_stateAssert] using hsa
  · simp only [Option.getD_some] at hst
    subst hst
    intro h; cases h
  · simp only [Option.getD_some] at hst
    subst hst
    exact ⟨hbuf, by simpa [basicURLParserFullWith_stateAssert] using hsa⟩
  · simp only [Option.getD_some] at hst
    subst hst
    trivial
  · simp only [Option.getD_some] at hst
    subst hst
    trivial

/-! ## Compositional `StepOutcomeInv` Lemmas -/

private def StepOutcomeInv (base : Option URLRecord) (stateOverride : Option URLParserState)
    (res : Except Bikeshed2Lean.StepExit Unit × SMState) : Prop :=
  match res.1 with
  | .ok () => URLMachineStrongInv base stateOverride res.2.state res.2.env
  | .error .done => URLSpecialNonOpaque res.2.env.url
  | .error .fail => URLSpecialNonOpaque res.2.env.url

private theorem stepOutcomeInv_dite {base stateOverride} {p : Prop} [Decidable p]
    {t : p → Except Bikeshed2Lean.StepExit Unit × SMState}
    {e : ¬p → Except Bikeshed2Lean.StepExit Unit × SMState}
    (ht : ∀ h : p, StepOutcomeInv base stateOverride (t h))
    (he : ∀ h : ¬p, StepOutcomeInv base stateOverride (e h)) :
    StepOutcomeInv base stateOverride (if h : p then t h else e h) := by
  by_cases hp : p
  · simp only [hp, ↓reduceDIte]; exact ht hp
  · simp only [hp, ↓reduceDIte]; exact he hp

private theorem stepOutcomeInv_ite {base stateOverride} {p : Prop} [Decidable p]
    {t e : Except Bikeshed2Lean.StepExit Unit × SMState}
    (ht : p → StepOutcomeInv base stateOverride t)
    (he : ¬p → StepOutcomeInv base stateOverride e) :
    StepOutcomeInv base stateOverride (if p then t else e) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]; exact ht hp
  · simp only [hp, ↓reduceIte]; exact he hp

private theorem stepOutcomeInv_bind {base stateOverride} {α : Type}
    {m : Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv α}
    {f : α → Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv Unit}
    {s : SMState} (Q : α → SMState → Prop)
    (hm : match m.run.run s with
      | (.ok a, s') => Q a s'
      | (.error .done, s') => URLSpecialNonOpaque s'.env.url
      | (.error .fail, s') => URLSpecialNonOpaque s'.env.url)
    (hf : ∀ a s', Q a s' → StepOutcomeInv base stateOverride ((f a).run.run s')) :
    StepOutcomeInv base stateOverride ((m >>= f).run.run s) := by
  rw [Bikeshed2Lean.StepM.run_bind]
  cases hrun : m.run.run s with
  | mk r s' =>
      rw [hrun] at hm
      cases r with
      | ok a => exact hf a s' hm
      | error e =>
          cases e <;> exact hm

private theorem stepM_run_seqRight {St Err Env α β : Type}
    (m : Bikeshed2Lean.StepM St Err Env α) (n : Bikeshed2Lean.StepM St Err Env β)
    (s : Bikeshed2Lean.StateMachineState St Err Env) :
    (m *> n).run.run s =
      match m.run.run s with
      | (.ok _, s') => n.run.run s'
      | (.error e, s') => (.error e, s') :=
  Bikeshed2Lean.StepM.run_bind m (fun _ => n) s

private theorem opaquePath_match_append {p : URLPath} (hp : p.isOpaque = false)
    (seg : Infra.ASCIIString) (f : (v : Infra.ASCIIString) → p = .opaque v → URLPath) :
    URLPath.isOpaque (match (generalizing := false) _h : p with | .list ps => .list (ps ++ [seg]) | .opaque v => f v _h) = false := by
  cases p with
  | list _ => rfl
  | «opaque» _ => simp at hp

private theorem forEachStepM_preserves {α : Type}
    (P : SMState → Prop) (xs : List α)
    (body : α → Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv
      (Bikeshed2Lean.LoopStep Unit Unit))
    (hstep : ∀ x s a s', P s → (body x).run.run s = (.ok a, s') → P s')
    (hfail : ∀ x s e s', P s → (body x).run.run s = (.error e, s') → False)
    {s : SMState} (hs : P s) :
    ∃ s', (Bikeshed2Lean.forEachStepM xs body).run.run s = (.ok (), s') ∧ P s' := by
  induction xs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons x rest ih =>
      unfold Bikeshed2Lean.forEachStepM
      rw [Bikeshed2Lean.StepM.run_bind]
      cases hb : (body x).run.run s with
      | mk r s1 =>
          cases r with
          | error e => exact False.elim (hfail x s e s1 hs hb)
          | ok ls =>
              have hs1 : P s1 := hstep x s ls s1 hs hb
              cases ls with
              | continue_ _ => exact ih hs1
              | stop _ => exact ⟨s1, rfl, hs1⟩
              | ret _ => exact ⟨s1, rfl, hs1⟩

private theorem forEachStepM_preserves_eq {α : Type}
    (P : SMState → Prop) {xs : List α}
    {body : α → Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv
      (Bikeshed2Lean.LoopStep Unit Unit)}
    {s : SMState} {r : Except Bikeshed2Lean.StepExit Unit} {s' : SMState}
    (heq : (Bikeshed2Lean.forEachStepM xs body).run.run s = (r, s'))
    (hs : P s)
    (hstep : ∀ x st a st', P st → (body x).run.run st = (.ok a, st') → P st')
    (hfail : ∀ x st e st', P st → (body x).run.run st = (.error e, st') → False) :
    r = .ok () ∧ P s' := by
  rcases forEachStepM_preserves P xs body hstep hfail hs with ⟨s2, hs2, hp2⟩
  rw [hs2] at heq
  cases heq
  exact ⟨rfl, hp2⟩

local macro "run_stepm" : tactic =>
  `(tactic| try simp only [
      Bikeshed2Lean.StepM.run_bind, stepM_run_seqRight,
      Bikeshed2Lean.StepM.run_pure,
      Bikeshed2Lean.StepM.run_dite, Bikeshed2Lean.StepM.run_ite,
      Bikeshed2Lean.StepM.run_setState, Bikeshed2Lean.StepM.run_setEnv,
      Bikeshed2Lean.StepM.run_modifyEnv, Bikeshed2Lean.StepM.run_getEnv,
      Bikeshed2Lean.StepM.run_getState, Bikeshed2Lean.StepM.run_getMachineState,
      Bikeshed2Lean.StepM.run_currentChar, Bikeshed2Lean.StepM.run_remaining,
      Bikeshed2Lean.StepM.run_decreasePointer, Bikeshed2Lean.StepM.run_increasePointer,
      Bikeshed2Lean.StepM.run_startOver,
      Bikeshed2Lean.StepM.run_recordError, Bikeshed2Lean.StepM.run_recordErrors,
      Bikeshed2Lean.StepM.run_finish, Bikeshed2Lean.StepM.run_fail])

/-! ## Per-State Preservation Lemmas (All 21 States) -/

private theorem preserve_schemeStart (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .schemeStart env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_schemeStart base stateOverride env
        (strongInv_weaken base stateOverride .schemeStart env hs)).run.run
        ⟨.schemeStart, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hbuf, hno⟩
  unfold basicURLParserFullWith_step_schemeStart
  run_stepm
  apply stepOutcomeInv_dite
  · intro halpha
    run_stepm
    refine ⟨hurl, hbase, ?_, hno⟩
    cases hc : (if ptr < 0 then none else inp[ptr.toNat]?) with
    | none => simp [hc] at halpha
    | some ch =>
        simp only [hc, Option.getD_some] at halpha ⊢
        rw [hbuf]
        simp only [Infra.isASCIIString_push, Infra.isASCIIString_empty, Bool.true_and]
        exact Infra.isASCIICodePoint_asciiLowerChar _ (Infra.isASCIICodePoint_of_isASCIIAlpha _ halpha)
  · intro _
    apply stepOutcomeInv_dite
    · intro hnone
      run_stepm
      exact ⟨hurl, hbase, hbuf, hno (Option.isNone_iff_eq_none.mp hnone)⟩
    · intro _
      run_stepm
      exact hurl

private theorem preserve_scheme (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .scheme env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_scheme base stateOverride env
        (strongInv_weaken base stateOverride .scheme env hs)).run.run
        ⟨.scheme, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hasc, hno⟩
  unfold basicURLParserFullWith_step_scheme
  run_stepm
  apply stepOutcomeInv_dite
  · intro hcont
    run_stepm
    refine ⟨hurl, hbase, ?_, hno⟩
    cases hc : (if ptr < 0 then none else inp[ptr.toNat]?) with
    | none => simp [hc] at hcont
    | some ch =>
        simp only [hc, Option.getD_some] at hcont ⊢
        have hcont' : (Infra.isASCIIAlphanumeric ch || ch == '+' || ch == '-' || ch == '.') = true := by
          simpa [Bool.or_eq_true, beq_iff_eq] using hcont
        simp [Infra.isASCIIString_push, hasc,
          Infra.isASCIICodePoint_asciiLowerChar _ (isASCII_of_schemeCont hcont')]
  · intro _
    apply stepOutcomeInv_dite
    · intro _
      apply stepOutcomeInv_dite
      · intro hsov
        run_stepm
        apply stepOutcomeInv_dite; · intro _; exact hurl
        intro hn1; run_stepm
        apply stepOutcomeInv_dite; · intro _; exact hurl
        intro hn2; run_stepm
        apply stepOutcomeInv_dite; · intro _; exact hurl
        intro _; run_stepm
        apply stepOutcomeInv_dite; · intro _; exact hurl
        intro _; run_stepm
        simp only [hsov, ↓reduceIte]
        run_stepm
        have hsp_eq : isSpecialScheme ⟨env.buffer, hasc⟩ = isSpecialScheme env.url.scheme := by
          cases h1 : isSpecialScheme env.url.scheme <;>
            cases h2 : isSpecialScheme ⟨env.buffer, hasc⟩ <;> simp_all
        have hinv12 : URLSpecialNonOpaque { env.url with scheme := ⟨env.buffer, hasc⟩ } := by
          intro hsp
          apply hurl
          simpa [URLRecord.isSpecial, hsp_eq] using hsp
        apply stepOutcomeInv_dite
        · intro _; run_stepm; exact urlInvariant_of_same_scheme_path hinv12 rfl rfl
        · intro _; run_stepm; exact hinv12
      · intro hsov
        run_stepm
        simp only [hsov, ↓reduceIte]
        run_stepm
        have hnone : stateOverride = none := by
          cases hso : stateOverride with
          | none => rfl
          | some _ => simp [hso] at hsov
        have hopq : env.url.opaquePath = false := hno hnone
        have hinv_new : URLSpecialNonOpaque { env.url with scheme := ⟨env.buffer, hasc⟩ } :=
          urlInvariant_of_not_opaque (by simpa [URLRecord.opaquePath] using hopq)
        apply stepOutcomeInv_dite
        · intro _
          apply stepOutcomeInv_dite <;> intro _ <;> (run_stepm; exact ⟨hinv_new, hbase, rfl, hopq⟩)
        · intro hnfile
          apply stepOutcomeInv_dite
          · intro hsame
            run_stepm
            simp only [Bool.and_eq_true, Bikeshed2Lean.isIdentical, beq_iff_eq] at hsame
            rcases hsame with ⟨⟨hsp_new, hbs⟩, hbeq⟩
            have hbne : (base.getD default).scheme.val ≠ "file" := by
              intro hbf
              apply hnfile
              have hval := congrArg Infra.ASCIIString.val hbeq
              dsimp only at hval
              simp [← hval, hbf]
            have hbopq : URLRecord.opaquePath (base.getD default) = false := by
              cases hb : base with
              | none => simp [hb] at hbs
              | some b =>
                  simp only [hb, Option.elim_some] at hbase
                  simp only [hb, Option.getD_some] at hbeq ⊢
                  exact not_opaque_of_special_inv hbase (by simpa [URLRecord.isSpecial, hbeq] using hsp_new)
            exact ⟨hinv_new, hbase, rfl, hopq, hbs, hbne, hbopq⟩
          · intro _
            apply stepOutcomeInv_dite
            · intro _; run_stepm; exact ⟨hinv_new, hbase, rfl, hopq⟩
            · intro hnotsp
              apply stepOutcomeInv_dite
              · intro _; run_stepm; exact ⟨hinv_new, hbase, rfl, hopq⟩
              · intro _
                run_stepm
                have hnotsp' : ({ env.url with scheme := ⟨env.buffer, hasc⟩, path := .opaque ⟨"", by decide⟩ } : URLRecord).isSpecial = false := by
                  simpa [URLRecord.isSpecial] using Bool.eq_false_iff.mpr hnotsp
                exact ⟨urlInvariant_of_not_special hnotsp', hbase, by simp [URLRecord.opaquePath]⟩
    · intro _
      apply stepOutcomeInv_dite
      · intro hnone
        run_stepm
        exact ⟨hurl, hbase, rfl, hno (Option.isNone_iff_eq_none.mp hnone)⟩
      · intro _; run_stepm; exact hurl

private theorem preserve_noScheme (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .noScheme env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_noScheme base env
        (strongInv_weaken base stateOverride .noScheme env hs)).run.run
        ⟨.noScheme, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hbuf, hopq⟩
  unfold basicURLParserFullWith_step_noScheme
  run_stepm
  apply stepOutcomeInv_dite
  · intro _; run_stepm; exact hurl
  · intro hnotfail
    have hbs : base.isSome = true := by
      cases hb : base with
      | none => simp [hb] at hnotfail
      | some _ => rfl
    apply stepOutcomeInv_dite
    · intro _
      run_stepm
      have hb_inv : URLSpecialNonOpaque (base.getD default) := by
        cases hb : base with
        | none => simp [hb] at hbs
        | some b =>
            simp only [hb, Option.elim_some] at hbase
            simpa [hb] using urlSpecialNonOpaque_of_invariant hbase
      exact ⟨urlInvariant_of_same_scheme_path hb_inv rfl rfl, hbase, trivial⟩
    · intro hnot_opq_hash
      have hb_not_opq : URLRecord.opaquePath (base.getD default) = false := by
        cases hb_o : URLRecord.opaquePath (base.getD default) with
        | false => rfl
        | true =>
            by_cases hch : (if ptr < 0 then none else inp[ptr.toNat]?) = some '#'
            · simp [hb_o, hch] at hnot_opq_hash
            · simp [hb_o, hch] at hnotfail
      apply stepOutcomeInv_dite
      · intro hnefile
        run_stepm
        have hnefile' : (base.getD default).scheme.val ≠ "file" := by simpa [bne_iff_ne] using hnefile
        exact ⟨hurl, hbase, hbuf, hopq, hbs, hnefile', hb_not_opq⟩
      · intro _
        run_stepm
        exact ⟨hurl, hbase, hbuf, hopq⟩

private theorem preserve_specialRelativeOrAuthority (base : Option URLRecord)
    (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .specialRelativeOrAuthority env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_specialRelativeOrAuthority base env
        (strongInv_weaken base stateOverride .specialRelativeOrAuthority env hs)).run.run
        ⟨.specialRelativeOrAuthority, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hbuf, hopq, hbs, hne, hbopq⟩
  unfold basicURLParserFullWith_step_specialRelativeOrAuthority
  run_stepm
  apply stepOutcomeInv_dite <;> intro _ <;> run_stepm
  · exact ⟨hurl, hbase, hbuf, hopq⟩
  · exact ⟨hurl, hbase, hbuf, hopq, hbs, hne, hbopq⟩

private theorem preserve_pathOrAuthority (base : Option URLRecord)
    (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .pathOrAuthority env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_pathOrAuthority base env
        (strongInv_weaken base stateOverride .pathOrAuthority env hs)).run.run
        ⟨.pathOrAuthority, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hbuf, hopq⟩
  unfold basicURLParserFullWith_step_pathOrAuthority
  run_stepm
  apply stepOutcomeInv_dite <;> intro _ <;> run_stepm
  · exact ⟨hurl, hbase, hopq⟩
  · exact ⟨hurl, hbase, hopq, by simp [hbuf]⟩

private theorem preserve_relative (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .relative env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_relative base env
        (strongInv_weaken base stateOverride .relative env hs)).run.run
        ⟨.relative, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hbuf, hopq, hbs, hne, hbopq⟩
  unfold basicURLParserFullWith_step_relative
  run_stepm
  have hinv_bpath : URLSpecialNonOpaque
      { env.url with scheme := (base.getD default).scheme, path := (base.getD default).path } :=
    urlInvariant_of_not_opaque (by simpa [URLRecord.opaquePath] using hbopq)
  have hinv_s : URLSpecialNonOpaque { env.url with scheme := (base.getD default).scheme } :=
    urlInvariant_of_not_opaque (by simpa [URLRecord.opaquePath] using hopq)
  apply stepOutcomeInv_dite
  · intro _; run_stepm; exact ⟨hinv_s, hbase, hbuf, hopq⟩
  · intro _
    apply stepOutcomeInv_dite
    · intro _; run_stepm; exact ⟨hinv_s, hbase, hbuf, hopq⟩
    · intro _
      run_stepm
      apply stepOutcomeInv_dite
      · intro _; run_stepm; exact ⟨urlInvariant_of_same_scheme_path hinv_bpath rfl rfl, hbase, trivial⟩
      · intro _
        apply stepOutcomeInv_dite
        · intro _; run_stepm; exact ⟨urlInvariant_of_same_scheme_path hinv_bpath rfl rfl, hbase, trivial⟩
        · intro _
          apply stepOutcomeInv_dite
          · intro _
            run_stepm
            refine ⟨urlInvariant_of_not_opaque ?_, hbase, ?_, by simp [hbuf]⟩
            · exact URLRecord.shortenPath_preserves_opaquePath _ (by simpa [URLRecord.opaquePath] using hbopq)
            · exact URLRecord.shortenPath_preserves_opaquePath _ (by simpa [URLRecord.opaquePath] using hbopq)
          · intro _
            run_stepm
            exact ⟨urlInvariant_of_same_scheme_path hinv_bpath rfl rfl, hbase, hbuf, hbopq, hbs, hne, hbopq⟩

private theorem preserve_relativeSlash (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .relativeSlash env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_relativeSlash base env
        (strongInv_weaken base stateOverride .relativeSlash env hs)).run.run
        ⟨.relativeSlash, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hbuf, hopq⟩
  unfold basicURLParserFullWith_step_relativeSlash
  run_stepm
  apply stepOutcomeInv_dite
  · intro _
    apply stepOutcomeInv_dite <;> intro _ <;> (run_stepm; exact ⟨hurl, hbase, hbuf, hopq⟩)
  · intro _
    apply stepOutcomeInv_dite
    · intro _; run_stepm; exact ⟨hurl, hbase, hopq⟩
    · intro _
      run_stepm
      exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, hopq, by simp [hbuf]⟩

private theorem preserve_specialAuthoritySlashes (base : Option URLRecord)
    (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .specialAuthoritySlashes env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_specialAuthoritySlashes base env
        (strongInv_weaken base stateOverride .specialAuthoritySlashes env hs)).run.run
        ⟨.specialAuthoritySlashes, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hbuf, hopq⟩
  unfold basicURLParserFullWith_step_specialAuthoritySlashes
  run_stepm
  apply stepOutcomeInv_dite <;> intro _ <;> (run_stepm; exact ⟨hurl, hbase, hbuf, hopq⟩)

private theorem preserve_specialAuthorityIgnoreSlashes (base : Option URLRecord)
    (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .specialAuthorityIgnoreSlashes env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_specialAuthorityIgnoreSlashes base env
        (strongInv_weaken base stateOverride .specialAuthorityIgnoreSlashes env hs)).run.run
        ⟨.specialAuthorityIgnoreSlashes, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hbuf, hopq⟩
  unfold basicURLParserFullWith_step_specialAuthorityIgnoreSlashes
  run_stepm
  apply stepOutcomeInv_dite <;> intro _ <;> run_stepm
  · exact ⟨hurl, hbase, hopq⟩
  · exact ⟨hurl, hbase, hbuf, hopq⟩

private theorem preserve_authority (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .authority env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_authority base env
        (strongInv_weaken base stateOverride .authority env hs)).run.run
        ⟨.authority, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hopq⟩
  dsimp only at hopq
  unfold basicURLParserFullWith_step_authority
  run_stepm
  apply stepOutcomeInv_dite
  · intro _
    apply stepOutcomeInv_dite <;> intro _ <;> run_stepm <;>
    · split <;>
      · rename_i heq
        have ⟨hr, hs2_st, hs2_inv, hs2_opq⟩ :=
          forEachStepM_preserves_eq
            (fun st => st.state = .authority ∧ URLSpecialNonOpaque st.env.url ∧ st.env.url.opaquePath = false)
            heq ⟨rfl, hurl, hopq⟩
            (fun cp st a st' ⟨hp1, hp2, hp3⟩ hrun => by
              simp only [Bikeshed2Lean.StepM.run_bind, Bikeshed2Lean.StepM.run_getEnv,
                Bikeshed2Lean.isIdentical] at hrun
              by_cases hcolon : ((cp == ':') && (st.env.passwordTokenSeen == false)) = true
              · simp only [hcolon, ↓reduceIte] at hrun
                cases hrun; exact ⟨hp1, hp2, hp3⟩
              · simp only [hcolon] at hrun
                by_cases hpwd : (st.env.passwordTokenSeen == true) = true
                · simp only [hpwd, ↓reduceIte] at hrun
                  cases hrun; exact ⟨hp1, urlInvariant_of_same_scheme_path hp2 rfl rfl, hp3⟩
                · simp only [hpwd] at hrun
                  cases hrun; exact ⟨hp1, urlInvariant_of_same_scheme_path hp2 rfl rfl, hp3⟩)
            (fun cp st e st' _ hrun => by
              simp only [Bikeshed2Lean.StepM.run_bind, Bikeshed2Lean.StepM.run_getEnv,
                Bikeshed2Lean.isIdentical] at hrun
              by_cases hcolon : ((cp == ':') && (st.env.passwordTokenSeen == false)) = true
              · simp only [hcolon, ↓reduceIte] at hrun; cases hrun
              · simp only [hcolon] at hrun
                by_cases hpwd : (st.env.passwordTokenSeen == true) = true
                · simp only [hpwd, ↓reduceIte] at hrun; cases hrun
                · simp only [hpwd] at hrun; cases hrun)
        first
        | (cases hr; done)
        | (change URLMachineStrongInv base stateOverride _ _; rw [hs2_st]; exact ⟨hs2_inv, hbase, hs2_opq⟩)
  · intro _
    apply stepOutcomeInv_dite
    · intro _
      apply stepOutcomeInv_dite
      · intro _; run_stepm; exact hurl
      · intro _; run_stepm; exact ⟨hurl, hbase, hopq⟩
    · intro _; run_stepm; exact ⟨hurl, hbase, hopq⟩

private theorem preserve_host_or_hostname
    (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host)
    (base : Option URLRecord) (stateOverride : Option URLParserState)
    (st : URLParserState) (hst : st = .host ∨ st = .hostname)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hurl : URLSpecialNonOpaque env.url)
    (hbase : Option.elim base True URLRecord.Invariant)
    (hopq : env.url.opaquePath = false)
    (hinv : basicURLParserFullWith_inv base .host env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_host hostFn base stateOverride env hinv).run.run
        ⟨st, env, inp, ptr, errs⟩) := by
  unfold basicURLParserFullWith_step_host
  rw [Bikeshed2Lean.StepM.run_bind, Bikeshed2Lean.StepM.run_currentChar]
  dsimp only
  simp only [Bikeshed2Lean.StepM.run_ite]
  apply stepOutcomeInv_dite
  · intro _; run_stepm; exact ⟨hurl, hbase, hopq⟩
  · intro _
    apply stepOutcomeInv_dite
    · intro _
      run_stepm
      apply stepOutcomeInv_dite
      · intro _; run_stepm; exact hurl
      · intro _
        run_stepm
        apply stepOutcomeInv_dite
        · intro _; run_stepm; exact hurl
        · intro _
          run_stepm
          cases (hostFn env.buffer (URLRecord.isNotSpecial env.url)).value with
          | none => run_stepm; exact hurl
          | some h =>
              run_stepm
              exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, fun _ => hopq⟩
    · intro _
      apply stepOutcomeInv_dite
      · intro _
        rw [Bikeshed2Lean.StepM.run_bind, Bikeshed2Lean.StepM.run_decreasePointer]
        dsimp only
        run_stepm
        apply stepOutcomeInv_dite
        · intro _; run_stepm; exact hurl
        · intro _
          apply stepOutcomeInv_dite
          · intro _; run_stepm; exact hurl
          · intro _
            run_stepm
            cases (hostFn env.buffer (URLRecord.isNotSpecial env.url)).value with
            | none => run_stepm; exact hurl
            | some h =>
                run_stepm
                apply stepOutcomeInv_dite
                · intro _; run_stepm; exact urlInvariant_of_same_scheme_path hurl rfl rfl
                · intro _; run_stepm
                  exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, rfl, hopq⟩
      · intro _
        run_stepm
        apply stepOutcomeInv_dite <;> intro _ <;> run_stepm <;>
          apply stepOutcomeInv_dite <;> intro _ <;>
          (run_stepm; rcases hst with rfl | rfl <;> exact ⟨hurl, hbase, hopq⟩)

private theorem preserve_port (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .port env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_port base stateOverride env
        (strongInv_weaken base stateOverride .port env hs)).run.run
        ⟨.port, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hno⟩
  unfold basicURLParserFullWith_step_port
  run_stepm
  apply stepOutcomeInv_dite
  · intro _; run_stepm; exact ⟨hurl, hbase, hno⟩
  · intro _
    apply stepOutcomeInv_dite
    · intro _
      apply stepOutcomeInv_dite
      · intro _
        apply stepOutcomeInv_dite
        · intro _; run_stepm; exact hurl
        · intro _
          run_stepm
          apply stepOutcomeInv_dite
          · intro _; run_stepm; exact urlInvariant_of_same_scheme_path hurl rfl rfl
          · intro hnotov
            run_stepm
            apply stepOutcomeInv_dite
            · intro _; run_stepm; exact urlInvariant_of_same_scheme_path hurl rfl rfl
            · intro _
              run_stepm
              have hnone : stateOverride = none := by
                cases hso : stateOverride with
                | none => rfl
                | some _ => simp [hso] at hnotov
              exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, rfl, hno hnone⟩
      · intro hbuf
        run_stepm
        apply stepOutcomeInv_dite
        · intro _; run_stepm; exact hurl
        · intro hnotov
          run_stepm
          have hnone : stateOverride = none := by
            cases hso : stateOverride with
            | none => rfl
            | some _ => simp [hso] at hnotov
          have hbuf' : env.buffer = "" := by simpa [bne_iff_ne] using hbuf
          exact ⟨hurl, hbase, hbuf', hno hnone⟩
    · intro _; run_stepm; exact hurl

private theorem preserve_file (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .file env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_file base env
        (strongInv_weaken base stateOverride .file env hs)).run.run
        ⟨.file, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hbuf, hopq⟩
  unfold basicURLParserFullWith_step_file
  run_stepm
  have hinv_file : URLSpecialNonOpaque
      { env.url with scheme := ⟨"file", by decide⟩, host := some .empty } :=
    urlInvariant_of_not_opaque (by simpa [URLRecord.opaquePath] using hopq)
  apply stepOutcomeInv_dite
  · intro _
    apply stepOutcomeInv_dite <;> intro _ <;> (run_stepm; exact ⟨hinv_file, hbase, hbuf, hopq⟩)
  · intro _
    apply stepOutcomeInv_dite
    · intro hbfile
      run_stepm
      simp only [Bool.and_eq_true, Bikeshed2Lean.isIdentical, beq_iff_eq] at hbfile
      have hbopq : URLRecord.opaquePath (base.getD default) = false := by
        cases hb : base with
        | none => simp [hb] at hbfile
        | some b =>
            simp only [hb, Option.elim_some] at hbase
            simp only [hb, Option.getD_some] at hbfile ⊢
            exact not_opaque_of_file_inv hbase hbfile.2
      have hinv_b : URLSpecialNonOpaque
          { env.url with
            scheme := ⟨"file", by decide⟩,
            host := (base.getD default).host,
            path := (base.getD default).path,
            query := (base.getD default).query } :=
        urlInvariant_of_not_opaque (by simpa [URLRecord.opaquePath] using hbopq)
      apply stepOutcomeInv_dite
      · intro _; run_stepm; exact ⟨urlInvariant_of_same_scheme_path hinv_b rfl rfl, hbase, trivial⟩
      · intro _
        apply stepOutcomeInv_dite
        · intro _; run_stepm; exact ⟨urlInvariant_of_same_scheme_path hinv_b rfl rfl, hbase, trivial⟩
        · intro _
          apply stepOutcomeInv_dite
          · intro _
            run_stepm
            apply stepOutcomeInv_dite
            · intro _
              run_stepm
              refine ⟨urlInvariant_of_not_opaque ?_, hbase, ?_, by simp [hbuf]⟩
              · exact URLRecord.shortenPath_preserves_opaquePath _ (by simpa [URLRecord.opaquePath] using hbopq)
              · exact URLRecord.shortenPath_preserves_opaquePath _ (by simpa [URLRecord.opaquePath] using hbopq)
            · intro _
              run_stepm
              exact ⟨urlInvariant_of_not_opaque (by simp [URLRecord.opaquePath]), hbase,
                by simp [URLRecord.opaquePath], by simp [hbuf]⟩
          · intro _
            run_stepm
            exact ⟨hinv_b, hbase, hbuf, hbopq⟩
    · intro _
      run_stepm
      exact ⟨hinv_file, hbase, hopq, by simp [hbuf]⟩

private theorem preserve_fileSlash (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .fileSlash env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_fileSlash base env
        (strongInv_weaken base stateOverride .fileSlash env hs)).run.run
        ⟨.fileSlash, env, inp, ptr, errs⟩) := by
  rcases env with ⟨enc, ⟨sch, usr, pwd, host, port, path, qry, frg⟩, buf, a1, a2, a3⟩
  rcases hs with ⟨hurl, hbase, hbuf, hopq⟩
  dsimp only at hurl hbuf hopq
  unfold basicURLParserFullWith_step_fileSlash
  run_stepm
  apply stepOutcomeInv_dite
  · intro _
    apply stepOutcomeInv_dite <;> intro _ <;> (run_stepm; exact ⟨hurl, hbase, hopq⟩)
  · intro _
    apply stepOutcomeInv_dite
    · intro _
      run_stepm
      apply stepOutcomeInv_dite
      · intro _
        run_stepm
        cases path with
        | «opaque» _ => simp [URLRecord.opaquePath] at hopq
        | list ps =>
            dsimp only
            exact ⟨urlInvariant_of_not_opaque (by simp [URLRecord.opaquePath]), hbase,
              by simp [URLRecord.opaquePath], by simp [hbuf]⟩
      · intro _
        run_stepm
        exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, hopq, by simp [hbuf]⟩
    · intro _
      run_stepm
      exact ⟨hurl, hbase, hopq, by simp [hbuf]⟩

private theorem preserve_fileHost
    (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host)
    (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .fileHost env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_fileHost hostFn base stateOverride env
        (strongInv_weaken base stateOverride .fileHost env hs)).run.run
        ⟨.fileHost, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, hopq⟩
  unfold basicURLParserFullWith_step_fileHost
  run_stepm
  apply stepOutcomeInv_dite
  · intro _
    run_stepm
    apply stepOutcomeInv_dite
    · intro hwin
      run_stepm
      simp only [Bool.and_eq_true] at hwin
      exact ⟨hurl, hbase, hopq, isASCIIString_of_isWindowsDriveLetter hwin.2⟩
    · intro _
      apply stepOutcomeInv_dite
      · intro hbuf_eq
        run_stepm
        have hbuf : env.buffer = "" := by simpa [beq_iff_eq] using hbuf_eq
        apply stepOutcomeInv_dite
        · intro _; run_stepm; exact urlInvariant_of_same_scheme_path hurl rfl rfl
        · intro _; run_stepm; exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, hbuf, hopq⟩
      · intro _
        run_stepm
        cases (hostFn env.buffer (URLRecord.isNotSpecial env.url)).value with
        | none => run_stepm; exact hurl
        | some h =>
            run_stepm
            apply stepOutcomeInv_ite <;> intro _ <;>
            · apply stepOutcomeInv_dite
              · intro _; run_stepm; exact urlInvariant_of_same_scheme_path hurl rfl rfl
              · intro _; run_stepm; exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, rfl, hopq⟩
  · intro _
    run_stepm
    exact ⟨hurl, hbase, hopq⟩

private theorem preserve_pathStart (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .pathStart env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_pathStart base stateOverride env
        (strongInv_weaken base stateOverride .pathStart env hs)).run.run
        ⟨.pathStart, env, inp, ptr, errs⟩) := by
  rcases env with ⟨enc, ⟨sch, usr, pwd, host, port, path, qry, frg⟩, buf, a1, a2, a3⟩
  rcases hs with ⟨hurl, hbase, hbuf, hopq⟩
  dsimp only at hurl hbuf hopq
  unfold basicURLParserFullWith_step_pathStart
  run_stepm
  apply stepOutcomeInv_dite
  · intro _
    apply stepOutcomeInv_dite <;> intro _ <;> run_stepm <;>
      apply stepOutcomeInv_dite <;> intro _ <;> (run_stepm; exact ⟨hurl, hbase, hopq, by simp [hbuf]⟩)
  · intro _
    apply stepOutcomeInv_dite
    · intro _; run_stepm; exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, trivial⟩
    · intro _
      apply stepOutcomeInv_dite
      · intro _; run_stepm; exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, trivial⟩
      · intro _
        apply stepOutcomeInv_dite
        · intro _
          run_stepm
          apply stepOutcomeInv_dite <;> intro _ <;> (run_stepm; exact ⟨hurl, hbase, hopq, by simp [hbuf]⟩)
        · intro _
          apply stepOutcomeInv_dite
          · intro _
            run_stepm
            cases path with
            | «opaque» _ => simp [URLRecord.opaquePath] at hopq
            | list ps =>
                dsimp only
                exact ⟨urlInvariant_of_not_opaque (by simp [URLRecord.opaquePath]), hbase,
                  hbuf, by simp [URLRecord.opaquePath]⟩
          · intro _
            run_stepm
            exact ⟨hurl, hbase, hbuf, hopq⟩

private theorem preserve_path (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .path env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_path base stateOverride env
        (strongInv_weaken base stateOverride .path env hs)).run.run
        ⟨.path, env, inp, ptr, errs⟩) := by
  rcases env with ⟨enc, ⟨sch, usr, pwd, host, port, path, qry, frg⟩, buf, a1, a2, a3⟩
  rcases hs with ⟨hurl, hbase, hopq, hasc⟩
  dsimp only at hurl hopq hasc
  unfold basicURLParserFullWith_step_path
  run_stepm
  apply stepOutcomeInv_dite
  · intro _
    apply stepOutcomeInv_dite <;> intro _ <;> run_stepm <;>
    · apply stepOutcomeInv_dite
      · intro _
        run_stepm
        apply stepOutcomeInv_dite <;> intro _ <;> run_stepm
        · have hsh : (URLRecord.shortenPath _ hopq).opaquePath = false :=
            URLRecord.shortenPath_preserves_opaquePath _ hopq
          apply stepOutcomeInv_dite <;> intro _ <;> apply stepOutcomeInv_dite <;> intro _ <;>
            first
            | exact ⟨urlInvariant_of_not_opaque (opaquePath_match_append hsh _ _), hbase, trivial⟩
            | exact ⟨urlInvariant_of_not_opaque (opaquePath_match_append hsh _ _), hbase,
                opaquePath_match_append hsh _ _, by simp⟩
        · have hsh : (URLRecord.shortenPath _ hopq).opaquePath = false :=
            URLRecord.shortenPath_preserves_opaquePath _ hopq
          apply stepOutcomeInv_dite <;> intro _ <;> apply stepOutcomeInv_dite <;> intro _ <;>
            first
            | exact ⟨urlInvariant_of_not_opaque (by simpa [URLRecord.opaquePath] using hsh), hbase, trivial⟩
            | exact ⟨urlInvariant_of_not_opaque hsh, hbase, hsh, by simp⟩
      · intro _
        apply stepOutcomeInv_dite
        · intro _
          run_stepm
          apply stepOutcomeInv_dite <;> intro _ <;> apply stepOutcomeInv_dite <;> intro _ <;>
          · cases path with
            | «opaque» _ => simp [URLRecord.opaquePath] at hopq
            | list _ =>
                first
                | exact ⟨urlInvariant_of_not_opaque (by simp [URLRecord.opaquePath]), hbase, trivial⟩
                | exact ⟨urlInvariant_of_not_opaque (by simp [URLRecord.opaquePath]), hbase,
                    by simp [URLRecord.opaquePath], by simp⟩
        · intro _
          apply stepOutcomeInv_dite
          · intro _
            apply stepOutcomeInv_dite <;> intro _ <;> run_stepm <;>
            · apply stepOutcomeInv_dite <;> intro _ <;> apply stepOutcomeInv_dite <;> intro _ <;>
              · cases path with
                | «opaque» _ => simp [URLRecord.opaquePath] at hopq
                | list _ =>
                    first
                    | exact ⟨urlInvariant_of_not_opaque (by simp [URLRecord.opaquePath]), hbase, trivial⟩
                    | exact ⟨urlInvariant_of_not_opaque (by simp [URLRecord.opaquePath]), hbase,
                        by simp [URLRecord.opaquePath], by simp⟩
          · intro _
            run_stepm
            apply stepOutcomeInv_dite <;> intro _ <;> apply stepOutcomeInv_dite <;> intro _ <;>
              first
              | exact ⟨urlInvariant_of_not_opaque (by simpa [URLRecord.opaquePath] using hopq), hbase, trivial⟩
              | exact ⟨urlInvariant_of_not_opaque hopq, hbase, hopq, by simp⟩
  · intro _
    run_stepm
    apply stepOutcomeInv_dite <;> intro _ <;>
      apply stepOutcomeInv_dite <;> intro _ <;>
      (run_stepm; exact ⟨hurl, hbase, hopq, by simp [Infra.isASCIIString_append, hasc, (utf8PercentEncodeScalar _ _).valid]⟩)

private theorem preserve_opaquePath (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .opaquePath env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_opaquePath base env
        (strongInv_weaken base stateOverride .opaquePath env hs)).run.run
        ⟨.opaquePath, env, inp, ptr, errs⟩) := by
  rcases env with ⟨enc, ⟨sch, usr, pwd, host, port, path, qry, frg⟩, buf, a1, a2, a3⟩
  rcases hs with ⟨hurl, hbase, hopq⟩
  dsimp only at hurl hopq
  unfold basicURLParserFullWith_step_opaquePath
  run_stepm
  have hnotsp : isSpecialScheme sch = false := by
    cases hsp : isSpecialScheme sch with
    | false => rfl
    | true =>
        have hlist := hurl hsp
        simp only [URLPath.isList_eq_not_isOpaque] at hlist
        simp only [URLRecord.opaquePath] at hopq
        rw [hopq] at hlist
        cases hlist
  apply stepOutcomeInv_dite
  · intro _; run_stepm; exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, trivial⟩
  · intro _
    apply stepOutcomeInv_dite
    · intro _; run_stepm; exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, trivial⟩
    · intro _
      apply stepOutcomeInv_dite
      · intro _
        run_stepm
        apply stepOutcomeInv_dite <;> intro _ <;> run_stepm <;>
        · cases path with
          | list _ => simp [URLRecord.opaquePath] at hopq
          | «opaque» _ =>
              dsimp only
              exact ⟨urlInvariant_of_not_special (by simpa [URLRecord.isSpecial] using hnotsp),
                hbase, by simp [URLRecord.opaquePath]⟩
      · intro _
        apply stepOutcomeInv_dite
        · intro _
          run_stepm
          apply stepOutcomeInv_dite <;> intro _ <;>
            apply stepOutcomeInv_dite <;> intro _ <;>
            · run_stepm
              cases path with
              | list _ => simp [URLRecord.opaquePath] at hopq
              | «opaque» _ =>
                  dsimp only
                  exact ⟨urlInvariant_of_not_special (by simpa [URLRecord.isSpecial] using hnotsp),
                    hbase, by simp [URLRecord.opaquePath]⟩
        · intro _
          run_stepm
          exact ⟨hurl, hbase, hopq⟩

private theorem preserve_query (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .query env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_query base stateOverride env
        (strongInv_weaken base stateOverride .query env hs)).run.run
        ⟨.query, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, _⟩
  unfold basicURLParserFullWith_step_query
  run_stepm
  apply stepOutcomeInv_dite <;> intro _ <;> run_stepm <;>
  · apply stepOutcomeInv_dite
    · intro _
      run_stepm
      apply stepOutcomeInv_dite <;> intro _ <;>
        (run_stepm; exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, trivial⟩)
    · intro _
      apply stepOutcomeInv_dite
      · intro _
        run_stepm
        apply stepOutcomeInv_dite <;> intro _ <;>
          apply stepOutcomeInv_dite <;> intro _ <;>
          (run_stepm; exact ⟨hurl, hbase, trivial⟩)
      · intro _
        run_stepm
        exact ⟨hurl, hbase, trivial⟩

private theorem preserve_fragment (base : Option URLRecord) (stateOverride : Option URLParserState)
    (env : URLParserEnv) (inp : List Char) (ptr : Int) (errs : List ValidationError)
    (hs : URLMachineStrongInv base stateOverride .fragment env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_step_fragment base env
        (strongInv_weaken base stateOverride .fragment env hs)).run.run
        ⟨.fragment, env, inp, ptr, errs⟩) := by
  rcases hs with ⟨hurl, hbase, _⟩
  unfold basicURLParserFullWith_step_fragment
  run_stepm
  apply stepOutcomeInv_dite
  · intro _
    run_stepm
    apply stepOutcomeInv_dite <;> intro _ <;>
      apply stepOutcomeInv_dite <;> intro _ <;>
      (run_stepm; exact ⟨urlInvariant_of_same_scheme_path hurl rfl rfl, hbase, trivial⟩)
  · intro _
    run_stepm
    exact ⟨hurl, hbase, trivial⟩

/-! ## Whole-Machine Preservation & `InvBundle` Construction -/

private theorem dispatch_step_outcome_inv
    (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host)
    (base : Option URLRecord) (stateOverride : Option URLParserState)
    (s : SMState) (hs : URLMachineStrongInv base stateOverride s.state s.env) :
    StepOutcomeInv base stateOverride
      ((basicURLParserFullWith_dispatch hostFn base stateOverride s.state s.env
        (strongInv_weaken base stateOverride s.state s.env hs)).run.run s) := by
  rcases s with ⟨st, env, inp, ptr, errs⟩
  dsimp only at hs ⊢
  cases st with
  | schemeStart => exact preserve_schemeStart base stateOverride env inp ptr errs hs
  | scheme => exact preserve_scheme base stateOverride env inp ptr errs hs
  | noScheme => exact preserve_noScheme base stateOverride env inp ptr errs hs
  | specialRelativeOrAuthority =>
      exact preserve_specialRelativeOrAuthority base stateOverride env inp ptr errs hs
  | pathOrAuthority => exact preserve_pathOrAuthority base stateOverride env inp ptr errs hs
  | relative => exact preserve_relative base stateOverride env inp ptr errs hs
  | relativeSlash => exact preserve_relativeSlash base stateOverride env inp ptr errs hs
  | specialAuthoritySlashes =>
      exact preserve_specialAuthoritySlashes base stateOverride env inp ptr errs hs
  | specialAuthorityIgnoreSlashes =>
      exact preserve_specialAuthorityIgnoreSlashes base stateOverride env inp ptr errs hs
  | authority => exact preserve_authority base stateOverride env inp ptr errs hs
  | host =>
      exact preserve_host_or_hostname hostFn base stateOverride .host (Or.inl rfl)
        env inp ptr errs hs.1 hs.2.1 hs.2.2 (strongInv_weaken base stateOverride .host env hs)
  | hostname =>
      exact preserve_host_or_hostname hostFn base stateOverride .hostname (Or.inr rfl)
        env inp ptr errs hs.1 hs.2.1 hs.2.2 (strongInv_weaken base stateOverride .hostname env hs)
  | port => exact preserve_port base stateOverride env inp ptr errs hs
  | file => exact preserve_file base stateOverride env inp ptr errs hs
  | fileSlash => exact preserve_fileSlash base stateOverride env inp ptr errs hs
  | fileHost => exact preserve_fileHost hostFn base stateOverride env inp ptr errs hs
  | pathStart => exact preserve_pathStart base stateOverride env inp ptr errs hs
  | path => exact preserve_path base stateOverride env inp ptr errs hs
  | opaquePath => exact preserve_opaquePath base stateOverride env inp ptr errs hs
  | query => exact preserve_query base stateOverride env inp ptr errs hs
  | fragment => exact preserve_fragment base stateOverride env inp ptr errs hs

/-- Complete state-invariant witness bundle for `basicURLParserFullWith` parameterized by any `hostFn`. -/
def urlMachineInvWitness
    (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host) :
    basicURLParserFullWith_Invariants hostFn :=
  fun base stateOverride url =>
    { StrongInv := URLMachineStrongInv base stateOverride
      init := strongInv_init base url stateOverride
      weaken := strongInv_weaken base stateOverride
      post := fun _ _ _ => trivial
      preserve_ok := fun s hs s' hrun => by
        have hout := dispatch_step_outcome_inv hostFn base stateOverride s hs
        rw [hrun] at hout
        exact hout
      preserve_done := fun _ _ _ _ => trivial
      preserve_fail := fun _ _ _ _ => trivial }

private def urlMachineSpecialNonOpaqueWitness
    (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host)
    (base : Option URLRecord) (stateOverride : Option URLParserState) (url : Option URLRecord) :
    Bikeshed2Lean.InvWitness
      (basicURLParserFullWith_initPre base url stateOverride)
      (basicURLParserFullWith_inv base)
      (fun env => URLSpecialNonOpaque env.url)
      (basicURLParserFullWith_dispatch hostFn base stateOverride) where
  StrongInv := URLMachineStrongInv base stateOverride
  init := strongInv_init base url stateOverride
  weaken := strongInv_weaken base stateOverride
  post := fun _ _ hs => hs.1
  preserve_ok := fun s hs s' hrun => by
    have hout := dispatch_step_outcome_inv hostFn base stateOverride s hs
    rw [hrun] at hout
    exact hout
  preserve_done := fun s hs s' hrun => by
    have hout := dispatch_step_outcome_inv hostFn base stateOverride s hs
    rw [hrun] at hout
    exact hout
  preserve_fail := fun s hs s' hrun => by
    have hout := dispatch_step_outcome_inv hostFn base stateOverride s hs
    rw [hrun] at hout
    exact hout

private theorem runStateMachineInvLoop_irrel {St Err Env : Type} (rank : St → Nat)
    {StepInv : St → Env → Prop}
    (dispatch : (st : St) → (env : Env) → StepInv st env → Bikeshed2Lean.StepM St Err Env Unit)
    (hprog : Bikeshed2Lean.StepProgressInv rank StepInv dispatch)
    (S1 S2 : St → Env → Prop)
    (w1 : ∀ st env, S1 st env → StepInv st env)
    (w2 : ∀ st env, S2 st env → StepInv st env)
    (p1 : ∀ s (hs : S1 s.state s.env) s',
      (dispatch s.state s.env (w1 s.state s.env hs)).run.run s = (.ok (), s') → S1 s'.state s'.env)
    (p2 : ∀ s (hs : S2 s.state s.env) s',
      (dispatch s.state s.env (w2 s.state s.env hs)).run.run s = (.ok (), s') → S2 s'.state s'.env)
    (s : Bikeshed2Lean.StateMachineState St Err Env)
    (hs1 : S1 s.state s.env) (hs2 : S2 s.state s.env) :
    Bikeshed2Lean.runStateMachineInvLoop rank dispatch hprog S1 w1 p1 s hs1 =
      Bikeshed2Lean.runStateMachineInvLoop rank dispatch hprog S2 w2 p2 s hs2 := by
  conv => lhs; unfold Bikeshed2Lean.runStateMachineInvLoop
  conv => rhs; unfold Bikeshed2Lean.runStateMachineInvLoop
  split
  · next s' h1 =>
    split
    · next s'' h2 =>
      have h : (Except.error Bikeshed2Lean.StepExit.done, s') = (Except.error Bikeshed2Lean.StepExit.done, s'') :=
        h1.symm.trans h2
      cases h; rfl
    · next s'' h2 => exact False.elim (by cases (h1.symm.trans h2))
    · next s'' h2 => exact False.elim (by cases (h1.symm.trans h2))
  · next s' h1 =>
    split
    · next s'' h2 => exact False.elim (by cases (h1.symm.trans h2))
    · next s'' h2 =>
      have h : (Except.error Bikeshed2Lean.StepExit.fail, s') = (Except.error Bikeshed2Lean.StepExit.fail, s'') :=
        h1.symm.trans h2
      cases h; rfl
    · next s'' h2 => exact False.elim (by cases (h1.symm.trans h2))
  · next s' h1 =>
    by_cases heof : s'.pointer ≥ (s'.input.length : Int)
    · simp only [heof, ↓reduceDIte]
      split
      · next s'' h2 => exact False.elim (by cases (h1.symm.trans h2))
      · next s'' h2 => exact False.elim (by cases (h1.symm.trans h2))
      · next s'' h2 =>
        have heq : s' = s'' := (Prod.mk.inj (h1.symm.trans h2)).2
        subst heq
        simp [heof]
    · simp only [heof, ↓reduceDIte]
      split
      · next s'' h2 => exact False.elim (by cases (h1.symm.trans h2))
      · next s'' h2 => exact False.elim (by cases (h1.symm.trans h2))
      · next s'' h2 =>
        have heq : s' = s'' := (Prod.mk.inj (h1.symm.trans h2)).2
        subst heq
        simp only [heof, ↓reduceDIte]
        have hdec : Prod.Lex (· < ·) (· < ·)
            (rank s'.state, (s'.input.length - (s'.pointer + 1)).toNat)
            (rank s.state, (s.input.length - s.pointer).toNat) := by
          have ⟨hin, hord⟩ := hprog s (w1 s.state s.env hs1) s' h1
          rw [hin] at heof ⊢
          rcases hord with hlt | ⟨heq, hptr⟩
          · exact Prod.Lex.left _ _ hlt
          · rw [heq]; exact Prod.Lex.right _ (by omega)
        exact runStateMachineInvLoop_irrel rank dispatch hprog S1 S2 w1 w2 p1 p2
          { s' with pointer := s'.pointer + 1 } (p1 s hs1 s' h1) (p2 s hs2 s' h2)
termination_by (rank s.state, (s.input.length - s.pointer).toNat)
decreasing_by exact hdec

private theorem runStateMachineInv_irrel {St Err Env : Type} (rank : St → Nat)
    {InitPre StepInv : St → Env → Prop} {PostInv1 PostInv2 : Env → Prop}
    {dispatch : (st : St) → (env : Env) → StepInv st env → Bikeshed2Lean.StepM St Err Env Unit}
    (hprog : Bikeshed2Lean.StepProgressInv rank StepInv dispatch)
    (w1 : Bikeshed2Lean.InvWitness InitPre StepInv PostInv1 dispatch)
    (w2 : Bikeshed2Lean.InvWitness InitPre StepInv PostInv2 dispatch)
    (s : Bikeshed2Lean.StateMachineState St Err Env) (hinit : InitPre s.state s.env) :
    Bikeshed2Lean.runStateMachineInv rank hprog w1 s hinit =
      Bikeshed2Lean.runStateMachineInv rank hprog w2 s hinit :=
  runStateMachineInvLoop_irrel rank dispatch hprog w1.StrongInv w2.StrongInv
    w1.weaken w2.weaken w1.preserve_ok w2.preserve_ok s (w1.init s.state s.env hinit) (w2.init s.state s.env hinit)

/-! ## Unparameterized Driver, Postcondition Theorem, and URL Attribute Setters -/

abbrev defaultHostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host :=
  @hostParser

/-- Unparameterized WHATWG `basic URL parser` backed by `basicURLParserFullWith` and `urlMachineInvWitness`. -/
def basicURLParserFull (input : String)
    (base : Option URLRecord := none) (encoding : Encoding.Encoding := Encoding.utf8)
    (url : Option URLRecord := none) (stateOverride : Option URLParserState := none)
    (precondition1 : stateOverride = none ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true := by simp)
    (precondition2 : (stateOverride = none) → (url = none) := by simp)
    (baseValid : Option.elim base True URLRecord.Invariant := by trivial)
    (urlValid : Option.elim url True URLRecord.Invariant := by trivial)
    (entryStateValid : Option.elim stateOverride True (fun overrideState =>
      basicURLParserFullWith_stateAssert base overrideState
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) :
    Bikeshed2Lean.StateMachineResult ValidationError URLParserEnv :=
  basicURLParserFullWith defaultHostFn (urlMachineInvWitness defaultHostFn)
    input base encoding url stateOverride precondition1 precondition2 baseValid urlValid entryStateValid

/-- Every execution of `basicURLParserFullWith` preserves that a special URL's path is a list. -/
theorem basicURLParserFullWith_special_url_never_opaque
    (hostFn : String → Bool → Bikeshed2Lean.ParseOutcome ValidationError Host)
    (w : basicURLParserFullWith_Invariants hostFn)
    (input : String) (base : Option URLRecord) (encoding : Encoding.Encoding)
    (url : Option URLRecord) (stateOverride : Option URLParserState)
    (h_assert_1 : stateOverride = none ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true)
    (h_assert_2 : (stateOverride = none) → (url = none))
    (h_base_inv : Option.elim base True URLRecord.Invariant)
    (h_url_inv : Option.elim url True URLRecord.Invariant)
    (h_entry : Option.elim stateOverride True (fun _st =>
      basicURLParserFullWith_stateAssert base _st
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv))) :
    URLRecord.isSpecial (basicURLParserFullWith hostFn w input base encoding url stateOverride
      h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url = true →
      URLPath.isList (basicURLParserFullWith hostFn w input base encoding url stateOverride
        h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url.path = true := by
  unfold basicURLParserFullWith
  dsimp only
  rw [runStateMachineInv_irrel URLParserState.rank
    (basicURLParserFullWith_progress hostFn base stateOverride)
    (w base stateOverride url)
    (urlMachineSpecialNonOpaqueWitness hostFn base stateOverride url)]
  exact Bikeshed2Lean.runStateMachineInv_post URLParserState.rank
    (basicURLParserFullWith_progress hostFn base stateOverride)
    (urlMachineSpecialNonOpaqueWitness hostFn base stateOverride url) _ _

/-- Every execution of `basicURLParserFull` preserves that a special URL's path is a list. -/
theorem basicURLParserFull_special_url_never_opaque
    (input : String) (base : Option URLRecord := none)
    (encoding : Encoding.Encoding := Encoding.utf8) (url : Option URLRecord := none)
    (stateOverride : Option URLParserState := none)
    (h_assert_1 : stateOverride = none ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨
      Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true := by simp)
    (h_assert_2 : (stateOverride = none) → (url = none) := by simp)
    (h_base_inv : Option.elim base True URLRecord.Invariant := by trivial)
    (h_url_inv : Option.elim url True URLRecord.Invariant := by trivial)
    (h_entry : Option.elim stateOverride True (fun _st =>
      basicURLParserFullWith_stateAssert base _st
        ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "",
           atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv)) := by trivial) :
    URLRecord.isSpecial (basicURLParserFull input base encoding url stateOverride
      h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url = true →
      URLPath.isList (basicURLParserFull input base encoding url stateOverride
        h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry).env.url.path = true :=
  basicURLParserFullWith_special_url_never_opaque defaultHostFn (urlMachineInvWitness defaultHostFn)
    input base encoding url stateOverride h_assert_1 h_assert_2 h_base_inv h_url_inv h_entry

def setHref (targetURL : URLRecord) (newValue : String) :
    Except (List ValidationError) (URLRecord × List ValidationError) :=
  setHrefWith (urlMachineInvWitness defaultHostFn) targetURL newValue

def setProtocol (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  setProtocolWith (urlMachineInvWitness defaultHostFn) targetURL newValue targetURLValid

def setHost (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  setHostWith (urlMachineInvWitness defaultHostFn) targetURL newValue targetURLValid

def setHostname (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  setHostnameWith (urlMachineInvWitness defaultHostFn) targetURL newValue targetURLValid

def setPort (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  setPortWith (urlMachineInvWitness defaultHostFn) targetURL newValue targetURLValid

def setPathname (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  setPathnameWith (urlMachineInvWitness defaultHostFn) targetURL newValue targetURLValid

def setSearch (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  setSearchWith (urlMachineInvWitness defaultHostFn) targetURL newValue targetURLValid

def setHash (targetURL : URLRecord) (newValue : String)
    (targetURLValid : URLRecord.Invariant targetURL) : URLRecord × List ValidationError :=
  setHashWith (urlMachineInvWitness defaultHostFn) targetURL newValue targetURLValid

end

end URL.Proofs
