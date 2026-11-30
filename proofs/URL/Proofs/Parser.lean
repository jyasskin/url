import URL.Spec.Parser
import URL.Proofs.HostEquiv

/-!
# Basic URL Parser Unfolding & Full Consistency Proofs (`URL/Proofs/Parser.lean`)
-/

namespace URL

/-! ## Loop Step Unfolding Lemmas -/

theorem parserLoop_advance_lt {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st st' : ParserMachineState}
    (hstep : parserStep u q chk cs base st = (st', .advance))
    (hlt : st.ptr < cs.length) :
    parserLoop u q chk cs base st = parserLoop u q chk cs base { st' with ptr := st.ptr + 1 } := by
  conv => lhs; unfold parserLoop
  split <;> rename_i heq <;> rw [hstep] at heq <;> cases heq
  simp [hlt]

theorem parserLoop_advance_eof {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st st' : ParserMachineState}
    (hstep : parserStep u q chk cs base st = (st', .advance))
    (heof : ¬ st.ptr < cs.length) :
    parserLoop u q chk cs base st = .ok (st'.url, st'.errs) := by
  conv => lhs; unfold parserLoop
  split <;> rename_i heq <;> rw [hstep] at heq <;> cases heq
  simp [heof]

theorem parserLoop_reconsume {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st st' : ParserMachineState}
    (hstep : parserStep u q chk cs base st = (st', .reconsume)) :
    parserLoop u q chk cs base st = parserLoop u q chk cs base { st' with ptr := st.ptr } := by
  conv => lhs; unfold parserLoop
  split <;> rename_i heq <;> rw [hstep] at heq <;> cases heq
  rfl

theorem parserLoop_skipOne_lt {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st st' : ParserMachineState}
    (hstep : parserStep u q chk cs base st = (st', .skipOne))
    (hlt : st.ptr + 1 < cs.length) :
    parserLoop u q chk cs base st = parserLoop u q chk cs base { st' with ptr := st.ptr + 2 } := by
  conv => lhs; unfold parserLoop
  split <;> rename_i heq <;> rw [hstep] at heq <;> cases heq
  simp [hlt]

theorem parserLoop_skipOne_eof {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st st' : ParserMachineState}
    (hstep : parserStep u q chk cs base st = (st', .skipOne))
    (heof : ¬ st.ptr + 1 < cs.length) :
    parserLoop u q chk cs base st = .ok (st'.url, st'.errs) := by
  conv => lhs; unfold parserLoop
  split <;> rename_i heq <;> rw [hstep] at heq <;> cases heq
  simp [heof]

theorem parserLoop_rewind {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st st' : ParserMachineState} {n : Nat}
    (hstep : parserStep u q chk cs base st = (st', .rewind n)) :
    parserLoop u q chk cs base st = parserLoop u q chk cs base { st' with ptr := st.ptr - n } := by
  conv => lhs; unfold parserLoop
  split <;> rename_i heq <;> rw [hstep] at heq <;> cases heq
  rfl

theorem parserLoop_resetToStart {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st st' : ParserMachineState}
    (hstep : parserStep u q chk cs base st = (st', .resetToStart)) :
    parserLoop u q chk cs base st = parserLoop u q chk cs base { st' with ptr := 0 } := by
  conv => lhs; unfold parserLoop
  split <;> rename_i heq <;> rw [hstep] at heq <;> cases heq
  rfl

theorem parserLoop_fail {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st st' : ParserMachineState}
    (hstep : parserStep u q chk cs base st = (st', .fail)) :
    parserLoop u q chk cs base st = .error st'.errs := by
  conv => lhs; unfold parserLoop
  split <;> rename_i heq <;> rw [hstep] at heq <;> cases heq
  rfl

theorem parserLoop_stop_true {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st st' : ParserMachineState}
    (hstep : parserStep u q chk cs base st = (st', .stop true)) :
    parserLoop u q chk cs base st = .error st'.errs := by
  conv => lhs; unfold parserLoop
  split <;> rename_i heq <;> rw [hstep] at heq <;> cases heq
  rfl

theorem parserLoop_stop_false {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st st' : ParserMachineState}
    (hstep : parserStep u q chk cs base st = (st', .stop false)) :
    parserLoop u q chk cs base st = .ok (st'.url, st'.errs) := by
  conv => lhs; unfold parserLoop
  split <;> rename_i heq <;> rw [hstep] at heq <;> cases heq
  rfl


theorem parserStepFull_none (u : UTS46) (q : QueryEncoder) (chk : Bool)
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState) :
    parserStepFull u q chk cs base none st = parserStep u q chk cs base st := by
  unfold parserStepFull parserStep
  cases st.state <;> simp [stepSchemeStartFull, stepSchemeFull, stepHostFull, stepPortFull,
    stepFileHostFull, stepPathStartFull, stepPathFull, stepQueryFull]

private theorem parserLoopFull_none_eq (u : UTS46) (q : QueryEncoder) (chk : Bool)
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState) :
    (let (res, errs, failed) := parserLoopFull u q chk cs base none st
     if failed then Except.error errs else Except.ok (res, errs)) =
      parserLoop u q chk cs base st := by
  unfold parserLoopFull parserLoop
  rw [parserStepFull_none]
  cases hstep : parserStep u q chk cs base st with
  | mk st' act =>
    dsimp only
    cases act with
    | advance =>
      by_cases hlt : st.ptr < cs.length
      · simp only [hlt, ↓reduceDIte]
        exact parserLoopFull_none_eq u q chk cs base { st' with ptr := st.ptr + 1 }
      · simp [hlt]
    | reconsume =>
      exact parserLoopFull_none_eq u q chk cs base { st' with ptr := st.ptr }
    | skipOne =>
      by_cases hlt : st.ptr + 1 < cs.length
      · simp only [hlt, ↓reduceDIte]
        exact parserLoopFull_none_eq u q chk cs base { st' with ptr := st.ptr + 2 }
      · simp [hlt]
    | rewind n =>
      exact parserLoopFull_none_eq u q chk cs base { st' with ptr := st.ptr - n }
    | resetToStart =>
      exact parserLoopFull_none_eq u q chk cs base { st' with ptr := 0 }
    | fail =>
      simp
    | stop failed =>
      cases failed <;> simp
termination_by (st.state.rank, cs.length + 1 - st.ptr)
decreasing_by
  all_goals
    have hprog := parserStep_rank_progress u q chk cs base st
    rw [hstep] at hprog
    dsimp only [StepRankOK] at hprog
    simp_wf
  · by_cases hltR : st'.state.rank < st.state.rank
    · exact Prod.Lex.left _ _ hltR
    · have heqR : st'.state.rank = st.state.rank := by omega
      rw [heqR]
      exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ hprog
  · exact Prod.Lex.left _ _ hprog
  · exact Prod.Lex.left _ _ hprog
  · exact Prod.Lex.left _ _ hprog

/-- Without `url` or `state override`, `basicURLParserFull` agrees identically with
    `basicURLParserCore`. -/
theorem basicURLParserFull_no_override
    (u : UTS46) (q : QueryEncoder) (chk : Bool) (rawInput : String) (base : Option URLRecord) :
    (let (res, errs, failed) := basicURLParserFull u q chk rawInput base none none
     if failed then Except.error errs else Except.ok (res, errs)) =
      basicURLParserCore u q chk rawInput base := by
  unfold basicURLParserFull basicURLParserCore preprocessURLInput
  exact parserLoopFull_none_eq u q chk (preprocessURLInputWith true rawInput).1 base _

end URL
