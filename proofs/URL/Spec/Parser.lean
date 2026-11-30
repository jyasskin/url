import URL.Spec.ParserStates
import URL.Spec.ParserTermination

/-!
# Basic URL Parser Main Loops (`URL/Spec/Parser.lean`)

Normative loops and entrypoints for `basic URL parser` (`url.bs` lines 2292-3156).
-/

namespace URL

-- #region basic-url-parser-loop
/-- Tail-recursive `basic URL parser` state machine loop (without `url`/`state override`). -/
def parserLoop (u : UTS46) (q : QueryEncoder) (checkInputForIPv4 : Bool)
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState) : ParseResult URLRecord :=
  match _hstep : parserStep u q checkInputForIPv4 cs base st with
  | (st', .advance) =>
    if _hlt : st.ptr < cs.length then
      parserLoop u q checkInputForIPv4 cs base { st' with ptr := st.ptr + 1 }
    else
      .ok (st'.url, st'.errs)
  | (st', .reconsume) =>
    parserLoop u q checkInputForIPv4 cs base { st' with ptr := st.ptr }
  | (st', .skipOne) =>
    if _ : st.ptr + 1 < cs.length then
      parserLoop u q checkInputForIPv4 cs base { st' with ptr := st.ptr + 2 }
    else
      .ok (st'.url, st'.errs)
  | (st', .rewind n) =>
    parserLoop u q checkInputForIPv4 cs base { st' with ptr := st.ptr - n }
  | (st', .resetToStart) =>
    parserLoop u q checkInputForIPv4 cs base { st' with ptr := 0 }
  | (st', .fail) =>
    .error st'.errs
  | (st', .stop failed) =>
    if failed then .error st'.errs else .ok (st'.url, st'.errs)
termination_by (st.state.rank, cs.length + 1 - st.ptr)
decreasing_by
  all_goals
    have hprog := parserStep_rank_progress u q checkInputForIPv4 cs base st
    rw [_hstep] at hprog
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

/-- Parameterized `basic URL parser` (`without url / state override`). -/
def basicURLParserCore (u : UTS46) (q : QueryEncoder) (checkInputForIPv4 : Bool)
    (rawInput : String) (base : Option URLRecord := none) : ParseResult URLRecord :=
  let (cs, preErrs) := preprocessURLInput rawInput
  parserLoop u q checkInputForIPv4 cs base { state := .schemeStart, ptr := 0, errs := preErrs }

/-- `basic URL parser` (`url.bs` lines 2292-3156, checking `input` for IPv4 at line 1144). -/
def basicURLParser_patched (u : UTS46) (q : QueryEncoder)
    (rawInput : String) (base : Option URLRecord := none) : ParseResult URLRecord :=
  basicURLParserCore u q true rawInput base

/-- Tail-recursive full `basic URL parser` loop preserving `st.url` on both success and failure. -/
def parserLoopFull (u : UTS46) (q : QueryEncoder) (checkInputForIPv4 : Bool)
    (cs : List Char) (base : Option URLRecord) (stateOverride : Option ParserState)
    (st : ParserMachineState) : URLRecord × List ValidationError × Bool :=
  match _hstep : parserStepFull u q checkInputForIPv4 cs base stateOverride st with
  | (st', .advance) =>
    if _hlt : st.ptr < cs.length then
      parserLoopFull u q checkInputForIPv4 cs base stateOverride { st' with ptr := st.ptr + 1 }
    else
      (st'.url, st'.errs, false)
  | (st', .reconsume) =>
    parserLoopFull u q checkInputForIPv4 cs base stateOverride { st' with ptr := st.ptr }
  | (st', .skipOne) =>
    if _ : st.ptr + 1 < cs.length then
      parserLoopFull u q checkInputForIPv4 cs base stateOverride { st' with ptr := st.ptr + 2 }
    else
      (st'.url, st'.errs, false)
  | (st', .rewind n) =>
    parserLoopFull u q checkInputForIPv4 cs base stateOverride { st' with ptr := st.ptr - n }
  | (st', .resetToStart) =>
    parserLoopFull u q checkInputForIPv4 cs base stateOverride { st' with ptr := 0 }
  | (st', .fail) =>
    (st'.url, st'.errs, true)
  | (st', .stop failed) =>
    (st'.url, st'.errs, failed)
termination_by (st.state.rank, cs.length + 1 - st.ptr)
decreasing_by
  all_goals
    have hprog := parserStepFull_rank_progress u q checkInputForIPv4 cs base stateOverride st
    rw [_hstep] at hprog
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

/-- Full WHATWG `basic URL parser` (`url.bs` lines 2292-3156) including `url` and `state override`. -/
def basicURLParserFull (u : UTS46) (q : QueryEncoder) (checkInputForIPv4 : Bool)
    (rawInput : String) (base : Option URLRecord := none)
    (url : Option URLRecord := none) (stateOverride : Option ParserState := none) :
    URLRecord × List ValidationError × Bool :=
  let (cs, preErrs) := preprocessURLInputWith url.isNone rawInput
  parserLoopFull u q checkInputForIPv4 cs base stateOverride
    { state := stateOverride.getD .schemeStart
      ptr := 0
      url := url.getD {}
      errs := preErrs }
-- #endregion basic-url-parser-loop

/-- Legacy/unmodified `domain`-checking variant for specification gap counterexamples. -/
def basicURLParser_unmodified (u : UTS46) (q : QueryEncoder)
    (rawInput : String) (base : Option URLRecord := none) : ParseResult URLRecord :=
  basicURLParserCore u q false rawInput base

end URL
