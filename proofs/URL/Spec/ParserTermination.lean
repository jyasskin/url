import URL.Spec.ParserStates

/-!
# Basic URL Parser Termination Rank Lemmas (`URL/Spec/ParserTermination.lean`)

Per-state rank progress lemmas guaranteeing well-founded termination of `parserLoop` and
`parserLoopFull` along `(st.state.rank, cs.length + 1 - st.ptr)`.
-/

namespace URL

private theorem stepSchemeStart_rank (c : Option Char) (st : ParserMachineState) :
    StepRankOK .schemeStart (stepSchemeStart c st) := by
  unfold stepSchemeStart
  cases c with
  | none => simp [StepRankOK, ParserState.rank]
  | some ch =>
    dsimp only
    by_cases h : isAsciiAlpha ch
    · simp only [h, ↓reduceIte, StepRankOK, ParserState.rank]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, StepRankOK, ParserState.rank]; omega

private theorem stepScheme_rank (c : Option Char) (rem : List Char) (base : Option URLRecord)
    (st : ParserMachineState) (hs : st.state = .scheme) :
    StepRankOK .scheme (stepScheme c rem base st) := by
  unfold stepScheme
  cases c with
  | none => simp [StepRankOK, ParserState.rank]
  | some ch =>
    dsimp only
    by_cases h1 : isSchemeContChar ch
    · simp [h1, StepRankOK, ParserState.rank, hs]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : ch == ':'
      · simp only [h2, ↓reduceIte]
        rcases base with _ | b <;> dsimp only <;>
          repeat (first | split | simp [StepRankOK, ParserState.rank])
      · simp [h2, StepRankOK, ParserState.rank]

private theorem stepNoScheme_rank (c : Option Char) (base : Option URLRecord)
    (st : ParserMachineState) : StepRankOK .noScheme (stepNoScheme c base st) := by
  unfold stepNoScheme
  cases base with
  | none => simp [StepRankOK]
  | some b =>
    dsimp only
    by_cases h1 : b.hasOpaquePath && c != some '#'
    · simp [h1, StepRankOK]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : b.hasOpaquePath && c == some '#'
      · simp [h2, StepRankOK, ParserState.rank]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : b.scheme != "file" <;> simp [h3, StepRankOK, ParserState.rank]

private theorem stepSpecialRelativeOrAuthority_rank (c : Option Char) (rem : List Char)
    (st : ParserMachineState) :
    StepRankOK .specialRelativeOrAuthority (stepSpecialRelativeOrAuthority c rem st) := by
  unfold stepSpecialRelativeOrAuthority
  by_cases h : c == some '/' && startsWithSlash rem <;> simp [h, StepRankOK, ParserState.rank]

private theorem stepPathOrAuthority_rank (c : Option Char) (st : ParserMachineState) :
    StepRankOK .pathOrAuthority (stepPathOrAuthority c st) := by
  unfold stepPathOrAuthority
  by_cases h : c == some '/' <;> simp [h, StepRankOK, ParserState.rank]

private theorem stepRelative_rank (c : Option Char) (base : Option URLRecord)
    (st : ParserMachineState) (hs : st.state = .relative) :
    StepRankOK .relative (stepRelative c base st) := by
  unfold stepRelative
  cases base with
  | none => simp [StepRankOK]
  | some b =>
    dsimp only
    by_cases h1 : c == some '/'
    · simp [h1, StepRankOK, ParserState.rank]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : ({ st.url with scheme := b.scheme } : URLRecord).isSpecial && c == some '\\'
      · simp [h2, StepRankOK, ParserState.rank]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : c == some '?'
        · simp [h3, StepRankOK, ParserState.rank]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : c == some '#'
          · simp [h4, StepRankOK, ParserState.rank]
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]
            by_cases h5 : c.isSome <;> simp [h5, StepRankOK, ParserState.rank, hs]

private theorem stepRelativeSlash_rank (c : Option Char) (base : Option URLRecord)
    (st : ParserMachineState) : StepRankOK .relativeSlash (stepRelativeSlash c base st) := by
  unfold stepRelativeSlash
  by_cases h1 : st.url.isSpecial && (c == some '/' || c == some '\\')
  · simp [h1, StepRankOK, ParserState.rank]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c == some '/'
    · simp [h2, StepRankOK, ParserState.rank]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases base <;> simp [StepRankOK, ParserState.rank]

private theorem stepSpecialAuthoritySlashes_rank (c : Option Char) (rem : List Char)
    (st : ParserMachineState) :
    StepRankOK .specialAuthoritySlashes (stepSpecialAuthoritySlashes c rem st) := by
  unfold stepSpecialAuthoritySlashes
  by_cases h : c == some '/' && startsWithSlash rem <;> simp [h, StepRankOK, ParserState.rank]

private theorem stepSpecialAuthorityIgnoreSlashes_rank (c : Option Char)
    (st : ParserMachineState) (hs : st.state = .specialAuthorityIgnoreSlashes) :
    StepRankOK .specialAuthorityIgnoreSlashes (stepSpecialAuthorityIgnoreSlashes c st) := by
  unfold stepSpecialAuthorityIgnoreSlashes
  by_cases h : c != some '/' && c != some '\\' <;> simp [h, StepRankOK, ParserState.rank, hs]

private theorem stepAuthority_rank (c : Option Char) (st : ParserMachineState)
    (hs : st.state = .authority) : StepRankOK .authority (stepAuthority c st) := by
  unfold stepAuthority
  by_cases h1 : c == some '@'
  · simp [h1, StepRankOK, ParserState.rank, hs]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c == none || c == some '/' || c == some '?' || c == some '#' ||
        (st.url.isSpecial && c == some '\\')
    · simp only [h2, ↓reduceIte]
      by_cases h3 : st.atSignSeen && st.buffer == "" <;> simp [h3, StepRankOK, ParserState.rank]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases c <;> simp [StepRankOK, ParserState.rank, hs]

private theorem stepHost_rank (u : UTS46) (chk : Bool) (c : Option Char)
    (st : ParserMachineState) (s0 : ParserState) (hs0 : s0.rank = 9) (hs : st.state.rank = 9) :
    StepRankOK s0 (stepHost u chk c st) := by
  unfold stepHost
  by_cases h1 : c == some ':' && !st.insideBrackets
  · simp only [h1, ↓reduceIte]
    by_cases h2 : st.buffer == ""
    · simp [h2, StepRankOK]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases hostParserCore u chk st.buffer (!st.url.isSpecial) with
      | error _ => simp [StepRankOK]
      | ok _ => simp only [StepRankOK]; rw [hs0]; simp [ParserState.rank]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c == none || c == some '/' || c == some '?' || c == some '#' ||
        (st.url.isSpecial && c == some '\\')
    · simp only [h2, ↓reduceIte]
      by_cases h3 : st.url.isSpecial && st.buffer == ""
      · simp [h3, StepRankOK]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases hostParserCore u chk st.buffer (!st.url.isSpecial) with
        | error _ => simp [StepRankOK]
        | ok _ => simp only [StepRankOK]; rw [hs0]; simp [ParserState.rank]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases c <;> simp [StepRankOK, hs, hs0]

private theorem stepPort_rank (c : Option Char) (st : ParserMachineState)
    (hs : st.state = .port) : StepRankOK .port (stepPort c st) := by
  unfold stepPort
  have hfin : StepRankOK .port
      (if st.buffer != "" then
        let portVal := parseDecimalDigits st.buffer.toList
        if portVal ≥ 65536 then ({ st with errs := st.errs ++ [.portOutOfRange] }, .fail)
        else
          let newPort := if defaultPort st.url.scheme == some portVal then none else some portVal
          ({ st with url := { st.url with port := newPort }, buffer := "", state := .pathStart }, .reconsume)
      else ({ st with state := .pathStart }, .reconsume)) := by
    by_cases hbuf : st.buffer != ""
    · simp only [hbuf, ↓reduceIte]
      by_cases hge : parseDecimalDigits st.buffer.toList ≥ 65536 <;>
        simp [hge, StepRankOK, ParserState.rank]
    · simp [hbuf, StepRankOK, ParserState.rank]
  cases c with
  | none => exact hfin
  | some ch =>
    dsimp only
    by_cases h1 : isAsciiDigit ch
    · simp [h1, StepRankOK, ParserState.rank, hs]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : ch == '/' || ch == '?' || ch == '#' || (st.url.isSpecial && ch == '\\')
      · simp only [h2, ↓reduceIte]; exact hfin
      · simp [h2, StepRankOK]

private theorem stepFile_rank (c : Option Char) (tail : List Char) (base : Option URLRecord)
    (st : ParserMachineState) (hs : st.state = .file) :
    StepRankOK .file (stepFile c tail base st) := by
  unfold stepFile
  dsimp only
  by_cases h1 : c == some '/' || c == some '\\'
  · simp [h1, StepRankOK, ParserState.rank]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases base with
    | none => simp [StepRankOK, ParserState.rank]
    | some b =>
      dsimp only
      by_cases hb : b.scheme == "file"
      · simp only [hb, ↓reduceIte]
        by_cases hq : c == some '?'
        · simp [hq, StepRankOK, ParserState.rank]
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          by_cases hf : c == some '#'
          · simp [hf, StepRankOK, ParserState.rank]
          · simp only [hf, Bool.false_eq_true, ↓reduceIte]
            by_cases hs' : c.isSome
            · simp only [hs', ↓reduceIte]
              by_cases hw : !startsWithWindowsDriveLetterChars tail <;>
                simp [hw, StepRankOK, ParserState.rank]
            · simp [hs', StepRankOK, ParserState.rank, hs]
      · simp [hb, StepRankOK, ParserState.rank]

private theorem stepFileSlash_rank (c : Option Char) (tail : List Char) (base : Option URLRecord)
    (st : ParserMachineState) : StepRankOK .fileSlash (stepFileSlash c tail base st) := by
  unfold stepFileSlash
  by_cases h : c == some '/' || c == some '\\' <;> simp [h, StepRankOK, ParserState.rank]

private theorem stepFileHost_rank (u : UTS46) (chk : Bool) (c : Option Char)
    (st : ParserMachineState) (hs : st.state = .fileHost) :
    StepRankOK .fileHost (stepFileHost u chk c st) := by
  unfold stepFileHost
  by_cases h1 : c == none || c == some '/' || c == some '\\' || c == some '?' || c == some '#'
  · simp only [h1, ↓reduceIte]
    by_cases h2 : isWindowsDriveLetter st.buffer
    · simp [h2, StepRankOK, ParserState.rank]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : st.buffer == ""
      · simp [h3, StepRankOK, ParserState.rank]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases hostParserCore u chk st.buffer false <;> simp [StepRankOK, ParserState.rank]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases c <;> simp [StepRankOK, ParserState.rank, hs]

private theorem stepPathStart_rank (c : Option Char) (st : ParserMachineState)
    (hs : st.state = .pathStart) : StepRankOK .pathStart (stepPathStart c st) := by
  unfold stepPathStart
  by_cases h1 : st.url.isSpecial
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c == some '/' || c == some '\\' <;> simp [h2, StepRankOK, ParserState.rank]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c == some '?'
    · simp [h2, StepRankOK, ParserState.rank]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : c == some '#'
      · simp [h3, StepRankOK, ParserState.rank]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : c.isSome
        · simp only [h4, ↓reduceIte]
          by_cases h5 : c == some '/' <;> simp [h5, StepRankOK, ParserState.rank]
        · simp [h4, StepRankOK, ParserState.rank, hs]

private theorem stepPath_rank (c : Option Char) (rem : List Char) (st : ParserMachineState)
    (hs : st.state = .path) : StepRankOK .path (stepPath c rem st) := by
  unfold stepPath
  by_cases h1 : c == none || c == some '/' || (st.url.isSpecial && c == some '\\') ||
      c == some '?' || c == some '#'
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c == some '?'
    · simp [h2, StepRankOK, ParserState.rank]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : c == some '#' <;> simp [h3, StepRankOK, ParserState.rank, hs]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases c <;> simp [StepRankOK, ParserState.rank, hs]

private theorem stepOpaquePath_rank (c : Option Char) (rem : List Char) (st : ParserMachineState)
    (hs : st.state = .opaquePath) : StepRankOK .opaquePath (stepOpaquePath c rem st) := by
  unfold stepOpaquePath
  by_cases h1 : c == some '?'
  · simp [h1, StepRankOK, ParserState.rank]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c == some '#'
    · simp [h2, StepRankOK, ParserState.rank]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : c == some ' '
      · simp [h3, StepRankOK, ParserState.rank, hs]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases c <;> simp [StepRankOK, ParserState.rank, hs]

private theorem stepQuery_rank (q : QueryEncoder) (c : Option Char) (rem : List Char)
    (st : ParserMachineState) (hs : st.state = .query) :
    StepRankOK .query (stepQuery q c rem st) := by
  unfold stepQuery
  by_cases h1 : c == some '#' || c == none
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c == some '#' <;> simp [h2, StepRankOK, ParserState.rank, hs]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases c <;> simp [StepRankOK, ParserState.rank, hs]

private theorem stepFragment_rank (c : Option Char) (rem : List Char) (st : ParserMachineState)
    (hs : st.state = .fragment) : StepRankOK .fragment (stepFragment c rem st) := by
  unfold stepFragment
  cases c <;> simp [StepRankOK, ParserState.rank, hs]

/-- Unified termination progress theorem for `parserStep`. -/
theorem parserStep_rank_progress (u : UTS46) (q : QueryEncoder) (chk : Bool)
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState) :
    StepRankOK st.state (parserStep u q chk cs base st) := by
  unfold parserStep
  dsimp only
  cases hs : st.state
  · exact stepSchemeStart_rank _ st
  · exact stepScheme_rank _ _ base st hs
  · exact stepNoScheme_rank _ base st
  · exact stepSpecialRelativeOrAuthority_rank _ _ st
  · exact stepPathOrAuthority_rank _ st
  · exact stepRelative_rank _ base st hs
  · exact stepRelativeSlash_rank _ base st
  · exact stepSpecialAuthoritySlashes_rank _ _ st
  · exact stepSpecialAuthorityIgnoreSlashes_rank _ st hs
  · exact stepAuthority_rank _ st hs
  · exact stepHost_rank u chk _ st .host rfl (by simp [hs, ParserState.rank])
  · exact stepHost_rank u chk _ st .hostname rfl (by simp [hs, ParserState.rank])
  · exact stepPort_rank _ st hs
  · exact stepFile_rank _ _ base st hs
  · exact stepFileSlash_rank _ _ base st
  · exact stepFileHost_rank u chk _ st hs
  · exact stepPathStart_rank _ st hs
  · exact stepPath_rank _ _ st hs
  · exact stepOpaquePath_rank _ _ st hs
  · exact stepQuery_rank q _ _ st hs
  · exact stepFragment_rank _ _ st hs

private theorem stepSchemeStartFull_rank (ov : Option ParserState) (c : Option Char)
    (st : ParserMachineState) :
    StepRankOK .schemeStart (stepSchemeStartFull ov c st) := by
  unfold stepSchemeStartFull
  by_cases h : ov.isSome && (stepSchemeStart c st).2 == .reconsume
  · simp [h, StepRankOK]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact stepSchemeStart_rank c st

private theorem stepSchemeFull_rank (ov : Option ParserState) (c : Option Char)
    (rem : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hs : st.state = .scheme) :
    StepRankOK .scheme (stepSchemeFull ov c rem base st) := by
  unfold stepSchemeFull
  by_cases hnone : ov.isNone
  · simp only [hnone, ↓reduceIte]
    exact stepScheme_rank c rem base st hs
  · simp only [hnone, Bool.false_eq_true, ↓reduceIte]
    cases c with
    | none => simp [StepRankOK]
    | some ch =>
      dsimp only
      by_cases hcont : isSchemeContChar ch
      · simp only [hcont, ↓reduceIte]
        exact stepScheme_rank (some ch) rem base st hs
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        by_cases hcol : ch == ':'
        · simp only [hcol, ↓reduceIte]
          split <;> simp [StepRankOK]
        · simp [hcol, StepRankOK]

private theorem stepHostFull_rank (u : UTS46) (chk : Bool) (ov : Option ParserState)
    (c : Option Char) (st : ParserMachineState) (s0 : ParserState)
    (hs0 : s0.rank = 9) (hs : st.state.rank = 9) :
    StepRankOK s0 (stepHostFull u chk ov c st) := by
  unfold stepHostFull
  by_cases hnone : ov.isNone
  · simp only [hnone, ↓reduceIte]
    exact stepHost_rank u chk c st s0 hs0 hs
  · simp only [hnone, Bool.false_eq_true, ↓reduceIte]
    by_cases hfile : st.url.scheme == "file"
    · simp only [hfile, ↓reduceIte, StepRankOK]
      rw [hs0]; simp [ParserState.rank]
    · simp only [hfile, Bool.false_eq_true, ↓reduceIte]
      by_cases hcol : c == some ':' && !st.insideBrackets
      · simp only [hcol, ↓reduceIte]
        by_cases hemp : st.buffer == ""
        · simp [hemp, StepRankOK]
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          by_cases hov : ov == some .hostname
          · simp [hov, StepRankOK]
          · simp only [hov, Bool.false_eq_true, ↓reduceIte]
            exact stepHost_rank u chk c st s0 hs0 hs
      · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
        by_cases hdelim : c == none || c == some '/' || c == some '?' || c == some '#' ||
            (st.url.isSpecial && c == some '\\')
        · simp only [hdelim, ↓reduceIte]
          by_cases hsp : st.url.isSpecial && st.buffer == ""
          · simp [hsp, StepRankOK]
          · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
            by_cases hcp : st.buffer == "" && (st.url.includesCredentials || st.url.port.isSome)
            · simp [hcp, StepRankOK]
            · simp only [hcp, Bool.false_eq_true, ↓reduceIte]
              have hr := stepHost_rank u chk c st s0 hs0 hs
              cases hres : stepHost u chk c st with
              | mk st' act =>
                rw [hres] at hr
                cases act <;> simp [StepRankOK] at hr ⊢ <;> exact hr
        · simp only [hdelim, Bool.false_eq_true, ↓reduceIte]
          exact stepHost_rank u chk c st s0 hs0 hs

private theorem finishPortOverride_rank (st : ParserMachineState) (hs : st.state = .port) :
    StepRankOK .port (finishPortOverride st) := by
  unfold finishPortOverride
  have hr := stepPort_rank none st hs
  cases hres : stepPort none st with
  | mk st' act =>
    rw [hres] at hr
    cases act <;> simp only [StepRankOK] at hr ⊢
    · exact hr
    · by_cases hb : st.buffer != "" <;> simp [hb]
    · exact hr
    · exact hr
    · exact hr

private theorem stepPortFull_rank (ov : Option ParserState) (c : Option Char)
    (st : ParserMachineState) (hs : st.state = .port) :
    StepRankOK .port (stepPortFull ov c st) := by
  unfold stepPortFull
  by_cases hnone : ov.isNone
  · simp only [hnone, ↓reduceIte]
    exact stepPort_rank c st hs
  · simp only [hnone, Bool.false_eq_true, ↓reduceIte]
    cases c with
    | none => exact finishPortOverride_rank st hs
    | some ch =>
      dsimp only
      by_cases hdig : isAsciiDigit ch
      · simp only [hdig, ↓reduceIte]
        exact stepPort_rank (some ch) st hs
      · simp only [hdig, Bool.false_eq_true, ↓reduceIte]
        exact finishPortOverride_rank st hs

private theorem stepFileHostFull_rank (u : UTS46) (chk : Bool) (ov : Option ParserState)
    (c : Option Char) (st : ParserMachineState) (hs : st.state = .fileHost) :
    StepRankOK .fileHost (stepFileHostFull u chk ov c st) := by
  unfold stepFileHostFull
  by_cases hnone : ov.isNone
  · simp only [hnone, ↓reduceIte]
    exact stepFileHost_rank u chk c st hs
  · simp only [hnone, Bool.false_eq_true, ↓reduceIte]
    by_cases hdelim : c == none || c == some '/' || c == some '\\' || c == some '?' || c == some '#'
    · simp only [hdelim, ↓reduceIte]
      by_cases hemp : st.buffer == ""
      · simp [hemp, StepRankOK]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        cases hostParserCore u chk st.buffer false <;> simp [StepRankOK]
    · simp only [hdelim, Bool.false_eq_true, ↓reduceIte]
      exact stepFileHost_rank u chk c st hs

private theorem stepPathStartFull_rank (ov : Option ParserState) (c : Option Char)
    (st : ParserMachineState) (hs : st.state = .pathStart) :
    StepRankOK .pathStart (stepPathStartFull ov c st) := by
  unfold stepPathStartFull
  by_cases hcond : ov.isNone || st.url.isSpecial
  · simp only [hcond, ↓reduceIte]
    exact stepPathStart_rank c st hs
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    cases c with
    | none =>
      dsimp only
      split <;> simp [StepRankOK, hs]
    | some ch =>
      dsimp only
      split <;> simp [StepRankOK, ParserState.rank]

private theorem stepPathFull_rank (ov : Option ParserState) (c : Option Char)
    (rem : List Char) (st : ParserMachineState) (hs : st.state = .path) :
    StepRankOK .path (stepPathFull ov c rem st) := by
  unfold stepPathFull
  by_cases hcond : ov.isSome && (c == some '?' || c == some '#')
  · simp only [hcond, ↓reduceIte]
    cases c <;> simp [StepRankOK, hs]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact stepPath_rank c rem st hs

private theorem stepQueryFull_rank (q : QueryEncoder) (ov : Option ParserState)
    (c : Option Char) (rem : List Char) (st : ParserMachineState) (hs : st.state = .query) :
    StepRankOK .query (stepQueryFull q ov c rem st) := by
  unfold stepQueryFull
  by_cases hcond : ov.isSome && c == some '#'
  · simp [hcond, StepRankOK, hs]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact stepQuery_rank q c rem st hs

/-- Unified termination progress theorem for `parserStepFull`. -/
theorem parserStepFull_rank_progress (u : UTS46) (q : QueryEncoder) (chk : Bool)
    (cs : List Char) (base : Option URLRecord) (ov : Option ParserState)
    (st : ParserMachineState) :
    StepRankOK st.state (parserStepFull u q chk cs base ov st) := by
  unfold parserStepFull
  dsimp only
  cases hs : st.state
  · exact stepSchemeStartFull_rank ov _ st
  · exact stepSchemeFull_rank ov _ _ base st hs
  · exact stepNoScheme_rank _ base st
  · exact stepSpecialRelativeOrAuthority_rank _ _ st
  · exact stepPathOrAuthority_rank _ st
  · exact stepRelative_rank _ base st hs
  · exact stepRelativeSlash_rank _ base st
  · exact stepSpecialAuthoritySlashes_rank _ _ st
  · exact stepSpecialAuthorityIgnoreSlashes_rank _ st hs
  · exact stepAuthority_rank _ st hs
  · exact stepHostFull_rank u chk ov _ st .host rfl (by simp [hs, ParserState.rank])
  · exact stepHostFull_rank u chk ov _ st .hostname rfl (by simp [hs, ParserState.rank])
  · exact stepPortFull_rank ov _ st hs
  · exact stepFile_rank _ _ base st hs
  · exact stepFileSlash_rank _ _ base st
  · exact stepFileHostFull_rank u chk ov _ st hs
  · exact stepPathStartFull_rank ov _ st hs
  · exact stepPathFull_rank ov _ _ st hs
  · exact stepOpaquePath_rank _ _ st hs
  · exact stepQueryFull_rank q ov _ _ st hs
  · exact stepFragment_rank _ _ st hs

end URL
