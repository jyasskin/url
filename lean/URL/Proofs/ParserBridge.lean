import URL.Proofs.ParserRef

/-!
# AST Equivalence Bridge: `URL.Spec.UrlParser` / `URL.Spec.Setters` ↔ `URL.Proofs.ParserRef`

Proves exact step-by-step and loop-level equivalence between the inspectable AST execution engines
(`urlStepFullSpec`, `basicURLParserFullLoopSpec`, `basicURLParserFullWithSpec`,
`basicURLParserWithSpec`, `applyURLSetterSpec`) and the clean per-state functional reference
(`urlStepFull`, `basicURLParserFullLoop`, `basicURLParserFullWith`, `basicURLParserWith`,
`applyURLSetter`) ported from Arch B.
-/

namespace URL

private theorem beq_false_of_ne' {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false :=
  Bool.eq_false_iff.mpr (fun heq => h (eq_of_beq heq))

private theorem getElem?_some_lt' {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp h).1

private theorem some_beq_some {α : Type} [BEq α] (a b : α) :
    (some a == some b) = (a == b) := rfl

private theorem none_beq_some {α : Type} [BEq α] (b : α) :
    ((none : Option α) == some b) = false := rfl

private theorem some_bne_some {α : Type} [BEq α] (a b : α) :
    (some a != some b) = (a != b) := rfl

private theorem none_bne_some {α : Type} [BEq α] (b : α) :
    ((none : Option α) != some b) = true := rfl

private theorem cond_true' {α : Type} (t e : α) : cond true t e = t := rfl
private theorem cond_false' {α : Type} (t e : α) : cond false t e = e := rfl

private theorem char_beq_comm (a b : Char) : (a == b) = (b == a) :=
  Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (beq_iff_eq.mp h).symm,
    fun h => beq_iff_eq.mpr (beq_iff_eq.mp h).symm⟩

private theorem decide_lt_false_of_none {α : Type} {xs : List α} {i : Nat}
    (h : xs[i]? = none) : decide (i < xs.length) = false :=
  decide_eq_false (by have := List.getElem?_eq_none_iff.mp h; omega)

private theorem decide_ge_true_of_none {α : Type} {xs : List α} {i : Nat}
    (h : xs[i]? = none) : decide (i ≥ xs.length) = true :=
  decide_eq_true (List.getElem?_eq_none_iff.mp h)

private theorem decide_lt_true_of_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : decide (i < xs.length) = true :=
  decide_eq_true (List.getElem?_eq_some_iff.mp h).1

private theorem decide_ge_false_of_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : decide (i ≥ xs.length) = false :=
  decide_eq_false (by have := (List.getElem?_eq_some_iff.mp h).1; omega)

private theorem toNat_sub_add_one_add (a b : Nat) :
    ((a : Int) - ((b : Int) + 1) + 1).toNat = a - b := by
  have h1 : (a : Int) - ((b : Int) + 1) + 1 = (a : Int) - (b : Int) := by omega
  rw [h1, Int.toNat_sub]

private theorem toNat_sub_succ_add_one (a b : Nat) :
    ((a : Int) - ((b + 1 : Nat) : Int) + 1).toNat = a - b :=
  toNat_sub_add_one_add a b

private theorem toNat_ofNat_sub_succ_add_one (a b : Nat) :
    (Int.ofNat a - Int.ofNat (b + 1) + 1).toNat = a - b :=
  toNat_sub_add_one_add a b

private theorem parsePortBuffer_eq_error {sch : String} {buf : List Char} {e : ValidationError}
    (h : parsePortBuffer sch buf = .error e) : e = .portOutOfRange := by
  unfold parsePortBuffer at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h <;> cases h

private theorem parserState_port_beq_scheme :
    (ParserState.port == ParserState.scheme) = false := rfl

private theorem str_singleton_space : String.singleton ' ' = " " := rfl

private theorem any_slash_bslash (ch : Char) :
    ([('/', "/"), ('\\', "\\")].any (fun p => p.1 == ch)) = (ch == '/' || ch == '\\') := by
  simp only [List.any_cons, List.any_nil, Bool.or_false, char_beq_comm]

private theorem any_q_hash (ch : Char) :
    ([('?', "?"), ('#', "#")].any (fun p => p.1 == ch)) = (ch == '?' || ch == '#') := by
  simp only [List.any_cons, List.any_nil, Bool.or_false, char_beq_comm]

private theorem any_slash_q_hash (ch : Char) :
    ([('/', "/"), ('?', "?"), ('#', "#")].any (fun p => p.1 == ch)) =
      (ch == '/' || ch == '?' || ch == '#') := by
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc, char_beq_comm]

private theorem any_fileHost (ch : Char) :
    ([('/', "/"), ('\\', "\\"), ('?', "?"), ('#', "#")].any (fun p => p.1 == ch)) =
      (ch == '/' || ch == '\\' || ch == '?' || ch == '#') := by
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc, char_beq_comm]

private def execCont (p : UrlExecReg × UrlExecSig) (k : UrlExecReg → UrlExecReg × UrlExecSig) :
    UrlExecReg × UrlExecSig :=
  match p with
  | (r', .normal) => k r'
  | (_, .done) => p
  | (_, .fail) => p

private theorem execCont_normal (r : UrlExecReg) (k : UrlExecReg → UrlExecReg × UrlExecSig) :
    execCont (r, .normal) k = k r := rfl

private theorem execCont_done (r : UrlExecReg) (k : UrlExecReg → UrlExecReg × UrlExecSig) :
    execCont (r, .done) k = (r, .done) := rfl

private theorem execCont_fail (r : UrlExecReg) (k : UrlExecReg → UrlExecReg × UrlExecSig) :
    execCont (r, .fail) k = (r, .fail) := rfl

private theorem execUrlStmts_nil (ctx : UrlExecCtx) (reg : UrlExecReg) :
    execUrlStmts ctx [] reg = (reg, .normal) := by
  rw [execUrlStmts.eq_1]

private theorem execCont_nil (ctx : UrlExecCtx) (p : UrlExecReg × UrlExecSig) :
    execCont p (execUrlStmts ctx []) = p := by
  cases p with
  | mk r sig =>
      cases sig
      · simp [execCont, execUrlStmts_nil]
      · rfl
      · rfl

private theorem execUrlStmts_cons (ctx : UrlExecCtx) (s : UrlStmt) (ss : List UrlStmt)
    (reg : UrlExecReg) :
    execUrlStmts ctx (s :: ss) reg = execCont (execUrlStmt ctx s reg) (execUrlStmts ctx ss) := by
  rw [execUrlStmts.eq_2]
  cases execUrlStmt ctx s reg with
  | mk r' sig =>
      cases sig <;> rfl

private theorem execUrlStmt_ifThen (ctx : UrlExecCtx) (condB : UrlCond) (body : List UrlStmt)
    (reg : UrlExecReg) :
    execUrlStmt ctx (.ifThen condB body) reg =
      cond (evalUrlExecCond ctx reg condB) (execUrlStmts ctx body reg) (reg, .normal) := by
  rw [execUrlStmt.eq_1]
  cases evalUrlExecCond ctx reg condB <;> rfl

private theorem execUrlStmt_ifElseChain (ctx : UrlExecCtx)
    (brs : List (Option UrlCond × List UrlStmt)) (reg : UrlExecReg) :
    execUrlStmt ctx (.ifElseChain brs) reg = execUrlIfElse ctx brs reg := by
  rw [execUrlStmt.eq_2]

private theorem execUrlIfElse_nil (ctx : UrlExecCtx) (reg : UrlExecReg) :
    execUrlIfElse ctx [] reg = (reg, .normal) := by
  rw [execUrlIfElse.eq_1]

private theorem execUrlIfElse_none (ctx : UrlExecCtx) (body : List UrlStmt)
    (more : List (Option UrlCond × List UrlStmt)) (reg : UrlExecReg) :
    execUrlIfElse ctx ((none, body) :: more) reg = execUrlStmts ctx body reg := by
  rw [execUrlIfElse.eq_2]

private theorem execUrlIfElse_some (ctx : UrlExecCtx) (condB : UrlCond) (body : List UrlStmt)
    (more : List (Option UrlCond × List UrlStmt)) (reg : UrlExecReg) :
    execUrlIfElse ctx ((some condB, body) :: more) reg =
      cond (evalUrlExecCond ctx reg condB) (execUrlStmts ctx body reg) (execUrlIfElse ctx more reg) := by
  rw [execUrlIfElse.eq_3]
  cases evalUrlExecCond ctx reg condB <;> rfl

private def finishSpec (cs : List Char) : UrlExecReg × UrlExecSig → FullStepOutcome
  | (reg1, .done) => .done reg1.ms.url reg1.ms.errors
  | (reg1, .fail) => .fail reg1.ms.url reg1.ms.errors
  | (reg1, .normal) =>
      if reg1.rawPtr ≥ Int.ofNat cs.length then
        .done reg1.ms.url reg1.ms.errors
      else
        .next { reg1.ms with ptr := (reg1.rawPtr + 1).toNat }

private theorem urlStepFullSpec_eq_finishSpec (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      finishSpec cs
        (execUrlStmts
          { stateOverride := stateOverride, hostFn := hostFn, uts := uts,
            utf8Enc := utf8Enc, enc := enc, cs := cs, base := base }
          (urlStateSpecOf s.state).steps
          { ms := s, rawPtr := Int.ofNat s.ptr }) := by
  unfold urlStepFullSpec
  dsimp only
  cases (execUrlStmts
          { stateOverride := stateOverride, hostFn := hostFn, uts := uts,
            utf8Enc := utf8Enc, enc := enc, cs := cs, base := base }
          (urlStateSpecOf s.state).steps
          { ms := s, rawPtr := Int.ofNat s.ptr }) with
  | mk r' sig =>
      cases sig <;> rfl

private theorem finishSpec_done (cs : List Char) (r : UrlExecReg) :
    finishSpec cs (r, .done) = .done r.ms.url r.ms.errors := rfl

private theorem finishSpec_fail (cs : List Char) (r : UrlExecReg) :
    finishSpec cs (r, .fail) = .fail r.ms.url r.ms.errors := rfl

private theorem finishSpec_normal_lt (cs : List Char) (r : UrlExecReg)
    (hlt : r.rawPtr < Int.ofNat cs.length) :
    finishSpec cs (r, .normal) = .next { r.ms with ptr := (r.rawPtr + 1).toNat } := by
  dsimp only [finishSpec]
  split
  · exfalso; simp only [Int.ofNat_eq_natCast] at *; omega
  · rfl

private theorem finishSpec_normal_ge (cs : List Char) (r : UrlExecReg)
    (hge : r.rawPtr ≥ Int.ofNat cs.length) :
    finishSpec cs (r, .normal) = .done r.ms.url r.ms.errors := by
  dsimp only [finishSpec]
  split
  · rfl
  · exfalso; simp only [Int.ofNat_eq_natCast] at *; omega

private theorem isSpecial_shortenPath (u : URLRecord) :
    u.shortenPath.isSpecial = u.isSpecial := by
  simp only [URLRecord.isSpecial, URLRecord.shortenPath]
  split
  · rfl
  · split <;> rfl

local macro "reduce_spec" : tactic =>
  `(tactic| simp only [execUrlStmts_cons, execUrlStmts_nil, execCont_nil,
    execUrlStmt_ifThen, execUrlStmt_ifElseChain, execUrlIfElse_some, execUrlIfElse_none,
    execUrlIfElse_nil, execUrlStmt.eq_3, execUrlLeafStmt, evalUrlExecCond, applyUrlAssign,
    urlPathDelimCond, urlPathDelimWithOverrideCond, urlPortDelimCond, urlFileHostDelimCond,
    neitherSlashNorBackslashCond, neitherSlashNorSpecialBackslashCond, isSpecial_shortenPath,
    any_slash_bslash, any_q_hash, any_slash_q_hash, any_fileHost, str_singleton_space,
    execCont_normal, execCont_done, execCont_fail, cond_true', cond_false',
    some_beq_some, none_beq_some, some_bne_some, none_bne_some,
    finishSpec_done, finishSpec_fail, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
    Bool.not_true, Bool.not_false,
    Option.isSome_some, Option.isSome_none, Option.isNone_some, Option.isNone_none,
    beq_self_eq_true, bne_self_eq_false, decide_true, decide_false, parserState_port_beq_scheme,
    ↓Char.isValue, Char.reduceBEq, Char.reduceBNe, String.reduceBEq, String.reduceBNe])

local macro "reduce_with" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try reduce_spec
    try simp only [$ls,*]
    try reduce_spec
    try simp only [$ls,*]
    try reduce_spec
    try simp only [$ls,*]
    try reduce_spec
    try simp only [$ls,*]
    try reduce_spec
    try simp only [$ls,*]
    try reduce_spec
    try simp only [$ls,*]
    try reduce_spec))

private theorem urlStateSpecOf_0 : urlStateSpecOf .schemeStart = urlParserStatesSpec[0] := by rfl
private theorem urlStateSpecOf_1 : urlStateSpecOf .scheme = urlParserStatesSpec[1] := by rfl
private theorem urlStateSpecOf_2 : urlStateSpecOf .noScheme = urlParserStatesSpec[2] := by rfl
private theorem urlStateSpecOf_3 : urlStateSpecOf .specialRelativeOrAuthority = urlParserStatesSpec[3] := by rfl
private theorem urlStateSpecOf_4 : urlStateSpecOf .pathOrAuthority = urlParserStatesSpec[4] := by rfl
private theorem urlStateSpecOf_5 : urlStateSpecOf .relative = urlParserStatesSpec[5] := by rfl
private theorem urlStateSpecOf_6 : urlStateSpecOf .relativeSlash = urlParserStatesSpec[6] := by rfl
private theorem urlStateSpecOf_7 : urlStateSpecOf .specialAuthoritySlashes = urlParserStatesSpec[7] := by rfl
private theorem urlStateSpecOf_8 : urlStateSpecOf .specialAuthorityIgnoreSlashes = urlParserStatesSpec[8] := by rfl
private theorem urlStateSpecOf_9 : urlStateSpecOf .authority = urlParserStatesSpec[9] := by rfl
private theorem urlStateSpecOf_10a : urlStateSpecOf .host = urlParserStatesSpec[10] := by rfl
private theorem urlStateSpecOf_10b : urlStateSpecOf .hostname = urlParserStatesSpec[10] := by rfl
private theorem urlStateSpecOf_11 : urlStateSpecOf .port = urlParserStatesSpec[11] := by rfl
private theorem urlStateSpecOf_12 : urlStateSpecOf .file = urlParserStatesSpec[12] := by rfl
private theorem urlStateSpecOf_13 : urlStateSpecOf .fileSlash = urlParserStatesSpec[13] := by rfl
private theorem urlStateSpecOf_14 : urlStateSpecOf .fileHost = urlParserStatesSpec[14] := by rfl
private theorem urlStateSpecOf_15 : urlStateSpecOf .pathStart = urlParserStatesSpec[15] := by rfl
private theorem urlStateSpecOf_16 : urlStateSpecOf .path = urlParserStatesSpec[16] := by rfl
private theorem urlStateSpecOf_17 : urlStateSpecOf .opaquePath = urlParserStatesSpec[17] := by rfl
private theorem urlStateSpecOf_18 : urlStateSpecOf .query = urlParserStatesSpec[18] := by rfl
private theorem urlStateSpecOf_19 : urlStateSpecOf .fragment = urlParserStatesSpec[19] := by rfl

/-- Reachability invariant characterizing valid starting/intermediate states of `basic URL parser`. -/
def ValidBridgeState (stateOverride : Option ParserState) (base : Option URLRecord)
    (cs : List Char) (s : URLMachineState) : Prop :=
  s.ptr ≤ cs.length ∧
  ((s.state = .specialRelativeOrAuthority ∨ s.state = .relative ∨ s.state = .relativeSlash) →
    base.isSome = true) ∧
  (s.state = .fileSlash ∨ s.state = .fileHost → s.url.scheme = "file") ∧
  (s.state = .noScheme → stateOverride = none ∧ s.url = {}) ∧
  (stateOverride = none → (s.state = .schemeStart ∨ s.state = .scheme) → s.url = {})

section StateStepProofs
set_option linter.unusedSimpArgs false

private theorem stepSchemeStartSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .schemeStart) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      stepSchemeStartFull stateOverride cs s := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_0, urlParserStatesSpec, List.getElem_cons_zero]
  unfold stepSchemeStartFull
  cases h0 : cs[s.ptr]? with
  | none =>
      cases stateOverride with
      | none =>
          reduce_spec; simp only [h0]; reduce_spec
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [Int.ofNat_eq_natCast]
      | some ov =>
          reduce_spec; simp only [h0]; reduce_spec
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases ha : isASCIIAlpha ch
      · reduce_spec; simp only [h0, ha]; reduce_spec
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [Int.ofNat_eq_natCast]
      · have haf : isASCIIAlpha ch = false := Bool.eq_false_iff.mpr ha
        cases stateOverride with
        | none =>
            reduce_spec; simp only [h0, haf]; reduce_spec
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [Int.ofNat_eq_natCast]
        | some ov =>
            reduce_spec; simp only [h0, haf]; reduce_spec

private theorem stepSchemeSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (_hptr : s.ptr ≤ cs.length) (hst : s.state = .scheme) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      stepSchemeFull stateOverride cs base s := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_1, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepSchemeFull
  cases h0 : cs[s.ptr]? with
  | none =>
      cases stateOverride with
      | none =>
          reduce_spec; simp only [h0]; reduce_spec
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [Int.ofNat_eq_natCast]
      | some ov =>
          reduce_spec; simp only [h0]; reduce_spec
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hcont : isSchemeContChar ch
      · have hcont' : (isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.') = true := hcont
        reduce_spec; simp only [h0, hcont, hcont']; reduce_spec
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [Int.ofNat_eq_natCast]
      · have hcontf : isSchemeContChar ch = false := Bool.eq_false_iff.mpr hcont
        have hcontf' : (isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.') = false := hcontf
        by_cases hcol : ch = ':'
        · subst hcol
          have hal : isASCIIAlnum ':' = false := by decide
          have hcc : (isASCIIAlnum ':' || ':' == '+' || ':' == '-' || ':' == '.') = false := by decide
          cases stateOverride with
          | some ov =>
              reduce_spec; simp only [h0, hcontf, hcc, hal]; reduce_spec
              by_cases h1 : (s.url.isSpecial && !isSpecialScheme (String.ofList s.buffer)) = true
              · simp only [h1]; reduce_spec
              · have h1f : (s.url.isSpecial && !isSpecialScheme (String.ofList s.buffer)) = false :=
                  Bool.eq_false_iff.mpr h1
                simp only [h1f]; reduce_spec
                by_cases h2 : (!s.url.isSpecial && isSpecialScheme (String.ofList s.buffer)) = true
                · simp only [h2]; reduce_spec
                · have h2f : (!s.url.isSpecial && isSpecialScheme (String.ofList s.buffer)) = false :=
                    Bool.eq_false_iff.mpr h2
                  simp only [h2f]; reduce_spec
                  by_cases h3 : ((s.url.includesCredentials || s.url.port.isSome) && String.ofList s.buffer == "file") = true
                  · simp only [h3]; reduce_spec
                  · have h3f : ((s.url.includesCredentials || s.url.port.isSome) && String.ofList s.buffer == "file") = false :=
                      Bool.eq_false_iff.mpr h3
                    simp only [h3f]; reduce_spec
                    by_cases h4 : (s.url.scheme == "file" && s.url.host == some .empty) = true
                    · simp only [h4]; reduce_spec
                    · have h4f : (s.url.scheme == "file" && s.url.host == some .empty) = false :=
                        Bool.eq_false_iff.mpr h4
                      simp only [h4f, hst]; reduce_spec
                      by_cases hpdef : defaultPort (String.ofList s.buffer) == s.url.port
                      · simp only [hpdef]; reduce_spec; simp [ite_self]
                      · have hpdeff : (defaultPort (String.ofList s.buffer) == s.url.port) = false :=
                          Bool.eq_false_iff.mpr hpdef
                        simp only [hpdeff]; reduce_spec
          | none =>
              reduce_spec; simp only [h0, hcontf, hcc, hal]; reduce_spec
              by_cases hfile : String.ofList s.buffer = "file"
              · simp only [hfile]; reduce_spec
                by_cases hhas : (cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/') = true
                · simp only [hhas]; reduce_spec
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  simp [Int.ofNat_eq_natCast]
                · have hhasf : (cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/') = false :=
                    Bool.eq_false_iff.mpr hhas
                  simp only [hhasf]; reduce_spec
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  simp [Int.ofNat_eq_natCast]
              · have hfilef : (String.ofList s.buffer == "file") = false := beq_false_of_ne' hfile
                simp only [hfilef]; reduce_spec
                by_cases hsp : isSpecialScheme (String.ofList s.buffer)
                · simp only [URLRecord.isSpecial, hsp]; reduce_spec
                  cases base with
                  | none =>
                      reduce_spec
                      rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                      simp [Int.ofNat_eq_natCast]
                  | some b =>
                      reduce_spec
                      by_cases hbeq : b.scheme = String.ofList s.buffer
                      · simp only [hbeq]; reduce_spec
                        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                        simp [Int.ofNat_eq_natCast]
                      · have hbf : (b.scheme == String.ofList s.buffer) = false := beq_false_of_ne' hbeq
                        simp only [hbf]; reduce_spec
                        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                        simp [Int.ofNat_eq_natCast]
                · have hspf : isSpecialScheme (String.ofList s.buffer) = false := Bool.eq_false_iff.mpr hsp
                  simp only [URLRecord.isSpecial, hspf]; reduce_spec
                  cases hsl : cs[s.ptr + 1]? == some '/'
                  · reduce_spec
                    rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                    simp [Int.ofNat_eq_natCast]
                  · have hlt1 := getElem?_some_lt' (eq_of_beq hsl)
                    reduce_spec
                    rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                    simp [Int.ofNat_eq_natCast]; omega
        · have hcolf : (ch == ':') = false := beq_false_of_ne' hcol
          cases stateOverride with
          | none =>
              reduce_spec; simp only [h0, hcontf, hcontf', some_beq_some, hcolf]; reduce_spec
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp
          | some ov =>
              reduce_spec; simp only [h0, hcontf, hcontf', some_beq_some, hcolf]; reduce_spec

private theorem stepNoSchemeSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .noScheme)
    (hurl : s.url = {}) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepNoScheme cs base s).toFull s.url := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_2, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepNoScheme
  cases base with
  | none =>
      reduce_spec; rfl
  | some b =>
      by_cases hop : b.opaquePath
      · cases h0 : cs[s.ptr]? with
        | none =>
            reduce_spec; simp only [hop, h0]; reduce_spec; rfl
        | some ch =>
            have hlt := getElem?_some_lt' h0
            by_cases hhash : ch = '#'
            · subst hhash
              reduce_spec; simp only [hop, h0]; reduce_spec
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [hurl, StepOutcome.toFull, Int.ofNat_eq_natCast]
            · have hhf : (ch == '#') = false := beq_false_of_ne' hhash
              have hhne : (ch != '#') = true := by simp [bne, hhf]
              reduce_with [hop, h0, hhf, hhne]
              split <;> simp_all [StepOutcome.toFull]
      · have hopf : b.opaquePath = false := Bool.eq_false_iff.mpr hop
        by_cases hbf : b.scheme = "file"
        · reduce_spec; simp only [hopf, hbf]; reduce_spec
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
        · have hne : (b.scheme != "file") = true := by simp [bne, beq_false_of_ne' hbf]
          reduce_spec; simp only [hopf, hne]; reduce_spec
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, Int.ofNat_eq_natCast]

private theorem stepSpecialRelativeOrAuthoritySpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .specialRelativeOrAuthority) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepSpecialRelativeOrAuthority cs s).toFull s.url := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_3, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepSpecialRelativeOrAuthority
  cases h0 : cs[s.ptr]? with
  | none =>
      reduce_spec; simp only [h0]; reduce_spec
      rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
      simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hsl : ch = '/'
      · subst hsl
        cases h1 : cs[s.ptr + 1]? with
        | none =>
            reduce_spec; simp only [h0, h1]; reduce_spec
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
        | some ch2 =>
            have hlt1 := getElem?_some_lt' h1
            by_cases hsl2 : ch2 = '/'
            · subst hsl2
              reduce_spec; simp only [h0, h1]; reduce_spec
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [StepOutcome.toFull, Int.ofNat_eq_natCast]; omega
            · have hsl2f : (ch2 == '/') = false := beq_false_of_ne' hsl2
              reduce_with [h0, h1, some_beq_some, hsl2f]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              dsimp only; split <;> simp_all [StepOutcome.toFull, Int.ofNat_eq_natCast]
      · have hslf : (ch == '/') = false := beq_false_of_ne' hsl
        reduce_with [h0, some_beq_some, hslf]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        dsimp only; split <;> simp_all [StepOutcome.toFull, Int.ofNat_eq_natCast]

private theorem stepPathOrAuthoritySpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (_hptr : s.ptr ≤ cs.length) (hst : s.state = .pathOrAuthority) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepPathOrAuthority cs s).toFull s.url := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_4, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepPathOrAuthority
  cases h0 : cs[s.ptr]? with
  | none =>
      reduce_spec; simp only [h0]; reduce_spec
      rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
      simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hsl : ch = '/'
      · subst hsl
        reduce_spec; simp only [h0]; reduce_spec
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
      · have hslf : (ch == '/') = false := beq_false_of_ne' hsl
        reduce_with [h0, some_beq_some, hslf]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        dsimp only; split <;> simp_all [StepOutcome.toFull, Int.ofNat_eq_natCast]

private theorem stepRelativeSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (_hptr : s.ptr ≤ cs.length) (hst : s.state = .relative)
    (hbase : base.isSome = true) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepRelative cs base s).toFull s.url := by
  cases base with
  | none => simp at hbase
  | some b =>
      rw [urlStepFullSpec_eq_finishSpec]
      simp only [hst, urlStateSpecOf_5, urlParserStatesSpec, List.getElem_cons_succ,
        List.getElem_cons_zero]
      unfold stepRelative
      cases h0 : cs[s.ptr]? with
      | none =>
          have hge : s.ptr ≥ cs.length := by
            have := List.getElem?_eq_none_iff.mp h0
            omega
          reduce_with [h0, decide_lt_false_of_none h0]
          rw [finishSpec_normal_ge cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull]
      | some ch =>
          have hlt := getElem?_some_lt' h0
          by_cases hsl : ch = '/'
          · subst hsl
            reduce_with [h0, decide_lt_true_of_some h0]
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
          · have hslf : (ch == '/') = false := beq_false_of_ne' hsl
            by_cases hbsl : ch = '\\'
            · subst hbsl
              by_cases hsp : ({ s.url with scheme := b.scheme } : URLRecord).isSpecial
              · simp only [URLRecord.isSpecial] at hsp
                reduce_with [h0, URLRecord.isSpecial, hsp, decide_lt_true_of_some h0]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                simp [StepOutcome.toFull, URLRecord.isSpecial, hsp, Int.ofNat_eq_natCast]
              · have hspf : ({ s.url with scheme := b.scheme } : URLRecord).isSpecial = false :=
                  Bool.eq_false_iff.mpr hsp
                simp only [URLRecord.isSpecial] at hspf
                reduce_with [h0, URLRecord.isSpecial, hspf, decide_lt_true_of_some h0]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                simp [StepOutcome.toFull, URLRecord.isSpecial, hspf, Int.ofNat_eq_natCast]
            · have hbslf : (ch == '\\') = false := beq_false_of_ne' hbsl
              by_cases hq : ch = '?'
              · subst hq
                reduce_with [h0, decide_lt_true_of_some h0]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
              · have hqf : (ch == '?') = false := beq_false_of_ne' hq
                by_cases hhash : ch = '#'
                · subst hhash
                  reduce_with [h0, decide_lt_true_of_some h0]
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
                · have hhf : (ch == '#') = false := beq_false_of_ne' hhash
                  reduce_with [h0, hslf, hbslf, hqf, hhf, some_beq_some,
                    decide_lt_true_of_some h0]
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  simp [StepOutcome.toFull, Int.ofNat_eq_natCast]

private theorem stepRelativeSlashSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .relativeSlash)
    (hbase : base.isSome = true) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepRelativeSlash cs base s).toFull s.url := by
  cases base with
  | none => simp at hbase
  | some b =>
      rw [urlStepFullSpec_eq_finishSpec]
      simp only [hst, urlStateSpecOf_6, urlParserStatesSpec, List.getElem_cons_succ,
        List.getElem_cons_zero]
      unfold stepRelativeSlash
      cases h0 : cs[s.ptr]? with
      | none =>
          reduce_spec; simp only [h0]; reduce_spec
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
      | some ch =>
          have hlt := getElem?_some_lt' h0
          by_cases hsl : ch = '/'
          · subst hsl
            by_cases hsp : s.url.isSpecial
            · reduce_with [h0, hsp]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [StepOutcome.toFull, hsp, Int.ofNat_eq_natCast]
            · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
              reduce_with [h0, hspf]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [StepOutcome.toFull, hspf, Int.ofNat_eq_natCast]
          · have hslf : (ch == '/') = false := beq_false_of_ne' hsl
            by_cases hbsl : ch = '\\'
            · subst hbsl
              by_cases hsp : s.url.isSpecial
              · reduce_with [h0, hsp]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                simp [StepOutcome.toFull, hsp, Int.ofNat_eq_natCast]
              · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
                reduce_with [h0, hspf]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                simp [StepOutcome.toFull, hspf, Int.ofNat_eq_natCast]
            · have hbslf : (ch == '\\') = false := beq_false_of_ne' hbsl
              reduce_with [h0, hslf, hbslf]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              dsimp only; split <;> simp_all [StepOutcome.toFull, Int.ofNat_eq_natCast]

private theorem stepSpecialAuthoritySlashesSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .specialAuthoritySlashes) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepSpecialAuthoritySlashes cs s).toFull s.url := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_7, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepSpecialAuthoritySlashes
  cases h0 : cs[s.ptr]? with
  | none =>
      reduce_spec; simp only [h0]; reduce_spec
      rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
      simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hsl : ch = '/'
      · subst hsl
        cases h1 : cs[s.ptr + 1]? with
        | none =>
            reduce_spec; simp only [h0, h1]; reduce_spec
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
        | some ch2 =>
            have hlt1 := getElem?_some_lt' h1
            by_cases hsl2 : ch2 = '/'
            · subst hsl2
              reduce_spec; simp only [h0, h1]; reduce_spec
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [StepOutcome.toFull, Int.ofNat_eq_natCast]; omega
            · have hsl2f : (ch2 == '/') = false := beq_false_of_ne' hsl2
              reduce_with [h0, h1, some_beq_some, hsl2f]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              dsimp only; split <;> simp_all [StepOutcome.toFull, Int.ofNat_eq_natCast]
      · have hslf : (ch == '/') = false := beq_false_of_ne' hsl
        reduce_with [h0, some_beq_some, hslf]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        dsimp only; split <;> simp_all [StepOutcome.toFull, Int.ofNat_eq_natCast]

private theorem stepSpecialAuthorityIgnoreSlashesSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .specialAuthorityIgnoreSlashes) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepSpecialAuthorityIgnoreSlashes cs s).toFull s.url := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_8, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepSpecialAuthorityIgnoreSlashes
  cases h0 : cs[s.ptr]? with
  | none =>
      reduce_spec; simp only [h0]; reduce_spec
      rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
      simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hsl : ch = '/'
      · subst hsl
        reduce_with [h0]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          reduce_with [h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
        · have hslne : (ch != '/') = true := by simp [bne, beq_false_of_ne' hsl]
          have hbslne : (ch != '\\') = true := by simp [bne, beq_false_of_ne' hbsl]
          reduce_with [h0, hslne, hbslne]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          dsimp only; split <;> simp_all [StepOutcome.toFull, Int.ofNat_eq_natCast]

private theorem stepAuthoritySpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .authority) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepAuthority cs s).toFull s.url := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_9, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepAuthority
  have hp40 : "%40".toList = ['%', '4', '0'] := by decide
  cases h0 : cs[s.ptr]? with
  | none =>
      cases hat : s.atSignSeen <;> cases hemp : s.buffer.isEmpty
      all_goals
        (reduce_with [h0, hat, hemp])
      · rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [StepOutcome.toFull, Int.ofNat_eq_natCast, toNat_ofNat_sub_succ_add_one,
          toNat_sub_succ_add_one, toNat_sub_add_one_add]
      · rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [StepOutcome.toFull, Int.ofNat_eq_natCast, toNat_ofNat_sub_succ_add_one,
          toNat_sub_succ_add_one, toNat_sub_add_one_add]
      · rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [StepOutcome.toFull, Int.ofNat_eq_natCast, toNat_ofNat_sub_succ_add_one,
          toNat_sub_succ_add_one, toNat_sub_add_one_add]
      · simp [StepOutcome.toFull]
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hatCh : ch = '@'
      · subst hatCh
        cases hat : s.atSignSeen <;>
        · reduce_with [h0, hat, hp40]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, foldUserinfoBuffer, Int.ofNat_eq_natCast]
      · have hatChf : (ch == '@') = false := beq_false_of_ne' hatCh
        by_cases hdel : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
        · cases hat : s.atSignSeen <;> cases hemp : s.buffer.isEmpty
          all_goals
            (reduce_with [h0, hatChf, some_beq_some, hat, hemp, hdel])
          · rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [StepOutcome.toFull, hdel, Int.ofNat_eq_natCast, toNat_ofNat_sub_succ_add_one,
              toNat_sub_succ_add_one, toNat_sub_add_one_add]
          · rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [StepOutcome.toFull, hdel, Int.ofNat_eq_natCast, toNat_ofNat_sub_succ_add_one,
              toNat_sub_succ_add_one, toNat_sub_add_one_add]
          · rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [StepOutcome.toFull, hdel, Int.ofNat_eq_natCast, toNat_ofNat_sub_succ_add_one,
              toNat_sub_succ_add_one, toNat_sub_add_one_add]
          · simp [StepOutcome.toFull, hdel]
        · have hdelf : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false :=
            Bool.eq_false_iff.mpr hdel
          reduce_with [h0, hatChf, some_beq_some, hdelf]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, hdelf, Int.ofNat_eq_natCast]

private theorem stepHostSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .host ∨ s.state = .hostname) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      stepHostFull stateOverride hostFn uts cs s := by
  rw [urlStepFullSpec_eq_finishSpec]
  have hspec : urlStateSpecOf s.state = urlParserStatesSpec[10] := by
    rcases hst with h | h <;> rw [h] <;> rfl
  simp only [hspec, urlParserStatesSpec, List.getElem_cons_succ, List.getElem_cons_zero]
  unfold stepHostFull finishHostFull
  by_cases hfileov : stateOverride.isSome = true ∧ s.url.scheme = "file"
  · rcases hfileov with ⟨hsov, hfs⟩
    reduce_with [hsov, hfs]
    rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
    simp [Int.ofNat_eq_natCast]
  · have hfileovf : (stateOverride.isSome && (s.url.scheme == "file")) = false := by
      cases hsov : stateOverride.isSome <;> cases hfs : s.url.scheme == "file" <;> simp_all
    cases h0 : cs[s.ptr]? with
    | none =>
        cases hspb : s.url.isSpecial && s.buffer.isEmpty
        · cases hso : stateOverride.isSome
          · cases hv : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
            · reduce_with [h0, hfileovf, hspb, hso, hv]
              try (rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)])
              all_goals (try simp [hspb, hso, hv, Int.ofNat_eq_natCast])
          · have hnf : (s.url.scheme == "file") = false := by
              cases hfs : s.url.scheme == "file" <;> simp_all
            cases hc : s.buffer.isEmpty && (s.url.includesCredentials || s.url.port.isSome)
            · cases hv : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
              · reduce_with [h0, hfileovf, hspb, hso, hc, hv, hnf]
                all_goals (try simp [hspb, hso, hc, hv, hnf])
            · reduce_with [h0, hfileovf, hspb, hso, hc, hnf]
              all_goals (try simp [hspb, hso, hc, hnf])
        · reduce_with [h0, hfileovf, hspb]
    | some ch =>
        have hlt := getElem?_some_lt' h0
        by_cases hcol : ch = ':' ∧ s.insideBrackets = false
        · rcases hcol with ⟨rfl, hins⟩
          cases hemp : s.buffer.isEmpty
          · by_cases hsovhn : stateOverride == some .hostname
            · have hsov_some : stateOverride.isSome = true := by
                cases stateOverride <;> simp_all
              have hnf : (s.url.scheme == "file") = false := by
                cases hfs : s.url.scheme == "file" <;> simp_all
              reduce_with [h0, hfileovf, hins, hemp, hsovhn, hsov_some, hnf]
              all_goals (try simp [hins, hemp, hsovhn, hsov_some, hnf])
            · have hsovhnf : (stateOverride == some .hostname) = false := by
                cases h : stateOverride == some .hostname <;> simp_all
              cases hv : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value
              · reduce_with [h0, hfileovf, hins, hemp, hsovhnf, hv]
                all_goals (try simp [hins, hemp, hsovhnf, hv])
              · reduce_with [h0, hfileovf, hins, hemp, hsovhnf, hv]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                simp [hins, hemp, hsovhnf, hv, Int.ofNat_eq_natCast]
          · reduce_with [h0, hfileovf, hins, hemp]
            all_goals (try simp [hins, hemp])
        · have hcolf : (ch == ':' && !s.insideBrackets) = false := by
            cases h1 : ch == ':' <;> cases h2 : s.insideBrackets <;> simp_all
          by_cases hdel : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
          · cases hspb : s.url.isSpecial && s.buffer.isEmpty
            · cases hso : stateOverride.isSome
              · cases hv : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
                · reduce_with [h0, hfileovf, hcolf, hdel, hspb, hso, hv]
                  try (rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)])
                  all_goals (try simp [hcolf, hdel, hspb, hso, hv, Int.ofNat_eq_natCast])
              · have hnf : (s.url.scheme == "file") = false := by
                  cases hfs : s.url.scheme == "file" <;> simp_all
                cases hc : s.buffer.isEmpty && (s.url.includesCredentials || s.url.port.isSome)
                · cases hv : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
                  · reduce_with [h0, hfileovf, hcolf, hdel, hspb, hso, hc, hv, hnf]
                    all_goals (try simp [hcolf, hdel, hspb, hso, hc, hv, hnf])
                · reduce_with [h0, hfileovf, hcolf, hdel, hspb, hso, hc, hnf]
                  all_goals (try simp [hcolf, hdel, hspb, hso, hc, hnf])
            · reduce_with [h0, hfileovf, hcolf, hdel, hspb]
              all_goals (try simp [hcolf, hdel, hspb])
          · have hdelf : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false :=
              Bool.eq_false_iff.mpr hdel
            by_cases hl : ch = '['
            · subst hl
              reduce_with [h0, hfileovf, hcolf, hdelf]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [hfileovf, Int.ofNat_eq_natCast]
            · by_cases hr : ch = ']'
              · subst hr
                reduce_with [h0, hfileovf, hcolf, hdelf]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                simp [hfileovf, Int.ofNat_eq_natCast]
              · have hlf : (ch == '[') = false := beq_false_of_ne' hl
                have hrf : (ch == ']') = false := beq_false_of_ne' hr
                reduce_with [h0, hfileovf, hcolf, hdelf, hlf, hrf]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                simp [hfileovf, hcolf, hdelf, hlf, hrf, Int.ofNat_eq_natCast]

private theorem stepPortSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .port) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      stepPortFull stateOverride cs s := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_11, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepPortFull finishPortFull
  cases h0 : cs[s.ptr]? with
  | none =>
      cases hemp : s.buffer.isEmpty
      · cases hp : parsePortBuffer s.url.scheme s.buffer with
        | error e =>
            have he := parsePortBuffer_eq_error hp
            subst he
            reduce_with [h0, hemp, hp]
        | ok pv =>
            cases hso : stateOverride.isSome
            · reduce_with [h0, hemp, hp, hso, hst]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [hemp, hp, hso, Int.ofNat_eq_natCast]
            · reduce_with [h0, hemp, hp, hso, hst]
      · cases hso : stateOverride.isSome
        · reduce_with [h0, hemp, hso]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [hemp, hso, Int.ofNat_eq_natCast]
        · reduce_with [h0, hemp, hso]
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hdig : isASCIIDigit ch
      · reduce_with [h0, hdig]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [hdig, Int.ofNat_eq_natCast]
      · have hdigf : isASCIIDigit ch = false := Bool.eq_false_iff.mpr hdig
        by_cases hdel : (ch == '/' || ch == '?' || ch == '#' ||
            (s.url.isSpecial && ch == '\\') || stateOverride.isSome) = true
        · cases hemp : s.buffer.isEmpty
          · cases hp : parsePortBuffer s.url.scheme s.buffer with
            | error e =>
                have he := parsePortBuffer_eq_error hp
                subst he
                reduce_with [h0, hdigf, hdel, hemp, hp]
                all_goals (try simp [hdigf, hdel, hemp, hp])
            | ok pv =>
                cases hso : stateOverride.isSome
                · have hdel' : (ch == '/' || ch == '?' || ch == '#' ||
                      (s.url.isSpecial && ch == '\\')) = true := by
                    cases hso' : stateOverride.isSome <;> simp_all
                  reduce_with [h0, hdigf, hdel, hdel', hemp, hp, hso, hst]
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  simp [hdigf, hdel, hdel', hemp, hp, hso, Int.ofNat_eq_natCast]
                · reduce_with [h0, hdigf, hdel, hemp, hp, hso, hst]
                  all_goals (try simp [hdigf, hdel, hemp, hp, hso])
          · cases hso : stateOverride.isSome
            · have hdel' : (ch == '/' || ch == '?' || ch == '#' ||
                  (s.url.isSpecial && ch == '\\')) = true := by
                cases hso' : stateOverride.isSome <;> simp_all
              reduce_with [h0, hdigf, hdel, hdel', hemp, hso]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [hdigf, hdel, hdel', hemp, hso, Int.ofNat_eq_natCast]
            · reduce_with [h0, hdigf, hdel, hemp, hso]
              all_goals (try simp [hdigf, hdel, hemp, hso])
        · have hdelf : (ch == '/' || ch == '?' || ch == '#' ||
              (s.url.isSpecial && ch == '\\') || stateOverride.isSome) = false :=
            Bool.eq_false_iff.mpr hdel
          reduce_with [h0, hdigf, hdelf]
          all_goals (try simp [hdigf, hdelf])

private theorem stepFileSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .file) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepFile cs base s).toFull s.url := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_12, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepFile
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : s.ptr ≥ cs.length := by
        have := List.getElem?_eq_none_iff.mp h0
        omega
      cases base with
      | none =>
          reduce_with [h0, decide_lt_false_of_none h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
      | some b =>
          by_cases hbf : b.scheme = "file"
          · reduce_with [h0, hbf, decide_lt_false_of_none h0]
            rw [finishSpec_normal_ge cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [StepOutcome.toFull, hbf]
          · have hbff : (b.scheme == "file") = false := beq_false_of_ne' hbf
            reduce_with [h0, hbff, decide_lt_false_of_none h0]
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [StepOutcome.toFull, hbff, Int.ofNat_eq_natCast]
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hsl : ch = '/'
      · subst hsl
        reduce_with [h0]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
      · have hslf : (ch == '/') = false := beq_false_of_ne' hsl
        by_cases hbsl : ch = '\\'
        · subst hbsl
          reduce_with [h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
        · have hbslf : (ch == '\\') = false := beq_false_of_ne' hbsl
          cases base with
          | none =>
              reduce_with [h0, hslf, hbslf]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              dsimp only; split <;> simp_all [StepOutcome.toFull, Int.ofNat_eq_natCast]
          | some b =>
              by_cases hbf : b.scheme = "file"
              · by_cases hq : ch = '?'
                · subst hq
                  reduce_with [h0, hbf]
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  simp [StepOutcome.toFull, hbf, Int.ofNat_eq_natCast]
                · have hqf : (ch == '?') = false := beq_false_of_ne' hq
                  by_cases hhash : ch = '#'
                  · subst hhash
                    reduce_with [h0, hbf]
                    rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                    simp [StepOutcome.toFull, hbf, Int.ofNat_eq_natCast]
                  · have hhf : (ch == '#') = false := beq_false_of_ne' hhash
                    by_cases hdrv : startsWithWindowsDriveLetterList (cs.drop s.ptr)
                    · reduce_with [h0, hslf, hbslf, hbf, hqf, hhf, hdrv,
                        decide_lt_true_of_some h0]
                      rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                      dsimp only; split <;> try simp_all [StepOutcome.toFull, hbf, hdrv, Int.ofNat_eq_natCast]
                      all_goals (try (split <;> simp_all [StepOutcome.toFull, hbf, hdrv, Int.ofNat_eq_natCast]))
                    · have hdrvf : startsWithWindowsDriveLetterList (cs.drop s.ptr) = false :=
                        Bool.eq_false_iff.mpr hdrv
                      reduce_with [h0, hslf, hbslf, hbf, hqf, hhf, hdrvf,
                        decide_lt_true_of_some h0]
                      rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                      dsimp only; split <;> try simp_all [StepOutcome.toFull, hbf, hdrvf, Int.ofNat_eq_natCast]
                      all_goals (try (split <;> simp_all [StepOutcome.toFull, hbf, hdrvf, Int.ofNat_eq_natCast]))
              · have hbff : (b.scheme == "file") = false := beq_false_of_ne' hbf
                reduce_with [h0, hslf, hbslf, hbff]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                dsimp only; split <;> simp_all [StepOutcome.toFull, hbff, Int.ofNat_eq_natCast]

private theorem stepFileSlashSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .fileSlash) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepFileSlash cs base s).toFull s.url := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_13, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepFileSlash
  cases h0 : cs[s.ptr]? with
  | none =>
      cases base with
      | none =>
          reduce_with [h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
      | some b =>
          by_cases hbf : b.scheme = "file"
          · by_cases hdrv : startsWithWindowsDriveLetterList (cs.drop s.ptr)
            · reduce_with [h0, hbf, hdrv]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [StepOutcome.toFull, hbf, hdrv, Int.ofNat_eq_natCast]
            · have hdrvf : startsWithWindowsDriveLetterList (cs.drop s.ptr) = false :=
                Bool.eq_false_iff.mpr hdrv
              cases hbpath : b.path with
              | «opaque» op =>
                  reduce_with [h0, hbf, hdrvf, hbpath]
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  simp [StepOutcome.toFull, hbf, hdrvf, hbpath, Int.ofNat_eq_natCast]
              | list segs =>
                  cases segs with
                  | nil =>
                      reduce_with [h0, hbf, hdrvf, hbpath]
                      rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                      simp [StepOutcome.toFull, hbf, hdrvf, hbpath, Int.ofNat_eq_natCast]
                  | cons p0 ps =>
                      by_cases hnorm : isNormalizedWindowsDriveLetter p0
                      · reduce_with [h0, hbf, hdrvf, hbpath, hnorm]
                        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                        simp [StepOutcome.toFull, hbf, hdrvf, hbpath, hnorm, Int.ofNat_eq_natCast]
                      · have hnormf : isNormalizedWindowsDriveLetter p0 = false :=
                          Bool.eq_false_iff.mpr hnorm
                        reduce_with [h0, hbf, hdrvf, hbpath, hnormf]
                        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                        simp [StepOutcome.toFull, hbf, hdrvf, hbpath, hnormf, Int.ofNat_eq_natCast]
          · have hbff : (b.scheme == "file") = false := beq_false_of_ne' hbf
            reduce_with [h0, hbff]
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [StepOutcome.toFull, hbff, Int.ofNat_eq_natCast]
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hsl : ch = '/'
      · subst hsl
        reduce_with [h0]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
      · have hslf : (ch == '/') = false := beq_false_of_ne' hsl
        by_cases hbsl : ch = '\\'
        · subst hbsl
          reduce_with [h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
        · have hbslf : (ch == '\\') = false := beq_false_of_ne' hbsl
          cases base with
          | none =>
              reduce_with [h0, hslf, hbslf]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              dsimp only; split <;> simp_all [StepOutcome.toFull, Int.ofNat_eq_natCast]
          | some b =>
              by_cases hbf : b.scheme = "file"
              · by_cases hdrv : startsWithWindowsDriveLetterList (cs.drop s.ptr)
                · reduce_with [h0, hslf, hbslf, hbf, hdrv]
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  dsimp only; split <;> simp_all [StepOutcome.toFull, hbf, hdrv, Int.ofNat_eq_natCast]
                · have hdrvf : startsWithWindowsDriveLetterList (cs.drop s.ptr) = false :=
                    Bool.eq_false_iff.mpr hdrv
                  cases hbpath : b.path with
                  | «opaque» op =>
                      reduce_with [h0, hslf, hbslf, hbf, hdrvf, hbpath]
                      rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                      dsimp only; split <;> simp_all [StepOutcome.toFull, hbf, hdrvf, hbpath, Int.ofNat_eq_natCast]
                  | list segs =>
                      cases segs with
                      | nil =>
                          reduce_with [h0, hslf, hbslf, hbf, hdrvf, hbpath]
                          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                          dsimp only; split <;> simp_all [StepOutcome.toFull, hbf, hdrvf, hbpath, Int.ofNat_eq_natCast]
                      | cons p0 ps =>
                          by_cases hnorm : isNormalizedWindowsDriveLetter p0
                          · reduce_with [h0, hslf, hbslf, hbf, hdrvf, hbpath, hnorm]
                            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                            dsimp only; split <;> simp_all [StepOutcome.toFull, hbf, hdrvf, hbpath, hnorm, Int.ofNat_eq_natCast]
                          · have hnormf : isNormalizedWindowsDriveLetter p0 = false :=
                              Bool.eq_false_iff.mpr hnorm
                            reduce_with [h0, hslf, hbslf, hbf, hdrvf, hbpath, hnormf]
                            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                            dsimp only; split <;> simp_all [StepOutcome.toFull, hbf, hdrvf, hbpath, hnormf, Int.ofNat_eq_natCast]
              · have hbff : (b.scheme == "file") = false := beq_false_of_ne' hbf
                reduce_with [h0, hslf, hbslf, hbff]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                dsimp only; split <;> simp_all [StepOutcome.toFull, hbff, Int.ofNat_eq_natCast]

private theorem stepFileHostSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .fileHost)
    (hfile : s.url.scheme = "file") :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      stepFileHostFull stateOverride hostFn uts cs s := by
  have hnsp : s.url.isSpecial = true := by
    simp [URLRecord.isSpecial, hfile, isSpecialScheme]
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_14, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepFileHostFull finishFileHostFull
  cases h0 : cs[s.ptr]? with
  | none =>
      by_cases hdriv : stateOverride.isNone && isWindowsDriveLetter (String.ofList s.buffer)
      · reduce_with [h0, hdriv]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [hdriv, Int.ofNat_eq_natCast]
      · have hdrivf : (stateOverride.isNone && isWindowsDriveLetter (String.ofList s.buffer)) = false :=
          Bool.eq_false_iff.mpr hdriv
        by_cases hemp : s.buffer.isEmpty
        · cases hso : stateOverride.isSome
          · reduce_with [h0, hdrivf, hemp, hso]
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [hdrivf, hemp, hso, Int.ofNat_eq_natCast]
          · reduce_with [h0, hdrivf, hemp, hso]
            all_goals (try simp [hdrivf, hemp, hso])
        · have hempf : s.buffer.isEmpty = false := Bool.eq_false_iff.mpr hemp
          cases hv : (hostFn uts (String.ofList s.buffer) false).value with
          | none =>
              reduce_with [h0, hdrivf, hempf, hnsp, hv]
              all_goals (try simp [hdrivf, hempf, hnsp, hv])
          | some h =>
              by_cases hloc : h = .domain "localhost"
              · subst hloc
                cases hso : stateOverride.isSome
                · reduce_with [h0, hdrivf, hempf, hnsp, hv, hso]
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  simp [hdrivf, hempf, hnsp, hv, hso, Int.ofNat_eq_natCast]
                · reduce_with [h0, hdrivf, hempf, hnsp, hv, hso]
                  all_goals (try simp [hdrivf, hempf, hnsp, hv, hso])
              · have hlocf : (h == .domain "localhost") = false := beq_false_of_ne' hloc
                have hm : (match h with | .domain "localhost" => .empty | _ => h) = h := by
                  cases h with | domain d => simp_all | _ => rfl
                cases hso : stateOverride.isSome
                · reduce_with [h0, hdrivf, hempf, hnsp, hv, hlocf, hso]
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  simp [hdrivf, hempf, hnsp, hv, hso, hm, Int.ofNat_eq_natCast]
                · reduce_with [h0, hdrivf, hempf, hnsp, hv, hlocf, hso]
                  all_goals (try simp [hdrivf, hempf, hnsp, hv, hso, hm])
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hdel : (ch == '/' || ch == '\\' || ch == '?' || ch == '#') = true
      · by_cases hdriv : stateOverride.isNone && isWindowsDriveLetter (String.ofList s.buffer)
        · reduce_with [h0, hdel, hdriv]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [hdel, hdriv, Int.ofNat_eq_natCast]
        · have hdrivf : (stateOverride.isNone && isWindowsDriveLetter (String.ofList s.buffer)) = false :=
            Bool.eq_false_iff.mpr hdriv
          by_cases hemp : s.buffer.isEmpty
          · cases hso : stateOverride.isSome
            · reduce_with [h0, hdel, hdrivf, hemp, hso]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [hdel, hdrivf, hemp, hso, Int.ofNat_eq_natCast]
            · reduce_with [h0, hdel, hdrivf, hemp, hso]
              all_goals (try simp [hdel, hdrivf, hemp, hso])
          · have hempf : s.buffer.isEmpty = false := Bool.eq_false_iff.mpr hemp
            cases hv : (hostFn uts (String.ofList s.buffer) false).value with
            | none =>
                reduce_with [h0, hdel, hdrivf, hempf, hnsp, hv]
                all_goals (try simp [hdel, hdrivf, hempf, hnsp, hv])
            | some h =>
                by_cases hloc : h = .domain "localhost"
                · subst hloc
                  cases hso : stateOverride.isSome
                  · reduce_with [h0, hdel, hdrivf, hempf, hnsp, hv, hso]
                    rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                    simp [hdel, hdrivf, hempf, hnsp, hv, hso, Int.ofNat_eq_natCast]
                  · reduce_with [h0, hdel, hdrivf, hempf, hnsp, hv, hso]
                    all_goals (try simp [hdel, hdrivf, hempf, hnsp, hv, hso])
                · have hlocf : (h == .domain "localhost") = false := beq_false_of_ne' hloc
                  have hm : (match h with | .domain "localhost" => .empty | _ => h) = h := by
                    cases h with | domain d => simp_all | _ => rfl
                  cases hso : stateOverride.isSome
                  · reduce_with [h0, hdel, hdrivf, hempf, hnsp, hv, hlocf, hso]
                    rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                    simp [hdel, hdrivf, hempf, hnsp, hv, hso, hm, Int.ofNat_eq_natCast]
                  · reduce_with [h0, hdel, hdrivf, hempf, hnsp, hv, hlocf, hso]
                    all_goals (try simp [hdel, hdrivf, hempf, hnsp, hv, hso, hm])
      · have hdelf : (ch == '/' || ch == '\\' || ch == '?' || ch == '#') = false :=
          Bool.eq_false_iff.mpr hdel
        reduce_with [h0, hdelf]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [hdelf, Int.ofNat_eq_natCast]

private theorem stepPathStartSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .pathStart) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      stepPathStartFull stateOverride cs s := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_15, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepPathStartFull
  by_cases hsp : s.url.isSpecial
  · cases h0 : cs[s.ptr]? with
    | none =>
        reduce_with [hsp, h0, decide_lt_false_of_none h0, decide_ge_true_of_none h0]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [hsp, Int.ofNat_eq_natCast]
    | some ch =>
        have hlt := getElem?_some_lt' h0
        by_cases hsl : ch = '/'
        · subst hsl
          reduce_with [hsp, h0, decide_lt_true_of_some h0, decide_ge_false_of_some h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [hsp, Int.ofNat_eq_natCast]
        · by_cases hbsl : ch = '\\'
          · subst hbsl
            reduce_with [hsp, h0, decide_lt_true_of_some h0, decide_ge_false_of_some h0]
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [hsp, Int.ofNat_eq_natCast]
          · have hslne : (ch != '/') = true := by simp [bne, beq_false_of_ne' hsl]
            have hbslne : (ch != '\\') = true := by simp [bne, beq_false_of_ne' hbsl]
            have hslf : (ch == '/') = false := beq_false_of_ne' hsl
            have hbslf : (ch == '\\') = false := beq_false_of_ne' hbsl
            reduce_with [hsp, h0, hslne, hbslne, hslf, hbslf,
              decide_lt_true_of_some h0, decide_ge_false_of_some h0]
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            dsimp only; split <;> simp_all [hsp, hslf, hbslf, Int.ofNat_eq_natCast]
  · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
    cases h0 : cs[s.ptr]? with
    | none =>
        have hge : s.ptr ≥ cs.length := by
          have := List.getElem?_eq_none_iff.mp h0
          omega
        by_cases hcond : stateOverride.isSome && s.url.host.isNone
        · reduce_with [hspf, h0, hcond, decide_lt_false_of_none h0, decide_ge_true_of_none h0]
          rw [finishSpec_normal_ge cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          all_goals (try simp [hspf, hcond])
        · have hcondf : (stateOverride.isSome && s.url.host.isNone) = false :=
            Bool.eq_false_iff.mpr hcond
          reduce_with [hspf, h0, hcondf, decide_lt_false_of_none h0, decide_ge_true_of_none h0]
          rw [finishSpec_normal_ge cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          all_goals (try simp [hspf, hcondf])
    | some ch =>
        have hlt := getElem?_some_lt' h0
        by_cases hq : (stateOverride.isNone && (ch == '?')) = true
        · have hqo : stateOverride.isNone = true ∧ ch = '?' := by
            rcases Bool.and_eq_true _ _ |>.mp hq with ⟨a, b⟩
            exact ⟨a, eq_of_beq b⟩
          rcases hqo with ⟨hq1, hq2⟩
          subst hq2
          reduce_with [hspf, h0, hq1, decide_lt_true_of_some h0, decide_ge_false_of_some h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [hspf, hq1, Int.ofNat_eq_natCast]
        · have hqf : (stateOverride.isNone && (ch == '?')) = false := Bool.eq_false_iff.mpr hq
          by_cases hhash : (stateOverride.isNone && (ch == '#')) = true
          · have hho : stateOverride.isNone = true ∧ ch = '#' := by
              rcases Bool.and_eq_true _ _ |>.mp hhash with ⟨a, b⟩
              exact ⟨a, eq_of_beq b⟩
            rcases hho with ⟨hh1, hh2⟩
            subst hh2
            reduce_with [hspf, h0, hqf, hh1, decide_lt_true_of_some h0, decide_ge_false_of_some h0]
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [hspf, hqf, hh1, Int.ofNat_eq_natCast]
          · have hhf : (stateOverride.isNone && (ch == '#')) = false := Bool.eq_false_iff.mpr hhash
            by_cases hsl : ch = '/'
            · subst hsl
              reduce_with [hspf, h0, hqf, hhf, hlt, decide_lt_true_of_some h0, decide_ge_false_of_some h0]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [hspf, hqf, hhf, Int.ofNat_eq_natCast]
            · have hslne : (ch != '/') = true := by simp [bne, beq_false_of_ne' hsl]
              have hslf : (ch == '/') = false := beq_false_of_ne' hsl
              reduce_with [hspf, h0, hqf, hhf, hlt, hslne,
                decide_lt_true_of_some h0, decide_ge_false_of_some h0]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [hspf, hqf, hhf, hslf, Int.ofNat_eq_natCast]

local macro "solve_path_del" cs:term "," s:term "," "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    by_cases hdd : isDoubleDotSegment (String.ofList ($s).buffer)
    · reduce_with [hdd, $extra,*]
      rw [finishSpec_normal_lt $cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
      simp [hdd, Int.ofNat_eq_natCast, $extra,*]
    · have hddf : isDoubleDotSegment (String.ofList ($s).buffer) = false := Bool.eq_false_iff.mpr hdd
      by_cases hsd : isSingleDotSegment (String.ofList ($s).buffer)
      · reduce_with [hddf, hsd, $extra,*]
        rw [finishSpec_normal_lt $cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [hddf, hsd, Int.ofNat_eq_natCast, $extra,*]
      · have hsdf : isSingleDotSegment (String.ofList ($s).buffer) = false := Bool.eq_false_iff.mpr hsd
        by_cases hdrv : ($s).url.scheme == "file" && ($s).url.path == .list [] &&
            isWindowsDriveLetter (String.ofList ($s).buffer)
        · reduce_with [hddf, hsdf, hdrv, $extra,*]
          rw [finishSpec_normal_lt $cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [hddf, hsdf, hdrv, Int.ofNat_eq_natCast, $extra,*]
        · have hdrvf : (($s).url.scheme == "file" && ($s).url.path == .list [] &&
              isWindowsDriveLetter (String.ofList ($s).buffer)) = false := Bool.eq_false_iff.mpr hdrv
          reduce_with [hddf, hsdf, hdrvf, $extra,*]
          rw [finishSpec_normal_lt $cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [hddf, hsdf, hdrvf, Int.ofNat_eq_natCast, $extra,*]))

private theorem stepPathSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (_hptr : s.ptr ≤ cs.length) (hst : s.state = .path) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      stepPathFull stateOverride cs s := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_16, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepPathFull applyPathSegment
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : s.ptr ≥ cs.length := by
        have := List.getElem?_eq_none_iff.mp h0
        omega
      by_cases hdd : isDoubleDotSegment (String.ofList s.buffer)
      · reduce_with [h0, hdd, decide_ge_true_of_none h0]
        rw [finishSpec_normal_ge cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [hdd]
      · have hddf : isDoubleDotSegment (String.ofList s.buffer) = false :=
          Bool.eq_false_iff.mpr hdd
        by_cases hsd : isSingleDotSegment (String.ofList s.buffer)
        · reduce_with [h0, hddf, hsd, decide_ge_true_of_none h0]
          rw [finishSpec_normal_ge cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [hddf, hsd]
        · have hsdf : isSingleDotSegment (String.ofList s.buffer) = false :=
            Bool.eq_false_iff.mpr hsd
          by_cases hdrv : s.url.scheme == "file" && s.url.path == .list [] &&
              isWindowsDriveLetter (String.ofList s.buffer)
          · reduce_with [h0, hddf, hsdf, hdrv, decide_ge_true_of_none h0]
            rw [finishSpec_normal_ge cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [hddf, hsdf, hdrv]
          · have hdrvf : (s.url.scheme == "file" && s.url.path == .list [] &&
                isWindowsDriveLetter (String.ofList s.buffer)) = false :=
              Bool.eq_false_iff.mpr hdrv
            reduce_with [h0, hddf, hsdf, hdrvf, decide_ge_true_of_none h0]
            rw [finishSpec_normal_ge cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [hddf, hsdf, hdrvf]
  | some ch =>
      have hlt := getElem?_some_lt' h0
      have hge_f := decide_ge_false_of_some h0
      by_cases hdel : (ch == '/' || (s.url.isSpecial && ch == '\\') ||
          (stateOverride.isNone && (ch == '?' || ch == '#'))) = true
      · have hcases : (ch = '\\' ∧ s.url.isSpecial = true) ∨ ch = '/' ∨
            (ch = '?' ∧ stateOverride.isNone = true) ∨
            (ch = '#' ∧ stateOverride.isNone = true) := by
          rcases Bool.or_eq_true _ _ |>.mp hdel with h1 | h2
          · rcases Bool.or_eq_true _ _ |>.mp h1 with hsl | hbsl
            · exact Or.inr (Or.inl (eq_of_beq hsl))
            · have ⟨a, b⟩ := Bool.and_eq_true _ _ |>.mp hbsl
              exact Or.inl ⟨eq_of_beq b, a⟩
          · have ⟨hsov, hqh⟩ := Bool.and_eq_true _ _ |>.mp h2
            rcases Bool.or_eq_true _ _ |>.mp hqh with hq | hh
            · exact Or.inr (Or.inr (Or.inl ⟨eq_of_beq hq, hsov⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨eq_of_beq hh, hsov⟩))
        rcases hcases with ⟨rfl, hsp⟩ | rfl | ⟨rfl, hsov⟩ | ⟨rfl, hsov⟩
        · solve_path_del cs, s, [h0, hge_f, hsp]
        · solve_path_del cs, s, [h0, hge_f]
        · solve_path_del cs, s, [h0, hge_f, hsov]
        · solve_path_del cs, s, [h0, hge_f, hsov]
      · have hdelf : (ch == '/' || (s.url.isSpecial && ch == '\\') ||
            (stateOverride.isNone && (ch == '?' || ch == '#'))) = false :=
          Bool.eq_false_iff.mpr hdel
        have hdel_spec : (((ch == '/') || (s.url.isSpecial && (ch == '\\'))) ||
            (stateOverride.isNone && (ch == '?' || ch == '#'))) = false := by
          rcases Bool.or_eq_false_iff.mp hdelf with ⟨h1, h2⟩
          simp [h1, h2]
        unfold validateURLUnitAt
        by_cases h1 : (!isURLCodePoint ch && ch != '%') = true
        · have h2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := by
            rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨_, hne⟩
            cases hp : ch == '%' <;> simp_all
          reduce_with [h0, hdel_spec, h1, h2, decide_ge_false_of_some h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [hdelf, h1, Int.ofNat_eq_natCast]
        · have h1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr h1
          by_cases h2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true
          · reduce_with [h0, hdel_spec, h1f, h2, decide_ge_false_of_some h0]
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [hdelf, h1f, h2, Int.ofNat_eq_natCast]
          · have h2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr h2
            reduce_with [h0, hdel_spec, h1f, h2f, decide_ge_false_of_some h0]
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [hdelf, h1f, h2f, Int.ofNat_eq_natCast]

private theorem stepOpaquePathSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (_hptr : s.ptr ≤ cs.length) (hst : s.state = .opaquePath) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepOpaquePath cs s).toFull s.url := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_17, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepOpaquePath validateURLUnitAt
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : s.ptr ≥ cs.length := by
        have := List.getElem?_eq_none_iff.mp h0
        omega
      reduce_with [h0, decide_lt_false_of_none h0]
      rw [finishSpec_normal_ge cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
      simp [StepOutcome.toFull]
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hq : ch = '?'
      · subst hq
        reduce_with [h0, decide_lt_true_of_some h0]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
      · have hqf : (ch == '?') = false := beq_false_of_ne' hq
        by_cases hhash : ch = '#'
        · subst hhash
          reduce_with [h0, decide_lt_true_of_some h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, Int.ofNat_eq_natCast]
        · have hhf : (ch == '#') = false := beq_false_of_ne' hhash
          by_cases hsp : ch = ' '
          · subst hsp
            cases h1 : cs[s.ptr + 1]? with
            | none =>
                reduce_with [h0, h1, decide_lt_true_of_some h0]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                simp [StepOutcome.toFull, String.singleton, Int.ofNat_eq_natCast]
            | some c1 =>
                by_cases h1del : c1 == '?' || c1 == '#'
                · reduce_with [h0, h1, h1del, decide_lt_true_of_some h0]
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  simp [StepOutcome.toFull, h1del, Int.ofNat_eq_natCast]
                · have h1delf : (c1 == '?' || c1 == '#') = false := Bool.eq_false_iff.mpr h1del
                  reduce_with [h0, h1, h1delf, decide_lt_true_of_some h0]
                  rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                  simp [StepOutcome.toFull, h1delf, String.singleton, Int.ofNat_eq_natCast]
          · have hspf : (ch == ' ') = false := beq_false_of_ne' hsp
            by_cases h1 : (!isURLCodePoint ch && ch != '%') = true
            · have h2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := by
                rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨_, hne⟩
                cases hp : ch == '%' <;> simp_all
              reduce_with [h0, hqf, hhf, hspf, hlt, h1, h2, decide_lt_true_of_some h0]
              rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [StepOutcome.toFull, h1, Int.ofNat_eq_natCast]
            · have h1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr h1
              by_cases h2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true
              · reduce_with [h0, hqf, hhf, hspf, hlt, h1f, h2, decide_lt_true_of_some h0]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                simp [StepOutcome.toFull, h1f, h2, Int.ofNat_eq_natCast]
              · have h2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr h2
                reduce_with [h0, hqf, hhf, hspf, hlt, h1f, h2f, decide_lt_true_of_some h0]
                rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
                simp [StepOutcome.toFull, h1f, h2f, Int.ofNat_eq_natCast]

private theorem stepQuerySpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (_hptr : s.ptr ≤ cs.length) (hst : s.state = .query) :
    urlStepFullSpec stateOverride hostFn uts utf8QueryEncoder enc cs base s =
      stepQueryFull stateOverride enc cs s := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_18, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepQueryFull validateURLUnitAt
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : s.ptr ≥ cs.length := by
        have := List.getElem?_eq_none_iff.mp h0
        omega
      reduce_with [h0, decide_lt_false_of_none h0, decide_ge_true_of_none h0]
      rw [finishSpec_normal_ge cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
      all_goals (try simp)
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases hcond : stateOverride.isNone && ch == '#'
      · have hc : stateOverride.isNone = true ∧ ch = '#' := by
          rcases Bool.and_eq_true _ _ |>.mp hcond with ⟨a, b⟩
          exact ⟨a, eq_of_beq b⟩
        rcases hc with ⟨hc1, hc2⟩
        subst hc2
        reduce_with [h0, hc1, decide_lt_true_of_some h0, decide_ge_false_of_some h0]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [hc1, Int.ofNat_eq_natCast]
      · have hcondf : (stateOverride.isNone && ch == '#') = false := Bool.eq_false_iff.mpr hcond
        by_cases h1 : (!isURLCodePoint ch && ch != '%') = true
        · have h2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := by
            rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨_, hne⟩
            cases hp : ch == '%' <;> simp_all
          reduce_with [h0, hcondf, hlt, h1, h2,
            decide_lt_true_of_some h0, decide_ge_false_of_some h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [hcondf, h1, Int.ofNat_eq_natCast]
        · have h1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr h1
          by_cases h2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true
          · reduce_with [h0, hcondf, hlt, h1f, h2,
              decide_lt_true_of_some h0, decide_ge_false_of_some h0]
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [hcondf, h1f, h2, Int.ofNat_eq_natCast]
          · have h2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr h2
            reduce_with [h0, hcondf, hlt, h1f, h2f,
              decide_lt_true_of_some h0, decide_ge_false_of_some h0]
            rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
            simp [hcondf, h1f, h2f, Int.ofNat_eq_natCast]

private theorem stepFragmentSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (_hptr : s.ptr ≤ cs.length) (hst : s.state = .fragment) :
    urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s =
      (stepFragment cs s).toFull s.url := by
  rw [urlStepFullSpec_eq_finishSpec]
  simp only [hst, urlStateSpecOf_19, urlParserStatesSpec, List.getElem_cons_succ,
    List.getElem_cons_zero]
  unfold stepFragment validateURLUnitAt
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : s.ptr ≥ cs.length := by
        have := List.getElem?_eq_none_iff.mp h0
        omega
      reduce_with [h0, decide_lt_false_of_none h0]
      rw [finishSpec_normal_ge cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
      simp [StepOutcome.toFull]
  | some ch =>
      have hlt := getElem?_some_lt' h0
      by_cases h1 : (!isURLCodePoint ch && ch != '%') = true
      · have h2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := by
          rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨_, hne⟩
          cases hp : ch == '%' <;> simp_all
        reduce_with [h0, hlt, h1, h2, decide_lt_true_of_some h0]
        rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
        simp [StepOutcome.toFull, h1, Int.ofNat_eq_natCast]
      · have h1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true
        · reduce_with [h0, hlt, h1f, h2, decide_lt_true_of_some h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, h1f, h2, Int.ofNat_eq_natCast]
        · have h2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr h2
          reduce_with [h0, hlt, h1f, h2f, decide_lt_true_of_some h0]
          rw [finishSpec_normal_lt cs _ (by simp [Int.ofNat_eq_natCast]; omega)]
          simp [StepOutcome.toFull, h1f, h2f, Int.ofNat_eq_natCast]

end StateStepProofs

/-- Single-step AST equivalence: for any valid state `s`, `urlStepFullSpec` equals `urlStepFull`. -/
theorem urlStepFullSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hv : ValidBridgeState stateOverride base cs s) :
    urlStepFullSpec stateOverride hostFn uts utf8QueryEncoder enc cs base s =
      urlStepFull stateOverride hostFn uts enc cs base s := by
  rcases hv with ⟨hptr, hrel, hfile, hns, _⟩
  cases hst : s.state <;> simp only [urlStepFull, hst]
  · exact stepSchemeStartSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepSchemeSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepNoSchemeSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
      (hns hst).2
  · exact stepSpecialRelativeOrAuthoritySpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepPathOrAuthoritySpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepRelativeSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
      (hrel (Or.inr (Or.inl hst)))
  · exact stepRelativeSlashSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
      (hrel (Or.inr (Or.inr hst)))
  · exact stepSpecialAuthoritySlashesSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepSpecialAuthorityIgnoreSlashesSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepAuthoritySpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepHostSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr (Or.inl hst)
  · exact stepHostSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr (Or.inr hst)
  · exact stepPortSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepFileSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepFileSlashSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepFileHostSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
      (hfile (Or.inr hst))
  · exact stepPathStartSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepPathSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepOpaquePathSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst
  · exact stepQuerySpec_eq stateOverride hostFn uts enc cs base s hptr hst
  · exact stepFragmentSpec_eq stateOverride hostFn uts utf8QueryEncoder enc cs base s hptr hst

private theorem validBridgeState_of_state_ne {stateOverride : Option ParserState}
    {base : Option URLRecord} {cs : List Char} {s' : URLMachineState}
    (hptr : s'.ptr ≤ cs.length)
    (hne : s'.state ≠ .schemeStart ∧ s'.state ≠ .scheme ∧ s'.state ≠ .noScheme ∧
      s'.state ≠ .specialRelativeOrAuthority ∧ s'.state ≠ .relative ∧
      s'.state ≠ .relativeSlash ∧ s'.state ≠ .fileSlash ∧ s'.state ≠ .fileHost) :
    ValidBridgeState stateOverride base cs s' :=
  ⟨hptr,
    fun h => by rcases h with h | h | h <;> simp_all,
    fun h => by rcases h with h | h <;> simp_all,
    fun h => by exact False.elim (hne.2.2.1 h),
    fun _ h => by rcases h with h | h <;> simp_all⟩

private theorem stepHostFull_next_state (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s s' : URLMachineState)
    (hstep : stepHostFull stateOverride hostFn uts cs s = .next s') :
    (s'.state = .fileHost ∧ s'.url.scheme = "file") ∨
      s'.state = .port ∨ s'.state = .pathStart ∨ (s'.state = s.state ∧ s'.url = s.url) := by
  have hfin : finishHostFull stateOverride hostFn uts s = .next s' → s'.state = .pathStart := by
    intro hf
    unfold finishHostFull at hf
    by_cases h1 : s.url.isSpecial && s.buffer.isEmpty
    · simp only [h1, ↓reduceIte] at hf; cases hf
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hf
      by_cases h2 : stateOverride.isSome && s.buffer.isEmpty && (s.url.includesCredentials || s.url.port.isSome)
      · simp only [h2, ↓reduceIte] at hf; cases hf
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hf
        cases hval : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
        | none => simp only [hval] at hf; cases hf
        | some h =>
            simp only [hval] at hf
            cases hso : stateOverride.isSome with
            | true => simp only [hso, ↓reduceIte] at hf; cases hf
            | false =>
                simp only [hso, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hf
                subst hf; rfl
  unfold stepHostFull at hstep
  by_cases hc : stateOverride.isSome && s.url.scheme == "file"
  · simp only [hc, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
    subst hstep
    exact Or.inl ⟨rfl, eq_of_beq (Bool.and_eq_true _ _ |>.mp hc).2⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep
    cases h0 : cs[s.ptr]? with
    | none => simp only [h0] at hstep; exact Or.inr (Or.inr (Or.inl (hfin hstep)))
    | some ch =>
        simp only [h0] at hstep
        by_cases hcol : ch == ':' && !s.insideBrackets
        · simp only [hcol, ↓reduceIte] at hstep
          by_cases he : s.buffer.isEmpty
          · simp only [he, ↓reduceIte] at hstep; cases hstep
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hov : stateOverride == some .hostname
            · simp only [hov, ↓reduceIte] at hstep; cases hstep
            · simp only [hov, Bool.false_eq_true, ↓reduceIte] at hstep
              cases hval : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
              | none => simp only [hval] at hstep; cases hstep
              | some h =>
                  simp only [hval, FullStepOutcome.next.injEq] at hstep
                  subst hstep; exact Or.inr (Or.inl rfl)
        · simp only [hcol, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hd : ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')
          · simp only [hd, ↓reduceIte] at hstep; exact Or.inr (Or.inr (Or.inl (hfin hstep)))
          · simp only [hd, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
            subst hstep; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem stepPortFull_next_state (stateOverride : Option ParserState)
    (cs : List Char) (s s' : URLMachineState)
    (hstep : stepPortFull stateOverride cs s = .next s') :
    (s'.state = s.state ∧ s'.url = s.url) ∨ s'.state = .pathStart := by
  have hfin : finishPortFull stateOverride s = .next s' → s'.state = .pathStart := by
    intro hf
    unfold finishPortFull at hf
    by_cases h1 : !s.buffer.isEmpty
    · simp only [h1, ↓reduceIte] at hf
      cases hp : parsePortBuffer s.url.scheme s.buffer with
      | error e => simp only [hp] at hf; cases hf
      | ok p =>
          simp only [hp] at hf
          cases hso : stateOverride.isSome with
          | true => simp only [hso, ↓reduceIte] at hf; cases hf
          | false =>
              simp only [hso, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hf
              subst hf; rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hf
      cases hso : stateOverride.isSome with
      | true => simp only [hso, ↓reduceIte] at hf; cases hf
      | false =>
          simp only [hso, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hf
          subst hf; rfl
  unfold stepPortFull at hstep
  cases h0 : cs[s.ptr]? with
  | none => simp only [h0] at hstep; exact Or.inr (hfin hstep)
  | some ch =>
      simp only [h0] at hstep
      by_cases hd : isASCIIDigit ch
      · simp only [hd, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
        subst hstep; exact Or.inl ⟨rfl, rfl⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hdl : ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') || stateOverride.isSome
        · simp only [hdl, ↓reduceIte] at hstep; exact Or.inr (hfin hstep)
        · simp only [hdl, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep

private theorem stepFileHostFull_next_state (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s s' : URLMachineState)
    (hstep : stepFileHostFull stateOverride hostFn uts cs s = .next s') :
    (s'.state = s.state ∧ s'.url = s.url) ∨ s'.state = .path ∨ s'.state = .pathStart := by
  have hfin : finishFileHostFull stateOverride hostFn uts s = .next s' →
      s'.state = .path ∨ s'.state = .pathStart := by
    intro hf
    unfold finishFileHostFull at hf
    by_cases h1 : stateOverride.isNone && isWindowsDriveLetter (String.ofList s.buffer)
    · simp only [h1, ↓reduceIte, FullStepOutcome.next.injEq] at hf; subst hf; exact Or.inl rfl
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hf
      by_cases h2 : s.buffer.isEmpty
      · simp only [h2, ↓reduceIte] at hf
        cases hso : stateOverride.isSome with
        | true => simp only [hso, ↓reduceIte] at hf; cases hf
        | false =>
            simp only [hso, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hf
            subst hf; exact Or.inr rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hf
        cases hval : (hostFn uts (String.ofList s.buffer) false).value with
        | none => simp only [hval] at hf; cases hf
        | some h =>
            simp only [hval] at hf
            cases hso : stateOverride.isSome with
            | true => simp only [hso, ↓reduceIte] at hf; cases hf
            | false =>
                simp only [hso, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hf
                subst hf; exact Or.inr rfl
  unfold stepFileHostFull at hstep
  cases h0 : cs[s.ptr]? with
  | none => simp only [h0] at hstep; exact Or.inr (hfin hstep)
  | some ch =>
      simp only [h0] at hstep
      by_cases hd : ch == '/' || ch == '\\' || ch == '?' || ch == '#'
      · simp only [hd, ↓reduceIte] at hstep; exact Or.inr (hfin hstep)
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
        subst hstep; exact Or.inl ⟨rfl, rfl⟩

private theorem stepPathStartFull_next_state (stateOverride : Option ParserState)
    (cs : List Char) (s s' : URLMachineState)
    (hstep : stepPathStartFull stateOverride cs s = .next s') :
    s'.state = .path ∨ s'.state = .query ∨ s'.state = .fragment := by
  unfold stepPathStartFull at hstep
  by_cases hsp : s.url.isSpecial
  · simp only [hsp, ↓reduceIte] at hstep
    split at hstep <;> cases hstep <;> exact Or.inl rfl
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hstep
    cases h0 : cs[s.ptr]? with
    | none => simp only [h0] at hstep; cases hstep
    | some ch =>
        simp only [h0] at hstep
        by_cases h1 : stateOverride.isNone && ch == '?'
        · simp only [h1, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
          subst hstep; exact Or.inr (Or.inl rfl)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases h2 : stateOverride.isNone && ch == '#'
          · simp only [h2, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
            subst hstep; exact Or.inr (Or.inr rfl)
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases h3 : ch == '/'
            · simp only [h3, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
              subst hstep; exact Or.inl rfl
            · simp only [h3, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
              subst hstep; exact Or.inl rfl

private theorem stepPathFull_next_state (stateOverride : Option ParserState)
    (cs : List Char) (s s' : URLMachineState)
    (hstep : stepPathFull stateOverride cs s = .next s') :
    s'.state = s.state ∨ s'.state = .query ∨ s'.state = .fragment := by
  unfold stepPathFull at hstep
  cases h0 : cs[s.ptr]? with
  | none => simp only [h0] at hstep; cases hstep
  | some ch =>
      simp only [h0] at hstep
      by_cases hd : ch == '/' || (s.url.isSpecial && ch == '\\') ||
          (stateOverride.isNone && (ch == '?' || ch == '#'))
      · simp only [hd, ↓reduceIte] at hstep
        by_cases hq : ch == '?'
        · simp only [hq, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
          subst hstep; exact Or.inr (Or.inl rfl)
        · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hh : ch == '#'
          · simp only [hh, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
            subst hstep; exact Or.inr (Or.inr rfl)
          · simp only [hh, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
            subst hstep; exact Or.inl rfl
      · simp only [hd, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
        subst hstep; exact Or.inl rfl

private theorem stepQueryFull_next_state (stateOverride : Option ParserState)
    (enc : QueryEncoder) (cs : List Char) (s s' : URLMachineState)
    (hstep : stepQueryFull stateOverride enc cs s = .next s') :
    s'.state = s.state ∨ s'.state = .fragment := by
  unfold stepQueryFull at hstep
  cases h0 : cs[s.ptr]? with
  | none => simp only [h0] at hstep; cases hstep
  | some ch =>
      simp only [h0] at hstep
      by_cases hq : stateOverride.isNone && ch == '#'
      · simp only [hq, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
        subst hstep; exact Or.inr rfl
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
        subst hstep; exact Or.inl rfl

private theorem validBridgeState_next (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s s' : URLMachineState)
    (hv : ValidBridgeState stateOverride base cs s)
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .next s') :
    ValidBridgeState stateOverride base cs s' := by
  have hdec := urlStepFull_next_decreases stateOverride hostFn uts enc cs base s s' hv.1 hstep
  rcases hv with ⟨_, hrel, hfile, _, hnone⟩
  cases hst : s.state <;> simp only [urlStepFull, hst] at hstep
  · -- .schemeStart
    unfold stepSchemeStartFull at hstep
    cases h0 : cs[s.ptr]? with
    | none =>
        simp only [h0] at hstep
        by_cases hisn : stateOverride.isNone
        · simp only [hisn, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
          subst hstep
          have hso : stateOverride = none := by cases stateOverride <;> simp_all
          exact ⟨hdec.1, by simp, by simp, fun _ => ⟨hso, hnone hso (Or.inl hst)⟩, by simp⟩
        · simp only [hisn, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
    | some ch =>
        simp only [h0] at hstep
        by_cases ha : isASCIIAlpha ch
        · simp only [ha, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
          subst hstep
          exact ⟨hdec.1, by simp, by simp, by simp, fun hso _ => hnone hso (Or.inl hst)⟩
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hisn : stateOverride.isNone
          · simp only [hisn, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
            subst hstep
            have hso : stateOverride = none := by cases stateOverride <;> simp_all
            exact ⟨hdec.1, by simp, by simp, fun _ => ⟨hso, hnone hso (Or.inl hst)⟩, by simp⟩
          · simp only [hisn, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  · -- .scheme
    unfold stepSchemeFull at hstep
    cases h0 : cs[s.ptr]? with
    | none =>
        simp only [h0] at hstep
        by_cases hisn : stateOverride.isNone
        · simp only [hisn, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
          subst hstep
          have hso : stateOverride = none := by cases stateOverride <;> simp_all
          exact ⟨hdec.1, by simp, by simp, fun _ => ⟨hso, hnone hso (Or.inr hst)⟩, by simp⟩
        · simp only [hisn, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
    | some ch =>
        simp only [h0] at hstep
        by_cases hc : isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.'
        · simp only [hc, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
          subst hstep
          exact ⟨hdec.1, by simp [hst], by simp [hst], by simp [hst],
            fun hso _ => hnone hso (Or.inr hst)⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hcol : ch == ':'
          · simp only [hcol, ↓reduceIte] at hstep
            by_cases hso_some : stateOverride.isSome
            · simp only [hso_some, ↓reduceIte] at hstep
              split at hstep <;> cases hstep
            · simp only [hso_some, Bool.false_eq_true, ↓reduceIte] at hstep
              by_cases hf : String.ofList s.buffer == "file"
              · simp only [hf, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
                subst hstep; exact validBridgeState_of_state_ne hdec.1 (by simp)
              · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hstep
                by_cases hsp : ({ s.url with scheme := String.ofList s.buffer } : URLRecord).isSpecial
                · simp only [hsp, ↓reduceIte] at hstep
                  cases base with
                  | none =>
                      simp only [FullStepOutcome.next.injEq] at hstep
                      subst hstep; exact validBridgeState_of_state_ne hdec.1 (by simp)
                  | some b =>
                      dsimp only at hstep
                      cases hbeq : b.scheme == String.ofList s.buffer <;>
                        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hstep <;>
                        subst hstep
                      · exact validBridgeState_of_state_ne hdec.1 (by simp)
                      · exact ⟨hdec.1, fun _ => rfl, by simp, by simp, by simp⟩
                · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hstep
                  by_cases hsl : cs[s.ptr + 1]? == some '/'
                  · simp only [hsl, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
                    subst hstep; exact validBridgeState_of_state_ne hdec.1 (by simp)
                  · simp only [hsl, Bool.false_eq_true, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
                    subst hstep; exact validBridgeState_of_state_ne hdec.1 (by simp)
          · simp only [hcol, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hisn : stateOverride.isNone
            · simp only [hisn, ↓reduceIte, FullStepOutcome.next.injEq] at hstep
              subst hstep
              have hso : stateOverride = none := by cases stateOverride <;> simp_all
              exact ⟨hdec.1, by simp, by simp, fun _ => ⟨hso, hnone hso (Or.inr hst)⟩, by simp⟩
            · simp only [hisn, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  · -- .noScheme
    have hsub := toFull_eq_next hstep
    unfold stepNoScheme at hsub
    cases base with
    | none => simp only at hsub; cases hsub
    | some b =>
        dsimp only at hsub
        by_cases hop : b.opaquePath
        · simp only [hop, ↓reduceIte] at hsub
          split at hsub <;> cases hsub
          exact validBridgeState_of_state_ne hdec.1 (by simp)
        · simp only [hop, Bool.false_eq_true, ↓reduceIte] at hsub
          by_cases hnf : b.scheme != "file"
          · simp only [hnf, ↓reduceIte, StepOutcome.next.injEq] at hsub
            subst hsub; exact ⟨hdec.1, fun _ => rfl, by simp, by simp, by simp⟩
          · simp only [hnf, Bool.false_eq_true, ↓reduceIte, StepOutcome.next.injEq] at hsub
            subst hsub; exact validBridgeState_of_state_ne hdec.1 (by simp)
  · -- .specialRelativeOrAuthority
    have hsub := toFull_eq_next hstep
    unfold stepSpecialRelativeOrAuthority at hsub
    split at hsub <;> cases hsub
    · exact validBridgeState_of_state_ne hdec.1 (by simp)
    · exact ⟨hdec.1, fun _ => hrel (Or.inl hst), by simp, by simp, by simp⟩
  · -- .pathOrAuthority
    have hsub := toFull_eq_next hstep
    unfold stepPathOrAuthority at hsub
    split at hsub <;> cases hsub <;> exact validBridgeState_of_state_ne hdec.1 (by simp)
  · -- .relative
    have hsub := toFull_eq_next hstep
    unfold stepRelative at hsub
    split at hsub
    · cases hsub
    · dsimp only at hsub
      split at hsub
      · cases hsub; exact ⟨hdec.1, fun _ => hrel (Or.inr (Or.inl hst)), by simp, by simp, by simp⟩
      · split at hsub <;> cases hsub
        · exact ⟨hdec.1, fun _ => hrel (Or.inr (Or.inl hst)), by simp, by simp, by simp⟩
        · exact validBridgeState_of_state_ne hdec.1 (by simp)
      · cases hsub; exact validBridgeState_of_state_ne hdec.1 (by simp)
      · cases hsub; exact validBridgeState_of_state_ne hdec.1 (by simp)
      · cases hsub; exact validBridgeState_of_state_ne hdec.1 (by simp)
      · cases hsub
  · -- .relativeSlash
    have hsub := toFull_eq_next hstep
    unfold stepRelativeSlash at hsub
    split at hsub
    · split at hsub <;> cases hsub <;> exact validBridgeState_of_state_ne hdec.1 (by simp)
    · split at hsub
      · cases hsub; exact validBridgeState_of_state_ne hdec.1 (by simp)
      · split at hsub <;> cases hsub <;> exact validBridgeState_of_state_ne hdec.1 (by simp)
    · split at hsub <;> cases hsub <;> exact validBridgeState_of_state_ne hdec.1 (by simp)
  · -- .specialAuthoritySlashes
    have hsub := toFull_eq_next hstep
    unfold stepSpecialAuthoritySlashes at hsub
    split at hsub <;> cases hsub <;> exact validBridgeState_of_state_ne hdec.1 (by simp)
  · -- .specialAuthorityIgnoreSlashes
    have hsub := toFull_eq_next hstep
    unfold stepSpecialAuthorityIgnoreSlashes at hsub
    split at hsub <;> cases hsub <;> exact validBridgeState_of_state_ne hdec.1 (by simp [hst])
  · -- .authority
    have hsub := toFull_eq_next hstep
    unfold stepAuthority at hsub
    split at hsub
    · cases hsub; exact validBridgeState_of_state_ne hdec.1 (by simp [hst])
    · split at hsub
      · split at hsub <;> cases hsub <;> exact validBridgeState_of_state_ne hdec.1 (by simp)
      · cases hsub; exact validBridgeState_of_state_ne hdec.1 (by simp [hst])
    · split at hsub <;> cases hsub <;> exact validBridgeState_of_state_ne hdec.1 (by simp)
  · -- .host
    rcases stepHostFull_next_state stateOverride hostFn uts cs s s' hstep with ⟨hs, hsch⟩ | hs | hs | ⟨hs, _⟩
    · exact ⟨hdec.1, by simp [hs], fun _ => hsch, by simp [hs], by simp [hs]⟩
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs])
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs])
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs, hst])
  · -- .hostname
    rcases stepHostFull_next_state stateOverride hostFn uts cs s s' hstep with ⟨hs, hsch⟩ | hs | hs | ⟨hs, _⟩
    · exact ⟨hdec.1, by simp [hs], fun _ => hsch, by simp [hs], by simp [hs]⟩
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs])
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs])
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs, hst])
  · -- .port
    rcases stepPortFull_next_state stateOverride cs s s' hstep with ⟨hs, _⟩ | hs
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs, hst])
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs])
  · -- .file
    have hsub := toFull_eq_next hstep
    unfold stepFile at hsub
    dsimp only at hsub
    split at hsub
    · cases hsub; exact ⟨hdec.1, by simp, fun _ => rfl, by simp, by simp⟩
    · cases hsub; exact ⟨hdec.1, by simp, fun _ => rfl, by simp, by simp⟩
    · cases base with
      | none =>
          simp only [StepOutcome.next.injEq] at hsub
          subst hsub; exact validBridgeState_of_state_ne hdec.1 (by simp)
      | some b =>
          dsimp only at hsub
          by_cases hf : b.scheme == "file"
          · simp only [hf, ↓reduceIte] at hsub
            split at hsub
            · cases hsub; exact validBridgeState_of_state_ne hdec.1 (by simp)
            · cases hsub; exact validBridgeState_of_state_ne hdec.1 (by simp)
            · split at hsub <;> cases hsub <;> exact validBridgeState_of_state_ne hdec.1 (by simp)
            · cases hsub
          · simp only [hf, Bool.false_eq_true, ↓reduceIte, StepOutcome.next.injEq] at hsub
            subst hsub; exact validBridgeState_of_state_ne hdec.1 (by simp)
  · -- .fileSlash
    have hsub := toFull_eq_next hstep
    unfold stepFileSlash at hsub
    split at hsub <;> cases hsub
    · exact ⟨hdec.1, by simp, fun _ => hfile (Or.inl hst), by simp, by simp⟩
    · exact ⟨hdec.1, by simp, fun _ => hfile (Or.inl hst), by simp, by simp⟩
    · exact validBridgeState_of_state_ne hdec.1 (by simp)
  · -- .fileHost
    rcases stepFileHostFull_next_state stateOverride hostFn uts cs s s' hstep with ⟨hs, hu⟩ | hs | hs
    · exact ⟨hdec.1, by simp [hs, hst], fun _ => by rw [hu]; exact hfile (Or.inr hst),
        by simp [hs, hst], by simp [hs, hst]⟩
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs])
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs])
  · -- .pathStart
    rcases stepPathStartFull_next_state stateOverride cs s s' hstep with hs | hs | hs <;>
      exact validBridgeState_of_state_ne hdec.1 (by simp [hs])
  · -- .path
    rcases stepPathFull_next_state stateOverride cs s s' hstep with hs | hs | hs
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs, hst])
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs])
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs])
  · -- .opaquePath
    have hsub := toFull_eq_next hstep
    unfold stepOpaquePath at hsub
    split at hsub <;> cases hsub <;> exact validBridgeState_of_state_ne hdec.1 (by simp [hst])
  · -- .query
    rcases stepQueryFull_next_state stateOverride enc cs s s' hstep with hs | hs
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs, hst])
    · exact validBridgeState_of_state_ne hdec.1 (by simp [hs])
  · -- .fragment
    have hsub := toFull_eq_next hstep
    unfold stepFragment at hsub
    split at hsub <;> cases hsub <;> exact validBridgeState_of_state_ne hdec.1 (by simp [hst])

/-- Loop-level AST equivalence for any `ValidBridgeState`. -/
theorem basicURLParserFullLoopSpec_eq (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hv : ValidBridgeState stateOverride base cs s) :
    basicURLParserFullLoopSpec stateOverride hostFn uts utf8QueryEncoder enc cs base s =
      basicURLParserFullLoop stateOverride hostFn uts enc cs base s hv.1 := by
  rw [basicURLParserFullLoopSpec.eq_def]
  rw [urlStepFullSpec_eq stateOverride hostFn uts enc cs base s hv]
  cases hstep : urlStepFull stateOverride hostFn uts enc cs base s with
  | done u errs => rw [fullLoop_done hstep]
  | fail u errs => rw [fullLoop_fail hstep]
  | next s' =>
      have hdec := urlStepFull_next_decreases stateOverride hostFn uts enc cs base s s' hv.1 hstep
      have hv' := validBridgeState_next stateOverride hostFn uts enc cs base s s' hv hstep
      rw [fullLoop_next hstep hdec.1]
      simp only [hdec.1, hdec.2]
      exact basicURLParserFullLoopSpec_eq stateOverride hostFn uts enc cs base s' hv'
termination_by (s.state.rank, cs.length - s.ptr)
decreasing_by
  rcases hdec.2 with hlt | ⟨heq, hrem⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]; exact Prod.Lex.right _ hrem

private theorem preprocessInputForLoop_false (input : String) :
    preprocessInputForLoop false input = preprocessInputList input.toList := by
  simp [preprocessInputForLoop, preprocessInputList, basicURLParserPreambleSpec]

private theorem preprocessInputForLoop_true (input : String) :
    preprocessInputForLoop true input =
      (stripTabNLList input.toList,
        if input.toList.any isASCIITabOrNewline then [.invalidURLUnit] else []) := by
  simp [preprocessInputForLoop, basicURLParserPreambleSpec]

/-- Full `basic URL parser` equivalence when `url = none ∧ stateOverride = none`. -/
theorem basicURLParserFullWithSpec_none_eq
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord) :
    basicURLParserFullWithSpec hostFn uts utf8QueryEncoder enc input base none none =
      basicURLParserFullWith hostFn uts enc input base none none := by
  unfold basicURLParserFullWithSpec basicURLParserFullWith
  simp only [Option.isSome_none, preprocessInputForLoop_false]
  cases hpre : preprocessInputList input.toList with
  | mk cs preErrs =>
      refine basicURLParserFullLoopSpec_eq none hostFn uts enc cs base _ ?_
      exact ⟨Nat.zero_le _, fun h => by simp at h, fun h => by simp at h,
        fun h => by simp at h, fun _ _ => rfl⟩

/-- `basic URL parser` AST equivalence without overrides (`URL.Spec.UrlParser` ↔ `ParserRef`). -/
theorem basicURLParserWithSpec_eq
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord) :
    basicURLParserWithSpec hostFn uts utf8QueryEncoder enc input base =
      basicURLParserWith hostFn uts enc input base := by
  unfold basicURLParserWithSpec
  rw [basicURLParserFullWithSpec_none_eq]
  exact basicURLParserFull_no_override hostFn uts enc input base

/-- Full `basic URL parser` AST equivalence for all setter `stateOverride` states. -/
theorem basicURLParserFullWithSpec_override_eq
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord)
    (url : Option URLRecord) (st : ParserState)
    (hst : st = .schemeStart ∨ st = .host ∨ st = .hostname ∨ st = .port ∨
      st = .pathStart ∨ st = .query ∨ st = .fragment) :
    basicURLParserFullWithSpec hostFn uts utf8QueryEncoder enc input base url (some st) =
      basicURLParserFullWith hostFn uts enc input base url (some st) := by
  unfold basicURLParserFullWithSpec basicURLParserFullWith
  cases url with
  | none =>
      simp only [Option.isSome_none, preprocessInputForLoop_false]
      cases preprocessInputList input.toList with
      | mk cs preErrs =>
          refine basicURLParserFullLoopSpec_eq (some st) hostFn uts enc cs base _ ?_
          refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_⟩
          · intro h
            rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h
          · intro h
            rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h
          · intro h
            rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h
          · intro h; simp at h
  | some u0 =>
      simp only [Option.isSome_some, preprocessInputForLoop_true]
      refine basicURLParserFullLoopSpec_eq (some st) hostFn uts enc (stripTabNLList input.toList) base _ ?_
      refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_⟩
      · intro h
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h
      · intro h
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h
      · intro h
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h
      · intro h; simp at h

local macro "eval_setter_spec" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [applyURLSetterSpec, findSetterSpec, urlSettersSpec, List.find?, String.reduceBEq]
    repeat (
      first
      | rw [execSetterStmts.eq_1]
      | (rw [execSetterStmts.eq_def]; simp [evalSetterCond, $extra,*]))
    simp [applyURLSetter, $extra,*]))

/-- Exact equivalence of all 10 `URL` attribute setters (`URL.Spec.Setters` ↔ `applyURLSetter`). -/
theorem applyURLSetterSpec_eq (uts : UTS46) (enc : QueryEncoder) (setter newValue : String)
    (u0 : URLRecord) :
    applyURLSetterSpec uts utf8QueryEncoder enc setter newValue u0 =
      applyURLSetter uts enc setter newValue u0 := by
  have h1 := basicURLParserWithSpec_eq hostParser_patched uts enc newValue none
  have h2 := fun inp u ov hov =>
    basicURLParserFullWithSpec_override_eq hostParser_patched uts enc inp none (some u) ov hov
  have hstrip : ∀ ch s, stripLeadingPrefixChar ch s = stripLeadingChar ch s := fun _ _ => rfl
  by_cases hs_href : setter = "href"
  · subst hs_href
    cases hval : (basicURLParserWith hostParser_patched uts enc newValue none).value <;>
      eval_setter_spec [h1, hval, basicURLParser_patched]
  · by_cases hs_proto : setter = "protocol"
    · subst hs_proto
      eval_setter_spec [basicURLParserFull, h2 (newValue ++ ":") u0 .schemeStart (Or.inl rfl)]
    · by_cases hs_user : setter = "username"
      · subst hs_user
        by_cases hc : cannotHaveUsernamePasswordPort u0 <;> eval_setter_spec [hc]
      · by_cases hs_pwd : setter = "password"
        · subst hs_pwd
          by_cases hc : cannotHaveUsernamePasswordPort u0 <;> eval_setter_spec [hc]
        · by_cases hs_host : setter = "host"
          · subst hs_host
            by_cases hop : u0.opaquePath
            · eval_setter_spec [hop]
            · eval_setter_spec [hop, basicURLParserFull, h2 newValue u0 .host (Or.inr (Or.inl rfl))]
          · by_cases hs_hostname : setter = "hostname"
            · subst hs_hostname
              by_cases hop : u0.opaquePath
              · eval_setter_spec [hop]
              · eval_setter_spec [hop, basicURLParserFull, h2 newValue u0 .hostname (Or.inr (Or.inr (Or.inl rfl)))]
            · by_cases hs_port : setter = "port"
              · subst hs_port
                by_cases hc : cannotHaveUsernamePasswordPort u0
                · eval_setter_spec [hc]
                · by_cases hemp : newValue = ""
                  · subst hemp; eval_setter_spec [hc]
                  · have hempf : (newValue == "") = false := beq_false_of_ne' hemp
                    eval_setter_spec [hc, hempf, basicURLParserFull,
                      h2 newValue u0 .port (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
              · by_cases hs_path : setter = "pathname"
                · subst hs_path
                  by_cases hop : u0.opaquePath
                  · eval_setter_spec [hop]
                  · eval_setter_spec [hop, basicURLParserFull,
                      h2 newValue { u0 with path := .list [] } .pathStart
                        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
                · by_cases hs_search : setter = "search"
                  · subst hs_search
                    by_cases hemp : newValue = ""
                    · subst hemp; eval_setter_spec []
                    · have hempf : (newValue == "") = false := beq_false_of_ne' hemp
                      eval_setter_spec [hempf, hstrip, basicURLParserFull,
                        h2 (stripLeadingChar '?' newValue) { u0 with query := some "" } .query
                          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
                  · by_cases hs_hash : setter = "hash"
                    · subst hs_hash
                      by_cases hemp : newValue = ""
                      · subst hemp; eval_setter_spec []
                      · have hempf : (newValue == "") = false := beq_false_of_ne' hemp
                        eval_setter_spec [hempf, hstrip, basicURLParserFull,
                          h2 (stripLeadingChar '#' newValue) { u0 with fragment := some "" } .fragment
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))]
                    · have hfind : findSetterSpec setter = none := by
                        simp [findSetterSpec, urlSettersSpec, List.find?,
                          beq_false_of_ne' (Ne.symm hs_href), beq_false_of_ne' (Ne.symm hs_proto),
                          beq_false_of_ne' (Ne.symm hs_user), beq_false_of_ne' (Ne.symm hs_pwd),
                          beq_false_of_ne' (Ne.symm hs_host), beq_false_of_ne' (Ne.symm hs_hostname),
                          beq_false_of_ne' (Ne.symm hs_port), beq_false_of_ne' (Ne.symm hs_path),
                          beq_false_of_ne' (Ne.symm hs_search), beq_false_of_ne' (Ne.symm hs_hash)]
                      rw [applyURLSetterSpec, hfind]
                      dsimp only
                      unfold applyURLSetter
                      split <;> first | contradiction | rfl

end URL
