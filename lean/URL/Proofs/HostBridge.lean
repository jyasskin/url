import URL.Spec.HostParsing
import URL.Proofs.PercentEncoding

/-!
# Host Specification ↔ Functional Reference & Derivation Equivalence Proofs

Bridges the inspectable ASTs in `URL.Spec.HostWriting` and `URL.Spec.HostParsing` to:
1. Clean functional reference definitions (`domainParserRef`, `parseIPv4NumberRef`,
   `endsInNumberRef`, `ipv4ParserRef`, `ipv6ParserRef`, `opaqueHostParserRef`, `hostParserRef`)
   proved pointwise equal to the AST-executed parsers in `URL.Spec.HostParsing`.
2. Direct equivalence theorems (`acceptsHostSpec_iff_exists_derivation`,
   `acceptsOpaqueHostSpec_iff_exists_derivation`) proving that the inspectable `#host-writing`
   grammar rules `hostGrammarRule` (`AcceptsHostSpec`, `AcceptsOpaqueHostSpec`) accept a string
   iff a structured `ValidHostDerivation` / `ValidOpaqueHostDerivation` renders to it.
-/

namespace URL

/-! ## Step Lemmas for Linear AST Stepping -/

private theorem execLoopFreeStmts_nil
    (f1 : List Char → Option (Nat × Bool)) (f2 : String → Bool)
    (f3 : HostSubCall → String → ParseOutcome Host)
    (f4 : UTS46 → String → Bool → ParseOutcome String) (env : HostEnv) :
    execLoopFreeStmts f1 f2 f3 f4 [] env = (env, .normal) := rfl

private theorem execLoopFreeStmts_cons
    (f1 : List Char → Option (Nat × Bool)) (f2 : String → Bool)
    (f3 : HostSubCall → String → ParseOutcome Host)
    (f4 : UTS46 → String → Bool → ParseOutcome String)
    (s : HostStmt) (ss : List HostStmt) (env : HostEnv) :
    execLoopFreeStmts f1 f2 f3 f4 (s :: ss) env =
      let (env', sig) := execLoopFreeStmts.execLoopFreeStmt f1 f2 f3 f4 s env
      match sig with
      | .normal => execLoopFreeStmts f1 f2 f3 f4 ss env'
      | _ => (env', sig) := rfl

private theorem execLoopFreeStmts_append
    (f1 : List Char → Option (Nat × Bool)) (f2 : String → Bool)
    (f3 : HostSubCall → String → ParseOutcome Host)
    (f4 : UTS46 → String → Bool → ParseOutcome String)
    (s1 s2 : List HostStmt) (env : HostEnv) :
    execLoopFreeStmts f1 f2 f3 f4 (s1 ++ s2) env =
      let (env', sig) := execLoopFreeStmts f1 f2 f3 f4 s1 env
      match sig with
      | .normal => execLoopFreeStmts f1 f2 f3 f4 s2 env'
      | _ => (env', sig) := by
  induction s1 generalizing env with
  | nil => rfl
  | cons x xs ih =>
      rw [List.cons_append, execLoopFreeStmts_cons, execLoopFreeStmts_cons]
      rcases execLoopFreeStmts.execLoopFreeStmt f1 f2 f3 f4 x env with ⟨env', sig⟩
      cases sig <;> simp [ih]

private theorem lf_assert (f1 f2 f3 f4 c env) :
    execLoopFreeStmts.execLoopFreeStmt f1 f2 f3 f4 (.assertStmt c) env = (env, .normal) := rfl

private theorem lf_emitError (f1 f2 f3 f4 e env) :
    execLoopFreeStmts.execLoopFreeStmt f1 f2 f3 f4 (.emitError e) env =
      ({ env with errors := env.errors ++ [e] }, .normal) := rfl

private theorem lf_emitError_only (f1 f2 f3 f4 e env) :
    execLoopFreeStmts f1 f2 f3 f4 [.emitError e] env =
      ({ env with errors := env.errors ++ [e] }, .normal) := rfl

private theorem lf_returnFailure (f1 f2 f3 f4 env) :
    execLoopFreeStmts.execLoopFreeStmt f1 f2 f3 f4 .returnFailure env = (env, .fail) := rfl

private theorem lf_returnBool (f1 f2 f3 f4 b env) :
    execLoopFreeStmts.execLoopFreeStmt f1 f2 f3 f4 (.returnBool b) env = (env, .ret (.bool b)) := rfl

private theorem lf_ifThen (f1 f2 f3 f4 cond body env) :
    execLoopFreeStmts.execLoopFreeStmt f1 f2 f3 f4 (.ifThen cond body) env =
      if evalHostCond f1 f2 env cond then execLoopFreeStmts f1 f2 f3 f4 body env
      else (env, .normal) := rfl

private theorem lf_ifElseChain (f1 f2 f3 f4 brs env) :
    execLoopFreeStmts.execLoopFreeStmt f1 f2 f3 f4 (.ifElseChain brs) env =
      execLoopFreeStmts.execIfElse f1 f2 f3 f4 brs env := rfl

private theorem lf_ifElse_none (f1 f2 f3 f4 body more env) :
    execLoopFreeStmts.execIfElse f1 f2 f3 f4 ((none, body) :: more) env =
      execLoopFreeStmts f1 f2 f3 f4 body env := rfl

private theorem lf_ifElse_some (f1 f2 f3 f4 cond body more env) :
    execLoopFreeStmts.execIfElse f1 f2 f3 f4 ((some cond, body) :: more) env =
      if evalHostCond f1 f2 env cond then execLoopFreeStmts f1 f2 f3 f4 body env
      else execLoopFreeStmts.execIfElse f1 f2 f3 f4 more env := rfl

private theorem execGeneralStmts_nil (env : HostEnv) :
    execGeneralStmts [] env = (env, .normal) := by
  rw [execGeneralStmts.eq_def]

private theorem execGeneralStmts_cons (s : HostStmt) (ss : List HostStmt) (env : HostEnv) :
    execGeneralStmts (s :: ss) env =
      let (env', sig) := execGeneralStmt s env
      match sig with
      | .normal => execGeneralStmts ss env'
      | _ => (env', sig) := by
  rw [execGeneralStmts.eq_def]; rfl

private theorem execGeneralStmts_append (s1 s2 : List HostStmt) (env : HostEnv) :
    execGeneralStmts (s1 ++ s2) env =
      let (env', sig) := execGeneralStmts s1 env
      match sig with
      | .normal => execGeneralStmts s2 env'
      | _ => (env', sig) := by
  induction s1 generalizing env with
  | nil => rw [List.nil_append, execGeneralStmts_nil]
  | cons x xs ih =>
      rw [List.cons_append, execGeneralStmts_cons, execGeneralStmts_cons]
      rcases execGeneralStmt x env with ⟨env', sig⟩
      cases sig
      · exact ih env'
      · rfl
      · rfl
      · rfl
      · rfl

private theorem gs_ifThen (cond : HostCond) (body : List HostStmt) (env : HostEnv) :
    execGeneralStmt (.ifThen cond body) env =
      if evalHostCond parseIPv4NumberList endsInNumber env cond then
        execGeneralStmts body env
      else (env, .normal) := by
  rw [execGeneralStmt.eq_def]

private theorem gs_ifElseChain (brs : List (Option HostCond × List HostStmt)) (env : HostEnv) :
    execGeneralStmt (.ifElseChain brs) env = execGeneralIfElse brs env := by
  rw [execGeneralStmt.eq_def]

private theorem gs_forParts (body : List HostStmt) (env : HostEnv) :
    execGeneralStmt (.forEach .part .parts body) env = execForParts body env.parts env := by
  rw [execGeneralStmt.eq_def]

private theorem gs_forNums (body : List HostStmt) (env : HostEnv) :
    execGeneralStmt (.forEach .n .numbers body) env = execForNums body env.numbers env := by
  rw [execGeneralStmt.eq_def]

private theorem gs_whileLoop (kind : HostLoopKind) (cond : HostCond) (body : List HostStmt) (env : HostEnv) :
    execGeneralStmt (.whileLoop kind cond body) env =
      execWhileBound kind cond body env (loopMetric kind env) := by
  rw [execGeneralStmt.eq_def]

private theorem gs_ifElse_none (body : List HostStmt) (more : List (Option HostCond × List HostStmt)) (env : HostEnv) :
    execGeneralIfElse ((none, body) :: more) env = execGeneralStmts body env := by
  rw [execGeneralIfElse.eq_def]

private theorem gs_ifElse_some (cond : HostCond) (body : List HostStmt)
    (more : List (Option HostCond × List HostStmt)) (env : HostEnv) :
    execGeneralIfElse ((some cond, body) :: more) env =
      if evalHostCond parseIPv4NumberList endsInNumber env cond then
        execGeneralStmts body env
      else execGeneralIfElse more env := by
  rw [execGeneralIfElse.eq_def]

private theorem gs_assert (c : HostCond) (env : HostEnv) :
    execGeneralStmt (.assertStmt c) env = (env, .normal) := by rw [execGeneralStmt.eq_def]; rfl

private theorem gs_emitError (e : ValidationError) (env : HostEnv) :
    execGeneralStmt (.emitError e) env = ({ env with errors := env.errors ++ [e] }, .normal) := by
  rw [execGeneralStmt.eq_def]; rfl

private theorem gs_returnFailure (env : HostEnv) :
    execGeneralStmt .returnFailure env = (env, .fail) := by rw [execGeneralStmt.eq_def]; rfl

private theorem gs_continue (env : HostEnv) :
    execGeneralStmt .continueLoop env = (env, .cont) := by rw [execGeneralStmt.eq_def]; rfl

private theorem gs_break (env : HostEnv) :
    execGeneralStmt .breakLoop env = (env, .brk) := by rw [execGeneralStmt.eq_def]; rfl

private theorem gs_returnIPv4 (env : HostEnv) :
    execGeneralStmt (.returnExpr (.var .ipv4)) env = (env, .ret (.ipv4 (UInt32.ofNat env.ipv4))) := by
  rw [execGeneralStmt.eq_def]; rfl

private theorem gs_returnAddr (env : HostEnv) :
    execGeneralStmt (.returnExpr (.var .address)) env = (env, .ret (.ipv6 env.address)) := by
  rw [execGeneralStmt.eq_def]; rfl

private theorem gs_leaf (s : HostStmt) (env : HostEnv)
    (h1 : ∀ c b, s ≠ .ifThen c b) (h2 : ∀ b, s ≠ .ifElseChain b)
    (h3 : ∀ a l b, s ≠ .forEach a l b) (h4 : ∀ k c b, s ≠ .whileLoop k c b) :
    execGeneralStmt s env = execSingleLoopStep env s := by
  rw [execGeneralStmt.eq_def]
  cases s with
  | ifThen c b => exact False.elim (h1 c b rfl)
  | ifElseChain b => exact False.elim (h2 b rfl)
  | forEach a l b => exact False.elim (h3 a l b rfl)
  | whileLoop k c b => exact False.elim (h4 k c b rfl)
  | _ => rfl

private theorem execGeneralStmts_emitError_only (e : ValidationError) (env : HostEnv) :
    execGeneralStmts [.emitError e] env = ({ env with errors := env.errors ++ [e] }, .normal) := by
  rw [execGeneralStmts_cons, gs_emitError]; exact execGeneralStmts_nil _

private theorem execGeneralStmts_emitError_fail (e : ValidationError) (env : HostEnv) :
    execGeneralStmts [.emitError e, .returnFailure] env =
      ({ env with errors := env.errors ++ [e] }, .fail) := by
  rw [execGeneralStmts_cons, gs_emitError]
  dsimp only
  rw [execGeneralStmts_cons, gs_returnFailure]

private theorem execGeneralStmts_returnFailure_only (env : HostEnv) :
    execGeneralStmts [.returnFailure] env = (env, .fail) := by
  rw [execGeneralStmts_cons, gs_returnFailure]

private theorem execGeneralStmts_whileLoop_only (kind : HostLoopKind) (cond : HostCond)
    (body : List HostStmt) (env : HostEnv) :
    execGeneralStmts [.whileLoop kind cond body] env =
      execWhileBound kind cond body env (loopMetric kind env) := by
  rw [execGeneralStmts_cons, gs_whileLoop]
  rcases execWhileBound kind cond body env (loopMetric kind env) with ⟨e, sig⟩
  cases sig <;> simp [execGeneralStmts_nil]

private theorem execForParts_nil (body : List HostStmt) (env : HostEnv) :
    execForParts body [] env = (env, .normal) := by
  rw [execForParts.eq_def]

private theorem execForParts_cons (body : List HostStmt) (p : List Char) (ps : List (List Char)) (env : HostEnv) :
    execForParts body (p :: ps) env =
      let (env', sig) := execGeneralStmts body ({ env with part := p })
      match sig with
      | .normal | .cont => execForParts body ps env'
      | .brk => (env', .normal)
      | _ => (env', sig) := by
  rw [execForParts.eq_def]; rfl

private theorem execForNums_nil (body : List HostStmt) (env : HostEnv) :
    execForNums body [] env = (env, .normal) := by
  rw [execForNums.eq_def]

private theorem execForNums_cons (body : List HostStmt) (n : Nat) (ns : List Nat) (env : HostEnv) :
    execForNums body (n :: ns) env =
      let (env', sig) := execGeneralStmts body ({ env with n := n })
      match sig with
      | .normal | .cont => execForNums body ns env'
      | .brk => (env', .normal)
      | _ => (env', sig) := by
  rw [execForNums.eq_def]; rfl

private theorem execWhileBound_false (kind : HostLoopKind) (cond : HostCond)
    (body : List HostStmt) (env : HostEnv) (rem : Nat)
    (hcond : evalHostCond parseIPv4NumberList endsInNumber env cond = false) :
    execWhileBound kind cond body env rem = (env, .normal) := by
  rw [execWhileBound.eq_def]
  simp [hcond]

private theorem execWhileBound_succ_of (kind : HostLoopKind) (cond : HostCond)
    (body : List HostStmt) (env envB : HostEnv) (sigB : HostSig) (rem : Nat)
    (hcond : evalHostCond parseIPv4NumberList endsInNumber env cond = true)
    (hbody : execGeneralStmts body env = (envB, sigB)) :
    execWhileBound kind cond body env (rem + 1) =
      match sigB with
      | .normal | .cont =>
          if _hlt : loopMetric kind envB < rem + 1 then
            execWhileBound kind cond body envB (loopMetric kind envB)
          else (envB, .fail)
      | .brk => (envB, .normal)
      | _ => (envB, sigB) := by
  rw [execWhileBound.eq_def]
  simp only [hcond, ↓reduceIte, hbody]
  cases sigB <;> rfl

/-! ## Reference Functions & Exact AST Bridges -/

/-- Functional reference for `domainParser` (`domainParserSpec`). -/
def domainParserRef (uts : UTS46) (domain : String) (beStrict : Bool) : ParseOutcome String :=
  let strictResult := uts.toASCII domain true
  let errs : List ValidationError := if strictResult.isNone then [.domainToASCII] else []
  if beStrict then
    match strictResult with
    | none => ⟨none, errs⟩
    | some s => ⟨some s, errs⟩
  else
    let result :=
      if isASCIIString domain then some (asciiLowercase domain)
      else uts.toASCII domain false
    match result with
    | none => ⟨none, errs⟩
    | some r =>
        if r == "" || r.toList.any isForbiddenDomainCP then ⟨none, errs⟩
        else ⟨some r, errs⟩

private theorem ofList_cons_isEmpty_false (c : Char) (cs : List Char) :
    (String.ofList (c :: cs)).isEmpty = false := by
  have hne : String.ofList (c :: cs) ≠ "" := fun heq => by
    have h1 := congrArg String.toList heq
    simp at h1
  cases h : (String.ofList (c :: cs)).isEmpty
  · rfl
  · exact False.elim (hne (String.isEmpty_iff.mp h))

private theorem isEmpty_false_of_toList_cons (s : String) (c : Char) (cs : List Char)
    (h : s.toList = c :: cs) : s.isEmpty = false := by
  have hs : s = String.ofList (c :: cs) := String.ext (by simpa using h)
  rw [hs]
  exact ofList_cons_isEmpty_false c cs

private theorem domainParser_tail_eq (env : HostEnv) (sr : String) (hrs : env.result = some sr) :
    (let (env', sig) := execLoopFreeStmts noNumFn noEndsFn noSubHostFn noDomHostFn
        [ .ifThen (.varIsEmptyStr .result) [.returnFailure]
        , .ifThen (.varContainsForbiddenDomainCP .result) [.returnFailure]
        , .returnExpr (.var .result) ] env
     (match sig with | .ret (.optStr s?) => ⟨s?, env'.errors⟩ | _ => ⟨none, env'.errors⟩ : ParseOutcome String)) =
    (if sr == "" || sr.toList.any isForbiddenDomainCP then ⟨none, env.errors⟩
     else ⟨some sr, env.errors⟩ : ParseOutcome String) := by
  rw [execLoopFreeStmts_cons, lf_ifThen]
  simp only [evalHostCond, getHostStr, hrs, Option.getD_some]
  by_cases hemp : sr.isEmpty = true
  · have hsr : sr = "" := by simpa [String.isEmpty] using hemp
    subst hsr
    simp only [hemp, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    rw [execLoopFreeStmts_cons, lf_returnFailure]
  · have hemp_f : sr.isEmpty = false := Bool.eq_false_iff.mpr hemp
    have hb_f : (sr == "") = false := by
      cases h : sr == ""
      · rfl
      · have hs : sr = "" := eq_of_beq h
        subst hs
        exact False.elim (hemp rfl)
    simp only [hemp_f, hb_f, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    rw [execLoopFreeStmts_cons, lf_ifThen]
    simp only [evalHostCond, getHostStr, hrs, Option.getD_some]
    by_cases hfb : sr.toList.any isForbiddenDomainCP = true
    · simp only [hfb, ↓reduceIte]
      rw [execLoopFreeStmts_cons, lf_returnFailure]
    · have hfb_f : sr.toList.any isForbiddenDomainCP = false := Bool.eq_false_iff.mpr hfb
      simp only [hfb_f, Bool.false_eq_true, ↓reduceIte]
      rw [execLoopFreeStmts_cons]
      dsimp only [execLoopFreeStmts.execLoopFreeStmt]
      simp [hrs]

theorem domainParser_eq_ref (uts : UTS46) (domain : String) (beStrict : Bool) :
    domainParser uts domain beStrict = domainParserRef uts domain beStrict := by
  unfold domainParser domainParserRef
  dsimp only [domainParserSpec]
  rw [execLoopFreeStmts_cons]
  simp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign, getHostStr, Option.bind]
  rw [execLoopFreeStmts_cons, lf_ifThen]
  simp only [evalHostCond]
  have hnonStrict : ∀ (env : HostEnv) (huts : env.uts = some uts) (hdom : env.domain = domain)
      (hbs : env.beStrict = false),
      (let (env', sig) := execLoopFreeStmts noNumFn noEndsFn noSubHostFn noDomHostFn
          [ .letVar .result .nullLit
          , .ifElseChain
              [ (some (.varIsASCIIString .domain), [.setVar .result (.asciiLower .domain)])
              , (none,
                  [ .setVar .result (.domainParserToASCII .domain (.boolLit false))
                  , .ifThen (.varIsFailure .result) [.returnFailure] ]) ]
          , .ifThen (.varIsEmptyStr .result) [.returnFailure]
          , .ifThen (.varContainsForbiddenDomainCP .result) [.returnFailure]
          , .returnExpr (.var .result) ] env
       (match sig with | .ret (.optStr s?) => ⟨s?, env'.errors⟩ | _ => ⟨none, env'.errors⟩ : ParseOutcome String)) =
      (let result := if isASCIIString domain then some (asciiLowercase domain) else uts.toASCII domain false
       match result with
       | none => ⟨none, env.errors⟩
       | some r =>
           if r == "" || r.toList.any isForbiddenDomainCP then ⟨none, env.errors⟩
           else ⟨some r, env.errors⟩) := by
    intro env huts hdom _
    rw [execLoopFreeStmts_cons]
    dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign]
    rw [execLoopFreeStmts_cons, lf_ifElseChain, lf_ifElse_some]
    simp only [evalHostCond, getHostStr, hdom]
    by_cases hasc : isASCIIString domain = true
    · simp only [hasc, ↓reduceIte]
      rw [execLoopFreeStmts_cons]
      dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign, getHostStr, hdom]
      simp only [execLoopFreeStmts_nil]
      exact domainParser_tail_eq _ (asciiLowercase domain) rfl
    · have hasc_f : isASCIIString domain = false := Bool.eq_false_iff.mpr hasc
      simp only [hasc_f, Bool.false_eq_true, ↓reduceIte, lf_ifElse_none]
      rw [execLoopFreeStmts_cons]
      simp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign, getHostStr, huts, Option.bind]
      cases hrel : uts.toASCII domain false with
      | none =>
          rw [execLoopFreeStmts_cons, lf_ifThen]
          simp only [evalHostCond, Option.isNone_none, ↓reduceIte]
          rw [execLoopFreeStmts_cons, lf_returnFailure]
      | some r =>
          rw [execLoopFreeStmts_cons, lf_ifThen]
          simp only [evalHostCond, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
            execLoopFreeStmts_nil]
          exact domainParser_tail_eq _ r (by simp)
  cases hst : uts.toASCII domain true with
  | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      rw [execLoopFreeStmts_cons, lf_emitError]
      simp only [execLoopFreeStmts_nil, List.nil_append]
      rw [execLoopFreeStmts_cons, lf_ifThen]
      simp only [evalHostCond]
      cases beStrict with
      | true =>
          simp only [↓reduceIte]
          rw [execLoopFreeStmts_cons, lf_ifThen]
          simp only [evalHostCond, Option.isNone_none, ↓reduceIte]
          rw [execLoopFreeStmts_cons, lf_returnFailure]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hnonStrict _ rfl rfl rfl
  | some sr =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [execLoopFreeStmts_cons, lf_ifThen]
      simp only [evalHostCond]
      cases beStrict with
      | true =>
          simp only [↓reduceIte]
          rw [execLoopFreeStmts_cons, lf_ifThen]
          simp only [evalHostCond, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          rw [execLoopFreeStmts_cons]
          simp only [execLoopFreeStmts.execLoopFreeStmt]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hnonStrict _ rfl rfl rfl

def ipv4NumberPrefixSplit (cs : List Char) : List Char × Nat × Bool :=
  match cs with
  | '0' :: 'x' :: tl | '0' :: 'X' :: tl => (tl, 16, true)
  | '0' :: c :: tl => (c :: tl, 8, true)
  | _ => (cs, 10, false)

theorem ipv4NumberPrefixSplit_octal (c : Char) (tl : List Char) (hnx : c ≠ 'x') (hnX : c ≠ 'X') :
    ipv4NumberPrefixSplit ('0' :: c :: tl) = (c :: tl, 8, true) := by
  unfold ipv4NumberPrefixSplit
  split
  · next heq => cases heq; exact False.elim (hnx rfl)
  · next heq => cases heq; exact False.elim (hnX rfl)
  · next heq => cases heq; rfl
  · next h => exact False.elim (h c tl rfl)

theorem ipv4NumberPrefixSplit_dec (c c2 : Char) (tl : List Char) (hn0 : c ≠ '0') :
    ipv4NumberPrefixSplit (c :: c2 :: tl) = (c :: c2 :: tl, 10, false) := by
  unfold ipv4NumberPrefixSplit
  split
  · next heq => cases heq; exact False.elim (hn0 rfl)
  · next heq => cases heq; exact False.elim (hn0 rfl)
  · next heq => cases heq; exact False.elim (hn0 rfl)
  · rfl

/-- Functional reference for `parseIPv4Number` (`ipv4NumberParserSpec`). -/
def parseIPv4NumberRef (inp : String) : Option (Nat × Bool) :=
  let cs := inp.toList
  if cs.isEmpty then none
  else
    let (rest, radix, validationErr) := ipv4NumberPrefixSplit cs
    if rest.isEmpty then some (0, true)
    else if !rest.all (isHostRadixDigit radix) then none
    else some (parseHostRadix radix rest, validationErr)

private theorem parseIPv4Number_tail_eq (env : HostEnv) (hni : env.input.isEmpty = false) :
    (match (execLoopFreeStmts noNumFn noEndsFn noSubHostFn noDomHostFn
        (ipv4NumberParserSpec.steps.drop 4) env).snd with
     | .ret (.numBool p?) => p? | _ => none) =
    if !env.input.toList.all (isHostRadixDigit env.radix) then none
    else some (parseHostRadix env.radix env.input.toList, env.validationError) := by
  dsimp only [ipv4NumberParserSpec]
  rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
  rw [execLoopFreeStmts_cons, lf_ifThen]
  simp only [evalHostCond, getHostStr, hni, Bool.false_eq_true, ↓reduceIte]
  rw [execLoopFreeStmts_cons, lf_ifThen]
  simp only [evalHostCond, getHostNat]
  by_cases hall : env.input.toList.all (isHostRadixDigit env.radix) = true
  · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [execLoopFreeStmts_cons]
    dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign, getHostStr, getHostNat]
    rw [execLoopFreeStmts_cons]
    simp only [execLoopFreeStmts.execLoopFreeStmt]
  · have hall_f : env.input.toList.all (isHostRadixDigit env.radix) = false := Bool.eq_false_iff.mpr hall
    simp only [hall_f, Bool.not_false, ↓reduceIte]
    rw [execLoopFreeStmts_cons, lf_returnFailure]

private theorem parseIPv4Number_empty_tail (env : HostEnv) (hem : env.input.isEmpty = true) :
    (match (execLoopFreeStmts noNumFn noEndsFn noSubHostFn noDomHostFn
        (ipv4NumberParserSpec.steps.drop 4) env).snd with
     | .ret (.numBool p?) => p? | _ => none) = some (0, true) := by
  dsimp only [ipv4NumberParserSpec]
  rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
  rw [execLoopFreeStmts_cons, lf_ifThen]
  simp only [evalHostCond, getHostStr, hem, ↓reduceIte]
  rw [execLoopFreeStmts_cons]
  simp only [execLoopFreeStmts.execLoopFreeStmt]

private theorem evalCond_0x_octal (c : Char) (tl : List Char) (hnx : c ≠ 'x') (hnX : c ≠ 'X') :
    evalHostCond noNumFn noEndsFn { input := String.ofList ('0' :: c :: tl) } (.lenAtLeast2Prefix0x .input) = false := by
  dsimp only [evalHostCond, getHostStr]
  rw [String.toList_ofList]
  split
  · next heq => cases heq; exact False.elim (hnx rfl)
  · next heq => cases heq; exact False.elim (hnX rfl)
  · rfl

private theorem evalCond_0x_dec (c c2 : Char) (tl : List Char) (hn0 : c ≠ '0') :
    evalHostCond noNumFn noEndsFn { input := String.ofList (c :: c2 :: tl) } (.lenAtLeast2Prefix0x .input) = false := by
  dsimp only [evalHostCond, getHostStr]
  rw [String.toList_ofList]
  split
  · next heq => cases heq; exact False.elim (hn0 rfl)
  · next heq => cases heq; exact False.elim (hn0 rfl)
  · rfl

private theorem evalCond_0_octal (c : Char) (tl : List Char) :
    evalHostCond noNumFn noEndsFn { input := String.ofList ('0' :: c :: tl) } (.lenAtLeast2Prefix0 .input) = true := by
  dsimp only [evalHostCond, getHostStr]
  rw [String.toList_ofList]
  split
  · rfl
  · next h => exact False.elim (h c tl rfl)

private theorem evalCond_0_dec (c c2 : Char) (tl : List Char) (hn0 : c ≠ '0') :
    evalHostCond noNumFn noEndsFn { input := String.ofList (c :: c2 :: tl) } (.lenAtLeast2Prefix0 .input) = false := by
  dsimp only [evalHostCond, getHostStr]
  rw [String.toList_ofList]
  split
  · next heq => cases heq; exact False.elim (hn0 rfl)
  · rfl

private theorem parseIPv4Number_prefix_eq (c : Char) (cs : List Char) :
    let inp := String.ofList (c :: cs)
    execLoopFreeStmts noNumFn noEndsFn noSubHostFn noDomHostFn
      (ipv4NumberParserSpec.steps.take 4) { input := inp } =
      (let (rest, radix, validationErr) := ipv4NumberPrefixSplit (c :: cs)
       ({ input := String.ofList rest, radix := radix, validationError := validationErr }, .normal)) := by
  have his : (String.ofList (c :: cs)).isEmpty = false := ofList_cons_isEmpty_false c cs
  dsimp only [ipv4NumberParserSpec]
  rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_zero]
  rw [execLoopFreeStmts_cons, lf_ifThen]
  simp only [evalHostCond, getHostStr, his, Bool.false_eq_true, ↓reduceIte]
  rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign]
  rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign]
  rw [execLoopFreeStmts_cons, lf_ifElseChain, lf_ifElse_some]
  cases cs with
  | nil =>
      simp [evalHostCond, execLoopFreeStmts.execIfElse, execLoopFreeStmts_nil, ipv4NumberPrefixSplit]
  | cons c2 tl =>
      by_cases h0 : c = '0'
      · subst h0
        by_cases hx : c2 = 'x' ∨ c2 = 'X'
        · rcases hx with rfl | rfl
          · simp only [evalHostCond, String.toList_ofList, ↓reduceIte]
            rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign, getHostStr]
            rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign, getHostStr]
            rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign]
            simp [execLoopFreeStmts_nil, String.toList_ofList, ipv4NumberPrefixSplit]
          · simp only [evalHostCond, String.toList_ofList, ↓reduceIte]
            rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign, getHostStr]
            rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign, getHostStr]
            rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign]
            simp [execLoopFreeStmts_nil, String.toList_ofList, ipv4NumberPrefixSplit]
        · have hnx : c2 ≠ 'x' := fun h => hx (Or.inl h)
          have hnX : c2 ≠ 'X' := fun h => hx (Or.inr h)
          rw [evalCond_0x_octal c2 tl hnx hnX]
          simp only [Bool.false_eq_true, ↓reduceIte, lf_ifElse_some]
          rw [evalCond_0_octal c2 tl]
          simp only [↓reduceIte]
          rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign, getHostStr]
          rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign, getHostStr]
          rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign]
          simp [execLoopFreeStmts_nil, String.toList_ofList, ipv4NumberPrefixSplit_octal c2 tl hnx hnX]
      · rw [evalCond_0x_dec c c2 tl h0]
        simp only [Bool.false_eq_true, ↓reduceIte, lf_ifElse_some]
        rw [evalCond_0_dec c c2 tl h0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [execLoopFreeStmts.execIfElse]
        simp [execLoopFreeStmts_nil, ipv4NumberPrefixSplit_dec c c2 tl h0]

theorem parseIPv4Number_eq_ref (inp : String) :
    parseIPv4Number inp = parseIPv4NumberRef inp := by
  have hstr : inp = String.ofList inp.toList := (String.ext (by simp)).symm
  rw [hstr]
  cases hcs : inp.toList with
  | nil =>
      unfold parseIPv4Number parseIPv4NumberRef
      dsimp only [ipv4NumberParserSpec]
      rw [execLoopFreeStmts_cons, lf_ifThen]
      simp only [evalHostCond, getHostStr, String.toList_ofList, List.isEmpty_nil, ↓reduceIte]
      have hem : (String.ofList []).isEmpty = true := rfl
      simp only [hem, ↓reduceIte]
      rw [execLoopFreeStmts_cons, lf_returnFailure]
  | cons c rest =>
      have hsp : ipv4NumberParserSpec.steps =
          ipv4NumberParserSpec.steps.take 4 ++ ipv4NumberParserSpec.steps.drop 4 := rfl
      unfold parseIPv4Number parseIPv4NumberRef
      rw [hsp, execLoopFreeStmts_append, parseIPv4Number_prefix_eq c rest]
      dsimp only
      simp only [String.toList_ofList, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      generalize hmatch : ipv4NumberPrefixSplit (c :: rest) = trip
      rcases trip with ⟨rest0, rad, valErr⟩
      cases hr0 : rest0 with
      | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte]
          exact parseIPv4Number_empty_tail ({ input := String.ofList [], radix := rad, validationError := valErr }) rfl
      | cons a as =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          exact (parseIPv4Number_tail_eq ({ input := String.ofList (a :: as), radix := rad, validationError := valErr })
            (ofList_cons_isEmpty_false a as)).trans (by simp [String.toList_ofList])

/-- Functional reference for `endsInNumber` (`endsInNumberSpec`). -/
def endsInNumberRef (inp : String) : Bool :=
  let parts := splitOnChar '.' inp.toList
  let parts' := if parts.getLast? == some [] then parts.dropLast else parts
  let last := parts'.getLast?.getD []
  if !last.isEmpty && last.all isASCIIDigit then true
  else (parseIPv4Number (String.ofList last)).isSome

theorem endsInNumber_eq_ref (inp : String) : endsInNumber inp = endsInNumberRef inp := by
  unfold endsInNumber endsInNumberRef
  dsimp only [endsInNumberSpec]
  rw [execLoopFreeStmts_cons, lf_assert]
  dsimp only
  rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign, getHostStr]
  rw [execLoopFreeStmts_cons, lf_ifThen]
  simp only [evalHostCond]
  have htail : ∀ (env : HostEnv) (p : List (List Char)) (hp : env.parts = p),
      (let res := execLoopFreeStmts parseIPv4NumberList noEndsFn noSubHostFn noDomHostFn
          [ .letVar .last (.lastItem .parts)
          , .ifThen (.lastNonEmptyAllDigits .last) [.returnBool true]
          , .ifThen (.varNotFailure (.runIPv4NumberParser .last)) [.returnBool true]
          , .returnBool false ] env
       match res.snd with | .ret (.bool b) => b | _ => false) =
      (let last := p.getLast?.getD []
       if !last.isEmpty && last.all isASCIIDigit then true
       else (parseIPv4Number (String.ofList last)).isSome) := by
    intro env p hp
    rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign]
    rw [hp]
    rw [execLoopFreeStmts_cons, lf_ifThen]; simp only [evalHostCond]
    by_cases hd : (!(p.getLast?.getD []).isEmpty && (p.getLast?.getD []).all isASCIIDigit) = true
    · simp only [hd, ↓reduceIte]
      rw [execLoopFreeStmts_cons, lf_returnBool]
    · have hd_f : (!(p.getLast?.getD []).isEmpty && (p.getLast?.getD []).all isASCIIDigit) = false :=
        Bool.eq_false_iff.mpr hd
      simp only [hd_f, Bool.false_eq_true, ↓reduceIte]
      rw [execLoopFreeStmts_cons, lf_ifThen]
      rcases (⟨_, rfl⟩ : ∃ r, parseIPv4Number (String.ofList (p.getLast?.getD [])) = r) with ⟨pn, hpn⟩
      dsimp only [evalHostCond, getHostStr, parseIPv4NumberList]
      simp only [hpn]
      cases pn with
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          rw [execLoopFreeStmts_cons, lf_returnBool]
      | some v =>
          simp only [Option.isSome_some, ↓reduceIte]
          rw [execLoopFreeStmts_cons, lf_returnBool]
  by_cases hlast : ((splitOnChar '.' inp.toList).getLast? == some []) = true
  · simp only [hlast, ↓reduceIte]
    rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, execSimpleHostAssign]
    rw [execLoopFreeStmts_nil]
    dsimp only
    exact htail ({ input := inp, parts := (splitOnChar '.' inp.toList).dropLast }) _ rfl
  · have hlast_f : ((splitOnChar '.' inp.toList).getLast? == some []) = false := Bool.eq_false_iff.mpr hlast
    simp only [hlast_f, Bool.false_eq_true, ↓reduceIte]
    exact htail ({ input := inp, parts := splitOnChar '.' inp.toList }) _ rfl

theorem endsInNumber_eq_endsInNumberHostSpec (inp : String) :
    endsInNumber inp = endsInNumberHostSpec inp := by
  rw [endsInNumber_eq_ref]
  unfold endsInNumberRef endsInNumberHostSpec
  by_cases hemp : inp.isEmpty = true
  · have hnil : inp.toList = [] := by
      cases h : inp.toList with
      | nil => rfl
      | cons c cs =>
          have hf := isEmpty_false_of_toList_cons inp c cs h
          rw [hf] at hemp; cases hemp
    simp [hemp, hnil, splitOnChar, parseIPv4Number_eq_ref, parseIPv4NumberRef]
  · have hemp_f : inp.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hemp_f, Bool.false_eq_true, ↓reduceIte]
    have hp_ne : (let parts := splitOnChar '.' inp.toList
        if parts.getLast? == some [] then parts.dropLast else parts) ≠ [] := by
      cases hcs : inp.toList with
      | nil =>
          have hs : inp = "" := String.ext (by simpa using hcs)
          subst hs
          exact False.elim (hemp rfl)
      | cons c rest =>
          have hsp := splitOnChar_ne_nil '.' (c :: rest)
          match hparts : splitOnChar '.' (c :: rest) with
          | [] => exact False.elim (hsp hparts)
          | [x] =>
              have hx_ne : x ≠ [] := by
                have hback := splitOnChar_intercalate '.' (c :: rest)
                rw [hparts] at hback
                simp only [List.intercalate_singleton] at hback
                intro hx0; rw [hx0] at hback; cases hback
              have hgl : ([x] : List (List Char)).getLast? = some x := rfl
              dsimp only
              cases hlast : ([x] : List (List Char)).getLast? == some []
              · simp
              · rw [hgl] at hlast
                have hxeq : x = [] := eq_of_beq hlast
                exact False.elim (hx_ne hxeq)
          | x :: y :: zs =>
              dsimp only
              cases hlast : (x :: y :: zs).getLast? == some []
              · simp
              · simp [List.dropLast]
    cases hps : (let parts := splitOnChar '.' inp.toList
        if parts.getLast? == some [] then parts.dropLast else parts).getLast? with
    | none => exact False.elim (hp_ne (List.getLast?_eq_none_iff.mp hps))
    | some last =>
        simp only [Option.getD_some]
        by_cases hall : (!last.isEmpty && last.all isASCIIDigit) = true
        · simp [hall]
        · have hall_f : (!last.isEmpty && last.all isASCIIDigit) = false := Bool.eq_false_iff.mpr hall
          simp only [hall_f, Bool.false_eq_true, ↓reduceIte]
          rw [parseIPv4Number_eq_ref]
          unfold parseIPv4NumberRef ipv4NumberPrefixSplit
          cases hl : last with
          | nil => simp
          | cons c1 r1 =>
              cases r1 with
              | nil =>
                  simp only [String.toList_ofList, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                  have hr10 : (isHostRadixDigit 10) = isASCIIDigit := funext fun x => rfl
                  rw [hr10]
                  cases hc1 : isASCIIDigit c1 <;> simp [hc1]
              | cons c2 r2 =>
                  simp only [String.toList_ofList, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                  have hr16 : (isHostRadixDigit 16) = isASCIIHexDigit := funext fun x => rfl
                  have hr8 : (isHostRadixDigit 8) = (fun c => '0' ≤ c && c ≤ '7') := funext fun x => rfl
                  have hr10 : (isHostRadixDigit 10) = isASCIIDigit := funext fun x => rfl
                  by_cases h0 : c1 = '0'
                  · subst h0
                    by_cases hx : c2 = 'x' ∨ c2 = 'X'
                    · rcases hx with rfl | rfl <;>
                        (cases r2 with
                         | nil => simp
                         | cons a as =>
                             simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hr16]
                             cases (a :: as).all isASCIIHexDigit <;> simp)
                    · have hnx : c2 ≠ 'x' := fun h => hx (Or.inl h)
                      have hnX : c2 ≠ 'X' := fun h => hx (Or.inr h)
                      change (let (rest, radix, validationErr) := ipv4NumberPrefixSplit ('0' :: c2 :: r2);
                          (if rest.isEmpty then some (0, true) else if !rest.all (isHostRadixDigit radix) then none
                           else some (parseHostRadix radix rest, validationErr))).isSome = _
                      rw [ipv4NumberPrefixSplit_octal c2 r2 hnx hnX]
                      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hr8]
                      by_cases hall8 : (c2 :: r2).all (fun c => '0' ≤ c && c ≤ '7') = true
                      · simp only [hall8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
                      · have hall8_f : (c2 :: r2).all (fun c => '0' ≤ c && c ≤ '7') = false :=
                          Bool.eq_false_iff.mpr hall8
                        simp only [hall8_f, Bool.not_false, ↓reduceIte, Option.isSome_none]
                  · change (let (rest, radix, validationErr) := ipv4NumberPrefixSplit (c1 :: c2 :: r2);
                        (if rest.isEmpty then some (0, true) else if !rest.all (isHostRadixDigit radix) then none
                         else some (parseHostRadix radix rest, validationErr))).isSome = _
                    rw [ipv4NumberPrefixSplit_dec c1 c2 r2 h0]
                    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hr10]
                    by_cases hall10 : (c1 :: c2 :: r2).all isASCIIDigit = true
                    · simp only [hall10, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
                      split
                      · next heq => cases heq
                      · next heq => cases heq; exact False.elim (h0 rfl)
                      · next heq => cases heq; exact False.elim (h0 rfl)
                      · next heq => cases heq; exact False.elim (h0 rfl)
                      · rfl
                    · have hall10_f : (c1 :: c2 :: r2).all isASCIIDigit = false := Bool.eq_false_iff.mpr hall10
                      simp only [hall10_f, Bool.not_false, ↓reduceIte, Option.isSome_none]
                      split
                      · next heq => cases heq
                      · next heq => cases heq; exact False.elim (h0 rfl)
                      · next heq => cases heq; exact False.elim (h0 rfl)
                      · next heq => cases heq; exact False.elim (h0 rfl)
                      · rfl

/-- Functional reference for parsing IPv4 parts (`ipv4ParserSpec`). -/
def parseIPv4Parts :
    List (List Char) → List Nat → List ValidationError → Option (List Nat) × List ValidationError
  | [], nums, errs => (some nums, errs)
  | p :: ps, nums, errs =>
      match parseIPv4Number (String.ofList p) with
      | none => (none, errs ++ [.ipv4NonNumericPart])
      | some (num, isNonDec) =>
          let errs' := if isNonDec then errs ++ [.ipv4NonDecimalPart] else errs
          parseIPv4Parts ps (nums ++ [num]) errs'

def ipv4TailRef (parts1 : List (List Char)) (errs2 : List ValidationError) :
    ParseOutcome UInt32 :=
  if parts1.length > 4 then ⟨none, errs2 ++ [.ipv4TooManyParts]⟩
  else
    let (nums?, errs3) := parseIPv4Parts parts1 [] errs2
    match nums? with
    | none => ⟨none, errs3⟩
    | some numbers =>
        let errs4 := if numbers.any (· > 255) then errs3 ++ [.ipv4OutOfRangePart] else errs3
        if numbers.dropLast.any (· > 255) then ⟨none, errs4⟩
        else
          match numbers.getLast? with
          | none => ⟨none, errs4⟩
          | some lastNum =>
              if lastNum ≥ pow256 (5 - numbers.length) then ⟨none, errs4⟩
              else
                let ipv4 := (numbers.dropLast.zipIdx).foldl
                  (fun acc (n, c) => acc + n * pow256 (3 - c)) lastNum
                ⟨some (UInt32.ofNat ipv4), errs4⟩

/-- Functional reference for `ipv4Parser` (`ipv4ParserSpec`). -/
def ipv4ParserRef (inp : String) : ParseOutcome UInt32 :=
  let parts := splitOnChar '.' inp.toList
  let (parts1, errs1) :=
    if parts.getLast? == some [] then
      let errs := [.ipv4EmptyPart]
      if parts.length > 1 then (parts.dropLast, errs) else (parts, errs)
    else (parts, [])
  let errs2 := if parts1.length < 4 then errs1 ++ [.ipv4TooFewParts] else errs1
  ipv4TailRef parts1 errs2

private theorem execForParts_ipv4 (ps : List (List Char)) (env : HostEnv) :
    let (env', sig) := execForParts
      [ .letVar .ipv4Result (.runIPv4NumberParser .part)
      , .ifThen (.varIsFailure .ipv4Result) [.emitError .ipv4NonNumericPart, .returnFailure]
      , .ifThen (.tupleFlagTrue .ipv4Result 1) [.emitError .ipv4NonDecimalPart]
      , .appendList .numbers (.tupleElem .ipv4Result 0) ] ps env
    let (nums?, errs') := parseIPv4Parts ps env.numbers env.errors
    match nums? with
    | none => sig = .fail ∧ env'.errors = errs'
    | some ns => sig = .normal ∧ env'.numbers = ns ∧ env'.errors = errs' := by
  induction ps generalizing env with
  | nil => rw [execForParts_nil]; simp [parseIPv4Parts]
  | cons p ps ih =>
      rw [execForParts_cons, parseIPv4Parts]
      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
      dsimp only [execSingleLoopStep]
      cases hp : parseIPv4Number (String.ofList p) with
      | none =>
          simp only
          rw [execGeneralStmts_cons, gs_ifThen]
          simp only [evalHostCond, Option.isNone_none, ↓reduceIte]
          rw [execGeneralStmts_emitError_fail]
          simp
      | some res =>
          rcases res with ⟨num, fl⟩
          rw [execGeneralStmts_cons, gs_ifThen]
          simp only [evalHostCond, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          rw [execGeneralStmts_cons, gs_ifThen]
          cases fl with
          | false =>
              simp only [evalHostCond, Bool.false_eq_true, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
              dsimp only [execSingleLoopStep]
              rw [execGeneralStmts_nil]
              exact ih ({ env with
                part := p, ipv4Result := some (num, false), numbers := env.numbers ++ [num] })
          | true =>
              simp only [evalHostCond, ↓reduceIte]
              rw [execGeneralStmts_emitError_only]
              dsimp only
              rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
              dsimp only [execSingleLoopStep]
              rw [execGeneralStmts_nil]
              exact ih ({ env with
                part := p, ipv4Result := some (num, true),
                numbers := env.numbers ++ [num], errors := env.errors ++ [.ipv4NonDecimalPart] })

private def foldIPv4Nums (ns : List Nat) (counter ipv4Acc : Nat) : Nat :=
  match ns with
  | [] => ipv4Acc
  | x :: xs => foldIPv4Nums xs (counter + 1) (ipv4Acc + x * pow256 (3 - counter))

private theorem foldIPv4Nums_eq_zipIdx (ns : List Nat) (k acc : Nat) :
    foldIPv4Nums ns k acc =
      (ns.zipIdx k).foldl (fun a p => a + p.1 * pow256 (3 - p.2)) acc := by
  induction ns generalizing k acc with
  | nil => rfl
  | cons x xs ih =>
      simp only [foldIPv4Nums, List.zipIdx_cons, List.foldl_cons]
      exact ih (k + 1) (acc + x * pow256 (3 - k))

private theorem execForNums_ipv4 (ns : List Nat) (env : HostEnv) :
    let (env', sig) := execForNums
      [ .incrIPv4By (.ipv4AddTerm .n .counter)
      , .incrVar .counter 1 ] ns env
    sig = .normal ∧ env'.ipv4 = foldIPv4Nums ns env.counter env.ipv4 ∧
      env'.errors = env.errors := by
  induction ns generalizing env with
  | nil => rw [execForNums_nil]; simp [foldIPv4Nums]
  | cons x xs ih =>
      rw [execForNums_cons, foldIPv4Nums]
      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
      dsimp only [execSingleLoopStep]
      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
      dsimp only [execSingleLoopStep]
      rw [execGeneralStmts_nil]
      exact ih ({ env with
        n := x, ipv4 := env.ipv4 + x * pow256 (3 - env.counter), counter := env.counter + 1 })

private def ipv4TailStmts : List HostStmt :=
  ipv4ParserSpec.steps.drop 3

private theorem execIpv4Tail_eq (env : HostEnv) :
    (let res := execGeneralStmts ipv4TailStmts env
     match res.snd with | .ret (.ipv4 a) => ⟨some a, res.fst.errors⟩ | _ => ⟨none, res.fst.errors⟩) =
      ipv4TailRef env.parts env.errors := by
  unfold ipv4TailStmts ipv4ParserSpec ipv4TailRef
  rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
  rw [execGeneralStmts_cons, gs_ifThen]
  simp only [evalHostCond]
  by_cases hgt4 : env.parts.length > 4
  · simp only [hgt4, decide_true, ↓reduceIte]
    rw [execGeneralStmts_emitError_fail]
  · simp only [hgt4, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
    dsimp only [execSingleLoopStep]
    rw [execGeneralStmts_cons, gs_forParts]
    have hp := execForParts_ipv4 env.parts ({ env with numbers := [] })
    dsimp only at hp
    generalize execForParts _ env.parts ({ env with numbers := [] }) = resParts at hp ⊢
    rcases resParts with ⟨envP, sigP⟩
    cases hnums : (parseIPv4Parts env.parts [] env.errors).1 with
    | none =>
        rw [hnums] at hp
        rcases hp with ⟨rfl, herrP⟩
        dsimp only at herrP
        simp [herrP]
    | some numbers =>
        rw [hnums] at hp
        rcases hp with ⟨rfl, hnums_eq, herr_eq⟩
        dsimp only at hnums_eq herr_eq ⊢
        rw [execGeneralStmts_cons, gs_ifThen]
        simp only [evalHostCond, hnums_eq]
        have hstep_out : ∀ (envQ : HostEnv) (hq_nums : envQ.numbers = numbers),
            (match (execGeneralStmts
               [ .ifThen (.anyButLastItemGt .numbers 255) [.returnFailure]
               , .ifThen (.lastItemGePow256 .numbers) [.returnFailure]
               , .letVar .ipv4 (.lastItem .numbers)
               , .removeLastItem .numbers
               , .letVar .counter (.natLit 0)
               , .forEach .n .numbers
                   [ .incrIPv4By (.ipv4AddTerm .n .counter)
                   , .incrVar .counter 1 ]
               , .returnExpr (.var .ipv4) ] envQ).snd with
             | .ret (.ipv4 a) =>
                 (⟨some a, (execGeneralStmts
                   [ .ifThen (.anyButLastItemGt .numbers 255) [.returnFailure]
                   , .ifThen (.lastItemGePow256 .numbers) [.returnFailure]
                   , .letVar .ipv4 (.lastItem .numbers)
                   , .removeLastItem .numbers
                   , .letVar .counter (.natLit 0)
                   , .forEach .n .numbers
                       [ .incrIPv4By (.ipv4AddTerm .n .counter)
                       , .incrVar .counter 1 ]
                   , .returnExpr (.var .ipv4) ] envQ).fst.errors⟩ : ParseOutcome UInt32)
             | _ =>
                 (⟨none, (execGeneralStmts
                   [ .ifThen (.anyButLastItemGt .numbers 255) [.returnFailure]
                   , .ifThen (.lastItemGePow256 .numbers) [.returnFailure]
                   , .letVar .ipv4 (.lastItem .numbers)
                   , .removeLastItem .numbers
                   , .letVar .counter (.natLit 0)
                   , .forEach .n .numbers
                       [ .incrIPv4By (.ipv4AddTerm .n .counter)
                       , .incrVar .counter 1 ]
                   , .returnExpr (.var .ipv4) ] envQ).fst.errors⟩ : ParseOutcome UInt32)) =
            (if numbers.dropLast.any (· > 255) then (⟨none, envQ.errors⟩ : ParseOutcome UInt32)
             else match numbers.getLast? with
               | none => (⟨none, envQ.errors⟩ : ParseOutcome UInt32)
               | some lastNum =>
                   if lastNum ≥ pow256 (5 - numbers.length) then (⟨none, envQ.errors⟩ : ParseOutcome UInt32)
                   else (⟨some (UInt32.ofNat ((numbers.dropLast.zipIdx).foldl
                     (fun acc (n, c) => acc + n * pow256 (3 - c)) lastNum)), envQ.errors⟩ : ParseOutcome UInt32)) := by
          intro envQ hq_nums
          rw [execGeneralStmts_cons, gs_ifThen]
          simp only [evalHostCond, hq_nums]
          by_cases hdb : numbers.dropLast.any (· > 255) = true
          · simp only [hdb, ↓reduceIte]
            rw [execGeneralStmts_returnFailure_only]
          · have hdb_f : numbers.dropLast.any (· > 255) = false := Bool.eq_false_iff.mpr hdb
            simp only [hdb_f, Bool.false_eq_true, ↓reduceIte]
            rw [execGeneralStmts_cons, gs_ifThen]
            simp only [evalHostCond, hq_nums]
            cases hgl : numbers.getLast? with
            | none =>
                simp only [↓reduceIte]
                rw [execGeneralStmts_returnFailure_only]
            | some lastNum =>
                by_cases hpow : lastNum ≥ pow256 (5 - numbers.length)
                · simp only [hpow, decide_true, ↓reduceIte]
                  rw [execGeneralStmts_returnFailure_only]
                · simp only [hpow, decide_false, Bool.false_eq_true, ↓reduceIte]
                  rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                  dsimp only [execSingleLoopStep]
                  rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                  dsimp only [execSingleLoopStep]
                  rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                  dsimp only [execSingleLoopStep]
                  rw [execGeneralStmts_cons, gs_forNums]
                  have hfn := execForNums_ipv4 envQ.numbers.dropLast
                    ({ envQ with
                      numbers := envQ.numbers.dropLast,
                      ipv4 := envQ.numbers.getLast?.getD 0,
                      counter := 0 })
                  dsimp only at hfn
                  generalize execForNums _ envQ.numbers.dropLast _ = resN at hfn
                  rcases resN with ⟨envN, sigN⟩
                  rcases hfn with ⟨rfl, hipv, herrN⟩
                  dsimp only at hipv herrN ⊢
                  rw [execGeneralStmts_cons, gs_returnIPv4]
                  simp only [hipv, herrN, hq_nums, hgl, Option.getD_some]
                  congr 2; congr 1
                  rw [foldIPv4Nums_eq_zipIdx numbers.dropLast 0 lastNum]
        by_cases hany : numbers.any (· > 255) = true
        · simp only [hany, ↓reduceIte]
          rw [execGeneralStmts_emitError_only]
          dsimp only
          simpa [herr_eq] using
            hstep_out ({ envP with errors := envP.errors ++ [.ipv4OutOfRangePart] }) (by simpa using hnums_eq)
        · have hany_f : numbers.any (· > 255) = false := Bool.eq_false_iff.mpr hany
          simp only [hany_f, Bool.false_eq_true, ↓reduceIte]
          simpa [herr_eq] using hstep_out envP hnums_eq

theorem ipv4Parser_eq_ref (inp : String) : ipv4Parser inp = ipv4ParserRef inp := by
  have hprefix :
      execGeneralStmts (ipv4ParserSpec.steps.take 3) { input := inp } =
        (let parts := splitOnChar '.' inp.toList
         let (parts1, errs1) :=
           if parts.getLast? == some [] then
             let errs := [.ipv4EmptyPart]
             if parts.length > 1 then (parts.dropLast, errs) else (parts, errs)
           else (parts, [])
         let errs2 := if parts1.length < 4 then errs1 ++ [.ipv4TooFewParts] else errs1
         ({ input := inp, parts := parts1, errors := errs2 }, .normal)) := by
    dsimp only [ipv4ParserSpec]
    rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_zero]
    rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
    dsimp only [execSingleLoopStep]
    rw [execGeneralStmts_cons, gs_ifThen]
    simp only [evalHostCond]
    by_cases hgl : ((splitOnChar '.' inp.toList).getLast? == some []) = true
    · simp only [hgl, ↓reduceIte]
      rw [execGeneralStmts_cons, gs_emitError]
      dsimp only
      rw [execGeneralStmts_cons, gs_ifThen]
      simp only [evalHostCond]
      by_cases hgt1 : (splitOnChar '.' inp.toList).length > 1
      · simp only [hgt1, decide_true, ↓reduceIte]
        rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
        dsimp only [execSingleLoopStep]
        simp only [execGeneralStmts_nil]
        rw [execGeneralStmts_cons, gs_ifThen]
        simp only [evalHostCond]
        by_cases hlt4 : (splitOnChar '.' inp.toList).dropLast.length < 4
        · simp only [hlt4, decide_true, ↓reduceIte]
          rw [execGeneralStmts_emitError_only]
          simp only [execGeneralStmts_nil, List.nil_append]
        · simp only [hlt4, decide_false, Bool.false_eq_true, ↓reduceIte]
          simp only [execGeneralStmts_nil, List.nil_append]
      · simp only [hgt1, decide_false, Bool.false_eq_true, ↓reduceIte]
        simp only [execGeneralStmts_nil]
        rw [execGeneralStmts_cons, gs_ifThen]
        simp only [evalHostCond]
        by_cases hlt4 : (splitOnChar '.' inp.toList).length < 4
        · simp only [hlt4, decide_true, ↓reduceIte]
          rw [execGeneralStmts_emitError_only]
          simp only [execGeneralStmts_nil, List.nil_append]
        · simp only [hlt4, decide_false, Bool.false_eq_true, ↓reduceIte]
          simp only [execGeneralStmts_nil, List.nil_append]
    · have hgl_f : ((splitOnChar '.' inp.toList).getLast? == some []) = false := Bool.eq_false_iff.mpr hgl
      simp only [hgl_f, Bool.false_eq_true, ↓reduceIte]
      rw [execGeneralStmts_cons, gs_ifThen]
      simp only [evalHostCond]
      by_cases hlt4 : (splitOnChar '.' inp.toList).length < 4
      · simp only [hlt4, decide_true, ↓reduceIte]
        rw [execGeneralStmts_emitError_only]
        simp only [execGeneralStmts_nil]
      · simp only [hlt4, decide_false, Bool.false_eq_true, ↓reduceIte]
        simp only [execGeneralStmts_nil]
  have hsplit : ipv4ParserSpec.steps = ipv4ParserSpec.steps.take 3 ++ ipv4TailStmts := rfl
  unfold ipv4Parser
  rw [hsplit, execGeneralStmts_append, hprefix]
  dsimp only
  exact execIpv4Tail_eq _

/-! ## IPv6 Reference Helpers & Exact AST Bridges -/

/-- Scan up to 4 hex digits for one IPv6 piece (`scanHex4` loop in `ipv6ParserSpec`). -/
def scanHex4Aux (cs : List Char) (ptr val len : Nat) : Nat × Nat × Nat :=
  if _hlen : len < 4 then
    if hptr : ptr < cs.length then
      let c := cs[ptr]
      if isASCIIHexDigit c then
        scanHex4Aux cs (ptr + 1) (val * 16 + hexDigitVal c) (len + 1)
      else (val, len, ptr)
    else (val, len, ptr)
  else (val, len, ptr)
termination_by 4 - len

theorem scanHex4Aux_bounds (cs : List Char) (ptr val len : Nat) (hptr : ptr ≤ cs.length) :
    let res := scanHex4Aux cs ptr val len
    ptr ≤ res.2.2 ∧ res.2.2 ≤ cs.length ∧ len ≤ res.2.1 := by
  unfold scanHex4Aux
  split
  · split
    · next hlt =>
      dsimp only
      split
      · have ih := scanHex4Aux_bounds cs (ptr + 1) (val * 16 + hexDigitVal cs[ptr]) (len + 1) hlt
        omega
      · exact ⟨Nat.le_refl _, hptr, Nat.le_refl _⟩
    · exact ⟨Nat.le_refl _, hptr, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, hptr, Nat.le_refl _⟩
termination_by 4 - len

theorem scanHex4Aux_sub (cs : List Char) (ptr val len : Nat) :
    (scanHex4Aux cs ptr val len).2.2 + len = ptr + (scanHex4Aux cs ptr val len).2.1 := by
  rw [scanHex4Aux.eq_def]
  split
  · split
    · next hlt =>
      dsimp only
      split
      · have ih := scanHex4Aux_sub cs (ptr + 1) (val * 16 + hexDigitVal cs[ptr]) (len + 1)
        omega
      · simp
    · simp
  · simp
termination_by 4 - len

private theorem decDigitVal_le_nine (c : Char) (hd : isASCIIDigit c = true) :
    decDigitVal c ≤ 9 := by
  simp only [isASCIIDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
  unfold decDigitVal
  simp only [isASCIIDigit, hd, decide_true, Bool.and_self, ↓reduceIte]
  have h0 : '0'.toNat = 48 := rfl
  have h9 : '9'.toNat = 57 := rfl
  have hle : c.toNat ≤ 57 := by omega
  have hge : 48 ≤ c.toNat := by omega
  omega

/-- Scan decimal octet in IPv4-in-IPv6 (`ipv4InIPv6Digits` loop in `ipv6ParserSpec`). -/
def scanIPv4InIPv6Octet (cs : List Char) (ptr : Nat) (acc : Option Nat) :
    Option (Nat × Nat) × Option ValidationError :=
  if hptr : ptr < cs.length then
    let c := cs[ptr]
    if isASCIIDigit c then
      let num := decDigitVal c
      match acc with
      | none => scanIPv4InIPv6Octet cs (ptr + 1) (some num)
      | some 0 => (none, some .ipv4InIPv6InvalidCodePoint)
      | some a =>
          let nv := a * 10 + num
          if nv > 255 then (none, some .ipv4InIPv6OutOfRangePart)
          else scanIPv4InIPv6Octet cs (ptr + 1) (some nv)
    else
      match acc with
      | none => (none, some .ipv4InIPv6InvalidCodePoint)
      | some a => (some (a, ptr), none)
  else
    match acc with
    | none => (none, some .ipv4InIPv6InvalidCodePoint)
    | some a => (some (a, ptr), none)
termination_by cs.length - ptr

theorem scanIPv4InIPv6Octet_bounds (cs : List Char) (ptr : Nat) (acc : Option Nat)
    (hptr : ptr ≤ cs.length) (_hacc : ∀ a, acc = some a → a ≤ 255) :
    ∀ v nextPtr, (scanIPv4InIPv6Octet cs ptr acc).1 = some (v, nextPtr) →
      (acc = none → ptr < nextPtr) ∧ ptr ≤ nextPtr ∧ nextPtr ≤ cs.length := by
  intro v nextPtr ho
  revert _hacc
  cases acc with
  | none =>
      intro _hacc
      rw [scanIPv4InIPv6Octet.eq_def] at ho
      split at ho
      · next hlt =>
        dsimp only at ho
        split at ho
        · next hdig =>
          have hle9 := decDigitVal_le_nine cs[ptr] hdig
          have ih := scanIPv4InIPv6Octet_bounds cs (ptr + 1) (some (decDigitVal cs[ptr])) hlt
            (fun _ ha => by cases ha; omega) v nextPtr ho
          omega
        · cases ho
      · cases ho
  | some a =>
      intro _hacc
      cases a with
      | zero =>
          rw [scanIPv4InIPv6Octet.eq_def] at ho
          split at ho
          · dsimp only at ho
            split at ho
            · cases ho
            · simp only [Option.some.injEq, Prod.mk.injEq] at ho
              rcases ho with ⟨_, rfl⟩
              exact ⟨(fun h => by cases h), Nat.le_refl _, hptr⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨_, rfl⟩
            exact ⟨(fun h => by cases h), Nat.le_refl _, hptr⟩
      | succ k =>
          rw [scanIPv4InIPv6Octet.eq_def] at ho
          split at ho
          · next hlt =>
            dsimp only at ho
            split at ho
            · next hdig =>
              split at ho
              · next heq => cases heq
              · next heq => cases heq
              · next a _ heq =>
                cases heq
                split at ho
                · cases ho
                · have ih := scanIPv4InIPv6Octet_bounds cs (ptr + 1) _ hlt
                    (fun _ ha => by cases ha; omega) v nextPtr ho
                  omega
            · simp only [Option.some.injEq, Prod.mk.injEq] at ho
              rcases ho with ⟨_, rfl⟩
              exact ⟨(fun h => by cases h), Nat.le_refl _, hptr⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at ho
            rcases ho with ⟨_, rfl⟩
            exact ⟨(fun h => by cases h), Nat.le_refl _, hptr⟩
termination_by cs.length - ptr

/-- Functional reference for `ipv4InIPv6Outer` loop (`ipv6ParserSpec`). -/
def ipv4InIPv6Loop (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex numbersSeen : Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat) × List ValidationError :=
  if hptr : ptr < cs.length then
    if numbersSeen == 0 || (cs[ptr] == '.' && numbersSeen < 4) then
      let p := if numbersSeen > 0 then ptr + 1 else ptr
      match ho : (scanIPv4InIPv6Octet cs p none) with
      | (none, err?) => (none, match err? with | some e => errs ++ [e] | none => errs)
      | (some (ipv4Piece, nextPtr), _) =>
          have hp_le : p ≤ cs.length := by dsimp only [p]; split <;> omega
          have hb : p < nextPtr :=
            (scanIPv4InIPv6Octet_bounds cs p none hp_le (fun _ h => by cases h) ipv4Piece nextPtr
              (by rw [ho])).1 rfl
          have _hterm : cs.length - nextPtr < cs.length - ptr := by
            dsimp only [p] at hb; split at hb <;> omega
          let curVal := (address[pieceIndex]?.getD 0).toNat
          let address' := address.set pieceIndex (UInt16.ofNat (curVal * 0x100 + ipv4Piece))
          let numbersSeen' := numbersSeen + 1
          let pieceIndex' := if numbersSeen' == 2 || numbersSeen' == 4 then pieceIndex + 1 else pieceIndex
          ipv4InIPv6Loop cs nextPtr address' pieceIndex' numbersSeen' errs
    else (none, errs ++ [.ipv4InIPv6InvalidCodePoint])
  else
    if numbersSeen != 4 then (none, errs ++ [.ipv4InIPv6TooFewParts])
    else (some (address, pieceIndex), errs)
termination_by cs.length - ptr

/-- Functional reference for `ipv6Main` loop (`ipv6ParserSpec`). -/
def ipv6Loop (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex : Nat) (compress : Option Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat × Option Nat) × List ValidationError :=
  if hptr : ptr < cs.length then
    if pieceIndex == 8 then (none, errs ++ [.ipv6TooManyPieces])
    else if cs[ptr] == ':' then
      if compress.isSome then (none, errs ++ [.ipv6MultipleCompression])
      else ipv6Loop cs (ptr + 1) address (pieceIndex + 1) (some (pieceIndex + 1)) errs
    else
      let res := scanHex4Aux cs ptr 0 0
      let val := res.1
      let length := res.2.1
      let nextPtr := res.2.2
      have hb := scanHex4Aux_bounds cs ptr 0 0 (Nat.le_of_lt hptr)
      have _hle_ptr : ptr ≤ nextPtr := hb.1
      have _hle_cs : nextPtr ≤ cs.length := hb.2.1
      if hnp : nextPtr < cs.length then
        if cs[nextPtr] == '.' then
          if length == 0 then (none, errs ++ [.ipv4InIPv6InvalidCodePoint])
          else if pieceIndex > 6 then (none, errs ++ [.ipv4InIPv6TooManyPieces])
          else
            match (ipv4InIPv6Loop cs ptr address pieceIndex 0 errs) with
            | (none, errs') => (none, errs')
            | (some (addr', pIdx'), errs') => (some (addr', pIdx', compress), errs')
        else if cs[nextPtr] == ':' then
          if hge : nextPtr + 1 ≥ cs.length then (none, errs ++ [.ipv6InvalidCodePoint])
          else
            let errs' := if length > 1 && val < pow16 (length - 1) then errs ++ [.ipv6PieceLeadingZero] else errs
            let address' := address.set pieceIndex (UInt16.ofNat val)
            have _hterm : cs.length - (nextPtr + 1) < cs.length - ptr := by omega
            ipv6Loop cs (nextPtr + 1) address' (pieceIndex + 1) compress errs'
        else (none, errs ++ [.ipv6InvalidCodePoint])
      else
        let errs' := if length > 1 && val < pow16 (length - 1) then errs ++ [.ipv6PieceLeadingZero] else errs
        let address' := address.set pieceIndex (UInt16.ofNat val)
        have _hnp_eq : nextPtr = cs.length := by omega
        have _hterm : cs.length - nextPtr < cs.length - ptr := by omega
        ipv6Loop cs nextPtr address' (pieceIndex + 1) compress errs'
  else
    (some (address, pieceIndex, compress), errs)
termination_by cs.length - ptr

/-- Functional reference for `ipv6CompressSwap` loop (`ipv6ParserSpec`). -/
def ipv6CompressSwapLoop (address : List UInt16) (compress pieceIndex swaps : Nat) : List UInt16 :=
  if hcond : pieceIndex != 0 && swaps > 0 then
    have _hsw : swaps > 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond.2
    let j := compress + swaps - 1
    let ai := address[pieceIndex]?.getD 0
    let aj := address[j]?.getD 0
    let addr1 := address.set pieceIndex aj
    let addr2 := addr1.set j ai
    ipv6CompressSwapLoop addr2 compress (pieceIndex - 1) (swaps - 1)
  else address
termination_by swaps

/-- Functional reference for `ipv6Parser` (`ipv6ParserSpec`). -/
def ipv6ParserRef (inp : String) : ParseOutcome (List UInt16) :=
  let cs := inp.toList
  let address := List.replicate 8 (0 : UInt16)
  let (res, errs) :=
    match cs with
    | ':' :: ':' :: _ => ipv6Loop cs 2 address 1 (some 1) []
    | ':' :: _ => (none, [.ipv6InvalidCompression])
    | _ => ipv6Loop cs 0 address 0 none []
  match res with
  | none => ⟨none, errs⟩
  | some (address1, pieceIndex1, compress1) =>
      match compress1 with
      | some cIdx =>
          let swaps := pieceIndex1 - cIdx
          ⟨some (ipv6CompressSwapLoop address1 cIdx 7 swaps), errs⟩
      | none =>
          if pieceIndex1 != 8 then ⟨none, errs ++ [.ipv6TooFewPieces]⟩
          else ⟨some address1, errs⟩

private theorem execWhileScanHex4_eq (rem : Nat) (env : HostEnv)
    (hrem : rem = 4 - env.length) :
    let (env', sig) := execWhileBound .scanHex4
      (.andCond (.varLtNat .length 4) .cIsASCIIHexDigit)
      [ .setVar .value (.hexAdd .value)
      , .incrVar .pointer 1
      , .incrVar .length 1 ] env rem
    let (v, l, p) := scanHex4Aux env.cs env.pointer env.value env.length
    sig = .normal ∧ env'.value = v ∧ env'.length = l ∧ env'.pointer = p ∧
      env'.cs = env.cs ∧ env'.address = env.address ∧ env'.pieceIndex = env.pieceIndex ∧
      env'.compress = env.compress ∧ env'.errors = env.errors := by
  induction rem generalizing env with
  | zero =>
      have hge4 : ¬ (env.length < 4) := by omega
      have hcond : evalHostCond parseIPv4NumberList endsInNumber env
          (.andCond (.varLtNat .length 4) .cIsASCIIHexDigit) = false := by
        simp [evalHostCond, getHostNat, hge4]
      rw [execWhileBound_false _ _ _ _ _ hcond, scanHex4Aux.eq_def]
      simp [hge4]
  | succ r ih =>
      have hlt4 : env.length < 4 := by omega
      rw [scanHex4Aux.eq_def]
      by_cases hptr : env.pointer < env.cs.length
      · have hch_some : env.cs[env.pointer]? = some env.cs[env.pointer] := List.getElem?_eq_getElem hptr
        by_cases hhex : isASCIIHexDigit env.cs[env.pointer] = true
        · have hcond : evalHostCond parseIPv4NumberList endsInNumber env
              (.andCond (.varLtNat .length 4) .cIsASCIIHexDigit) = true := by
            simp [evalHostCond, getHostNat, hlt4, hch_some, hhex]
          have hbody : execGeneralStmts
              [ .setVar .value (.hexAdd .value)
              , .incrVar .pointer 1
              , .incrVar .length 1 ] env =
              ({ env with
                value := env.value * 16 + hexDigitVal env.cs[env.pointer],
                pointer := env.pointer + 1,
                length := env.length + 1 }, .normal) := by
            rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
            simp only [execSingleLoopStep, hch_some, Option.getD_some]
            rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
            dsimp only [execSingleLoopStep]
            rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
            dsimp only [execSingleLoopStep]
            rw [execGeneralStmts_nil]
          rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
          have hmeq : loopMetric .scanHex4
              ({ env with
                value := env.value * 16 + hexDigitVal env.cs[env.pointer],
                pointer := env.pointer + 1,
                length := env.length + 1 }) = r := by
            simp only [loopMetric]; omega
          have hmetric : r < r + 1 := Nat.lt_succ_self r
          simp only [hmeq, hmetric, ↓reduceDIte, hlt4, ↓reduceDIte, hptr, hhex, ↓reduceIte]
          exact ih ({ env with
            value := env.value * 16 + hexDigitVal env.cs[env.pointer],
            pointer := env.pointer + 1,
            length := env.length + 1 }) (by dsimp only; omega)
        · have hhex_f : isASCIIHexDigit env.cs[env.pointer] = false := Bool.eq_false_iff.mpr hhex
          have hcond : evalHostCond parseIPv4NumberList endsInNumber env
              (.andCond (.varLtNat .length 4) .cIsASCIIHexDigit) = false := by
            simp [evalHostCond, hch_some, hhex_f]
          rw [execWhileBound_false _ _ _ _ _ hcond]
          simp [hlt4, hptr, hhex_f]
      · have hnone : env.cs[env.pointer]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hptr)
        have hcond : evalHostCond parseIPv4NumberList endsInNumber env
            (.andCond (.varLtNat .length 4) .cIsASCIIHexDigit) = false := by
          simp [evalHostCond, hnone]
        rw [execWhileBound_false _ _ _ _ _ hcond]
        simp [hlt4, hptr]

private theorem execWhileIPv4Digits_aux (rem : Nat) (env : HostEnv)
    (hrem : rem = env.cs.length - env.pointer) :
    let (env', sig) := execWhileBound .ipv4InIPv6Digits .cIsASCIIDigit
      [ .letVar .number .cDecimalVal
      , .ifElseChain
          [ (some (.varIsNull .ipv4Piece), [.setVar .ipv4Piece (.var .number)])
          , (some (.varEqNat .ipv4Piece 0), [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure])
          , (none, [.setVar .ipv4Piece (.decAdd .ipv4Piece .number)]) ]
      , .ifThen (.varGtNat .ipv4Piece 255) [.emitError .ipv4InIPv6OutOfRangePart, .returnFailure]
      , .incrVar .pointer 1 ] env rem
    match scanIPv4InIPv6Octet env.cs env.pointer env.ipv4Piece with
    | (none, err?) =>
        if env.ipv4Piece.isNone ∧ !(env.pointer < env.cs.length && match env.cs[env.pointer]? with | some c => isASCIIDigit c | none => false) then
          sig = .normal ∧ env'.errors = env.errors ∧ env'.pointer = env.pointer ∧ env'.ipv4Piece = none
        else
          sig = .fail ∧ env'.errors = (match err? with | some e => env.errors ++ [e] | none => env.errors)
    | (some (v, np), _) =>
        sig = .normal ∧ env'.ipv4Piece = some v ∧ env'.pointer = np ∧ env'.errors = env.errors ∧
          env'.cs = env.cs ∧ env'.address = env.address ∧ env'.pieceIndex = env.pieceIndex ∧
          env'.numbersSeen = env.numbersSeen ∧ env'.compress = env.compress := by
  induction rem generalizing env with
  | zero =>
      have hge : ¬ (env.pointer < env.cs.length) := by omega
      have hnone : env.cs[env.pointer]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      have hcond : evalHostCond parseIPv4NumberList endsInNumber env .cIsASCIIDigit = false := by
        simp [evalHostCond, hnone]
      rw [execWhileBound_false _ _ _ _ _ hcond, scanIPv4InIPv6Octet.eq_def]
      cases hacc : env.ipv4Piece <;> simp [hge, hacc]
  | succ r ih =>
      rw [scanIPv4InIPv6Octet.eq_def]
      by_cases hptr : env.pointer < env.cs.length
      · have hch_some : env.cs[env.pointer]? = some env.cs[env.pointer] := List.getElem?_eq_getElem hptr
        by_cases hdig : isASCIIDigit env.cs[env.pointer] = true
        · have hcond : evalHostCond parseIPv4NumberList endsInNumber env .cIsASCIIDigit = true := by
            simp [evalHostCond, hch_some, hdig]
          simp only [hptr, ↓reduceDIte, hdig, ↓reduceIte]
          cases hacc : env.ipv4Piece with
          | none =>
              have hle9 := decDigitVal_le_nine env.cs[env.pointer] hdig
              have hngt : ¬ (decDigitVal env.cs[env.pointer] > 255) := by omega
              have hbody : execGeneralStmts
                  [ .letVar .number .cDecimalVal
                  , .ifElseChain
                      [ (some (.varIsNull .ipv4Piece), [.setVar .ipv4Piece (.var .number)])
                      , (some (.varEqNat .ipv4Piece 0), [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure])
                      , (none, [.setVar .ipv4Piece (.decAdd .ipv4Piece .number)]) ]
                  , .ifThen (.varGtNat .ipv4Piece 255) [.emitError .ipv4InIPv6OutOfRangePart, .returnFailure]
                  , .incrVar .pointer 1 ] env =
                  ({ env with
                    number := decDigitVal env.cs[env.pointer],
                    ipv4Piece := some (decDigitVal env.cs[env.pointer]),
                    pointer := env.pointer + 1 }, .normal) := by
                rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                simp only [execSingleLoopStep, hch_some, Option.getD_some]
                rw [execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                simp only [evalHostCond, hacc, Option.isNone_none, ↓reduceIte]
                rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                dsimp only [execSingleLoopStep]
                rw [execGeneralStmts_nil]
                dsimp only
                rw [execGeneralStmts_cons, gs_ifThen]
                simp only [evalHostCond, getHostNat, Option.getD_some, hngt, decide_false,
                  Bool.false_eq_true, ↓reduceIte]
                rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                dsimp only [execSingleLoopStep]
                rw [execGeneralStmts_nil]
              rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
              have hmeq : loopMetric .ipv4InIPv6Digits
                  ({ env with
                    number := decDigitVal env.cs[env.pointer],
                    ipv4Piece := some (decDigitVal env.cs[env.pointer]),
                    pointer := env.pointer + 1 }) = r := by
                simp only [loopMetric]; omega
              have hmetric : r < r + 1 := Nat.lt_succ_self r
              simp only [hmeq, hmetric, ↓reduceDIte]
              have hih := ih ({ env with
                number := decDigitVal env.cs[env.pointer],
                ipv4Piece := some (decDigitVal env.cs[env.pointer]),
                pointer := env.pointer + 1 }) (by dsimp only; omega)
              simp only [Option.isNone_some, Bool.false_eq_true, false_and, ↓reduceIte] at hih
              simp only [Option.isNone_none, hch_some, hdig, Bool.and_true]
              exact hih
          | some a =>
              cases a with
              | zero =>
                  have hbody : execGeneralStmts
                      [ .letVar .number .cDecimalVal
                      , .ifElseChain
                          [ (some (.varIsNull .ipv4Piece), [.setVar .ipv4Piece (.var .number)])
                          , (some (.varEqNat .ipv4Piece 0), [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure])
                          , (none, [.setVar .ipv4Piece (.decAdd .ipv4Piece .number)]) ]
                      , .ifThen (.varGtNat .ipv4Piece 255) [.emitError .ipv4InIPv6OutOfRangePart, .returnFailure]
                      , .incrVar .pointer 1 ] env =
                      ({ env with
                        number := decDigitVal env.cs[env.pointer],
                        errors := env.errors ++ [.ipv4InIPv6InvalidCodePoint] }, .fail) := by
                    rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                    simp only [execSingleLoopStep, hch_some, Option.getD_some]
                    rw [execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                    simp only [evalHostCond, hacc, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
                    rw [gs_ifElse_some]
                    simp only [evalHostCond, getHostNat, Option.getD_some, beq_self_eq_true, ↓reduceIte]
                    rw [execGeneralStmts_emitError_fail]
                  rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
                  simp
              | succ k =>
                  let nv := (k + 1) * 10 + decDigitVal env.cs[env.pointer]
                  by_cases hgt : nv > 255
                  · have hbody : execGeneralStmts
                        [ .letVar .number .cDecimalVal
                        , .ifElseChain
                            [ (some (.varIsNull .ipv4Piece), [.setVar .ipv4Piece (.var .number)])
                            , (some (.varEqNat .ipv4Piece 0), [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure])
                            , (none, [.setVar .ipv4Piece (.decAdd .ipv4Piece .number)]) ]
                        , .ifThen (.varGtNat .ipv4Piece 255) [.emitError .ipv4InIPv6OutOfRangePart, .returnFailure]
                        , .incrVar .pointer 1 ] env =
                        ({ env with
                          number := decDigitVal env.cs[env.pointer],
                          ipv4Piece := some nv,
                          errors := env.errors ++ [.ipv4InIPv6OutOfRangePart] }, .fail) := by
                      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                      simp only [execSingleLoopStep, hch_some, Option.getD_some]
                      rw [execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                      simp only [evalHostCond, hacc, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
                      rw [gs_ifElse_some]
                      simp only [evalHostCond, getHostNat, Option.getD_some,
                        show (k + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, gs_ifElse_none]
                      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                      simp only [execSingleLoopStep, Option.getD_some]
                      rw [execGeneralStmts_nil]
                      dsimp only
                      rw [execGeneralStmts_cons, gs_ifThen]
                      simp only [evalHostCond, getHostNat, Option.getD_some, hgt, nv, decide_true, ↓reduceIte]
                      rw [execGeneralStmts_emitError_fail]
                    rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
                    simp [nv, hgt]
                  · have hbody : execGeneralStmts
                        [ .letVar .number .cDecimalVal
                        , .ifElseChain
                            [ (some (.varIsNull .ipv4Piece), [.setVar .ipv4Piece (.var .number)])
                            , (some (.varEqNat .ipv4Piece 0), [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure])
                            , (none, [.setVar .ipv4Piece (.decAdd .ipv4Piece .number)]) ]
                        , .ifThen (.varGtNat .ipv4Piece 255) [.emitError .ipv4InIPv6OutOfRangePart, .returnFailure]
                        , .incrVar .pointer 1 ] env =
                        ({ env with
                          number := decDigitVal env.cs[env.pointer],
                          ipv4Piece := some nv,
                          pointer := env.pointer + 1 }, .normal) := by
                      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                      simp only [execSingleLoopStep, hch_some, Option.getD_some]
                      rw [execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                      simp only [evalHostCond, hacc, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
                      rw [gs_ifElse_some]
                      simp only [evalHostCond, getHostNat, Option.getD_some,
                        show (k + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, gs_ifElse_none]
                      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                      simp only [execSingleLoopStep, Option.getD_some]
                      rw [execGeneralStmts_nil]
                      dsimp only
                      rw [execGeneralStmts_cons, gs_ifThen]
                      simp only [evalHostCond, getHostNat, Option.getD_some, hgt, nv, decide_false,
                        Bool.false_eq_true, ↓reduceIte]
                      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                      dsimp only [execSingleLoopStep]
                      rw [execGeneralStmts_nil]
                    rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
                    have hmeq : loopMetric .ipv4InIPv6Digits
                        ({ env with
                          number := decDigitVal env.cs[env.pointer],
                          ipv4Piece := some nv,
                          pointer := env.pointer + 1 }) = r := by
                      simp only [loopMetric]; omega
                    have hmetric : r < r + 1 := Nat.lt_succ_self r
                    simp only [hmeq, hmetric, ↓reduceDIte, hgt, nv]
                    exact ih ({ env with
                      number := decDigitVal env.cs[env.pointer],
                      ipv4Piece := some nv,
                      pointer := env.pointer + 1 }) (by dsimp only; omega)
        · have hdig_f : isASCIIDigit env.cs[env.pointer] = false := Bool.eq_false_iff.mpr hdig
          have hcond : evalHostCond parseIPv4NumberList endsInNumber env .cIsASCIIDigit = false := by
            simp [evalHostCond, hch_some, hdig_f]
          rw [execWhileBound_false _ _ _ _ _ hcond]
          cases hacc : env.ipv4Piece <;> simp [hdig_f, hptr, hacc]
      · have hnone : env.cs[env.pointer]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hptr)
        have hcond : evalHostCond parseIPv4NumberList endsInNumber env .cIsASCIIDigit = false := by
          simp [evalHostCond, hnone]
        rw [execWhileBound_false _ _ _ _ _ hcond]
        cases hacc : env.ipv4Piece <;> simp [hptr, hacc]

private def ipv4OuterBody : List HostStmt :=
  [ .letVar .ipv4Piece .nullLit
  , .ifThen (.varGtNat .numbersSeen 0)
      [ .ifElseChain
          [ (some (.andCond (.cIsChar '.' ".") (.varLtNat .numbersSeen 4)), [.incrVar .pointer 1])
          , (none, [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure]) ] ]
  , .ifThen .cNotASCIIDigit [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure]
  , .whileLoop .ipv4InIPv6Digits .cIsASCIIDigit
      [ .letVar .number .cDecimalVal
      , .ifElseChain
          [ (some (.varIsNull .ipv4Piece), [.setVar .ipv4Piece (.var .number)])
          , (some (.varEqNat .ipv4Piece 0), [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure])
          , (none, [.setVar .ipv4Piece (.decAdd .ipv4Piece .number)]) ]
      , .ifThen (.varGtNat .ipv4Piece 255) [.emitError .ipv4InIPv6OutOfRangePart, .returnFailure]
      , .incrVar .pointer 1 ]
  , .setAddressPiece .pieceIndex .ipv4Piece
  , .incrVar .numbersSeen 1
  , .ifThen (.orCond (.varEqNat .numbersSeen 2) (.varEqNat .numbersSeen 4))
      [.incrVar .pieceIndex 1] ]

private theorem execWhileIPv4Outer_eq (rem : Nat) (env : HostEnv)
    (hrem : rem = env.cs.length - env.pointer) (hptr : env.pointer ≤ env.cs.length) :
    let (env', sig) := execWhileBound .ipv4InIPv6Outer .cIsNotEOF ipv4OuterBody env rem
    match sig with
    | .fail =>
        ipv4InIPv6Loop env.cs env.pointer env.address env.pieceIndex env.numbersSeen env.errors =
          (none, env'.errors)
    | .normal =>
        (if env'.numbersSeen != 4 then (none, env'.errors ++ [.ipv4InIPv6TooFewParts])
         else (some (env'.address, env'.pieceIndex), env'.errors)) =
          ipv4InIPv6Loop env.cs env.pointer env.address env.pieceIndex env.numbersSeen env.errors ∧
        env'.cs = env.cs ∧ env'.compress = env.compress ∧ env'.pointer = env.cs.length
    | _ => False := by
  induction rem using Nat.strongRecOn generalizing env with
  | ind rem ih =>
  cases rem with
  | zero =>
      have hge : ¬ (env.pointer < env.cs.length) := by omega
      have hpeq : env.pointer = env.cs.length := by omega
      have hcond : evalHostCond parseIPv4NumberList endsInNumber env .cIsNotEOF = false := by
        simp [evalHostCond, hge]
      rw [execWhileBound_false _ _ _ _ _ hcond, ipv4InIPv6Loop.eq_def]
      simp only [hge, ↓reduceDIte]
      by_cases h4 : env.numbersSeen != 4 <;> simp [hpeq]
  | succ r =>
      have hlt : env.pointer < env.cs.length := by omega
      have hcond : evalHostCond parseIPv4NumberList endsInNumber env .cIsNotEOF = true := by
        simp [evalHostCond, hlt]
      rw [ipv4InIPv6Loop.eq_def]
      simp only [hlt, ↓reduceDIte]
      have hch_ptr : env.cs[env.pointer]? = some env.cs[env.pointer] := List.getElem?_eq_getElem hlt
      by_cases hok : (env.numbersSeen == 0 || (env.cs[env.pointer] == '.' && env.numbersSeen < 4)) = true
      · simp only [hok, ↓reduceIte]
        have hp_lt : (if env.numbersSeen > 0 then env.pointer + 1 else env.pointer) ≤ env.cs.length := by
          split <;> omega
        let envStep :=
          if env.numbersSeen > 0 then
            ({ env with
              ipv4Piece := none,
              pointer := env.pointer + 1 })
          else
            ({ env with
              ipv4Piece := none })
        have hprefix_step :
            execGeneralStmts (ipv4OuterBody.take 3) env =
              if _hdig : envStep.pointer < env.cs.length ∧
                  isASCIIDigit (env.cs[envStep.pointer]?.getD ' ') then
                (envStep, .normal)
              else
                ({ envStep with
                  errors := env.errors ++ [.ipv4InIPv6InvalidCodePoint] }, .fail) := by
          unfold ipv4OuterBody
          rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_zero]
          cases hns : env.numbersSeen with
          | zero =>
              rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
              dsimp only [execSingleLoopStep]
              rw [execGeneralStmts_cons, gs_ifThen]
              simp only [evalHostCond, getHostNat, hns, Nat.lt_irrefl, decide_false,
                Bool.false_eq_true, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_ifThen]
              simp only [evalHostCond, hch_ptr]
              dsimp only [envStep]
              simp only [hns, Nat.lt_irrefl, ↓reduceIte]
              by_cases hdig0 : isASCIIDigit env.cs[env.pointer] = true
              · simp only [hlt, hch_ptr, Option.getD_some, hdig0, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte, and_self, ↓reduceDIte]
                rw [execGeneralStmts_nil]
              · have hdig0_f : isASCIIDigit env.cs[env.pointer] = false := Bool.eq_false_iff.mpr hdig0
                simp only [hch_ptr, Option.getD_some, hdig0_f, Bool.not_false, ↓reduceIte,
                  Bool.false_eq_true, and_false, ↓reduceDIte]
                rw [execGeneralStmts_emitError_fail]
          | succ k =>
              have hdot : (env.cs[env.pointer] == '.' && env.numbersSeen < 4) = true := by
                simpa [hns] using hok
              have hdot1 : (env.cs[env.pointer] == '.') = true := (Bool.and_eq_true _ _).mp hdot |>.1
              have hdot_eq : env.cs[env.pointer] = '.' := beq_iff_eq.mp hdot1
              have hlt4 : k + 1 < 4 := by
                have := (Bool.and_eq_true _ _).mp hdot |>.2
                simpa [hns] using this
              rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
              dsimp only [execSingleLoopStep]
              rw [execGeneralStmts_cons, gs_ifThen]
              simp only [evalHostCond, getHostNat, hns, Nat.zero_lt_succ, decide_true, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
              simp only [evalHostCond, getHostNat, hch_ptr, hdot_eq, beq_self_eq_true, hlt4,
                decide_true, Bool.true_and, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
              dsimp only [execSingleLoopStep]
              simp only [execGeneralStmts_nil]
              dsimp only [envStep]
              simp only [hns, Nat.zero_lt_succ, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_ifThen]
              by_cases hlt1 : env.pointer + 1 < env.cs.length
              · have hnext : env.cs[env.pointer + 1]? = some env.cs[env.pointer + 1] := List.getElem?_eq_getElem hlt1
                by_cases hdc : isASCIIDigit env.cs[env.pointer + 1] = true
                · dsimp only [evalHostCond]
                  simp only [hnext, hdc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    hlt1, Option.getD_some, and_self, ↓reduceDIte]
                  rw [execGeneralStmts_nil]
                · have hdc_f : isASCIIDigit env.cs[env.pointer + 1] = false := Bool.eq_false_iff.mpr hdc
                  dsimp only [evalHostCond]
                  simp only [hnext, hdc_f, Bool.not_false, ↓reduceIte, hlt1, Option.getD_some,
                    Bool.false_eq_true, and_false, ↓reduceDIte]
                  rw [execGeneralStmts_emitError_fail]
              · have hnext : env.cs[env.pointer + 1]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt1)
                dsimp only [evalHostCond]
                simp only [hnext, ↓reduceIte, hlt1, false_and, ↓reduceDIte]
                rw [execGeneralStmts_emitError_fail]
        have hbody_split : ipv4OuterBody = ipv4OuterBody.take 3 ++ ipv4OuterBody.drop 3 := rfl
        by_cases hdig : envStep.pointer < env.cs.length ∧
            isASCIIDigit (env.cs[envStep.pointer]?.getD ' ') = true
        · have hd := execWhileIPv4Digits_aux (envStep.cs.length - envStep.pointer) envStep rfl
          dsimp only at hd
          have henvStep_cs : envStep.cs = env.cs := by dsimp only [envStep]; split <;> rfl
          have henvStep_ptr : envStep.pointer = if env.numbersSeen > 0 then env.pointer + 1 else env.pointer := by
            dsimp only [envStep]; split <;> rfl
          have henvStep_acc : envStep.ipv4Piece = none := by dsimp only [envStep]; split <;> rfl
          have henvStep_errs : envStep.errors = env.errors := by dsimp only [envStep]; split <;> rfl
          have henvStep_addr : envStep.address = env.address := by dsimp only [envStep]; split <;> rfl
          have henvStep_pi : envStep.pieceIndex = env.pieceIndex := by dsimp only [envStep]; split <;> rfl
          have henvStep_ns : envStep.numbersSeen = env.numbersSeen := by dsimp only [envStep]; split <;> rfl
          have henvStep_comp : envStep.compress = env.compress := by dsimp only [envStep]; split <;> rfl
          rw [henvStep_cs, henvStep_acc] at hd
          have hcond_dig : (envStep.pointer < env.cs.length &&
              match env.cs[envStep.pointer]? with | some c => isASCIIDigit c | none => false) = true := by
            rcases hdig with ⟨h1, h2⟩
            rw [List.getElem?_eq_getElem h1] at h2 ⊢
            simp only [Option.getD_some] at h2
            simp [h1, h2]
          simp only [Option.isNone_none, hcond_dig, Bool.not_true] at hd
          split at hd
          · next err? hscan =>
            rw [henvStep_ptr] at hscan
            rcases hd with ⟨hsigD, herrD⟩
            generalize hresD : execWhileBound .ipv4InIPv6Digits .cIsASCIIDigit
              [ .letVar .number .cDecimalVal
              , .ifElseChain
                  [ (some (.varIsNull .ipv4Piece), [.setVar .ipv4Piece (.var .number)])
                  , (some (.varEqNat .ipv4Piece 0), [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure])
                  , (none, [.setVar .ipv4Piece (.decAdd .ipv4Piece .number)]) ]
              , .ifThen (.varGtNat .ipv4Piece 255) [.emitError .ipv4InIPv6OutOfRangePart, .returnFailure]
              , .incrVar .pointer 1 ] envStep (env.cs.length - envStep.pointer) = resD at hsigD herrD
            rcases resD with ⟨envD, sigD⟩
            dsimp only at hsigD herrD
            subst hsigD
            have hbody : execGeneralStmts ipv4OuterBody env = (envD, .fail) := by
              rw [hbody_split, execGeneralStmts_append, hprefix_step]
              simp only [hdig.1, hdig.2, and_self, ↓reduceDIte]
              dsimp only [ipv4OuterBody]
              rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
              rw [execGeneralStmts_cons, gs_whileLoop]
              simp only [loopMetric, henvStep_cs, hresD]
            rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
            dsimp only
            split
            · next err2 heq2 =>
              rw [hscan] at heq2; cases heq2
              simp [herrD, henvStep_errs]
              cases err? <;> rfl
            · next heq2 => rw [hscan] at heq2; cases heq2
          · next v np _ hscan =>
            rw [henvStep_ptr] at hscan
            rcases hd with ⟨hsigD, haccD, hnpD, herrD, hcsD, haddrD, hpiD, hnsD, hcompD⟩
            generalize hresD : execWhileBound .ipv4InIPv6Digits .cIsASCIIDigit
              [ .letVar .number .cDecimalVal
              , .ifElseChain
                  [ (some (.varIsNull .ipv4Piece), [.setVar .ipv4Piece (.var .number)])
                  , (some (.varEqNat .ipv4Piece 0), [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure])
                  , (none, [.setVar .ipv4Piece (.decAdd .ipv4Piece .number)]) ]
              , .ifThen (.varGtNat .ipv4Piece 255) [.emitError .ipv4InIPv6OutOfRangePart, .returnFailure]
              , .incrVar .pointer 1 ] envStep (env.cs.length - envStep.pointer) = resD at hsigD haccD hnpD herrD hcsD haddrD hpiD hnsD hcompD
            rcases resD with ⟨envD, sigD⟩
            dsimp only at hsigD haccD hnpD herrD hcsD haddrD hpiD hnsD hcompD
            subst hsigD
            let curVal := (env.address[env.pieceIndex]?.getD 0).toNat
            let addr' := env.address.set env.pieceIndex (UInt16.ofNat (curVal * 0x100 + v))
            let envAfter : HostEnv :=
              { envD with
                address := addr',
                numbersSeen := env.numbersSeen + 1,
                pieceIndex := if env.numbersSeen + 1 == 2 || env.numbersSeen + 1 == 4 then env.pieceIndex + 1 else env.pieceIndex }
            have hbody : execGeneralStmts ipv4OuterBody env = (envAfter, .normal) := by
              rw [hbody_split, execGeneralStmts_append, hprefix_step]
              simp only [hdig.1, hdig.2, and_self, ↓reduceDIte]
              dsimp only [ipv4OuterBody]
              rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
              rw [execGeneralStmts_cons, gs_whileLoop]
              simp only [loopMetric, henvStep_cs, hresD]
              rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
              simp only [execSingleLoopStep, haccD, haddrD, hpiD, henvStep_addr, henvStep_pi, Option.getD_some]
              rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
              simp only [execSingleLoopStep, hnsD, henvStep_ns]
              rw [execGeneralStmts_cons, gs_ifThen]
              dsimp only [evalHostCond, getHostNat]
              by_cases h24 : ((env.numbersSeen + 1 == 2) || (env.numbersSeen + 1 == 4)) = true
              · simp only [h24, ↓reduceIte]
                rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                dsimp only [execSingleLoopStep]
                rw [execGeneralStmts_nil]
                dsimp only
                rw [execGeneralStmts_nil]
                dsimp only [envAfter]
                rw [h24]
                simp [curVal, addr', haccD]
              · have h24_f : ((env.numbersSeen + 1 == 2) || (env.numbersSeen + 1 == 4)) = false :=
                  Bool.eq_false_iff.mpr h24
                simp only [h24_f, Bool.false_eq_true, ↓reduceIte]
                rw [execGeneralStmts_nil]
                dsimp only [envAfter]
                rw [h24_f]
                simp [curVal, addr', haccD]
            rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
            have hb_np : (if env.numbersSeen > 0 then env.pointer + 1 else env.pointer) < np ∧
                np ≤ env.cs.length := by
              have hb0 := scanIPv4InIPv6Octet_bounds env.cs _ none hp_lt (fun _ h => by cases h)
                v np (congrArg Prod.fst hscan)
              exact ⟨hb0.1 rfl, hb0.2.2⟩
            have hptr_lt_np : env.pointer < np := by
              rcases hb_np with ⟨h1, _⟩
              by_cases hgt0 : env.numbersSeen > 0 <;> simp [hgt0] at h1 <;> omega
            have hmetric : loopMetric .ipv4InIPv6Outer envAfter < r + 1 := by
              simp only [loopMetric, envAfter, hcsD, hnpD]
              omega
            simp only [hmetric, ↓reduceDIte]
            have hm_eq : loopMetric .ipv4InIPv6Outer envAfter = env.cs.length - np := by
              simp only [loopMetric, envAfter, hcsD, hnpD]
            have hm_lt : env.cs.length - np < r + 1 := hm_eq ▸ hmetric
            have hih := ih (env.cs.length - np) hm_lt envAfter
              (by simp [envAfter, hcsD, hnpD])
              (by simp only [envAfter, hcsD, hnpD]; exact hb_np.2)
            rw [hm_eq]
            generalize execWhileBound .ipv4InIPv6Outer .cIsNotEOF ipv4OuterBody envAfter (env.cs.length - np) = resAfter at hih ⊢
            rcases resAfter with ⟨envF, sigF⟩
            cases sigF with
            | fail =>
                dsimp only at hih ⊢
                split
                · next err2 heq2 => rw [hscan] at heq2; cases heq2
                · next heq2 =>
                  rw [hscan] at heq2; cases heq2
                  simpa [envAfter, hcsD, hnpD, herrD, henvStep_errs, curVal, addr'] using hih
            | normal =>
                dsimp only at hih ⊢
                rcases hih with ⟨hih1, hcsF, hcompF, hptrF⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [hih1]
                  symm
                  split
                  · next err2 heq2 => rw [hscan] at heq2; cases heq2
                  · next heq2 =>
                    rw [hscan] at heq2; cases heq2
                    simp [envAfter, hcsD, hnpD, herrD, henvStep_errs, curVal, addr']
                · simpa [envAfter, hcsD] using hcsF
                · simpa [envAfter, hcompD, henvStep_comp] using hcompF
                · simpa [envAfter, hcsD] using hptrF
            | cont => exact hih
            | brk => exact hih
            | ret _ => exact hih
        · have hnot_dig : scanIPv4InIPv6Octet env.cs
              (if env.numbersSeen > 0 then env.pointer + 1 else env.pointer) none =
              (none, some .ipv4InIPv6InvalidCodePoint) := by
            rw [scanIPv4InIPv6Octet.eq_def]
            by_cases hltp : envStep.pointer < env.cs.length
            · have hnd : isASCIIDigit env.cs[envStep.pointer] = false := by
                cases hc : isASCIIDigit env.cs[envStep.pointer]
                · rfl
                · exfalso; apply hdig
                  refine ⟨hltp, ?_⟩
                  rw [List.getElem?_eq_getElem hltp]
                  simpa using hc
              have hp_eq : (if env.numbersSeen > 0 then env.pointer + 1 else env.pointer) = envStep.pointer := by
                dsimp only [envStep]; split <;> rfl
              simp [hp_eq, hltp, hnd]
            · have hp_eq : (if env.numbersSeen > 0 then env.pointer + 1 else env.pointer) = envStep.pointer := by
                dsimp only [envStep]; split <;> rfl
              simp [hp_eq, hltp]
          have hbody : execGeneralStmts ipv4OuterBody env =
              ({ envStep with
                errors := env.errors ++ [.ipv4InIPv6InvalidCodePoint] }, .fail) := by
            rw [hbody_split, execGeneralStmts_append, hprefix_step]
            simp [hdig]
          rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
          dsimp only
          split
          · next err2 heq2 =>
            rw [hnot_dig] at heq2; cases heq2
            dsimp only [envStep]
          · next heq2 => rw [hnot_dig] at heq2; cases heq2
      · have hns_pos : env.numbersSeen > 0 :=
          Nat.pos_of_ne_zero fun hz => by apply hok; simp [hz]
        have hfalse : (env.cs[env.pointer] == '.' && env.numbersSeen < 4) = false := by
          cases hb : env.cs[env.pointer] == '.' && env.numbersSeen < 4
          · rfl
          · exfalso; apply hok; simp [hb]
        have hok_f : (env.numbersSeen == 0 || (env.cs[env.pointer] == '.' && env.numbersSeen < 4)) = false :=
          Bool.eq_false_iff.mpr hok
        simp only [hok_f, Bool.false_eq_true, ↓reduceIte]
        have hbody : execGeneralStmts ipv4OuterBody env =
            ({ env with
              ipv4Piece := none,
              errors := env.errors ++ [.ipv4InIPv6InvalidCodePoint] }, .fail) := by
          unfold ipv4OuterBody
          rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
          dsimp only [execSingleLoopStep]
          rw [execGeneralStmts_cons, gs_ifThen]
          simp only [evalHostCond, getHostNat, hns_pos, decide_true, ↓reduceIte]
          rw [execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
          have hcond_f : ∀ env1 : HostEnv, env1.cs = env.cs → env1.pointer = env.pointer →
              env1.numbersSeen = env.numbersSeen →
              evalHostCond parseIPv4NumberList endsInNumber env1
                (.andCond (.cIsChar '.' ".") (.varLtNat .numbersSeen 4)) = false := by
            intro env1 hcs1 hp1 hns1
            simpa [evalHostCond, getHostNat, hcs1, hp1, hns1, hch_ptr] using hfalse
          rw [hcond_f]
          · simp only [Bool.false_eq_true, ↓reduceIte, gs_ifElse_none]
            rw [execGeneralStmts_cons, gs_emitError]
            dsimp only
            rw [execGeneralStmts_cons, gs_returnFailure]
          · rfl
          · rfl
          · rfl
        rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]

private def ipv6MainBody : List HostStmt :=
  [ .ifThen (.varEqNat .pieceIndex 8) [.emitError .ipv6TooManyPieces, .returnFailure]
  , .ifThen (.cIsChar ':' ":")
      [ .ifThen (.varIsNonNull .compress) [.emitError .ipv6MultipleCompression, .returnFailure]
      , .incrVar .pointer 1
      , .incrVar .pieceIndex 1
      , .setVar .compress (.var .pieceIndex)
      , .continueLoop ]
  , .letVar .value (.natLit 0)
  , .letVar .length (.natLit 0)
  , .whileLoop .scanHex4 (.andCond (.varLtNat .length 4) .cIsASCIIHexDigit)
      [ .setVar .value (.hexAdd .value)
      , .incrVar .pointer 1
      , .incrVar .length 1 ]
  , .ifElseChain
      [ (some (.cIsChar '.' "."),
          [ .ifThen (.varEqNat .length 0) [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure]
          , .decrVarByVar .pointer .length
          , .ifThen (.varGtNat .pieceIndex 6) [.emitError .ipv4InIPv6TooManyPieces, .returnFailure]
          , .letVar .numbersSeen (.natLit 0)
          , .whileLoop .ipv4InIPv6Outer .cIsNotEOF ipv4OuterBody
          , .ifThen (.varNeNat .numbersSeen 4) [.emitError .ipv4InIPv6TooFewParts, .returnFailure]
          , .breakLoop ])
      , (some (.cIsChar ':' ":"),
          [ .incrVar .pointer 1
          , .ifThen .cIsEOF [.emitError .ipv6InvalidCodePoint, .returnFailure] ])
      , (some .cIsNotEOF,
          [ .emitError .ipv6InvalidCodePoint, .returnFailure ]) ]
  , .ifThen .lengthGt1LeadingZero [.emitError .ipv6PieceLeadingZero]
  , .setAddressPiece .pieceIndex .value
  , .incrVar .pieceIndex 1 ]

private theorem execWhileIPv6Main_eq (rem : Nat) (env : HostEnv)
    (hrem : rem = env.cs.length - env.pointer) (hptr : env.pointer ≤ env.cs.length) :
    let (env', sig) := execWhileBound .ipv6Main .cIsNotEOF ipv6MainBody env rem
    match sig with
    | .fail =>
        ipv6Loop env.cs env.pointer env.address env.pieceIndex env.compress env.errors = (none, env'.errors)
    | .normal =>
        ipv6Loop env.cs env.pointer env.address env.pieceIndex env.compress env.errors =
          (some (env'.address, env'.pieceIndex, env'.compress), env'.errors) ∧
        env'.cs = env.cs
    | _ => False := by
  induction rem using Nat.strongRecOn generalizing env with
  | ind rem ih =>
  cases rem with
  | zero =>
      have hge : ¬ (env.pointer < env.cs.length) := by omega
      have hcond : evalHostCond parseIPv4NumberList endsInNumber env .cIsNotEOF = false := by
        simp [evalHostCond, hge]
      dsimp only
      rw [execWhileBound_false _ _ _ _ _ hcond, ipv6Loop.eq_def]
      simp [hge]
  | succ r =>
      have hlt : env.pointer < env.cs.length := by omega
      have hch : env.cs[env.pointer]? = some env.cs[env.pointer] := List.getElem?_eq_getElem hlt
      have hcond : evalHostCond parseIPv4NumberList endsInNumber env .cIsNotEOF = true := by
        simp [evalHostCond, hlt]
      dsimp only
      rw [ipv6Loop.eq_def]
      simp only [hlt, ↓reduceDIte]
      by_cases h8 : env.pieceIndex == 8
      · simp only [h8, ↓reduceIte]
        have hbody : execGeneralStmts ipv6MainBody env =
            ({ env with errors := env.errors ++ [.ipv6TooManyPieces] }, .fail) := by
          unfold ipv6MainBody
          rw [execGeneralStmts_cons, gs_ifThen]
          simp only [evalHostCond, getHostNat, h8, ↓reduceIte]
          rw [execGeneralStmts_emitError_fail]
        rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
      · simp only [h8, Bool.false_eq_true, ↓reduceIte]
        by_cases hcol : env.cs[env.pointer] == ':'
        · have hcol_eq : env.cs[env.pointer] = ':' := beq_iff_eq.mp hcol
          by_cases hcomp : env.compress.isSome
          · simp only [hcol, hcomp, ↓reduceIte]
            have hbody : execGeneralStmts ipv6MainBody env =
                ({ env with errors := env.errors ++ [.ipv6MultipleCompression] }, .fail) := by
              unfold ipv6MainBody
              rw [execGeneralStmts_cons, gs_ifThen]
              simp only [evalHostCond, getHostNat, h8, Bool.false_eq_true, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_ifThen]
              simp only [evalHostCond, hch, hcol_eq, beq_self_eq_true, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_ifThen]
              simp only [evalHostCond, hcomp, ↓reduceIte]
              rw [execGeneralStmts_emitError_fail]
            rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
          · have hcomp_f : env.compress.isSome = false := Bool.eq_false_iff.mpr hcomp
            let envNextC : HostEnv :=
              { env with
                pointer := env.pointer + 1,
                pieceIndex := env.pieceIndex + 1,
                compress := some (env.pieceIndex + 1) }
            have hbody : execGeneralStmts ipv6MainBody env = (envNextC, .cont) := by
              unfold ipv6MainBody
              rw [execGeneralStmts_cons, gs_ifThen]
              simp only [evalHostCond, getHostNat, h8, Bool.false_eq_true, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_ifThen]
              simp only [evalHostCond, hch, hcol_eq, beq_self_eq_true, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_ifThen]
              simp only [evalHostCond, hcomp_f, Bool.false_eq_true, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
              dsimp only [execSingleLoopStep]
              rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
              dsimp only [execSingleLoopStep]
              rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
              dsimp only [execSingleLoopStep]
              rw [execGeneralStmts_cons, gs_continue]
            rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
            have hmetric : loopMetric .ipv6Main envNextC < Nat.succ r := by
              simp only [loopMetric, envNextC]; omega
            simp only [hcol, hcomp_f, Bool.false_eq_true, ↓reduceIte, hmetric, ↓reduceDIte]
            exact ih _ hmetric envNextC (by simp [loopMetric, envNextC]) (by simp [envNextC]; exact hlt)
        · have hcol_f : (env.cs[env.pointer] == ':') = false := Bool.eq_false_iff.mpr hcol
          have hcol_ne : env.cs[env.pointer] ≠ ':' := fun h => by rw [h] at hcol_f; cases hcol_f
          simp only [hcol_f, Bool.false_eq_true, ↓reduceIte]
          have hpre_split : ipv6MainBody = ipv6MainBody.take 5 ++ ipv6MainBody.drop 5 := rfl
          have hsc :
              let (envS, sigS) := execGeneralStmts (ipv6MainBody.take 5) env
              let res := scanHex4Aux env.cs env.pointer 0 0
              sigS = .normal ∧ envS.value = res.1 ∧ envS.length = res.2.1 ∧
                envS.pointer = res.2.2 ∧ envS.cs = env.cs ∧ envS.address = env.address ∧
                envS.pieceIndex = env.pieceIndex ∧ envS.compress = env.compress ∧
                envS.errors = env.errors := by
            unfold ipv6MainBody
            rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons,
              List.take_succ_cons, List.take_zero]
            rw [execGeneralStmts_cons, gs_ifThen]; simp only [evalHostCond, getHostNat, h8, Bool.false_eq_true, ↓reduceIte]
            rw [execGeneralStmts_cons, gs_ifThen]; simp only [evalHostCond, hch]
            have hc_b : (some env.cs[env.pointer] == some ':') = false := by simp [hcol_ne]
            simp only [hc_b, Bool.false_eq_true, ↓reduceIte]
            rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
            dsimp only [execSingleLoopStep]
            rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
            dsimp only [execSingleLoopStep]
            rw [execGeneralStmts_whileLoop_only]
            simp only [loopMetric]
            exact execWhileScanHex4_eq 4 ({ env with
              value := 0,
              length := 0 }) rfl
          generalize hpreExec : execGeneralStmts (ipv6MainBody.take 5) env = resPre at hsc
          rcases resPre with ⟨envS, sigS⟩
          rcases hsc with ⟨hsigS, hvS, hlS, hpS, hcsS, haddrS, hpiS, hcompS, herrS⟩
          subst hsigS
          have hb := scanHex4Aux_bounds env.cs env.pointer 0 0 hptr
          have hsub := scanHex4Aux_sub env.cs env.pointer 0 0
          generalize hres : scanHex4Aux env.cs env.pointer 0 0 = sc at hvS hlS hpS hb hsub ⊢
          rcases sc with ⟨val, length, nextPtr⟩
          dsimp only at hvS hlS hpS hb hsub ⊢
          have hdrop5 : ipv6MainBody.drop 5 =
              [ .ifElseChain
                  [ (some (.cIsChar '.' "."),
                      [ .ifThen (.varEqNat .length 0) [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure]
                      , .decrVarByVar .pointer .length
                      , .ifThen (.varGtNat .pieceIndex 6) [.emitError .ipv4InIPv6TooManyPieces, .returnFailure]
                      , .letVar .numbersSeen (.natLit 0)
                      , .whileLoop .ipv4InIPv6Outer .cIsNotEOF ipv4OuterBody
                      , .ifThen (.varNeNat .numbersSeen 4) [.emitError .ipv4InIPv6TooFewParts, .returnFailure]
                      , .breakLoop ])
                  , (some (.cIsChar ':' ":"),
                      [ .incrVar .pointer 1
                      , .ifThen .cIsEOF [.emitError .ipv6InvalidCodePoint, .returnFailure] ])
                  , (some .cIsNotEOF,
                      [ .emitError .ipv6InvalidCodePoint, .returnFailure ]) ]
              , .ifThen .lengthGt1LeadingZero [.emitError .ipv6PieceLeadingZero]
              , .setAddressPiece .pieceIndex .value
              , .incrVar .pieceIndex 1 ] := rfl
          by_cases hnp : nextPtr < env.cs.length
          · have hchn : env.cs[nextPtr]? = some env.cs[nextPtr] := List.getElem?_eq_getElem hnp
            have hchn_S : envS.cs[envS.pointer]? = some env.cs[nextPtr] := by rw [hcsS, hpS]; exact hchn
            simp only [hnp, ↓reduceDIte]
            by_cases hdotn : env.cs[nextPtr] == '.'
            · have hdot_eq : env.cs[nextPtr] = '.' := beq_iff_eq.mp hdotn
              have hdot_S : (envS.cs[envS.pointer]? == some '.') = true := by rw [hchn_S, hdot_eq]; rfl
              simp only [hdotn, ↓reduceIte]
              by_cases hlen0 : length == 0
              · have hlen0_S : (envS.length == 0) = true := by rw [hlS]; exact hlen0
                have hbody : execGeneralStmts ipv6MainBody env =
                    ({ envS with errors := env.errors ++ [.ipv4InIPv6InvalidCodePoint] }, .fail) := by
                  rw [hpre_split, execGeneralStmts_append, hpreExec]
                  dsimp only
                  rw [hdrop5, execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                  simp only [evalHostCond, hdot_S, ↓reduceIte]
                  rw [execGeneralStmts_cons, gs_ifThen]
                  simp only [evalHostCond, getHostNat, hlen0_S, ↓reduceIte]
                  rw [execGeneralStmts_emitError_fail]
                  simp [herrS]
                rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
                simp [hlen0]
              · have hlen0_S : (envS.length == 0) = false := by rw [hlS]; exact Bool.eq_false_iff.mpr hlen0
                have hptr_back : nextPtr - length = env.pointer := by omega
                have hsub_ptr : envS.pointer - envS.length = env.pointer := by rw [hpS, hlS]; exact hptr_back
                by_cases hgt6 : env.pieceIndex > 6
                · have hgt6_S : envS.pieceIndex > 6 := by rw [hpiS]; exact hgt6
                  have hbody : execGeneralStmts ipv6MainBody env =
                      ({ envS with
                        pointer := nextPtr - length,
                        errors := env.errors ++ [.ipv4InIPv6TooManyPieces] }, .fail) := by
                    rw [hpre_split, execGeneralStmts_append, hpreExec]
                    dsimp only
                    rw [hdrop5, execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                    simp only [evalHostCond, hdot_S, ↓reduceIte]
                    rw [execGeneralStmts_cons, gs_ifThen]
                    simp only [evalHostCond, getHostNat, hlen0_S, Bool.false_eq_true, ↓reduceIte]
                    rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                    dsimp only [execSingleLoopStep, getHostNat]
                    rw [execGeneralStmts_cons, gs_ifThen]
                    dsimp only [evalHostCond, getHostNat]
                    simp only [hgt6_S, decide_true, ↓reduceIte]
                    rw [execGeneralStmts_emitError_fail]
                    simp [herrS, hpS, hlS]
                  rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
                  simp [hlen0, hgt6]
                · have hgt6_S : ¬ (envS.pieceIndex > 6) := by rw [hpiS]; exact hgt6
                  have hmO : loopMetric .ipv4InIPv6Outer { envS with pointer := env.pointer, numbersSeen := 0 } =
                      env.cs.length - env.pointer := by
                    simp only [loopMetric, hcsS]
                  have ho := execWhileIPv4Outer_eq (env.cs.length - env.pointer)
                    ({ envS with
                      pointer := env.pointer,
                      numbersSeen := 0 })
                    (by simp [hcsS]) (by simpa [hcsS] using hptr)
                  dsimp only at ho
                  generalize hresO : execWhileBound .ipv4InIPv6Outer .cIsNotEOF ipv4OuterBody
                    ({ envS with
                      pointer := env.pointer,
                      numbersSeen := 0 }) (env.cs.length - env.pointer) = resO at ho
                  rcases resO with ⟨envO, sigO⟩
                  simp only [hcsS, haddrS, hpiS, hcompS, herrS] at ho
                  cases sigO with
                  | fail =>
                      have hbody : execGeneralStmts ipv6MainBody env = (envO, .fail) := by
                        rw [hpre_split, execGeneralStmts_append, hpreExec]
                        dsimp only
                        rw [hdrop5, execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                        simp only [evalHostCond, hdot_S, ↓reduceIte]
                        rw [execGeneralStmts_cons, gs_ifThen]
                        simp only [evalHostCond, getHostNat, hlen0_S, Bool.false_eq_true, ↓reduceIte]
                        rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                        dsimp only [execSingleLoopStep, getHostNat]
                        rw [hsub_ptr]
                        rw [execGeneralStmts_cons, gs_ifThen]
                        dsimp only [evalHostCond, getHostNat]
                        simp only [hgt6_S, decide_false, Bool.false_eq_true, ↓reduceIte]
                        rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                        dsimp only [execSingleLoopStep]
                        rw [execGeneralStmts_cons, gs_whileLoop]
                        rw [hmO, hresO]
                      rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
                      simp only [hlen0, Bool.false_eq_true, ↓reduceIte, hgt6]
                      rw [ho]
                  | normal =>
                      rcases ho with ⟨h1, hcsO, hcompO, _⟩
                      by_cases hns4 : envO.numbersSeen != 4
                      · have hbody : execGeneralStmts ipv6MainBody env =
                            ({ envO with errors := envO.errors ++ [.ipv4InIPv6TooFewParts] }, .fail) := by
                          rw [hpre_split, execGeneralStmts_append, hpreExec]
                          dsimp only
                          rw [hdrop5, execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                          simp only [evalHostCond, hdot_S, ↓reduceIte]
                          rw [execGeneralStmts_cons, gs_ifThen]
                          simp only [evalHostCond, getHostNat, hlen0_S, Bool.false_eq_true, ↓reduceIte]
                          rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                          dsimp only [execSingleLoopStep, getHostNat]
                          rw [hsub_ptr]
                          rw [execGeneralStmts_cons, gs_ifThen]
                          dsimp only [evalHostCond, getHostNat]
                          simp only [hgt6_S, decide_false, Bool.false_eq_true, ↓reduceIte]
                          rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                          dsimp only [execSingleLoopStep]
                          rw [execGeneralStmts_cons, gs_whileLoop]
                          rw [hmO, hresO]
                          dsimp only
                          rw [execGeneralStmts_cons, gs_ifThen]
                          simp only [evalHostCond, getHostNat, hns4, ↓reduceIte]
                          rw [execGeneralStmts_emitError_fail]
                        rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
                        simp [hlen0, hgt6, ← h1, hns4]
                      · have hns4_f : (envO.numbersSeen != 4) = false := Bool.eq_false_iff.mpr hns4
                        have hbody : execGeneralStmts ipv6MainBody env = (envO, .brk) := by
                          rw [hpre_split, execGeneralStmts_append, hpreExec]
                          dsimp only
                          rw [hdrop5, execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                          simp only [evalHostCond, hdot_S, ↓reduceIte]
                          rw [execGeneralStmts_cons, gs_ifThen]
                          simp only [evalHostCond, getHostNat, hlen0_S, Bool.false_eq_true, ↓reduceIte]
                          rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                          dsimp only [execSingleLoopStep, getHostNat]
                          rw [hsub_ptr]
                          rw [execGeneralStmts_cons, gs_ifThen]
                          dsimp only [evalHostCond, getHostNat]
                          simp only [hgt6_S, decide_false, Bool.false_eq_true, ↓reduceIte]
                          rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                          dsimp only [execSingleLoopStep]
                          rw [execGeneralStmts_cons, gs_whileLoop]
                          rw [hmO, hresO]
                          dsimp only
                          rw [execGeneralStmts_cons, gs_ifThen]
                          simp only [evalHostCond, getHostNat, hns4_f, Bool.false_eq_true, ↓reduceIte]
                          rw [execGeneralStmts_cons, gs_break]
                        rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
                        simp [hlen0, hgt6, ← h1, hns4_f, hcsO, hcompO]
                  | cont => exact False.elim ho
                  | brk => exact False.elim ho
                  | ret _ => exact False.elim ho
            · have hdotn_f : (env.cs[nextPtr] == '.') = false := Bool.eq_false_iff.mpr hdotn
              have hdot_ne : env.cs[nextPtr] ≠ '.' := fun h => by rw [h] at hdotn_f; cases hdotn_f
              have hdot_S_f : (envS.cs[envS.pointer]? == some '.') = false := by rw [hchn_S]; simp [hdot_ne]
              by_cases hcoln : env.cs[nextPtr] == ':'
              · have hcol_eq : env.cs[nextPtr] = ':' := beq_iff_eq.mp hcoln
                have hcol_S_t : (envS.cs[envS.pointer]? == some ':') = true := by rw [hchn_S, hcol_eq]; rfl
                simp only [hdotn_f, Bool.false_eq_true, ↓reduceIte, hcoln]
                by_cases hge : nextPtr + 1 ≥ env.cs.length
                · have heof_S : envS.pointer + 1 ≥ envS.cs.length := by
                    rw [hpS, hcsS]; exact hge
                  have hbody : execGeneralStmts ipv6MainBody env =
                      ({ envS with
                        pointer := nextPtr + 1,
                        errors := env.errors ++ [.ipv6InvalidCodePoint] }, .fail) := by
                    rw [hpre_split, execGeneralStmts_append, hpreExec]
                    dsimp only
                    rw [hdrop5, execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                    simp only [evalHostCond, hdot_S_f, Bool.false_eq_true, ↓reduceIte, gs_ifElse_some, hcol_S_t]
                    rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                    dsimp only [execSingleLoopStep]
                    rw [execGeneralStmts_cons, gs_ifThen]
                    dsimp only [evalHostCond]
                    simp only [heof_S, decide_true, ↓reduceIte]
                    rw [execGeneralStmts_emitError_fail]
                    simp [herrS, hpS]
                  rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
                  simp [hge]
                · have hnotge : ¬ (nextPtr + 1 ≥ env.cs.length) := hge
                  have hlt1 : nextPtr + 1 < env.cs.length := by omega
                  have heof_S_f : ¬ (envS.pointer + 1 ≥ envS.cs.length) := by
                    rw [hpS, hcsS]; exact hnotge
                  let errs' := if length > 1 && val < pow16 (length - 1) then env.errors ++ [.ipv6PieceLeadingZero] else env.errors
                  let envNext : HostEnv :=
                    { envS with
                      pointer := nextPtr + 1,
                      errors := errs',
                      address := env.address.set env.pieceIndex (UInt16.ofNat val),
                      pieceIndex := env.pieceIndex + 1 }
                  have hlead_S : (envS.length > 1 && envS.value < pow16 (envS.length - 1)) =
                      (length > 1 && val < pow16 (length - 1)) := by
                    rw [hlS, hvS]
                  have hbody : execGeneralStmts ipv6MainBody env = (envNext, .normal) := by
                    rw [hpre_split, execGeneralStmts_append, hpreExec]
                    dsimp only
                    rw [hdrop5, execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                    simp only [evalHostCond, hdot_S_f, Bool.false_eq_true, ↓reduceIte, gs_ifElse_some, hcol_S_t]
                    rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                    dsimp only [execSingleLoopStep]
                    rw [execGeneralStmts_cons, gs_ifThen]
                    dsimp only [evalHostCond]
                    simp only [heof_S_f, decide_false, Bool.false_eq_true, ↓reduceIte]
                    rw [execGeneralStmts_nil]
                    dsimp only
                    rw [execGeneralStmts_cons, gs_ifThen]
                    simp only [evalHostCond, hlS, hvS]
                    by_cases hlead : (length > 1 && val < pow16 (length - 1)) = true
                    · simp only [hlead, ↓reduceIte]
                      rw [execGeneralStmts_emitError_only]
                      dsimp only
                      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                      dsimp only [execSingleLoopStep]
                      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                      dsimp only [execSingleLoopStep]
                      rw [execGeneralStmts_nil]
                      simp [envNext, errs', hlead, herrS, haddrS, hpiS, hvS, hlS, hpS]
                    · have hlead_f : (length > 1 && val < pow16 (length - 1)) = false :=
                        Bool.eq_false_iff.mpr hlead
                      simp only [hlead_f, Bool.false_eq_true, ↓reduceIte]
                      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                      dsimp only [execSingleLoopStep]
                      rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                      dsimp only [execSingleLoopStep]
                      rw [execGeneralStmts_nil]
                      simp [envNext, errs', hlead_f, herrS, haddrS, hpiS, hvS, hlS, hpS]
                  rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
                  have hmetric : loopMetric .ipv6Main envNext < Nat.succ r := by
                    dsimp only [loopMetric, envNext]
                    rw [hcsS]; omega
                  simp only [hmetric, ↓reduceDIte, hnotge]
                  have hih := ih _ hmetric envNext
                    (by simp [loopMetric, envNext, hcsS])
                    (by simp [envNext, hcsS]; exact Nat.le_of_lt hlt1)
                  simpa [envNext, errs', hcsS, hcompS] using hih
              · have hcoln_f : (env.cs[nextPtr] == ':') = false := Bool.eq_false_iff.mpr hcoln
                have hcol_ne2 : env.cs[nextPtr] ≠ ':' := fun h => by rw [h] at hcoln_f; cases hcoln_f
                have hcol_S_f : (envS.cs[envS.pointer]? == some ':') = false := by rw [hchn_S]; simp [hcol_ne2]
                have hnp_S : envS.pointer < envS.cs.length := by rw [hpS, hcsS]; exact hnp
                have hbody : execGeneralStmts ipv6MainBody env =
                    ({ envS with errors := env.errors ++ [.ipv6InvalidCodePoint] }, .fail) := by
                  rw [hpre_split, execGeneralStmts_append, hpreExec]
                  dsimp only
                  rw [hdrop5, execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
                  simp only [evalHostCond, hdot_S_f, hcol_S_f, Bool.false_eq_true, ↓reduceIte, gs_ifElse_some]
                  simp only [hnp_S, decide_true, ↓reduceIte]
                  rw [execGeneralStmts_emitError_fail]
                  simp [herrS]
                rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
                simp [hdotn_f, hcoln_f]
          · have hnonen : env.cs[nextPtr]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hnp)
            have hnonen_S : envS.cs[envS.pointer]? = none := by rw [hcsS, hpS]; exact hnonen
            have hnp_S_f : ¬ (envS.pointer < envS.cs.length) := by rw [hpS, hcsS]; exact hnp
            have hnp_eq : nextPtr = env.cs.length := by omega
            let errs' := if length > 1 && val < pow16 (length - 1) then env.errors ++ [.ipv6PieceLeadingZero] else env.errors
            let envNext : HostEnv :=
              { envS with
                errors := errs',
                address := env.address.set env.pieceIndex (UInt16.ofNat val),
                pieceIndex := env.pieceIndex + 1 }
            have hbody : execGeneralStmts ipv6MainBody env = (envNext, .normal) := by
              rw [hpre_split, execGeneralStmts_append, hpreExec]
              dsimp only
              rw [hdrop5, execGeneralStmts_cons, gs_ifElseChain]
              simp only [execGeneralIfElse, evalHostCond, hnonen_S,
                show ((none : Option Char) == some '.') = false from rfl,
                show ((none : Option Char) == some ':') = false from rfl,
                hnp_S_f, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_ifThen]
              simp only [evalHostCond, hlS, hvS]
              by_cases hlead : (length > 1 && val < pow16 (length - 1)) = true
              · simp only [hlead, ↓reduceIte]
                rw [execGeneralStmts_emitError_only]
                dsimp only
                rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                dsimp only [execSingleLoopStep]
                rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                dsimp only [execSingleLoopStep]
                rw [execGeneralStmts_nil]
                simp [envNext, errs', hlead, herrS, haddrS, hpiS, hvS, hlS]
              · have hlead_f : (length > 1 && val < pow16 (length - 1)) = false :=
                  Bool.eq_false_iff.mpr hlead
                simp only [hlead_f, Bool.false_eq_true, ↓reduceIte]
                rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                dsimp only [execSingleLoopStep]
                rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                dsimp only [execSingleLoopStep]
                rw [execGeneralStmts_nil]
                simp [envNext, errs', hlead_f, herrS, haddrS, hpiS, hvS, hlS]
            rw [execWhileBound_succ_of _ _ _ _ _ _ r hcond hbody]
            have hmetric : loopMetric .ipv6Main envNext < Nat.succ r := by
              dsimp only [loopMetric, envNext]
              rw [hcsS, hpS]; omega
            simp only [hmetric, ↓reduceDIte, hnp, ↓reduceDIte]
            have hih := ih _ hmetric envNext
              (by simp [loopMetric, envNext, hcsS, hpS])
              (by dsimp only [envNext]; rw [hcsS, hpS, hnp_eq]; exact Nat.le_refl _)
            simpa [envNext, errs', hcsS, hpS, hcompS] using hih

private theorem execWhileCompressSwap_eq (rem : Nat) (env : HostEnv)
    (hrem : rem = env.swaps) :
    let (env', sig) := execWhileBound .ipv6CompressSwap
      (.andCond (.varNeNat .pieceIndex 0) (.varGtNat .swaps 0))
      [ .swapAddressWithCompressed
      , .decrBothBy1 .pieceIndex .swaps ] env rem
    sig = .normal ∧
      env'.address = ipv6CompressSwapLoop env.address (env.compress.getD 0) env.pieceIndex env.swaps ∧
      env'.errors = env.errors := by
  induction rem generalizing env with
  | zero =>
      have hsw0 : env.swaps = 0 := by omega
      have hcond : evalHostCond parseIPv4NumberList endsInNumber env
          (.andCond (.varNeNat .pieceIndex 0) (.varGtNat .swaps 0)) = false := by
        simp [evalHostCond, getHostNat, hsw0]
      rw [execWhileBound_false _ _ _ _ _ hcond, ipv6CompressSwapLoop.eq_def]
      simp [hsw0]
  | succ r ih =>
      rw [ipv6CompressSwapLoop.eq_def]
      by_cases hcond : (env.pieceIndex != 0 && env.swaps > 0) = true
      · have hcondE : evalHostCond parseIPv4NumberList endsInNumber env
            (.andCond (.varNeNat .pieceIndex 0) (.varGtNat .swaps 0)) = true := by
          simpa [evalHostCond, getHostNat] using hcond
        let j := env.compress.getD 0 + env.swaps - 1
        let addr1 := env.address.set env.pieceIndex (env.address[j]?.getD 0)
        let addr2 := addr1.set j (env.address[env.pieceIndex]?.getD 0)
        let envNext : HostEnv :=
          { env with
            address := addr2,
            pieceIndex := env.pieceIndex - 1,
            swaps := env.swaps - 1 }
        have hbody : execGeneralStmts
            [ .swapAddressWithCompressed
            , .decrBothBy1 .pieceIndex .swaps ] env = (envNext, .normal) := by
          rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
          dsimp only [execSingleLoopStep]
          rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
          dsimp only [execSingleLoopStep]
          rw [execGeneralStmts_nil]
        rw [execWhileBound_succ_of _ _ _ _ _ _ r hcondE hbody]
        have hsw_pos : env.swaps > 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact hcond.2
        have hmeq : loopMetric .ipv6CompressSwap envNext = r := by
          simp only [loopMetric, envNext]; omega
        have hr_lt : r < r + 1 := Nat.lt_succ_self r
        simp only [hcond, hmeq, hr_lt, ↓reduceDIte]
        exact ih envNext (by simp [envNext]; omega)
      · have hcond_f : (env.pieceIndex != 0 && env.swaps > 0) = false := Bool.eq_false_iff.mpr hcond
        have hcondE : evalHostCond parseIPv4NumberList endsInNumber env
            (.andCond (.varNeNat .pieceIndex 0) (.varGtNat .swaps 0)) = false := by
          simpa [evalHostCond, getHostNat] using hcond_f
        rw [execWhileBound_false _ _ _ _ _ hcondE]
        simp [hcond_f]

theorem ipv6Parser_eq_ref (inp : String) : ipv6Parser inp = ipv6ParserRef inp := by
  have hprefix_split : ipv6ParserSpec.steps = ipv6ParserSpec.steps.take 5 ++ ipv6ParserSpec.steps.drop 5 := rfl
  unfold ipv6Parser ipv6ParserRef
  rw [hprefix_split, execGeneralStmts_append]
  have htake :
      execGeneralStmts (ipv6ParserSpec.steps.take 5) { input := inp, cs := inp.toList } =
        match inp.toList with
        | ':' :: ':' :: _ =>
            ({ input := inp, cs := inp.toList, address := List.replicate 8 0,
               pointer := 2, pieceIndex := 1, compress := some 1 }, .normal)
        | ':' :: _ =>
            ({ input := inp, cs := inp.toList, address := List.replicate 8 0,
               pointer := 0, pieceIndex := 0, compress := none, errors := [.ipv6InvalidCompression] }, .fail)
        | _ =>
            ({ input := inp, cs := inp.toList, address := List.replicate 8 0,
               pointer := 0, pieceIndex := 0, compress := none }, .normal) := by
    dsimp only [ipv6ParserSpec]
    rw [List.take_succ_cons, List.take_succ_cons, List.take_succ_cons, List.take_succ_cons,
      List.take_succ_cons, List.take_zero]
    rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
    dsimp only [execSingleLoopStep]
    rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
    dsimp only [execSingleLoopStep]
    rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
    dsimp only [execSingleLoopStep]
    rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
    dsimp only [execSingleLoopStep]
    rw [execGeneralStmts_cons, gs_ifThen]
    simp only [evalHostCond]
    cases hcs : inp.toList with
    | nil =>
        have hnone : ((none : Option Char) == some ':') = false := rfl
        simp only [List.getElem?_nil, hnone, Bool.false_eq_true, ↓reduceIte]
        rw [execGeneralStmts_nil]
    | cons c0 rest0 =>
        by_cases hc0 : c0 = ':'
        · subst hc0
          cases rest0 with
          | nil =>
              simp only [List.getElem?_cons_zero, beq_self_eq_true, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_ifThen]
              simp only [evalHostCond, List.getElem?_cons_succ, List.getElem?_nil,
                show ((none : Option Char) != some ':') = true from rfl, ↓reduceIte]
              rw [execGeneralStmts_emitError_fail]
              simp
          | cons c1 rest1 =>
              by_cases hc1 : c1 = ':'
              · subst hc1
                simp only [List.getElem?_cons_zero, beq_self_eq_true, ↓reduceIte]
                rw [execGeneralStmts_cons, gs_ifThen]
                simp only [evalHostCond, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                dsimp only [execSingleLoopStep]
                rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                dsimp only [execSingleLoopStep]
                rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
                dsimp only [execSingleLoopStep]
                simp only [execGeneralStmts_nil]
              · have hc1_b : (some c1 != some ':') = true := by simp [hc1]
                simp only [List.getElem?_cons_zero, beq_self_eq_true, ↓reduceIte]
                rw [execGeneralStmts_cons, gs_ifThen]
                simp only [evalHostCond, List.getElem?_cons_succ, List.getElem?_cons_zero, hc1_b, ↓reduceIte]
                rw [execGeneralStmts_emitError_fail]
                let e0 : HostEnv :=
                  { input := inp, cs := ':' :: c1 :: rest1, address := List.replicate 8 0,
                    pointer := 0, pieceIndex := 0, compress := none }
                let e1 : HostEnv :=
                  { input := inp, cs := ':' :: c1 :: rest1, address := List.replicate 8 0,
                    pointer := 2, pieceIndex := 1, compress := some 1 }
                let e2 : HostEnv :=
                  { input := inp, cs := ':' :: c1 :: rest1, address := List.replicate 8 0,
                    pointer := 0, pieceIndex := 0, compress := none, errors := [.ipv6InvalidCompression] }
                have hm_col : (match ':' :: c1 :: rest1 with
                    | ':' :: ':' :: _ => (e1, HostSig.normal)
                    | ':' :: _ => (e2, HostSig.fail)
                    | _ => (e0, HostSig.normal)) = (e2, HostSig.fail) := by
                  split
                  · next heq => cases heq; exact False.elim (hc1 rfl)
                  · rfl
                  · next _ h2 => exact False.elim (h2 (c1 :: rest1) rfl)
                simpa [e0, e1, e2] using hm_col.symm
        · have hne0 : ((c0 :: rest0)[0]? == some ':') = false := by
            cases rest0 <;> simp [hc0]
          simp only [hne0, Bool.false_eq_true, ↓reduceIte]
          rw [execGeneralStmts_nil]
          cases rest0 with
          | nil =>
              split
              · next heq => cases heq
              · next heq => cases heq; exact False.elim (hc0 rfl)
              · rfl
          | cons c1 rest1 =>
              split
              · next heq => cases heq; exact False.elim (hc0 rfl)
              · next heq => cases heq; exact False.elim (hc0 rfl)
              · rfl
  have htail :
      ∀ (env : HostEnv) (_hptr : env.pointer ≤ env.cs.length),
        let (env', sig) := execGeneralStmts (ipv6ParserSpec.steps.drop 5) env
        (match sig with | .ret (.ipv6 ps) => (⟨some ps, env'.errors⟩ : ParseOutcome (List UInt16)) | _ => ⟨none, env'.errors⟩) =
          (let (res, errs) := ipv6Loop env.cs env.pointer env.address env.pieceIndex env.compress env.errors
           match res with
           | none => ⟨none, errs⟩
           | some (address1, pieceIndex1, compress1) =>
               match compress1 with
               | some cIdx => ⟨some (ipv6CompressSwapLoop address1 cIdx 7 (pieceIndex1 - cIdx)), errs⟩
               | none =>
                   if pieceIndex1 != 8 then ⟨none, errs ++ [.ipv6TooFewPieces]⟩
                   else ⟨some address1, errs⟩) := by
    intro env hptr
    have hdrop5 : ipv6ParserSpec.steps.drop 5 =
        [ .whileLoop .ipv6Main .cIsNotEOF ipv6MainBody
        , .ifElseChain
            [ (some (.varIsNonNull .compress),
                [ .letVar .swaps (.subVars .pieceIndex .compress)
                , .setVar .pieceIndex (.natLit 7)
                , .whileLoop .ipv6CompressSwap (.andCond (.varNeNat .pieceIndex 0) (.varGtNat .swaps 0))
                    [ .swapAddressWithCompressed
                    , .decrBothBy1 .pieceIndex .swaps ] ])
            , (some (.andCond (.varIsNull .compress) (.varNeNat .pieceIndex 8)),
                [ .emitError .ipv6TooFewPieces, .returnFailure ]) ]
        , .returnExpr (.var .address) ] := rfl
    rw [hdrop5, execGeneralStmts_cons, gs_whileLoop]
    simp only [loopMetric]
    have hm := execWhileIPv6Main_eq (env.cs.length - env.pointer) env rfl hptr
    dsimp only at hm
    generalize hresM : execWhileBound .ipv6Main .cIsNotEOF ipv6MainBody env (env.cs.length - env.pointer) = resM at hm
    rcases resM with ⟨envM, sigM⟩
    cases sigM with
    | fail =>
        dsimp only at hm
        rw [hm]
    | normal =>
        rcases hm with ⟨hloop, _⟩
        dsimp only at hloop
        rw [hloop]
        rw [execGeneralStmts_cons, gs_ifElseChain, gs_ifElse_some]
        have hce : evalHostCond parseIPv4NumberList endsInNumber (envM, HostSig.normal).fst
            (.varIsNonNull .compress) = envM.compress.isSome := rfl
        rw [hce]
        cases hcomp : envM.compress with
        | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, gs_ifElse_some,
              hcomp, Option.isNone_none, Bool.true_and, evalHostCond, getHostNat]
            by_cases hp8 : envM.pieceIndex != 8
            · simp only [hp8, ↓reduceIte]
              rw [execGeneralStmts_cons, gs_emitError]
              dsimp only
              rw [execGeneralStmts_cons, gs_returnFailure]
            · simp only [hp8, Bool.false_eq_true, ↓reduceIte]
              unfold execGeneralIfElse
              dsimp only
              rw [execGeneralStmts_cons, gs_returnAddr]
        | some cIdx =>
            simp only [Option.isSome_some, ↓reduceIte]
            rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
            simp only [execSingleLoopStep, hcomp, Option.getD_some]
            rw [execGeneralStmts_cons, gs_leaf _ _ (by simp) (by simp) (by simp) (by simp)]
            dsimp only [execSingleLoopStep]
            rw [execGeneralStmts_cons, gs_whileLoop]
            simp only [loopMetric]
            have hsw := execWhileCompressSwap_eq (envM.pieceIndex - cIdx)
              ({ envM with
                compress := some cIdx,
                swaps := envM.pieceIndex - cIdx,
                pieceIndex := 7 }) rfl
            dsimp only at hsw
            generalize execWhileBound .ipv6CompressSwap _ _ _ (envM.pieceIndex - cIdx) = resS at hsw ⊢
            rcases resS with ⟨envS, sigS⟩
            rcases hsw with ⟨rfl, haddrS, herrS⟩
            dsimp only at haddrS herrS
            rw [execGeneralStmts_nil]
            rw [execGeneralStmts_cons, gs_returnAddr]
            simp [haddrS, herrS]
    | cont => exact False.elim hm
    | brk => exact False.elim hm
    | ret _ => exact False.elim hm
  rw [htake]
  cases hcs : inp.toList with
  | nil =>
      exact htail _ (by simp)
  | cons c0 rest0 =>
      by_cases hc0 : c0 = ':'
      · subst hc0
        cases rest0 with
        | nil => rfl
        | cons c1 rest1 =>
            by_cases hc1 : c1 = ':'
            · subst hc1
              exact htail _ (by simp)
            · simp [hc1]
      · let env0 : HostEnv :=
          { input := inp, cs := c0 :: rest0, address := List.replicate 8 0,
            pointer := 0, pieceIndex := 0, compress := none }
        let e1 : HostEnv :=
          { input := inp, cs := c0 :: rest0, address := List.replicate 8 0,
            pointer := 2, pieceIndex := 1, compress := some 1 }
        let e2 : HostEnv :=
          { input := inp, cs := c0 :: rest0, address := List.replicate 8 0,
            pointer := 0, pieceIndex := 0, compress := none, errors := [.ipv6InvalidCompression] }
        have hm_other : (match c0 :: rest0 with
            | ':' :: ':' :: _ => (e1, HostSig.normal)
            | ':' :: _ => (e2, HostSig.fail)
            | _ => (env0, HostSig.normal)) = (env0, HostSig.normal) := by
          cases rest0 with
          | nil => simp [hc0, env0]
          | cons c1 rest1 => simp [hc0, env0]
        have hm_rhs : (match c0 :: rest0 with
            | ':' :: ':' :: _ => ipv6Loop (c0 :: rest0) 2 (List.replicate 8 0) 1 (some 1) []
            | ':' :: _ => (none, [.ipv6InvalidCompression])
            | _ => ipv6Loop (c0 :: rest0) 0 (List.replicate 8 0) 0 none []) =
            ipv6Loop env0.cs env0.pointer env0.address env0.pieceIndex env0.compress env0.errors := by
          cases rest0 <;> simp [hc0, env0]
        dsimp only
        rw [hm_other, hm_rhs]
        dsimp only [e1, e2]
        exact htail env0 (by simp [env0])

/-! ## Opaque Host & Top-Level Host Parser Bridges -/

/-- Character-level URL-unit error checker matching `checkURLUnitsErrors`. -/
def checkURLUnitsErrors : List Char → List ValidationError
  | [] => []
  | c :: rest =>
      let e1 := if !isURLCodePoint c && c != '%' then [.invalidURLUnit] else []
      let e2 :=
        if c == '%' then
          match rest with
          | h1 :: h2 :: _ => if !(isASCIIHexDigit h1 && isASCIIHexDigit h2) then [.invalidURLUnit] else []
          | _ => [.invalidURLUnit]
        else []
      e1 ++ e2 ++ checkURLUnitsErrors rest

/-- Errors produced by `opaqueHostParser` (`opaqueHostParserSpec`). -/
def opaqueHostUnitsErrors (cs : List Char) : List ValidationError :=
  (if hasNonURLNonPctList cs then [.invalidURLUnit] else []) ++
  (if hasBadPctList cs then [.invalidURLUnit] else [])

theorem checkURLUnitsErrors_eq_nil_iff (cs : List Char) :
    checkURLUnitsErrors cs = [] ↔ hasNonURLNonPctList cs = false ∧ hasBadPctList cs = false := by
  induction cs with
  | nil => simp [checkURLUnitsErrors, hasNonURLNonPctList, hasBadPctList]
  | cons c rest ih =>
      unfold checkURLUnitsErrors hasNonURLNonPctList hasBadPctList
      simp only [List.append_eq_nil_iff]
      cases hpct : c == '%' with
      | false =>
          have hne_pct : (c != '%') = true := by simp [bne, hpct]
          simp only [Bool.false_eq_true, ↓reduceIte, hne_pct, Bool.and_true, Bool.or_eq_false_iff,
            true_and]
          constructor
          · rintro ⟨he1, hrest⟩
            rcases ih.mp hrest with ⟨hr1, hr2⟩
            have hc1 : (!isURLCodePoint c) = false := by
              cases hb : !isURLCodePoint c <;> simp [hb] at he1 ⊢
            exact ⟨⟨hc1, hr1⟩, hr2⟩
          · rintro ⟨⟨hc1, hr1⟩, hr2⟩
            exact ⟨by simp [hc1], ih.mpr ⟨hr1, hr2⟩⟩
      | true =>
          have heq_pct : (c != '%') = false := by simp [bne, hpct]
          simp only [↓reduceIte, heq_pct, Bool.and_false, Bool.or_eq_false_iff]
          cases rest with
          | nil => simp
          | cons h1 bs1 =>
              cases bs1 with
              | nil => simp
              | cons h2 _ =>
                  cases hh : isASCIIHexDigit h1 && isASCIIHexDigit h2 with
                  | true =>
                      simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and, and_true]
                      exact ih
                  | false =>
                      simp [hh]

theorem opaqueHostUnitsErrors_eq_nil_iff (cs : List Char) :
    opaqueHostUnitsErrors cs = [] ↔ checkURLUnitsErrors cs = [] := by
  rw [checkURLUnitsErrors_eq_nil_iff]
  unfold opaqueHostUnitsErrors
  simp

/-- Functional reference for `opaqueHostParser` (`opaqueHostParserSpec`). -/
def opaqueHostParserRef (inp : String) : ParseOutcome Host :=
  let cs := inp.toList
  if cs.any isForbiddenHostCP then ⟨none, [.hostInvalidCodePoint]⟩
  else
    let errs := opaqueHostUnitsErrors cs
    let enc := utf8PercentEncodeString inp inC0EncodeSet
    ⟨some (if enc == "" then Host.empty else Host.opaque enc), errs⟩

theorem opaqueHostParser_eq_ref (inp : String) : opaqueHostParser inp = opaqueHostParserRef inp := by
  unfold opaqueHostParser opaqueHostParserRef
  dsimp only [opaqueHostParserSpec]
  rw [execLoopFreeStmts_cons, lf_ifThen]
  simp only [evalHostCond, getHostStr]
  by_cases hfb : inp.toList.any isForbiddenHostCP = true
  · simp only [hfb, ↓reduceIte]
    rw [execLoopFreeStmts_cons, lf_emitError]
    dsimp only
    rw [execLoopFreeStmts_cons, lf_returnFailure]
    rfl
  · have hfb_f : inp.toList.any isForbiddenHostCP = false := Bool.eq_false_iff.mpr hfb
    simp only [hfb_f, Bool.false_eq_true, ↓reduceIte]
    have htail2 : ∀ (env : HostEnv) (hinp : env.input = inp),
        (match (execLoopFreeStmts noNumFn noEndsFn noSubHostFn noDomHostFn
            [ .ifThen (.varContainsBadPct .input) [.emitError .invalidURLUnit]
            , .returnExpr (.utf8PercentEncodeC0 .input) ] env).snd with
         | .ret (.host h) =>
             ⟨some h, (execLoopFreeStmts noNumFn noEndsFn noSubHostFn noDomHostFn
               [ .ifThen (.varContainsBadPct .input) [.emitError .invalidURLUnit]
               , .returnExpr (.utf8PercentEncodeC0 .input) ] env).fst.errors⟩
         | _ =>
             ⟨none, (execLoopFreeStmts noNumFn noEndsFn noSubHostFn noDomHostFn
               [ .ifThen (.varContainsBadPct .input) [.emitError .invalidURLUnit]
               , .returnExpr (.utf8PercentEncodeC0 .input) ] env).fst.errors⟩ : ParseOutcome Host) =
        (let errs := if hasBadPctList inp.toList then env.errors ++ [.invalidURLUnit] else env.errors
         let enc := utf8PercentEncodeString inp inC0EncodeSet
         ⟨some (if enc == "" then Host.empty else Host.opaque enc), errs⟩) := by
      intro env hinp
      rw [execLoopFreeStmts_cons, lf_ifThen]
      simp only [evalHostCond, getHostStr, hinp]
      by_cases h2 : hasBadPctList inp.toList = true
      · simp only [h2, ↓reduceIte]
        rw [lf_emitError_only]
        dsimp only
        rw [execLoopFreeStmts_cons]
        simp only [execLoopFreeStmts.execLoopFreeStmt, getHostStr, hinp]
      · have h2_f : hasBadPctList inp.toList = false := Bool.eq_false_iff.mpr h2
        simp only [h2_f, Bool.false_eq_true, ↓reduceIte]
        rw [execLoopFreeStmts_cons]
        simp only [execLoopFreeStmts.execLoopFreeStmt, getHostStr, hinp]
    rw [execLoopFreeStmts_cons, lf_ifThen]
    simp only [evalHostCond, getHostStr]
    by_cases h1 : hasNonURLNonPctList inp.toList = true
    · simp only [h1, ↓reduceIte]
      rw [lf_emitError_only]
      dsimp only
      simp only [List.nil_append]
      have ht := htail2 ({ input := inp, errors := [.invalidURLUnit] }) rfl
      simp only [List.singleton_append] at ht
      exact ht.trans (by simp only [opaqueHostUnitsErrors, h1]; cases hasBadPctList inp.toList <;> simp)
    · have h1_f : hasNonURLNonPctList inp.toList = false := Bool.eq_false_iff.mpr h1
      simp only [h1_f, Bool.false_eq_true, ↓reduceIte]
      have ht := htail2 ({ input := inp }) rfl
      simp only [List.nil_append] at ht
      exact ht.trans (by simp [opaqueHostUnitsErrors, h1_f])

/-- Functional reference for `hostParser` (`hostParserSpec`). -/
def hostParserRef (checkBomInInput : Bool) (uts : UTS46) (inp : String) (isOpaque : Bool) :
    ParseOutcome Host :=
  match inp.toList with
  | '[' :: _ =>
      if inp.toList.getLast? != some ']' then ⟨none, [.ipv6Unclosed]⟩
      else
        let inner := String.ofList ((inp.toList.drop 1).dropLast)
        let r := ipv6Parser inner
        ⟨r.value.map .ipv6, r.errors⟩
  | _ =>
      if isOpaque then opaqueHostParser inp
      else
        let errs1 := if hasPercentEncodedByte inp then [.domainPercentEncoded] else []
        let domain := utf8DecodeWithoutBOM (percentDecodeString inp)
        let domRes := domainParser uts domain false
        let errs2 := errs1 ++ domRes.errors
        match domRes.value with
        | none => ⟨none, errs2⟩
        | some asciiDomain =>
            if endsInNumber asciiDomain then
              let checkedStr := if checkBomInInput then inp else domain
              let errs3 :=
                if !isASCIIString checkedStr then errs2 ++ [.ipv4NonASCIIInput] else errs2
              let v4Res := ipv4Parser asciiDomain
              ⟨v4Res.value.map .ipv4, errs3 ++ v4Res.errors⟩
            else
              ⟨some (.domain asciiDomain), errs2⟩

private theorem hostParser_nonBracket_eq (checkBomInInput : Bool) (uts : UTS46) (inp : String)
    (isOpaque : Bool) (hnot : inp.toList.head? ≠ some '[') :
    hostParser checkBomInInput uts inp isOpaque = hostParserRef checkBomInInput uts inp isOpaque := by
  have hhead_f : (inp.toList.head? == some '[') = false := by
    cases hb : inp.toList.head? == some '['
    · rfl
    · exact False.elim (hnot (eq_of_beq hb))
  have hmatch : hostParserRef checkBomInInput uts inp isOpaque =
      (if isOpaque then opaqueHostParser inp
       else
         let errs1 := if hasPercentEncodedByte inp then ([.domainPercentEncoded] : List ValidationError) else []
         let domain := utf8DecodeWithoutBOM (percentDecodeString inp)
         let domRes := domainParser uts domain false
         let errs2 := errs1 ++ domRes.errors
         match domRes.value with
         | none => ⟨none, errs2⟩
         | some asciiDomain =>
             if endsInNumber asciiDomain then
               let checkedStr := if checkBomInInput then inp else domain
               let errs3 :=
                 if !isASCIIString checkedStr then errs2 ++ [ValidationError.ipv4NonASCIIInput] else errs2
               let v4Res := ipv4Parser asciiDomain
               ⟨v4Res.value.map .ipv4, errs3 ++ v4Res.errors⟩
             else ⟨some (.domain asciiDomain), errs2⟩) := by
    unfold hostParserRef
    split
    · next _ heq => simp [heq] at hnot
    · rfl
  unfold hostParser
  rw [hmatch]
  dsimp only [hostParserSpec]
  rw [execLoopFreeStmts_cons, lf_ifThen]
  simp only [evalHostCond, getHostStr, hhead_f, Bool.false_eq_true, ↓reduceIte]
  rw [execLoopFreeStmts_cons, lf_ifThen]
  simp only [evalHostCond]
  by_cases hop : isOpaque = true
  · simp only [hop, ↓reduceIte]
    rw [execLoopFreeStmts_cons]
    dsimp only [execLoopFreeStmts.execLoopFreeStmt, getHostStr, hostSubDispatch]
    cases h : opaqueHostParser inp with
    | mk val errs =>
        cases val <;> simp
  · have hop_f : isOpaque = false := Bool.eq_false_iff.mpr hop
    simp only [hop_f, Bool.false_eq_true, ↓reduceIte]
    rw [execLoopFreeStmts_cons, lf_assert]; dsimp only
    rw [execLoopFreeStmts_cons, lf_ifThen]; simp only [evalHostCond, getHostStr]
    let tailStmts : List HostStmt :=
      [ .letVar .domain (.utf8DecodeWithoutBOMPercentDecode .input)
      , .letVar .asciiDomain (.runDomainParser .domain false)
      , .ifThen (.varIsFailure .asciiDomain) [.returnFailure]
      , .ifThen (.varEndsInNumber .asciiDomain)
          [ .ifThen (.varNotASCIIString (if checkBomInInput then .input else .domain)) [.emitError .ipv4NonASCIIInput]
          , .returnExpr (.runIPv4Parser .asciiDomain) ]
      , .returnExpr (.var .asciiDomain) ]
    have hstep_mid : ∀ (env : HostEnv) (henv : env.uts = some uts ∧ env.input = inp),
        (match (execLoopFreeStmts parseIPv4NumberList endsInNumber hostSubDispatch domainParser tailStmts env).snd with
         | .ret (.host h) =>
             (⟨some h, (execLoopFreeStmts parseIPv4NumberList endsInNumber hostSubDispatch domainParser tailStmts env).fst.errors⟩ : ParseOutcome Host)
         | _ =>
             (⟨none, (execLoopFreeStmts parseIPv4NumberList endsInNumber hostSubDispatch domainParser tailStmts env).fst.errors⟩ : ParseOutcome Host)) =
        (let domain := utf8DecodeWithoutBOM (percentDecodeString inp)
         let domRes := domainParser uts domain false
         let errs2 := env.errors ++ domRes.errors
         match domRes.value with
         | none => ⟨none, errs2⟩
         | some asciiDomain =>
             if endsInNumber asciiDomain then
               let checkedStr := if checkBomInInput then inp else domain
               let errs3 :=
                 if !isASCIIString checkedStr then errs2 ++ [ValidationError.ipv4NonASCIIInput] else errs2
               let v4Res := ipv4Parser asciiDomain
               ⟨v4Res.value.map .ipv4, errs3 ++ v4Res.errors⟩
             else ⟨some (.domain asciiDomain), errs2⟩) := by
      intro env ⟨huts, hinp⟩
      dsimp only [tailStmts]
      rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, getHostStr]
      rw [execLoopFreeStmts_cons]; dsimp only [execLoopFreeStmts.execLoopFreeStmt, getHostStr]
      simp only [huts, hinp]
      cases hdom : domainParser uts (utf8DecodeWithoutBOM (percentDecodeString inp)) false with
      | mk val derrs =>
          cases val with
          | none =>
              rw [execLoopFreeStmts_cons, lf_ifThen]
              simp only [evalHostCond, Option.isNone_none, ↓reduceIte]
              rw [execLoopFreeStmts_cons, lf_returnFailure]
          | some asciiDomain =>
              rw [execLoopFreeStmts_cons, lf_ifThen]
              simp only [evalHostCond, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
              rw [execLoopFreeStmts_cons, lf_ifThen]
              simp only [evalHostCond, getHostStr, Option.getD_some]
              by_cases hend : endsInNumber asciiDomain = true
              · simp only [hend, ↓reduceIte]
                rw [execLoopFreeStmts_cons, lf_ifThen]
                cases checkBomInInput with
                | true =>
                    simp only [evalHostCond, getHostStr, ↓reduceIte]
                    by_cases hasc : isASCIIString inp = true
                    · simp only [hasc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rw [execLoopFreeStmts_cons]
                      simp only [execLoopFreeStmts.execLoopFreeStmt, hostSubDispatch, getHostStr, Option.getD_some]
                      cases h4 : (ipv4Parser asciiDomain).value <;> simp
                    · have hasc_f : isASCIIString inp = false := Bool.eq_false_iff.mpr hasc
                      simp only [hasc_f, Bool.not_false, ↓reduceIte]
                      rw [lf_emitError_only]
                      dsimp only
                      rw [execLoopFreeStmts_cons]
                      simp only [execLoopFreeStmts.execLoopFreeStmt, hostSubDispatch, getHostStr, Option.getD_some]
                      cases h4 : (ipv4Parser asciiDomain).value <;> simp
                | false =>
                    simp only [evalHostCond, getHostStr, Bool.false_eq_true, ↓reduceIte]
                    by_cases hasc : isASCIIString (utf8DecodeWithoutBOM (percentDecodeString inp)) = true
                    · simp only [hasc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rw [execLoopFreeStmts_cons]
                      simp only [execLoopFreeStmts.execLoopFreeStmt, hostSubDispatch, getHostStr, Option.getD_some]
                      cases h4 : (ipv4Parser asciiDomain).value <;> simp
                    · have hasc_f : isASCIIString (utf8DecodeWithoutBOM (percentDecodeString inp)) = false :=
                        Bool.eq_false_iff.mpr hasc
                      simp only [hasc_f, Bool.not_false, ↓reduceIte]
                      rw [lf_emitError_only]
                      dsimp only
                      rw [execLoopFreeStmts_cons]
                      simp only [execLoopFreeStmts.execLoopFreeStmt, hostSubDispatch, getHostStr, Option.getD_some]
                      cases h4 : (ipv4Parser asciiDomain).value <;> simp
              · have hend_f : endsInNumber asciiDomain = false := Bool.eq_false_iff.mpr hend
                simp only [hend_f, Bool.false_eq_true, ↓reduceIte]
                rw [execLoopFreeStmts_cons]
                dsimp only [execLoopFreeStmts.execLoopFreeStmt, getHostStr, Option.getD_some]
    by_cases hpct : hasPercentEncodedByte inp = true
    · simp only [hpct, ↓reduceIte]
      rw [lf_emitError_only]
      dsimp only
      simp only [List.nil_append]
      exact hstep_mid _ ⟨rfl, rfl⟩
    · have hpct_f : hasPercentEncodedByte inp = false := Bool.eq_false_iff.mpr hpct
      simp only [hpct_f, Bool.false_eq_true, ↓reduceIte]
      exact hstep_mid _ ⟨rfl, rfl⟩

theorem hostParser_eq_ref (checkBomInInput : Bool) (uts : UTS46) (inp : String) (isOpaque : Bool) :
    hostParser checkBomInInput uts inp isOpaque = hostParserRef checkBomInInput uts inp isOpaque := by
  cases hcs : inp.toList with
  | nil =>
      exact hostParser_nonBracket_eq checkBomInInput uts inp isOpaque (by simp [hcs])
  | cons c rest =>
      by_cases hbr : c = '['
      · subst hbr
        unfold hostParser hostParserRef
        dsimp only [hostParserSpec]
        rw [execLoopFreeStmts_cons, lf_ifThen]
        simp only [evalHostCond, getHostStr, hcs, List.head?_cons, beq_self_eq_true, ↓reduceIte]
        rw [execLoopFreeStmts_cons, lf_ifThen]
        simp only [evalHostCond, getHostStr, hcs]
        cases rest with
        | nil =>
            simp only [List.getLast?_singleton, show (some '[' != some ']') = true from rfl, ↓reduceIte]
            rw [execLoopFreeStmts_cons, lf_emitError]
            dsimp only
            rw [execLoopFreeStmts_cons, lf_returnFailure]
            simp
        | cons a as =>
            by_cases hlast : (a :: as).getLast? = some ']'
            · have hlast_b : (('[' :: a :: as).getLast? == some ']') = true := by
                simp [List.getLast?_cons_cons, hlast]
              have hne : (('[' :: a :: as).getLast? != some ']') = false := by
                rw [bne, hlast_b]; rfl
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              rw [execLoopFreeStmts_cons]
              simp only [execLoopFreeStmts.execLoopFreeStmt, hostSubDispatch, getHostStr, hcs,
                List.drop_succ_cons, List.drop_zero]
              cases (ipv6Parser (String.ofList (a :: as).dropLast)).value <;> simp
            · have hlast_b : (('[' :: a :: as).getLast? == some ']') = false := by
                simp [List.getLast?_cons_cons, hlast]
              have hne : (('[' :: a :: as).getLast? != some ']') = true := by
                rw [bne, hlast_b]; rfl
              simp only [hne, ↓reduceIte]
              rw [execLoopFreeStmts_cons, lf_emitError]
              dsimp only
              rw [execLoopFreeStmts_cons, lf_returnFailure]
              simp
      · exact hostParser_nonBracket_eq checkBomInInput uts inp isOpaque (by
          simp only [hcs, List.head?_cons, ne_eq, Option.some.injEq]; exact hbr)

theorem hostParser_patched_eq_ref (uts : UTS46) (inp : String) (isOpaque : Bool) :
    hostParser_patched uts inp isOpaque = hostParserRef true uts inp isOpaque :=
  hostParser_eq_ref true uts inp isOpaque

/-! ## Inspectable `#host-writing` Grammar ↔ Derivation Equivalence -/

private theorem matchesIPv4_iff (uts : UTS46) (s : String) :
    matchesHostNt uts .validIPv4 s ↔ ∃ v4 : ValidIPv4Derivation, v4.render = s := by
  unfold matchesHostNt hostGrammarRule matchesHostExprAt
  simp only [ValidIPv4Derivation.render, ValidIPv4Derivation.renderList]
  constructor
  · rintro ⟨hlen, hall⟩
    have hsp := splitOnChar_intercalate '.' s.toList
    cases hparts : splitOnChar '.' s.toList with
    | nil => simp [hparts] at hlen
    | cons p1 r1 =>
        cases r1 with
        | nil => simp [hparts] at hlen
        | cons p2 r2 =>
            cases r2 with
            | nil => simp [hparts] at hlen
            | cons p3 r3 =>
                cases r3 with
                | nil => simp [hparts] at hlen
                | cons p4 r4 =>
                    cases r4 with
                    | cons p5 r5 => simp [hparts] at hlen
                    | nil =>
                        rw [hparts] at hsp hall
                        have hv : ∀ p ∈ [p1, p2, p3, p4], isValidIPv4PartList p = true := fun p hp => hall p hp
                        refine ⟨⟨⟨p1, hv p1 (by simp)⟩, ⟨p2, hv p2 (by simp)⟩,
                          ⟨p3, hv p3 (by simp)⟩, ⟨p4, hv p4 (by simp)⟩⟩, ?_⟩
                        exact String.ext (by simpa using hsp)
  · rintro ⟨v4, rfl⟩
    have hnosep : ∀ p ∈ [v4.p1.chars, v4.p2.chars, v4.p3.chars, v4.p4.chars], '.' ∉ p := by
      intro p hp hdot
      have hv : isValidIPv4PartList p = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;>
          first | exact v4.p1.valid | exact v4.p2.valid | exact v4.p3.valid | exact v4.p4.valid
      simp only [isValidIPv4PartList, Bool.and_eq_true] at hv
      have hd := List.all_eq_true.mp hv.1.1.2 '.' hdot
      cases hd
    have hsp := splitOnChar_of_intercalate '.' [v4.p1.chars, v4.p2.chars, v4.p3.chars, v4.p4.chars]
      (by simp) hnosep
    simp only [String.toList_ofList, hsp, List.length_cons, List.length_nil, true_and]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      first | exact v4.p1.valid | exact v4.p2.valid | exact v4.p3.valid | exact v4.p4.valid

private theorem ipv6Pieces_of_list {segs : List (List Char)} (hne : segs ≠ [])
    (hall : ∀ p ∈ segs, isValidIPv6PieceList p = true) :
    ∃ ps : ValidIPv6PiecesDerivation, ps.pieces.map (·.chars) = segs ∧ ps.effLen = segs.length := by
  induction segs with
  | nil => exact False.elim (hne rfl)
  | cons p rest ih =>
      have hp : isValidIPv6PieceList p = true := hall p (by simp)
      cases rest with
      | nil => exact ⟨⟨[⟨p, hp⟩], by simp⟩, rfl, rfl⟩
      | cons p2 rest2 =>
          rcases ih (by simp) (fun q hq => hall q (by simp [hq])) with ⟨ps', hmap, hlen⟩
          refine ⟨⟨⟨p, hp⟩ :: ps'.pieces, by simp⟩, ?_, ?_⟩
          · simp [hmap]
          · simp only [ValidIPv6PiecesDerivation.effLen, List.length_cons] at hlen ⊢
            omega

private theorem ipv6Pieces_split (ps : ValidIPv6PiecesDerivation) :
    splitOnChar ':' ps.renderList = ps.pieces.map (·.chars) := by
  apply splitOnChar_of_intercalate ':' (ps.pieces.map (·.chars))
  · intro h; exact ps.nonEmpty (List.map_eq_nil_iff.mp h)
  · intro seg hseg hcol
    rcases List.mem_map.mp hseg with ⟨p, _, rfl⟩
    have hv := p.valid
    simp only [isValidIPv6PieceList, isShortestHexInRange, Bool.and_eq_true] at hv
    have hx := List.all_eq_true.mp hv.1.1.2 ':' hcol
    cases hx

private theorem ipv6Pieces_nonempty_render (ps : ValidIPv6PiecesDerivation) :
    ps.renderList ≠ [] := by
  intro h0
  have hsp := congrArg (splitOnChar ':') h0
  rw [ipv6Pieces_split] at hsp
  cases hp : ps.pieces with
  | nil => exact ps.nonEmpty hp
  | cons p rest =>
      rw [hp] at hsp
      simp only [List.map_cons, splitOnChar, List.cons.injEq] at hsp
      have hv := p.valid
      simp only [isValidIPv6PieceList, isShortestHexInRange, Bool.and_eq_true] at hv
      have hne : p.chars ≠ [] := by simpa using hv.1.1.1
      exact hne hsp.1

private theorem effectivePieces_iff (cs : List Char) (k : Nat) :
    effectivePieceLengthOfPieces cs = some k ↔
      ∃ ps : ValidIPv6PiecesDerivation, ps.effLen = k ∧ ps.renderList = cs := by
  unfold effectivePieceLengthOfPieces
  constructor
  · intro h
    by_cases hok : ((splitOnChar ':' cs).length ≥ 1 && (splitOnChar ':' cs).all isValidIPv6PieceList) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hne := splitOnChar_ne_nil ':' cs
      have hall := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hok).2
      rcases ipv6Pieces_of_list hne hall with ⟨ps, hmap, hlen⟩
      refine ⟨ps, hlen, ?_⟩
      unfold ValidIPv6PiecesDerivation.renderList
      rw [hmap, splitOnChar_intercalate]
    · simp [hok] at h
  · rintro ⟨ps, rfl, rfl⟩
    rw [ipv6Pieces_split]
    have hge1 : (ps.pieces.map (·.chars)).length ≥ 1 := by
      cases hp : ps.pieces with
      | nil => exact False.elim (ps.nonEmpty hp)
      | cons _ _ => simp
    have hall : (ps.pieces.map (·.chars)).all isValidIPv6PieceList = true := by
      rw [List.all_eq_true]
      intro seg hseg
      rcases List.mem_map.mp hseg with ⟨p, _, rfl⟩
      exact p.valid
    simp [hall, ValidIPv6PiecesDerivation.effLen, ps.nonEmpty]

private theorem ipv4_no_colon (v4 : ValidIPv4Derivation) : ∀ c ∈ v4.renderList, c ≠ ':' := by
  intro c hc hcol
  subst hcol
  have hall : ∀ p ∈ [v4.p1.chars, v4.p2.chars, v4.p3.chars, v4.p4.chars], ':' ∉ p := by
    intro p hp hmem
    have hv : isValidIPv4PartList p = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        first | exact v4.p1.valid | exact v4.p2.valid | exact v4.p3.valid | exact v4.p4.valid
    have hd := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hv).1).1).2 ':' hmem
    cases hd
  have hrl : v4.renderList = v4.p1.chars ++ '.' :: v4.p2.chars ++ '.' :: v4.p3.chars ++ '.' :: v4.p4.chars := by
    simp [ValidIPv4Derivation.renderList, List.append_assoc]
  rw [hrl] at hc
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with ((h1 | hc1 | h2) | hc2 | h3) | hc3 | h4
  · exact hall _ (by simp) h1
  · exact absurd hc1 (by decide)
  · exact hall _ (by simp) h2
  · exact absurd hc2 (by decide)
  · exact hall _ (by simp) h3
  · exact absurd hc3 (by decide)
  · exact hall _ (by simp) h4

private theorem ipv4_renderList_ne_nil (v4 : ValidIPv4Derivation) : v4.renderList ≠ [] := by
  intro h
  have hrl : v4.renderList = v4.p1.chars ++ '.' :: v4.p2.chars ++ '.' :: v4.p3.chars ++ '.' :: v4.p4.chars := by
    simp [ValidIPv4Derivation.renderList, List.append_assoc]
  rw [hrl] at h
  simp at h

private theorem isValidIPv4String_iff (uts : UTS46) (s : String) :
    isValidIPv4String s = true ↔ ∃ v4 : ValidIPv4Derivation, v4.render = s := by
  have h1 : isValidIPv4String s = true ↔ matchesHostNt uts .validIPv4 s := by
    simp [isValidIPv4String, matchesHostNt, hostGrammarRule, matchesHostExprAt,
      isShortestDecimalInRange, isValidIPv4PartList]
  exact h1.trans (matchesIPv4_iff uts s)

private theorem effectivePiecesAndIPv4_iff (uts : UTS46) (cs : List Char) (k : Nat) :
    effectivePieceLengthOfPiecesAndIPv4 cs = some k ↔
      ∃ pv4 : ValidIPv6PiecesAndIPv4Derivation, pv4.effLen = k ∧ pv4.renderList = cs := by
  unfold effectivePieceLengthOfPiecesAndIPv4
  constructor
  · intro h
    cases hsp : splitLastChar (· == ':') cs with
    | none =>
        rw [hsp] at h
        dsimp only at h
        split at h
        · next hv4 =>
          simp only [effectivePieceLengthSpec, Option.some.injEq] at h
          subst h
          rcases (isValidIPv4String_iff uts (String.ofList cs)).mp hv4 with ⟨v4, hv4_eq⟩
          refine ⟨.ipv4Only v4, rfl, ?_⟩
          have := congrArg String.toList hv4_eq
          simpa [ValidIPv4Derivation.render, ValidIPv6PiecesAndIPv4Derivation.renderList] using this
        · cases h
    | some trip =>
        rcases trip with ⟨pre, sep, post⟩
        rw [hsp] at h
        dsimp only at h
        have hspec := (splitLastChar_eq_some_iff (· == ':') cs pre sep post).mp hsp
        have hsep : sep = ':' := eq_of_beq hspec.2.1
        subst hsep
        split at h
        · next hv4 =>
          rcases hpe : effectivePieceLengthOfPieces pre with _ | m
          · rw [hpe] at h; simp at h
          · rw [hpe] at h
            simp only [Option.map_some, effectivePieceLengthSpec, Option.some.injEq] at h
            subst h
            rcases (effectivePieces_iff pre m).mp hpe with ⟨ps, hps_len, hps_ren⟩
            rcases (isValidIPv4String_iff uts (String.ofList post)).mp hv4 with ⟨v4, hv4_eq⟩
            refine ⟨.piecesAndIPv4 ps v4, by simp [ValidIPv6PiecesAndIPv4Derivation.effLen, hps_len], ?_⟩
            have hv4_list : v4.renderList = post := by
              have := congrArg String.toList hv4_eq
              simpa [ValidIPv4Derivation.render] using this
            rw [ValidIPv6PiecesAndIPv4Derivation.renderList, hps_ren, hv4_list, hspec.1]
        · cases h
  · rintro ⟨pv4, rfl, rfl⟩
    cases pv4 with
    | ipv4Only v4 =>
        have hnone : splitLastChar (· == ':') v4.renderList = none := by
          rw [splitLastChar_eq_none_iff]
          intro x hx
          exact beq_false_of_ne (ipv4_no_colon v4 x hx)
        have hv4 : isValidIPv4String (String.ofList v4.renderList) = true :=
          (isValidIPv4String_iff uts _).mpr ⟨v4, rfl⟩
        simp [hnone, hv4, ValidIPv6PiecesAndIPv4Derivation.renderList,
          ValidIPv6PiecesAndIPv4Derivation.effLen, effectivePieceLengthSpec]
    | piecesAndIPv4 ps v4 =>
        have hsp : splitLastChar (· == ':') (ps.renderList ++ ':' :: v4.renderList) =
            some (ps.renderList, ':', v4.renderList) := by
          rw [splitLastChar_eq_some_iff]
          refine ⟨rfl, rfl, fun x hx => beq_false_of_ne (ipv4_no_colon v4 x hx)⟩
        have hv4 : isValidIPv4String (String.ofList v4.renderList) = true :=
          (isValidIPv4String_iff uts _).mpr ⟨v4, rfl⟩
        have hpe : effectivePieceLengthOfPieces ps.renderList = some ps.effLen :=
          (effectivePieces_iff ps.renderList ps.effLen).mpr ⟨ps, rfl, rfl⟩
        simp [ValidIPv6PiecesAndIPv4Derivation.renderList, ValidIPv6PiecesAndIPv4Derivation.effLen,
          hsp, hv4, hpe, effectivePieceLengthSpec]

private theorem effectivePieces_pv4_none (pv4 : ValidIPv6PiecesAndIPv4Derivation) :
    effectivePieceLengthOfPieces pv4.renderList = none := by
  cases h : effectivePieceLengthOfPieces pv4.renderList with
  | none => rfl
  | some k =>
      exfalso
      rcases (effectivePieces_iff pv4.renderList k).mp h with ⟨ps, _, hren⟩
      have hdot_in_v4 : ∀ (v4 : ValidIPv4Derivation), '.' ∈ v4.renderList := by
        intro v4; simp [ValidIPv4Derivation.renderList, List.intercalate, List.intersperse]
      have hdot : '.' ∈ pv4.renderList := by
        cases pv4 with
        | ipv4Only v4 => exact hdot_in_v4 v4
        | piecesAndIPv4 pps v4 => simp [ValidIPv6PiecesAndIPv4Derivation.renderList, hdot_in_v4 v4]
      rw [← hren] at hdot
      have hmem_seg : ∃ p ∈ ps.pieces, '.' ∈ p.chars := by
        have hback : List.intercalate [':'] (ps.pieces.map (·.chars)) = ps.renderList := rfl
        rw [← hback] at hdot
        clear h hren hback
        have haux : ∀ (qs : List ValidIPv6Piece), qs ≠ [] →
            '.' ∈ List.intercalate [':'] (qs.map (·.chars)) → ∃ p ∈ qs, '.' ∈ p.chars := by
          intro qs hqne hqmem
          induction qs with
          | nil => exact False.elim (hqne rfl)
          | cons q rs ih =>
              cases rs with
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.intercalate_singleton] at hqmem
                  exact ⟨q, by simp, hqmem⟩
              | cons r2 rs2 =>
                  simp only [List.map_cons] at hqmem
                  rw [List.intercalate_cons_of_ne_nil (by simp)] at hqmem
                  simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
                    or_false] at hqmem
                  rcases hqmem with hq | hcol | hr
                  · exact ⟨q, by simp, hq⟩
                  · exact absurd hcol (by decide)
                  · rcases ih (by simp) hr with ⟨p, hp1, hp2⟩
                    exact ⟨p, by simp [hp1], hp2⟩
        exact haux ps.pieces ps.nonEmpty hdot
      rcases hmem_seg with ⟨p, _, hdot_seg⟩
      have hx := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp p.valid).1).1).2 '.' hdot_seg
      cases hx

private theorem matchesIPv6_iff (uts : UTS46) (s : String) :
    matchesHostNt uts .validIPv6 s ↔ ∃ v6 : ValidIPv6Derivation, v6.render = s := by
  unfold matchesHostNt hostGrammarRule matchesHostExprAt
  dsimp only [HostNonterminal.rank]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, rfl | rfl | rfl, he⟩
    · simp only [matchesHostExprAt] at he
      rcases (effectivePieces_iff s.toList 8).mp he with ⟨ps, h8, hren⟩
      exact ⟨.fullPieces ps h8, String.ext (by simpa [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList] using hren)⟩
    · simp only [matchesHostExprAt] at he
      rcases (effectivePiecesAndIPv4_iff uts s.toList 8).mp he with ⟨pv4, h8, hren⟩
      exact ⟨.fullPiecesAndIPv4 pv4 h8, String.ext (by simpa [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList] using hren)⟩
    · simp only [matchesHostExprAt] at he
      rcases he with ⟨preStr, tailStr, hs_eq, hpre, htail, hsum⟩
      have hpreOpt : ∃ pre : Option ValidIPv6PiecesDerivation,
          (pre.map (fun x => String.ofList x.renderList) |>.getD "") = preStr ∧
          (pre.map (·.effLen) |>.getD 0) = if preStr = "" then 0 else (splitOnChar ':' preStr.toList).length := by
        rcases hpre with rfl | hmp
        · exact ⟨none, rfl, rfl⟩
        · simp only [HostNonterminal.rank, Nat.zero_lt_one, ↓reduceDIte, hostGrammarRule,
            matchesHostExprAt, String.toList_ofList] at hmp
          rcases hmp with ⟨_, hall⟩
          rcases ipv6Pieces_of_list (splitOnChar_ne_nil ':' preStr.toList)
            (fun p hp => by simpa [Nat.zero_lt_one, String.toList_ofList, isValidIPv6PieceList] using hall p hp) with ⟨ps, hmap, hlen⟩
          have hren : String.ofList ps.renderList = preStr := String.ext (by
            unfold ValidIPv6PiecesDerivation.renderList
            rw [hmap, splitOnChar_intercalate]; simp)
          have hne_pre : preStr ≠ "" := by
            intro h0; subst h0
            have h0_l : ps.renderList = [] := by
              have hcl := congrArg String.toList hren
              simpa [String.toList_ofList] using hcl
            exact ipv6Pieces_nonempty_render ps h0_l
          refine ⟨some ps, by simpa using hren, ?_⟩
          simp only [hne_pre, ↓reduceIte]
          simp [← hren, ipv6Pieces_split, ValidIPv6PiecesDerivation.effLen]
      have htailOpt : ∃ post : IPv6CompressedTail,
          String.ofList post.renderList = tailStr ∧
          post.effLen = (if tailStr = "" then 0 else match effectivePieceLengthOfPieces tailStr.toList with
            | some k => k | none => (effectivePieceLengthOfPiecesAndIPv4 tailStr.toList).getD 0) := by
        rcases htail with rfl | ⟨t, htmem, htmatch⟩
        · exact ⟨.none, rfl, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at htmem
          rcases htmem with rfl | rfl
          · simp only [HostNonterminal.rank, Nat.zero_lt_one, ↓reduceDIte, hostGrammarRule,
              matchesHostExprAt, String.toList_ofList] at htmatch
            rcases htmatch with ⟨_, hall⟩
            rcases ipv6Pieces_of_list (splitOnChar_ne_nil ':' tailStr.toList)
              (fun p hp => by simpa [Nat.zero_lt_one, String.toList_ofList, isValidIPv6PieceList] using hall p hp) with ⟨ps, hmap, _⟩
            have hren : ps.renderList = tailStr.toList := by
              unfold ValidIPv6PiecesDerivation.renderList
              rw [hmap, splitOnChar_intercalate]
            have hne_tail : tailStr ≠ "" := by
              intro h0
              have := ipv6Pieces_nonempty_render ps
              rw [hren, h0] at this; exact this rfl
            have heff : effectivePieceLengthOfPieces tailStr.toList = some ps.effLen :=
              (effectivePieces_iff tailStr.toList ps.effLen).mpr ⟨ps, rfl, hren⟩
            refine ⟨.pieces ps, String.ext (by simpa [IPv6CompressedTail.renderList] using hren), ?_⟩
            simp [hne_tail, heff, IPv6CompressedTail.effLen]
          · simp only [HostNonterminal.rank, hostGrammarRule,
              matchesHostExprAt, List.mem_cons, List.not_mem_nil, or_false] at htmatch
            rcases htmatch with ⟨_, rfl | rfl, hmt⟩
            · simp only [matchesHostExprAt] at hmt
              rcases hmt with ⟨s1, s2, hts, hs1, s3, s4, hts2, hc, hv4⟩
              have hm4 : matchesHostNt uts .validIPv4 s4 := by
                simpa [matchesHostNt, hostGrammarRule, matchesHostExprAt, HostNonterminal.rank] using hv4
              rcases (matchesIPv4_iff uts s4).mp hm4 with ⟨v4, hv4_ren⟩
              simp only [HostNonterminal.rank, hostGrammarRule,
                matchesHostExprAt] at hs1
              rcases ipv6Pieces_of_list (splitOnChar_ne_nil ':' s1.toList)
                (fun p hp => by simpa [Nat.zero_lt_one, String.toList_ofList, isValidIPv6PieceList] using hs1.2 p hp) with ⟨ps, hmap, _⟩
              have hs1_ren : ps.renderList = s1.toList := by
                unfold ValidIPv6PiecesDerivation.renderList; rw [hmap, splitOnChar_intercalate]
              let pv4 : ValidIPv6PiecesAndIPv4Derivation := .piecesAndIPv4 ps v4
              have hpv4_ren : pv4.renderList = tailStr.toList := by
                have hv4_l : v4.renderList = s4.toList := by
                  have := congrArg String.toList hv4_ren
                  simpa [ValidIPv4Derivation.render] using this
                simp only [pv4, ValidIPv6PiecesAndIPv4Derivation.renderList, hs1_ren, hv4_l]
                have htsl := congrArg String.toList hts
                rw [hts2, hc] at htsl
                simpa [String.toList_append] using htsl.symm
              have hne_tail : tailStr ≠ "" := by
                intro h0
                rw [h0] at hpv4_ren
                have hsp := (List.append_eq_nil_iff.mp hpv4_ren).1
                exact ipv6Pieces_nonempty_render ps hsp
              have hpnone : effectivePieceLengthOfPieces tailStr.toList = none := by
                rw [← hpv4_ren]; exact effectivePieces_pv4_none pv4
              have heff4 : effectivePieceLengthOfPiecesAndIPv4 tailStr.toList = some pv4.effLen :=
                (effectivePiecesAndIPv4_iff uts tailStr.toList pv4.effLen).mpr ⟨pv4, rfl, hpv4_ren⟩
              refine ⟨.piecesAndIPv4 pv4, String.ext (by simpa [IPv6CompressedTail.renderList] using hpv4_ren), ?_⟩
              simp [hne_tail, hpnone, heff4, IPv6CompressedTail.effLen]
            · have hm4 : matchesHostNt uts .validIPv4 tailStr := by
                simpa [matchesHostNt, hostGrammarRule, matchesHostExprAt, HostNonterminal.rank] using hmt
              rcases (matchesIPv4_iff uts tailStr).mp hm4 with ⟨v4, hv4_ren⟩
              let pv4 : ValidIPv6PiecesAndIPv4Derivation := .ipv4Only v4
              have hpv4_ren : pv4.renderList = tailStr.toList := by
                have := congrArg String.toList hv4_ren
                simpa [pv4, ValidIPv6PiecesAndIPv4Derivation.renderList, ValidIPv4Derivation.render] using this
              have hne_tail : tailStr ≠ "" := by
                intro h0
                rw [h0] at hpv4_ren
                exact ipv4_renderList_ne_nil v4 (by simpa [pv4, ValidIPv6PiecesAndIPv4Derivation.renderList] using hpv4_ren)
              have hpnone : effectivePieceLengthOfPieces tailStr.toList = none := by
                rw [← hpv4_ren]; exact effectivePieces_pv4_none pv4
              have heff4 : effectivePieceLengthOfPiecesAndIPv4 tailStr.toList = some pv4.effLen :=
                (effectivePiecesAndIPv4_iff uts tailStr.toList pv4.effLen).mpr ⟨pv4, rfl, hpv4_ren⟩
              refine ⟨.piecesAndIPv4 pv4, String.ext (by simpa [IPv6CompressedTail.renderList] using hpv4_ren), ?_⟩
              simp [hne_tail, hpnone, heff4, IPv6CompressedTail.effLen]
      rcases hpreOpt with ⟨pre, hpre_s, hpre_len⟩
      rcases htailOpt with ⟨post, hpost_s, hpost_len⟩
      have hle7 : (pre.map (·.effLen) |>.getD 0) + post.effLen ≤ 7 := by
        rw [hpre_len, hpost_len]; exact hsum
      refine ⟨.compressed pre post hle7, ?_⟩
      apply String.ext
      simp only [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList, hs_eq, String.toList_append]
      rw [← hpre_s, ← hpost_s]
      cases pre <;> simp [String.toList_ofList]
  · rintro ⟨v6, rfl⟩
    cases v6 with
    | fullPieces ps h8 =>
        refine ⟨.effectiveLenEq .validIPv6Pieces 8, Or.inl rfl, ?_⟩
        simp only [matchesHostExprAt]
        exact (effectivePieces_iff _ 8).mpr ⟨ps, h8, by simp [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList]⟩
    | fullPiecesAndIPv4 pv4 h8 =>
        refine ⟨.effectiveLenEq .validIPv6PiecesAndIPv4 8, Or.inr (Or.inl rfl), ?_⟩
        simp only [matchesHostExprAt]
        exact (effectivePiecesAndIPv4_iff uts _ 8).mpr ⟨pv4, h8, by simp [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList]⟩
    | compressed pre post hle7 =>
        refine ⟨.compressedIPv6 .validIPv6Pieces [.validIPv6Pieces, .validIPv6PiecesAndIPv4] 7,
          Or.inr (Or.inr rfl), ?_⟩
        simp only [matchesHostExprAt]
        let preStr := (pre.map (fun x => String.ofList x.renderList) |>.getD "")
        let tailStr := String.ofList post.renderList
        refine ⟨preStr, tailStr, ?_, ?_, ?_, ?_⟩
        · apply String.ext
          simp only [preStr, tailStr, ValidIPv6Derivation.render, ValidIPv6Derivation.renderList,
            String.toList_append, String.toList_ofList]
          cases pre <;> simp
        · cases pre with
          | none => left; rfl
          | some ps =>
              right
              simp only [HostNonterminal.rank, hostGrammarRule, matchesHostExprAt, preStr,
                Option.map_some, Option.getD_some, String.toList_ofList, ipv6Pieces_split]
              refine ⟨by cases hp : ps.pieces with | nil => exact False.elim (ps.nonEmpty hp) | cons _ _ => simp, ?_⟩
              intro p hp
              rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
              exact q.valid
        · cases post with
          | none => left; rfl
          | pieces ps =>
              right
              refine ⟨.validIPv6Pieces, by simp, ?_⟩
              simp only [HostNonterminal.rank, hostGrammarRule, matchesHostExprAt, tailStr,
                IPv6CompressedTail.renderList, String.toList_ofList, ipv6Pieces_split]
              refine ⟨by cases hp : ps.pieces with | nil => exact False.elim (ps.nonEmpty hp) | cons _ _ => simp, ?_⟩
              intro p hp
              rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
              exact q.valid
          | piecesAndIPv4 pv4 =>
              right
              refine ⟨.validIPv6PiecesAndIPv4, by simp, ?_⟩
              simp only [HostNonterminal.rank, hostGrammarRule, matchesHostExprAt, List.mem_cons,
                List.not_mem_nil, or_false]
              cases pv4 with
              | ipv4Only v4 =>
                  refine ⟨.ref .validIPv4, Or.inr rfl, ?_⟩
                  rw [matchesHostExprAt.eq_def]
                  simp only [HostNonterminal.rank]
                  simpa [matchesHostNt, HostNonterminal.rank, tailStr, IPv6CompressedTail.renderList,
                    ValidIPv6PiecesAndIPv4Derivation.renderList, ValidIPv4Derivation.render] using
                    (matchesIPv4_iff uts v4.render).mpr ⟨v4, rfl⟩
              | piecesAndIPv4 ps v4 =>
                  refine ⟨.seq [.ref .validIPv6Pieces, .charLit ':', .ref .validIPv4], Or.inl rfl, ?_⟩
                  simp only [matchesHostExprAt]
                  refine ⟨String.ofList ps.renderList, ":" ++ v4.render, ?_, ?_, ?_⟩
                  · apply String.ext
                    simp [tailStr, IPv6CompressedTail.renderList, ValidIPv6PiecesAndIPv4Derivation.renderList,
                      ValidIPv4Derivation.render, String.toList_append]
                  · simp only [HostNonterminal.rank, hostGrammarRule, matchesHostExprAt, String.toList_ofList,
                      ipv6Pieces_split]
                    refine ⟨by cases hp : ps.pieces with | nil => exact False.elim (ps.nonEmpty hp) | cons _ _ => simp, ?_⟩
                    intro p hp
                    rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
                    exact q.valid
                  · refine ⟨":", v4.render, rfl, rfl, ?_⟩
                    simpa [matchesHostNt, HostNonterminal.rank] using (matchesIPv4_iff uts v4.render).mpr ⟨v4, rfl⟩
        · have hpre_len : (if preStr = "" then 0 else (splitOnChar ':' preStr.toList).length) =
              (pre.map (·.effLen) |>.getD 0) := by
            cases pre with
            | none => simp [preStr]
            | some ps =>
                have hne : preStr ≠ "" := by
                  intro h0
                  have he := congrArg String.toList h0
                  dsimp only [preStr, Option.map_some, Option.getD_some] at he
                  rw [String.toList_ofList] at he
                  exact ipv6Pieces_nonempty_render ps he
                simp only [hne, ↓reduceIte]
                simp [preStr, ipv6Pieces_split, ValidIPv6PiecesDerivation.effLen]
          have htail_len : (if tailStr = "" then 0 else match effectivePieceLengthOfPieces tailStr.toList with
              | some k => k | none => (effectivePieceLengthOfPiecesAndIPv4 tailStr.toList).getD 0) =
              post.effLen := by
            cases post with
            | none => simp [tailStr, IPv6CompressedTail.renderList, IPv6CompressedTail.effLen]
            | pieces ps =>
                have hne : tailStr ≠ "" := by
                  intro h0
                  have he := congrArg String.toList h0
                  dsimp only [tailStr, IPv6CompressedTail.renderList] at he
                  rw [String.toList_ofList] at he
                  exact ipv6Pieces_nonempty_render ps he
                have heff := (effectivePieces_iff ps.renderList ps.effLen).mpr ⟨ps, rfl, rfl⟩
                simp only [hne, ↓reduceIte]
                simp [tailStr, IPv6CompressedTail.renderList, IPv6CompressedTail.effLen, heff]
            | piecesAndIPv4 pv4 =>
                have hne : tailStr ≠ "" := by
                  intro h0
                  have he := congrArg String.toList h0
                  dsimp only [tailStr, IPv6CompressedTail.renderList] at he
                  rw [String.toList_ofList] at he
                  cases pv4 with
                  | ipv4Only v4 =>
                      exact ipv4_renderList_ne_nil v4 (by simpa [ValidIPv6PiecesAndIPv4Derivation.renderList] using he)
                  | piecesAndIPv4 ps v4 =>
                      exact ipv6Pieces_nonempty_render ps (List.append_eq_nil_iff.mp he).1
                have hpnone := effectivePieces_pv4_none pv4
                have heff4 := (effectivePiecesAndIPv4_iff uts pv4.renderList pv4.effLen).mpr ⟨pv4, rfl, rfl⟩
                simp only [hne, ↓reduceIte]
                simp [tailStr, IPv6CompressedTail.renderList, IPv6CompressedTail.effLen, hpnone, heff4]
          erw [hpre_len, htail_len]; exact hle7

theorem acceptsHostSpec_iff_exists_derivation (uts : UTS46) (s : String) :
    AcceptsHostSpec uts s ↔ ∃ d : ValidHostDerivation uts, renderHost d = s := by
  unfold AcceptsHostSpec matchesHostNt
  simp only [hostGrammarRule, matchesHostExprAt, HostNonterminal.rank,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, rfl | rfl | rfl, he⟩
    · simp only [matchesHostExprAt, HostNonterminal.rank,
        hostGrammarRule] at he
      rcases he with ⟨ascii, hst, hend⟩
      exact ⟨.domain ⟨s, ascii, hst, hend⟩, rfl⟩
    · have hm : matchesHostNt uts .validIPv4 s := by
        simpa [matchesHostNt, hostGrammarRule, matchesHostExprAt, HostNonterminal.rank] using he
      rcases (matchesIPv4_iff uts s).mp hm with ⟨v4, rfl⟩
      exact ⟨.ipv4 v4, rfl⟩
    · simp only [matchesHostExprAt] at he
      rcases he with ⟨s1, s2, hs, hc1, s3, s4, hs2, hv6, hc2⟩
      have hm : matchesHostNt uts .validIPv6 s3 := by
        simpa [matchesHostNt, hostGrammarRule, matchesHostExprAt, HostNonterminal.rank] using hv6
      rcases (matchesIPv6_iff uts s3).mp hm with ⟨v6, rfl⟩
      subst hc1 hs hs2 hc2
      exact ⟨.ipv6 v6, rfl⟩
  · rintro ⟨d, rfl⟩
    cases d with
    | domain dom =>
        refine ⟨.ref .validDomainString, Or.inl rfl, ?_⟩
        simp only [matchesHostExprAt, HostNonterminal.rank, hostGrammarRule]
        exact ⟨dom.ascii, dom.strictValid, dom.noEndsInNumber⟩
    | ipv4 v4 =>
        refine ⟨.ref .validIPv4, Or.inr (Or.inl rfl), ?_⟩
        rw [matchesHostExprAt.eq_def]
        simp only [HostNonterminal.rank]
        simpa [matchesHostNt, HostNonterminal.rank, renderHost] using (matchesIPv4_iff uts _).mpr ⟨v4, rfl⟩
    | ipv6 v6 =>
        refine ⟨.seq [.charLit '[', .ref .validIPv6, .charLit ']'], Or.inr (Or.inr rfl), ?_⟩
        simp only [matchesHostExprAt]
        refine ⟨"[", v6.render ++ "]", rfl, rfl, v6.render, "]", rfl, ?_, rfl⟩
        simpa [matchesHostNt, HostNonterminal.rank] using (matchesIPv6_iff uts v6.render).mpr ⟨v6, rfl⟩

theorem acceptsOpaqueHostSpec_iff_exists_derivation (uts : UTS46) (s : String) :
    AcceptsOpaqueHostSpec uts s ↔ ∃ d : ValidOpaqueHostDerivation, renderOpaqueHost d = s := by
  unfold AcceptsOpaqueHostSpec matchesHostNt
  simp only [hostGrammarRule, matchesHostExprAt, HostNonterminal.rank, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, rfl | rfl, he⟩
    · simp only [matchesHostExprAt] at he
      rcases he with ⟨us, hlen, hall, hren⟩
      have hne : us ≠ [] := by intro h0; subst h0; simp at hlen
      exact ⟨.units us hne hall, hren⟩
    · simp only [matchesHostExprAt] at he
      rcases he with ⟨s1, s2, hs, hc1, s3, s4, hs2, hv6, hc2⟩
      have hm : matchesHostNt uts .validIPv6 s3 := by
        simpa [matchesHostNt, hostGrammarRule, matchesHostExprAt, HostNonterminal.rank] using hv6
      rcases (matchesIPv6_iff uts s3).mp hm with ⟨v6, rfl⟩
      subst hc1 hs hs2 hc2
      exact ⟨.ipv6 v6, rfl⟩
  · rintro ⟨d, rfl⟩
    cases d with
    | units us hne hall =>
        refine ⟨.urlUnitsAtLeastExclForbiddenHost 1, Or.inl rfl, ?_⟩
        simp only [matchesHostExprAt]
        have hge : us.length ≥ 1 := by cases us with | nil => exact False.elim (hne rfl) | cons _ _ => simp
        exact ⟨us, hge, hall, rfl⟩
    | ipv6 v6 =>
        refine ⟨.seq [.charLit '[', .ref .validIPv6, .charLit ']'], Or.inr rfl, ?_⟩
        simp only [matchesHostExprAt]
        refine ⟨"[", v6.render ++ "]", rfl, rfl, v6.render, "]", rfl, ?_, rfl⟩
        simpa [matchesHostNt, HostNonterminal.rank] using (matchesIPv6_iff uts v6.render).mpr ⟨v6, rfl⟩

end URL