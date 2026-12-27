module

public import URL.Spec

/-!
# Proof-Layer Compatibility Aliases & Model Helpers

Thin `abbrev` bridges from the Strategy 1b proof vocabulary to the compiled `Infra`
and generic `Bikeshed2Lean` libraries (zero duplication of Infra definitions), plus
non-normative algebraic proof-model types (`URLUnit`, `URLMachineState`, etc.) and the
equivalence theorem `strictlySplit_eq_splitOnChar` connecting `Infra.strictlySplit`
to structural `splitOnChar`.
-/

namespace URL.Proofs

open URL

@[expose] public section

/-! ## Transparent `abbrev` Aliases to Compiled `Infra` Definitions -/

abbrev isC0Control : Char → Bool := Infra.isC0Control
abbrev isC0OrSpace : Char → Bool := Infra.isC0ControlOrSpace
abbrev isASCIITabOrNewline : Char → Bool := Infra.isASCIITabOrNewline
abbrev isASCIIDigit : Char → Bool := Infra.isASCIIDigit
abbrev isASCIIUpperAlpha : Char → Bool := Infra.isASCIIUpperAlpha
abbrev isASCIILowerAlpha : Char → Bool := Infra.isASCIILowerAlpha
abbrev isASCIIAlpha : Char → Bool := Infra.isASCIIAlpha
abbrev isASCIIAlnum : Char → Bool := Infra.isASCIIAlphanumeric
abbrev isASCIIHexDigit : Char → Bool := Infra.isASCIIHexDigit
abbrev isASCII : Char → Bool := Infra.isASCIICodePoint
abbrev isASCIIString : String → Bool := Infra.isASCIIString
abbrev asciiLowerChar : Char → Char := Infra.asciiLowerChar
abbrev asciiLowercase : String → String := Infra.asciiLowercase
abbrev isNoncharacter : Char → Bool := Infra.isNoncharacter

/-! ## Transparent `abbrev` Aliases to Generic `Bikeshed2Lean` Combinators -/

abbrev decDigitVal : Char → Nat := Bikeshed2Lean.decDigitVal
abbrev hexDigitVal : Char → Nat := Bikeshed2Lean.hexDigitVal
abbrev hexByteVal : UInt8 → Nat := Bikeshed2Lean.hexByteVal
abbrev upperHexDigitChar : Nat → Char := Bikeshed2Lean.upperHexDigitChar
abbrev splitFirstChar : (Char → Bool) → List Char → List Char × Option (Char × List Char) :=
  Bikeshed2Lean.splitFirst
abbrev splitLastChar : (Char → Bool) → List Char → Option (List Char × Char × List Char) :=
  Bikeshed2Lean.splitLast
abbrev dropWhileChar : (Char → Bool) → List Char → List Char := Bikeshed2Lean.dropWhile
abbrev dropWhileEndChar : (Char → Bool) → List Char → List Char := Bikeshed2Lean.dropWhileEnd
abbrev trimList {α : Type} : (α → Bool) → List α → List α := Bikeshed2Lean.trimList
abbrev hasLeadingOrTrailing {α : Type} : (α → Bool) → List α → Bool :=
  Bikeshed2Lean.hasLeadingOrTrailing
abbrev isRadixDigit : Nat → Char → Bool := Bikeshed2Lean.isRadixDigit
abbrev parseRadixNatList : Nat → List Char → Nat := Bikeshed2Lean.parseRadixNat
abbrev isShortestRadixInRange : Nat → Nat → Nat → String → Bool :=
  Bikeshed2Lean.isShortestRadixInRange
abbrev isRadixInRange : Nat → Nat → Nat → String → Bool := Bikeshed2Lean.isRadixInRange
abbrev swapAt {α : Type} [Inhabited α] : List α → Nat → Nat → List α := Bikeshed2Lean.swapAt
abbrev hasPairMatching {α : Type} [BEq α] : α → (α → Bool) → List α → Bool :=
  Bikeshed2Lean.hasPairMatching
abbrev hasFollowingPairViolation {α : Type} [BEq α] : α → (α → Bool) → List α → Bool :=
  Bikeshed2Lean.hasFollowingPairViolation
abbrev natToDecList : Nat → List Char := Bikeshed2Lean.natToDecList
abbrev stripLeadingChar : Char → String → String := Bikeshed2Lean.stripLeadingChar
abbrev LoopStep := Bikeshed2Lean.LoopStep
abbrev forEachLoop {α σ ρ : Type} := @Bikeshed2Lean.forEachLoop α σ ρ
abbrev hostParser_patched (input : String) (isOpaque : Bool) : ParseOutcome Host :=
  hostParser input isOpaque

/-! ## Transparent Aliases to Compiled `Encoding` Definitions -/

abbrev EncodeOrFailFn := Encoding.EncodeOrFailFn
export Encoding (utf8EncodeCharList utf8EncodeList utf8EncodeString)
abbrev utf8DecodeWithoutBOM (bs : Infra.ByteSequence) : String :=
  String.ofList (Encoding.utf8DecodeWithoutBOM (Bikeshed2Lean.SeqLike.toList bs))

/-! ## Proof-Model Helpers -/

def pathList (u : URLRecord) : List Infra.ASCIIString :=
  match u.path with
  | .list ps => ps
  | .opaque _ => []

/-- Proof-model helper for appending a segment to a list `URLPath`. -/
def appendPathSegment (p : URLPath) (seg : Infra.ASCIIString) : URLPath :=
  match p with
  | .list segs => .list (segs ++ [seg])
  | .opaque s => .opaque s

/-- Proof-model helper for appending ASCII text to an opaque `URLPath`. -/
def appendOpaquePath (p : URLPath) (s : Infra.ASCIIString) : URLPath :=
  match p with
  | .opaque prev => .opaque (prev ++ s)
  | .list segs => .list segs

/-- Mutable state carried by the clean algebraic `basicURLParserLoop` model. -/
structure URLMachineState where
  url : URLRecord
  state : URLParserState
  buffer : List Char
  atSignSeen : Bool
  insideBrackets : Bool
  passwordTokenSeen : Bool
  ptr : Nat
  errors : List ValidationError
  deriving Repr

/-- Control result of executing one state transition in `basicURLParserLoop`. -/
inductive StepOutcome where
  | next (ms : URLMachineState)
  | done (url : URLRecord) (errors : List ValidationError)
  | fail (errors : List ValidationError)

/-- Control result of executing one state transition in `basicURLParserFullLoop`. -/
inductive FullStepOutcome where
  | next (ms : URLMachineState)
  | done (url : URLRecord) (errors : List ValidationError)
  | fail (url : URLRecord) (errors : List ValidationError)

def StepOutcome.toFull (u : URLRecord) : StepOutcome → FullStepOutcome
  | .next ms => .next ms
  | .done url errs => .done url errs
  | .fail errs => .fail u errs

def FullStepOutcome.toStepOutcome : FullStepOutcome → StepOutcome
  | .next ms => .next ms
  | .done url errs => .done url errs
  | .fail _ errs => .fail errs

/-! ## `Bikeshed2Lean.ParseM` Evaluation Lemmas -/

@[simp] theorem parseM_run_pure {Err α : Type} (a : α) (st : Bikeshed2Lean.ParseState Err) :
    ((pure a : Bikeshed2Lean.ParseM Err α).run).run st = (.ok a, st) := rfl

@[simp] theorem parseM_run_bind {Err α β : Type} (m : Bikeshed2Lean.ParseM Err α)
    (f : α → Bikeshed2Lean.ParseM Err β) (st : Bikeshed2Lean.ParseState Err) :
    ((m >>= f).run).run st =
      match (m.run).run st with
      | (.ok a, st') => ((f a).run).run st'
      | (.error e, st') => (.error e, st') := by
  change (ExceptT.run (ExceptT.bind m f)).run st = _
  simp only [ExceptT.bind, ExceptT.run_mk, StateT.run_bind]
  cases hm : (m.run).run st with
  | mk r st' =>
      change StateT.run (ExceptT.bindCont f ((m.run).run st).1) ((m.run).run st).2 = _
      rw [hm]
      cases r <;> rfl

@[simp] theorem parseM_run_seqRight {Err α β : Type} (m : Bikeshed2Lean.ParseM Err α)
    (n : Bikeshed2Lean.ParseM Err β) (st : Bikeshed2Lean.ParseState Err) :
    ((m *> n).run).run st =
      match (m.run).run st with
      | (.ok _, st') => (n.run).run st'
      | (.error e, st') => (.error e, st') :=
  parseM_run_bind m (fun _ => n) st

@[simp] theorem parseM_run_fail {Err α : Type} (st : Bikeshed2Lean.ParseState Err) :
    ((Bikeshed2Lean.MonadParse.fail : Bikeshed2Lean.ParseM Err α).run).run st = (.error (), st) := rfl

@[simp] theorem parseM_run_recordError {Err : Type} (e : Err) (st : Bikeshed2Lean.ParseState Err) :
    ((Bikeshed2Lean.MonadParse.recordError e : Bikeshed2Lean.ParseM Err Unit).run).run st =
      (.ok (), { st with errors := st.errors ++ [e] }) := rfl

@[simp] theorem parseM_run_recordErrors {Err : Type} (es : List Err) (st : Bikeshed2Lean.ParseState Err) :
    ((Bikeshed2Lean.recordErrors es : Bikeshed2Lean.ParseM Err Unit).run).run st =
      (.ok (), { st with errors := st.errors ++ es }) := rfl

@[simp] theorem parseM_run_ite {Err α : Type} (c : Prop) [Decidable c]
    (t e : Bikeshed2Lean.ParseM Err α) (st : Bikeshed2Lean.ParseState Err) :
    (((if c then t else e) : Bikeshed2Lean.ParseM Err α).run).run st =
      if c then (t.run).run st else (e.run).run st := by
  split <;> rfl

@[simp] theorem parseM_run_dite {Err α : Type} (c : Prop) [Decidable c]
    (t : c → Bikeshed2Lean.ParseM Err α) (e : ¬c → Bikeshed2Lean.ParseM Err α)
    (st : Bikeshed2Lean.ParseState Err) :
    (((if h : c then t h else e h) : Bikeshed2Lean.ParseM Err α).run).run st =
      if h : c then ((t h).run).run st else ((e h).run).run st := by
  split <;> rfl

@[simp] theorem id_pure_eq {α : Type} (a : α) : (Pure.pure (f := Id) a) = a := rfl

def trimC0SpaceList (cs : List Char) : List Char :=
  trimList isC0OrSpace cs

def stripTabNLList (cs : List Char) : List Char :=
  cs.filter (fun c => !isASCIITabOrNewline c)

def parseDecNatList (cs : List Char) : Nat :=
  parseRadixNatList 10 cs

def parseHexNatList (cs : List Char) : Nat :=
  parseRadixNatList 16 cs

def parseOctalNatList (cs : List Char) : Nat :=
  parseRadixNatList 8 cs

def normalizeWindowsDriveLetter (s : String) : String :=
  match s.toList with
  | [c1, _] => String.ofList [c1, ':']
  | _ => s

def isASCIIHexByte (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x46) || (0x61 ≤ b && b ≤ 0x66)

/-! ## Equivalence Between Compiled `Infra.strictlySplit` and Structural `splitOnChar` -/

private theorem length_takeWhile_le {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.takeWhile p).length ≤ xs.length
  | [] => by simp
  | x :: xs => by
      simp only [List.takeWhile_cons]
      cases p x
      · simp
      · have ih := length_takeWhile_le p xs
        simp only [↓reduceIte, List.length_cons]
        omega

private theorem collectWhileLoop_eq_takeWhile {α : Type} (p : α → Bool) (xs : List α)
    (pos : Nat) (acc : List α) (hpos : pos ≤ xs.length) :
    Bikeshed2Lean.collectWhileLoop p xs pos acc =
      (acc ++ (xs.drop pos).takeWhile p, pos + ((xs.drop pos).takeWhile p).length) := by
  unfold Bikeshed2Lean.collectWhileLoop
  split
  · rename_i hlt
    have hdrop : xs.drop pos = xs[pos] :: xs.drop (pos + 1) := List.drop_eq_getElem_cons hlt
    rw [hdrop, List.takeWhile_cons]
    split
    · rename_i hp
      have ih := collectWhileLoop_eq_takeWhile p xs (pos + 1) (acc ++ [xs[pos]]) (by omega)
      rw [ih]
      refine Prod.ext ?_ ?_
      · simp only [List.append_assoc, List.singleton_append]
      · simp only [List.length_cons]; omega
    · simp
  · rename_i hge
    have heq : pos = xs.length := by omega
    subst heq
    simp

private theorem splitOnChar_eq_takeWhile (sep : Char) (cs : List Char) :
    let pre := cs.takeWhile (fun c => c != sep)
    splitOnChar sep cs =
      if pre.length < cs.length then
        pre :: splitOnChar sep (cs.drop (pre.length + 1))
      else
        [pre] := by
  induction cs with
  | nil => simp [splitOnChar]
  | cons c rest ih =>
      simp only [splitOnChar]
      by_cases hsep : c = sep
      · subst hsep
        simp
      · have hbeq : (c == sep) = false := beq_false_of_ne hsep
        have hne : (c != sep) = true := bne_iff_ne.mpr hsep
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.takeWhile_cons, hne, List.length_cons]
        by_cases hlt : (rest.takeWhile (fun c => c != sep)).length < rest.length
        · have ih' : splitOnChar sep rest =
              rest.takeWhile (fun c => c != sep) ::
                splitOnChar sep (rest.drop ((rest.takeWhile (fun c => c != sep)).length + 1)) := by
            simpa [hlt] using ih
          rw [ih']
          have hlt' : (rest.takeWhile (fun c => c != sep)).length + 1 < rest.length + 1 := by omega
          simp only [hlt', ↓reduceIte]
          rfl
        · have ih' : splitOnChar sep rest = [rest.takeWhile (fun c => c != sep)] := by
            simpa [hlt] using ih
          rw [ih']
          have hlt' : ¬ ((rest.takeWhile (fun c => c != sep)).length + 1 < rest.length + 1) := by omega
          simp [hlt']

private theorem strictlySplit_whileLoop_eq (input : String) (delimiter : Char)
    (pos : Nat) (acc : List String) (_hpos : pos ≤ input.toList.length) :
    Infra.strictlySplit.loop input delimiter pos acc =
      if pos < input.toList.length then
        Bikeshed2Lean.LoopOutcome.completed (input.toList.length,
          acc ++ (splitOnChar delimiter (input.toList.drop (pos + 1))).map String.ofList)
      else
        Bikeshed2Lean.LoopOutcome.completed (pos, acc) := by
  unfold Infra.strictlySplit.loop
  split
  · rename_i hlt
    simp only [Bikeshed2Lean.StringLike.toChars_string] at hlt
    have hcw : Infra.collectCodePoints (fun c => c != delimiter) input (pos + 1) =
        (String.ofList ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)),
         (pos + 1) + ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length) := by
      unfold Infra.collectCodePoints Bikeshed2Lean.collectWhile
      simp only [Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.StringLike.ofChars_string]
      rw [collectWhileLoop_eq_takeWhile _ _ _ _ (by omega)]
      simp
    simp only [hcw, Infra.listAppend]
    have hpre_le : ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length ≤
        (input.toList.drop (pos + 1)).length := length_takeWhile_le _ _
    have hrest_len : (input.toList.drop (pos + 1)).length = input.toList.length - (pos + 1) := List.length_drop
    have hpos_next : pos + 1 + ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length ≤
        input.toList.length := by omega
    have ih := strictlySplit_whileLoop_eq input delimiter
      (pos + 1 + ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length)
      (acc ++ [String.ofList ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter))]) hpos_next
    rw [ih]
    have hsplit := splitOnChar_eq_takeWhile delimiter (input.toList.drop (pos + 1))
    dsimp only at hsplit
    rw [hsplit]
    by_cases hlt2 : pos + 1 + ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length <
        input.toList.length
    · have hlt_rest : ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length <
          (input.toList.drop (pos + 1)).length := by omega
      simp only [hlt, hlt2, hlt_rest, ↓reduceIte, List.map_cons, List.append_assoc, List.singleton_append, Id.run_pure]
      have hdrop_eq :
          input.toList.drop (pos + 1 + ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length + 1) =
          (input.toList.drop (pos + 1)).drop (((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length + 1) := by
        simp [List.drop_drop, Nat.add_assoc]
      rw [hdrop_eq]
    · have hge_rest : ¬ (((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length <
          (input.toList.drop (pos + 1)).length) := by omega
      have heq_len : pos + 1 + ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length =
          input.toList.length := by omega
      simp only [hlt, hlt2, hge_rest, ↓reduceIte, List.map_cons, List.map_nil, Id.run_pure]
      rw [heq_len]
  · rename_i hge
    simp only [Bikeshed2Lean.StringLike.toChars_string] at hge
    simp [hge, Id.run]
termination_by input.toList.length - pos
decreasing_by
  simp only [Bikeshed2Lean.StringLike.toChars_string] at *
  have _hcw2 : (Infra.collectCodePoints (fun c => c != delimiter) input (pos + 1)).2 ≥ pos + 1 :=
    Bikeshed2Lean.collectWhile_ge _ _ _
  omega

/-- Compiled `Infra.strictlySplit` equals structural `splitOnChar` mapped through `String.ofList`. -/
theorem strictlySplit_eq_splitOnChar (input : String) (sep : Char) :
    Infra.strictlySplit input sep = (splitOnChar sep input.toList).map String.ofList := by
  unfold Infra.strictlySplit
  have hcw : Infra.collectCodePoints (fun c => c != sep) input 0 =
      (String.ofList (input.toList.takeWhile (fun c => c != sep)),
       (input.toList.takeWhile (fun c => c != sep)).length) := by
    unfold Infra.collectCodePoints Bikeshed2Lean.collectWhile
    rw [collectWhileLoop_eq_takeWhile _ _ _ _ (Nat.zero_le _)]
    simp
  simp only [hcw, Infra.listAppend, List.nil_append]
  have hpre_le : (input.toList.takeWhile (fun c => c != sep)).length ≤ input.toList.length :=
    length_takeWhile_le _ _
  rw [strictlySplit_whileLoop_eq input sep (input.toList.takeWhile (fun c => c != sep)).length
    [String.ofList (input.toList.takeWhile (fun c => c != sep))] hpre_le]
  have hsplit := splitOnChar_eq_takeWhile sep input.toList
  dsimp only at hsplit
  rw [hsplit]
  by_cases hlt : (input.toList.takeWhile (fun c => c != sep)).length < input.toList.length
  · simp [hlt, Id.run]
  · simp [hlt, Id.run]

/-! ## Pure-Lean UTS #46 Bridge Lemmas for `domainParserToASCII` -/

theorem splitOnChar_dot_eq_splitDot (cs : List Char) :
    splitOnChar '.' cs = UTS46.splitDot cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      unfold splitOnChar UTS46.splitDot
      rw [ih]
      rfl

private theorem isForbiddenDomainCodePoint_false_of_std3 (c : Char)
    (h : UTS46.isSTD3HostChar c = true) :
    isForbiddenDomainCodePoint c = false := by
  unfold UTS46.isSTD3HostChar Infra.isASCIIDigit Infra.isASCIILowerAlpha at h
  simp only [Bikeshed2Lean.CharLike.toNat_char, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  unfold isForbiddenDomainCodePoint isForbiddenHostCodePoint Infra.isC0Control
  simp only [Bikeshed2Lean.CharLike.toNat_char, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, decide_eq_false_iff_not]
  rcases h with ((rfl | rfl) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · decide
  · decide
  · repeat constructor
    all_goals first
      | omega
      | (right; omega)
      | (intro heq; subst heq; simp at h1 h2)
  · repeat constructor
    all_goals first
      | omega
      | (right; omega)
      | (intro heq; subst heq; simp at h1 h2)

/-- Host-delimiting characters rejected by strict UTS #46 `ToASCII` (`VerifyDnsLength`,
    `UseSTD3ASCIIRules`, `CheckHyphens`, etc.) that terminate or corrupt a URL host token. -/
def isURLHostDelimiter (char : Char) : Bool :=
  char == '/' || char == '\\' || char == '?' || char == '#' || char == ':' || char == '@' ||
  char == '[' || char == ']' || char == '%' || char == ' ' || char == '\t' || char == '\n' ||
  char == '\r' || Infra.isC0Control char || char == '\x7F'

private theorem isNonComposing_of_urlHostDelimiter (c : Char)
    (h : isURLHostDelimiter c = true) :
    UTS46.isNonComposingNonSTD3ASCII c = true := by
  unfold isURLHostDelimiter Infra.isC0Control at h
  simp only [Bikeshed2Lean.CharLike.toNat_char, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  unfold UTS46.isNonComposingNonSTD3ASCII UTS46.isSTD3HostChar
    Infra.isASCIIDigit Infra.isASCIILowerAlpha Infra.isASCIIUpperAlpha
  simp only [Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_iff_ne, beq_eq_false_iff_ne,
    decide_eq_true_eq, decide_eq_false_iff_not]
  rcases h with (((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | ⟨_, hc0⟩) | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · refine ⟨⟨⟨⟨⟨by omega, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro heq; subst heq; simp at hc0
    · intro heq; subst heq; simp at hc0
    · left; omega
    · left; omega
    · left; omega
    · intro heq; subst heq; simp at hc0
    · intro heq; subst heq; simp at hc0
    · intro heq; subst heq; simp at hc0
  · decide

private theorem parseRadixFold_ge_mul (radix acc : Nat) (cs : List Char) :
    acc * radix ^ cs.length ≤ cs.foldl (fun a c => a * radix + Bikeshed2Lean.hexDigitVal c) acc := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (acc * radix + Bikeshed2Lean.hexDigitVal c)
      have h2 : acc * radix ^ (cs.length + 1) = (acc * radix) * radix ^ cs.length := by
        rw [Nat.pow_succ, Nat.mul_comm (radix ^ cs.length) radix, ← Nat.mul_assoc]
      have h3 : (acc * radix) * radix ^ cs.length ≤
          (acc * radix + Bikeshed2Lean.hexDigitVal c) * radix ^ cs.length :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      omega

private theorem splitOnChar_dot_ne_nil (cs : List Char) : splitOnChar '.' cs ≠ [] := by
  cases cs with
  | nil => simp [splitOnChar]
  | cons x xs =>
      unfold splitOnChar
      split
      · simp
      · cases splitOnChar '.' xs <;> simp

private theorem splitOnChar_dot_intercalate (cs : List Char) :
    List.intercalate ['.'] (splitOnChar '.' cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      unfold splitOnChar
      by_cases hdot : c = '.'
      · subst hdot
        simp only [beq_self_eq_true, ↓reduceIte]
        cases hsp : splitOnChar '.' cs with
        | nil => exact absurd hsp (splitOnChar_dot_ne_nil cs)
        | cons p ps =>
            rw [hsp] at ih
            simpa [List.intercalate, List.intersperse] using ih
      · have hbeq : (c == '.') = false := by simp [hdot]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        cases hsp : splitOnChar '.' cs with
        | nil => exact absurd hsp (splitOnChar_dot_ne_nil cs)
        | cons p ps =>
            rw [hsp] at ih
            cases ps with
            | nil => simpa [List.intercalate, List.intersperse] using ih
            | cons q qs => simpa [List.intercalate, List.intersperse] using ih

private theorem isValidIPv4PartList_len_le_3 (cs : List Char)
    (h : isValidIPv4PartList cs = true) :
    1 ≤ cs.length ∧ cs.length ≤ 3 ∧ ∀ c ∈ cs, Infra.isASCIIDigit c = true := by
  unfold isValidIPv4PartList at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    List.isEmpty_eq_false_iff, List.all_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hne, hdig⟩, hlead⟩, hle255⟩
  have hpos : 1 ≤ cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  refine ⟨hpos, ?_, hdig⟩
  by_cases h3 : cs.length ≤ 3
  · exact h3
  · exfalso
    cases cs with
    | nil => exact absurd rfl hne
    | cons d0 tl =>
        have htl_len : tl.length ≥ 3 := by simp at h3; omega
        have hd0_ne : d0 ≠ '0' := by
          rcases hlead with h1 | h2
          · simp only [List.length_cons] at h1; omega
          · simpa using h2
        have hd0_dig := hdig d0 List.mem_cons_self
        unfold Infra.isASCIIDigit at hd0_dig
        simp only [Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq] at hd0_dig
        have hd0_ge : 0x31 ≤ d0.toNat := by
          have hne30 : d0.toNat ≠ 0x30 := by
            intro heq
            apply hd0_ne
            apply Char.ext
            cases hval : d0.val with
            | ofBitVec bv =>
                have hbv : bv = ('0' : Char).val.toBitVec := by
                  apply BitVec.eq_of_toNat_eq
                  simpa [Char.toNat, UInt32.toNat, hval] using heq
                rw [hbv]
          omega
        have hval : Bikeshed2Lean.hexDigitVal d0 ≥ 1 := by
          unfold Bikeshed2Lean.hexDigitVal
          simp only [show 0x30 ≤ d0.toNat ∧ d0.toNat ≤ 0x39 by omega, decide_true,
            Bool.and_self, ↓reduceIte]
          omega
        unfold Bikeshed2Lean.parseRadixNat at hle255
        simp only [List.foldl_cons] at hle255
        have hge := parseRadixFold_ge_mul 10 (0 * 10 + Bikeshed2Lean.hexDigitVal d0) tl
        have hpow : 1000 ≤ 10 ^ tl.length := by
          have : 10 ^ 3 ≤ 10 ^ tl.length := Nat.pow_le_pow_right (by omega) htl_len
          omega
        have hmul : 1000 ≤ (0 * 10 + Bikeshed2Lean.hexDigitVal d0) * 10 ^ tl.length := by
          have h1 : 1 * 1000 ≤ (0 * 10 + Bikeshed2Lean.hexDigitVal d0) * 10 ^ tl.length :=
            Nat.mul_le_mul (by omega) hpow
          omega
        omega

theorem domainParserToASCII_strict_valid (s : String) (r : Domain)
    (h : domainParserToASCII s true = some ⟨r.val, r.valid⟩) :
    ∀ c ∈ r.val.val.toList, isForbiddenDomainCodePoint c = false := by
  unfold domainParserToASCII at h
  split at h
  · cases h
  · rename_i out hout
    simp only [Option.some.injEq] at h
    have hval : out = r.val.val := congrArg (fun x => x.val.val) h
    rw [← hval]
    intro c hc
    exact isForbiddenDomainCodePoint_false_of_std3 c (UTS46.strict_toASCII_returns_std3_host_chars s out hout c hc)

theorem domainParserToASCII_strict_ascii_eq_lower (s : String) (r : Domain)
    (hasc : Infra.isASCIIString s = true) (h : domainParserToASCII s true = some ⟨r.val, r.valid⟩) :
    r.val.val = Infra.asciiLowercase s := by
  unfold domainParserToASCII at h
  split at h
  · cases h
  · rename_i out hout
    simp only [Option.some.injEq] at h
    have hval : out = r.val.val := congrArg (fun x => x.val.val) h
    rw [← hval]
    exact UTS46.strict_toASCII_lowercases_ascii s out hasc hout

theorem domainParserToASCII_strict_implies_relaxed (s : String) (r : Domain)
    (h : domainParserToASCII s true = some ⟨r.val, r.valid⟩) :
    domainParserToASCII s false = some r.val := by
  unfold domainParserToASCII at h ⊢
  split at h
  · cases h
  · rename_i out hout
    simp only [Option.some.injEq] at h
    have hrel := UTS46.strict_toASCII_matches_relaxed s out hout
    split
    · rename_i hnone; rw [hrel] at hnone; cases hnone
    · rename_i out' hout'
      rw [hrel] at hout'
      simp only [Option.some.injEq] at hout'
      subst hout'
      exact congrArg (fun x => some x.val) h

theorem domainParserToASCII_strict_ipv4 (s : String)
    (h : isValidIPv4String s = true) :
    ∃ r : Domain, domainParserToASCII s true = some ⟨r.val, r.valid⟩ ∧ r.val.val = s := by
  unfold isValidIPv4String at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨hlen4, hall⟩
  have hsp_eq := splitOnChar_dot_eq_splitDot s.toList
  have hlabels : ∀ lbl ∈ UTS46.splitDot s.toList,
      1 ≤ lbl.length ∧ lbl.length ≤ 63 ∧
      ∀ c ∈ lbl, Infra.isASCIIDigit c = true ∨ Infra.isASCIILowerAlpha c = true := by
    intro lbl hlbl
    rw [← hsp_eq] at hlbl
    have ⟨h1, h3, hd⟩ := isValidIPv4PartList_len_le_3 lbl (hall lbl hlbl)
    exact ⟨h1, by omega, fun c hc => Or.inl (hd c hc)⟩
  have hlen_bounds : 1 ≤ s.toList.length ∧ s.toList.length ≤ 253 := by
    have hjoin := splitOnChar_dot_intercalate s.toList
    cases hps : splitOnChar '.' s.toList with
    | nil => simp [hps] at hlen4
    | cons p0 r0 => cases r0 with
      | nil => simp [hps] at hlen4
      | cons p1 r1 => cases r1 with
        | nil => simp [hps] at hlen4
        | cons p2 r2 => cases r2 with
          | nil => simp [hps] at hlen4
          | cons p3 r3 => cases r3 with
            | cons _ _ => simp [hps] at hlen4
            | nil =>
                have hp0 := isValidIPv4PartList_len_le_3 p0 (hall p0 (by simp [hps]))
                have hp1 := isValidIPv4PartList_len_le_3 p1 (hall p1 (by simp [hps]))
                have hp2 := isValidIPv4PartList_len_le_3 p2 (hall p2 (by simp [hps]))
                have hp3 := isValidIPv4PartList_len_le_3 p3 (hall p3 (by simp [hps]))
                rw [hps] at hjoin
                have hcs : s.toList = p0 ++ '.' :: (p1 ++ '.' :: (p2 ++ '.' :: p3)) := by
                  simpa [List.intercalate, List.intersperse] using hjoin.symm
                rw [hcs]
                simp only [List.length_append, List.length_cons]
                omega
  have hne : s ≠ "" := by
    intro hemp; subst hemp; simp at hlen_bounds
  have hto := UTS46.strict_toASCII_preserves_alphanumeric_labels s hne hlen_bounds.2 hlabels
  refine ⟨⟨⟨s, UTS46.toASCII_returns_ascii s true s hto⟩,
    bne_iff_ne.mpr (UTS46.strict_toASCII_returns_nonempty s s hto)⟩, ?_, rfl⟩
  unfold domainParserToASCII
  split
  · rename_i hnone; rw [hto] at hnone; cases hnone
  · rename_i out hout
    rw [hto] at hout
    simp only [Option.some.injEq] at hout
    subst hout
    rfl

theorem domainParserToASCII_strict_no_delimiters (s : String) (r : Domain)
    (h : domainParserToASCII s true = some ⟨r.val, r.valid⟩) :
    ∀ c ∈ s.toList, isURLHostDelimiter c = false := by
  unfold domainParserToASCII at h
  split at h
  · cases h
  · rename_i out hout
    intro c hc
    cases hd : isURLHostDelimiter c
    · rfl
    · have hnc := isNonComposing_of_urlHostDelimiter c hd
      have hfalse := UTS46.strict_toASCII_rejects_non_composing_disallowed_ascii s out hout c hc
      rw [hnc] at hfalse
      cases hfalse

theorem domainParserToASCII_leading_bom_ignored (s : String) (b : Bool) :
    domainParserToASCII ("\uFEFF" ++ s) b = domainParserToASCII s b := by
  have hbom := UTS46.toASCII_ignores_leading_bom s b
  cases b
  · unfold domainParserToASCII
    split
    · rename_i h1
      split
      · rfl
      · rename_i out h2; rw [hbom] at h1; rw [h2] at h1; cases h1
    · rename_i out1 h1
      split
      · rename_i h2; rw [hbom] at h1; rw [h2] at h1; cases h1
      · rename_i out2 h2
        rw [hbom] at h1; rw [h2] at h1
        simp only [Option.some.injEq] at h1
        subst h1
        rfl
  · unfold domainParserToASCII
    split
    · rename_i h1
      split
      · rfl
      · rename_i out h2; rw [hbom] at h1; rw [h2] at h1; cases h1
    · rename_i out1 h1
      split
      · rename_i h2; rw [hbom] at h1; rw [h2] at h1; cases h1
      · rename_i out2 h2
        rw [hbom] at h1; rw [h2] at h1
        simp only [Option.some.injEq] at h1
        subst h1
        rfl

end

end URL.Proofs
