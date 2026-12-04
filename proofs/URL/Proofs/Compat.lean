import Bikeshed2Lean
import Infra
import Encoding
import URL.Manual
import URL.Generated

/-!
# Proof-Layer Compatibility Aliases & Model Helpers

Thin `abbrev` bridges from the Strategy 1b proof vocabulary to the compiled `Infra`
and generic `Bikeshed2Lean` libraries (zero duplication of Infra definitions), plus
non-normative algebraic proof-model types (`URLUnit`, `splitOnChar`, etc.) and the
equivalence theorem `strictlySplit_eq_splitOnChar` connecting `Infra.strictlySplit`
to structural `splitOnChar`.
-/

namespace URL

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
abbrev hasTwoFollowingChar : (Char → Bool) → List Char → Nat → Bool :=
  Bikeshed2Lean.hasTwoFollowing
abbrev hasTwoFollowingByte : (UInt8 → Bool) → List UInt8 → Nat → Bool :=
  Bikeshed2Lean.hasTwoFollowing
abbrev hasPairMatching {α : Type} [BEq α] : α → (α → Bool) → List α → Bool :=
  Bikeshed2Lean.hasPairMatching
abbrev hasFollowingPairViolation {α : Type} [BEq α] : α → (α → Bool) → List α → Bool :=
  Bikeshed2Lean.hasFollowingPairViolation
abbrev natToDecList : Nat → List Char := Bikeshed2Lean.natToDecList
abbrev stripLeadingChar : Char → String → String := Bikeshed2Lean.stripLeadingChar
abbrev LoopStep := Bikeshed2Lean.LoopStep
abbrev forEachLoop {α σ ρ : Type} := @Bikeshed2Lean.forEachLoop α σ ρ
abbrev ParseOutcome (α : Type) := Bikeshed2Lean.ParseOutcome ValidationError α
abbrev hostParser_patched (uts : UTS46Oracle) (input : String) (isOpaque : Bool) : ParseOutcome Host :=
  hostParser uts input isOpaque

/-! ## Transparent Aliases to Compiled `Encoding` Definitions -/

abbrev EncodeOrFailFn := Encoding.EncodeOrFailFn
export Encoding.Proofs (utf8EncodeCharList utf8EncodeList utf8EncodeString)
abbrev utf8DecodeWithoutBOM (bs : List UInt8) : String :=
  String.ofList (Encoding.utf8DecodeWithoutBOM bs)

/-! ## Proof-Model Helpers -/

def URLRecord.pathList (u : URLRecord) : List Infra.ASCIIString :=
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

/-- Adapter converting the generated `Bikeshed2Lean.StateMachineResult` to `ParseOutcome URLRecord`. -/
abbrev URLStepState := Bikeshed2Lean.StateMachineState URLParserState ValidationError URLParserEnv
abbrev URLStepResult := Bikeshed2Lean.StateMachineResult ValidationError URLParserEnv

def URLStepResult.toParseOutcome (r : URLStepResult) : ParseOutcome URLRecord :=
  ⟨if r.succeeded then some r.env.url else none, r.errors⟩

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

/-- Host-delimiting characters rejected by strict UTS #46 `ToASCII` (`VerifyDnsLength`,
    `UseSTD3ASCIIRules`, `CheckHyphens`, etc.) that terminate or corrupt a URL host token. -/
def isURLHostDelimiter (c : Char) : Bool :=
  c == '/' || c == '\\' || c == '?' || c == '#' || c == ':' || c == '@' || c == '[' || c == ']' ||
  c == '%' || c == ' ' || c == '\t' || c == '\n' || c == '\r' || Infra.isC0Control c || c == '\x7F'

/-- Structural list splitter matching `Infra.strictlySplit`. -/
def splitOnChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c == sep then
        [] :: splitOnChar sep cs
      else
        match splitOnChar sep cs with
        | [] => [[c]]
        | p :: ps => (c :: p) :: ps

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

/-! ## Proof-Model `URLUnit` Algebraic Type -/

/-- A single URL unit: either a URL code point or a percent-encoded byte `%HH`. -/
inductive URLUnit where
  | cp (c : Char)
  | pct (h1 h2 : Char)
  deriving DecidableEq, Repr

def URLUnit.renderList : URLUnit → List Char
  | .cp c => [c]
  | .pct h1 h2 => ['%', h1, h2]

def renderURLUnitsList (us : List URLUnit) : List Char :=
  us.flatMap URLUnit.renderList

def renderURLUnits (us : List URLUnit) : String :=
  String.ofList (renderURLUnitsList us)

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

private theorem collectWhileAux_eq_takeWhile {α : Type} (p : α → Bool) (xs : List α)
    (pos : Nat) (acc : List α) (hpos : pos ≤ xs.length) :
    Bikeshed2Lean.collectWhileAux p xs pos acc =
      (acc ++ (xs.drop pos).takeWhile p, pos + ((xs.drop pos).takeWhile p).length) := by
  unfold Bikeshed2Lean.collectWhileAux
  split
  · rename_i hlt
    have hdrop : xs.drop pos = xs[pos] :: xs.drop (pos + 1) := List.drop_eq_getElem_cons hlt
    rw [hdrop, List.takeWhile_cons]
    split
    · rename_i hp
      have ih := collectWhileAux_eq_takeWhile p xs (pos + 1) (acc ++ [xs[pos]]) (by omega)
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
    Infra.strictlySplit.whileLoop_3 input delimiter pos acc =
      if pos < input.toList.length then
        Except.ok (input.toList.length,
          acc ++ (splitOnChar delimiter (input.toList.drop (pos + 1))).map String.ofList)
      else
        Except.ok (pos, acc) := by
  unfold Infra.strictlySplit.whileLoop_3
  split
  · rename_i hlt
    simp only [Bikeshed2Lean.StringLike.toChars_string] at hlt
    have hcw : Infra.collectCodePoints (fun c => c != delimiter) input (pos + 1) =
        (String.ofList ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)),
         (pos + 1) + ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length) := by
      unfold Infra.collectCodePoints Bikeshed2Lean.collectWhile
      simp only [Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.StringLike.ofChars_string]
      rw [collectWhileAux_eq_takeWhile _ _ _ _ (by omega)]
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
      simp only [hlt, hlt2, hlt_rest, ↓reduceIte, List.map_cons, List.append_assoc, List.singleton_append]
      have hdrop_eq :
          input.toList.drop (pos + 1 + ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length + 1) =
          (input.toList.drop (pos + 1)).drop (((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length + 1) := by
        simp [List.drop_drop, Nat.add_assoc]
      rw [hdrop_eq]
    · have hge_rest : ¬ (((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length <
          (input.toList.drop (pos + 1)).length) := by omega
      have heq_len : pos + 1 + ((input.toList.drop (pos + 1)).takeWhile (fun c => c != delimiter)).length =
          input.toList.length := by omega
      simp only [hlt, hlt2, hge_rest, ↓reduceIte, List.map_cons, List.map_nil]
      rw [heq_len]
  · rename_i hge
    simp only [Bikeshed2Lean.StringLike.toChars_string] at hge
    simp [hge]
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
    rw [collectWhileAux_eq_takeWhile _ _ _ _ (Nat.zero_le _)]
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
  · simp [hlt]
  · simp [hlt]

end URL
