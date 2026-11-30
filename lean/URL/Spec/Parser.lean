import URL.Spec.HostParser
import URL.Spec.UTS46

/-!
Single Source of Truth for WHATWG `basic URL parser` (`url/url.bs` lines 2292–3156),
including:
- Input preprocessing (`url` given vs not given)
- State-machine step 9 loop
- All 20 state blocks (21 state names) and all 19 `url` / `state override` branches
- Direct lowering to `urlStepFull`, `urlStep`, `basicURLParserLoop`, `basicURLParserFullLoop`,
  `basicURLParser_patched`, `basicURLParser_unmodified`, and `basicURLParserFull`.
-/

namespace URL

/-! ## Pure State-Step Helpers (`url/url.bs` lines 2312–3146) -/

/-- Preprocessing steps 1–3 of `basic URL parser` (`url/url.bs` lines 2312–2326).
    When `stripOuterC0 = true` (`url` not given), checks & trims leading/trailing C0/space.
    Always checks and strips ASCII tabs and newlines. -/
def preprocessInputListWith (stripOuterC0 : Bool) (cs : List Char) :
    List Char × List ValidationError :=
  let (cs1, errs1) :=
    if stripOuterC0 then
      let hasEdge :=
        match cs.head?, cs.getLast? with
        | some h, some t => isC0OrSpace h || isC0OrSpace t
        | _, _ => false
      let e := if hasEdge then [.invalidURLUnit] else []
      (trimC0SpaceList cs, e)
    else
      (cs, [])
  let errs2 := if cs1.any isASCIITabOrNewline then errs1 ++ [.invalidURLUnit] else errs1
  (stripTabNLList cs1, errs2)

def preprocessInputList (cs : List Char) : List Char × List ValidationError :=
  preprocessInputListWith true cs

def preprocessInput (input : String) : String × List ValidationError :=
  let (cs, errs) := preprocessInputList input.toList
  (String.ofList cs, errs)

/-- Checks whether `cs[idx + 1]?` and `cs[idx + 2]?` are both ASCII hex digits. -/
def hasTwoHexAfter (cs : List Char) (idx : Nat) : Bool :=
  match cs[idx + 1]?, cs[idx + 2]? with
  | some h1, some h2 => isASCIIHexDigit h1 && isASCIIHexDigit h2
  | _, _ => false

/-- Valid characters in `scheme state` after the leading ASCII alpha (`url/url.bs:2368`). -/
def isSchemeContChar (c : Char) : Bool :=
  isASCIIAlnum c || c == '+' || c == '-' || c == '.'

/-- Scans a `scheme:` prefix (`scheme start` + `scheme`, `url/url.bs:2350–2372`). -/
def scanSchemePrefixList : List Char → Option (String × List Char)
  | [] => none
  | c0 :: rest =>
      if isASCIIAlpha c0 then
        match splitFirstChar (fun c => !isSchemeContChar c) rest with
        | (tail, some (':', afterColon)) =>
            some (String.ofList ((c0 :: tail).map asciiLowerChar), afterColon)
        | _ => none
      else
        none

/-- Encodes an opaque-path slice (`url/url.bs:3051–3075`).
    `followedByDelim` records whether `?` or `#` immediately follows the slice so a trailing
    space encodes as `"%20"` while interior/EOF spaces stay `" "`. -/
def encodeOpaquePathChars (followedByDelim : Bool) : List Char → String
  | [] => ""
  | [' '] => if followedByDelim then "%20" else " "
  | [c] => String.ofList (utf8PercentEncodeCharList inC0EncodeSet c)
  | ' ' :: rest => " " ++ encodeOpaquePathChars followedByDelim rest
  | c :: rest =>
      String.ofList (utf8PercentEncodeCharList inC0EncodeSet c) ++
        encodeOpaquePathChars followedByDelim rest

/-- Validation check for a non-EOF code point in `path`, `opaque path`, `query`, and `fragment`. -/
def validateURLUnitAt (cs : List Char) (ptr : Nat) (ch : Char) : List ValidationError :=
  if (!isURLCodePoint ch && ch != '%') || (ch == '%' && !hasTwoHexAfter cs ptr) then
    [.invalidURLUnit]
  else
    []

/-- Appends one segment to a list `URLPath`. -/
def appendPathSegment (p : URLPath) (seg : String) : URLPath :=
  match p with
  | .list segs => .list (segs ++ [seg])
  | .opaque s => .opaque s

/-- Appends text to an opaque `URLPath`. -/
def appendOpaquePath (p : URLPath) (s : String) : URLPath :=
  match p with
  | .opaque cur => .opaque (cur ++ s)
  | .list _ => .opaque s

/-- Folds the userinfo buffer emitted before `@` in `authority state` (`url/url.bs` lines 2597–2625). -/
def foldUserinfoBuffer (atSignSeen passwordTokenSeen : Bool) (username password : String)
    (buf : List Char) : Bool × String × String :=
  let raw := if atSignSeen then ['%', '4', '0'] ++ buf else buf
  raw.foldl
    (fun (pwdSeen, u, p) cp =>
      if cp == ':' && !pwdSeen then
        (true, u, p)
      else
        let enc := String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp)
        if pwdSeen then (true, u, p ++ enc) else (false, u ++ enc, p))
    (passwordTokenSeen, username, password)

/-- Parses a decimal port buffer in `port state` (`url/url.bs` lines 2749–2758). -/
def parsePortBuffer (scheme : String) (buf : List Char) : Except ValidationError (Option UInt16) :=
  let portVal := parseDecNatList buf
  if portVal ≥ 65536 then
    .error .portOutOfRange
  else
    let p16 := UInt16.ofNat portVal
    if defaultPort scheme == some p16 then
      .ok none
    else
      .ok (some p16)

/-- Applies `path state` segment finalization for delimiter `c` (`url/url.bs` lines 2980–3016). -/
def applyPathSegment (url : URLRecord) (buf : List Char) (c : Option Char) :
    URLRecord × List ValidationError :=
  let isBackslash := url.isSpecial && c == some '\\'
  let errs := if isBackslash then [.invalidReverseSolidus] else []
  let isSlashOrBackslash := c == some '/' || isBackslash
  let segStr := String.ofList buf
  let url1 :=
    if isDoubleDotSegment segStr then
      let shortened := url.shortenPath
      if !isSlashOrBackslash then
        { shortened with path := appendPathSegment shortened.path "" }
      else
        shortened
    else if isSingleDotSegment segStr && !isSlashOrBackslash then
      { url with path := appendPathSegment url.path "" }
    else if !isSingleDotSegment segStr then
      let normalized :=
        if url.scheme == "file" && url.path == .list [] && isWindowsDriveLetter segStr then
          normalizeWindowsDriveLetter segStr
        else
          segStr
      { url with path := appendPathSegment url.path normalized }
    else
      url
  (url1, errs)

/-- Mutable state carried by `basic URL parser` (`url/url.bs` lines 2315–2340). -/
structure URLMachineState where
  url : URLRecord
  state : ParserState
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
  deriving Repr

/-- Control result of executing one transition in `basicURLParserFullLoop`, preserving
    any in-place mutations to `url` even on failure (`url/url.bs` lines 2306–2307). -/
inductive FullStepOutcome where
  | next (ms : URLMachineState)
  | done (url : URLRecord) (errors : List ValidationError)
  | fail (url : URLRecord) (errors : List ValidationError)
  deriving Repr

def FullStepOutcome.toStepOutcome : FullStepOutcome → StepOutcome
  | .next ms => .next ms
  | .done url errs => .done url errs
  | .fail _ errs => .fail errs

/-! ## Declarative `basic URL parser` DSL (`URL/Spec/Parser`) -/

/-- Pointer & exit control produced by running a state's steps (before step 9 pointer increment). -/
inductive StepCtrl where
  | advance
  | reconsume
  | skipOne
  | rewindBufPlus1 (len : Nat)
  | resetToStart
  | stop
  | fail
  deriving DecidableEq, Repr

/-- Boolean conditions appearing in `basic URL parser` (`url/url.bs` lines 2347–3152). -/
inductive ParserCond where
  | cIsEOF
  | cIsNotEOF
  | cIs (ch : Char)
  | cIsNot (ch : Char)
  | cIsASCIIAlpha
  | cIsASCIIAlnumOrPlusMinusDot
  | cIsASCIIDigit
  | remStartsWith (prefixStr : String)
  | remNotStartsWith (prefixStr : String)
  | tailNotStartsWithDriveLetter
  | stateOverrideGiven
  | stateOverrideNotGiven
  | stateOverrideIs (st : ParserState)
  | baseIsNull
  | baseNonNull
  | baseHasOpaquePath
  | baseSchemeIs (s : String)
  | baseSchemeIsNot (s : String)
  | baseSchemeEqUrlScheme
  | basePathNonEmptyAndFirstNormalizedDrive
  | urlIsSpecial
  | urlIsNotSpecial
  | urlSchemeIs (s : String)
  | urlHostIsNull
  | urlHostIsEmpty
  | urlIncludesCredentials
  | urlPortNonNull
  | bufferIsEmpty
  | bufferIsNotEmpty
  | bufferIs (s : String)
  | bufferIsSpecialScheme
  | bufferIsNotSpecialScheme
  | bufferIsWindowsDriveLetter
  | flagAtSignSeen
  | flagInsideBracketsFalse
  | encodingNotUTF8
  | and (a b : ParserCond)
  | or (a b : ParserCond)
  | briefOr (alts : List ParserCond)
  deriving Repr

/-- Imperative statements inside a `basic URL parser` state (`url/url.bs` lines 2347–3152). -/
inductive ParserStmt where
  | valError (err : ValidationError)
  | setState (st : ParserState)
  | incPointer1
  | decPointer1
  | rewindPointerBufPlus1
  | startOver
  | ret
  | retFail
  | assert (msg : String)
  | clearBuffer
  | appendCLowerToBuffer
  | appendCToBuffer
  | prependBufferStr (s : String)
  | setFlagAtSignSeen (b : Bool)
  | updateInsideBracketsFromC
  | setUrlSchemeFromBuffer
  | setUrlSchemeLit (s : String)
  | setUrlSchemeFromBase
  | setUrlHostEmpty
  | setUrlHostFromBase
  | setUrlPathEmpty
  | setUrlPathFromBase
  | setUrlPathOpaqueEmpty
  | appendEmptyToUrlPath
  | appendBasePath0ToUrlPath
  | shortenUrlPath
  | setUrlQueryNull
  | setUrlQueryEmpty
  | setUrlQueryFromBase
  | setUrlFragmentEmpty
  | cloneBaseIntoUrl (includePathAndQuery : Bool)
  | elideDefaultPortIfMatches
  | foldAtSignUserinfo
  | parseHost (isOpaque : ParserCond) (setStateOnOk : Option ParserState) (localhostEmpty : Bool)
  | parsePortAndFinalize (returnIfOverride : Bool)
  | applyPathDelimAndAdvance
  | encodeAndAppendPathUnit
  | encodeAndAppendOpaquePathSpace
  | encodeAndAppendOpaquePathChar
  | forceEncodingUTF8
  | encodeAndAppendQueryFromBuffer
  | appendCToBufferValidated
  | encodeAndAppendFragmentChar
  | condChain (arms : List (ParserCond × List ParserStmt)) (fallback : List ParserStmt)
  | inlineDecPtrAndThen (stmts : List ParserStmt)
  deriving Repr

/-- A state block `<dt>...<dd><ol>...</ol>` in `basic URL parser`. -/
structure StateDef where
  states : List ParserState
  steps : List ParserStmt
  deriving Repr

/-- Local execution state used when interpreting `List ParserStmt`. -/
structure ExecEnv where
  st : URLMachineState
  ctrl : StepCtrl := .advance
  terminated : Bool := false

/-- Evaluate a `ParserCond` against the input, base, stateOverride, and machine state. -/
def evalParserCond (cs : List Char) (base : Option URLRecord)
    (stateOverride : Option ParserState) (s : URLMachineState) : ParserCond → Bool
  | .cIsEOF => cs[s.ptr]?.isNone
  | .cIsNotEOF => cs[s.ptr]?.isSome
  | .cIs ch => cs[s.ptr]? == some ch
  | .cIsNot ch => cs[s.ptr]? != some ch
  | .cIsASCIIAlpha =>
      match cs[s.ptr]? with
      | some ch => isASCIIAlpha ch
      | none => false
  | .cIsASCIIAlnumOrPlusMinusDot =>
      match cs[s.ptr]? with
      | some ch => isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.'
      | none => false
  | .cIsASCIIDigit =>
      match cs[s.ptr]? with
      | some ch => isASCIIDigit ch
      | none => false
  | .remStartsWith pref =>
      (cs.drop (s.ptr + 1)).take pref.length == pref.toList
  | .remNotStartsWith pref =>
      (cs.drop (s.ptr + 1)).take pref.length != pref.toList
  | .tailNotStartsWithDriveLetter =>
      !startsWithWindowsDriveLetterList (cs.drop s.ptr)
  | .stateOverrideGiven => stateOverride.isSome
  | .stateOverrideNotGiven => stateOverride.isNone
  | .stateOverrideIs st => stateOverride == some st
  | .baseIsNull => base.isNone
  | .baseNonNull => base.isSome
  | .baseHasOpaquePath =>
      match base with
      | some b => b.opaquePath
      | none => false
  | .baseSchemeIs sch =>
      match base with
      | some b => b.scheme == sch
      | none => false
  | .baseSchemeIsNot sch =>
      match base with
      | some b => b.scheme != sch
      | none => false
  | .baseSchemeEqUrlScheme =>
      match base with
      | some b => b.scheme == s.url.scheme
      | none => false
  | .basePathNonEmptyAndFirstNormalizedDrive =>
      match base with
      | some b =>
          match b.path with
          | .list (p0 :: _) => isNormalizedWindowsDriveLetter p0
          | _ => false
      | none => false
  | .urlIsSpecial => s.url.isSpecial
  | .urlIsNotSpecial => !s.url.isSpecial
  | .urlSchemeIs sch => s.url.scheme == sch
  | .urlHostIsNull => s.url.host.isNone
  | .urlHostIsEmpty => s.url.host == some .empty
  | .urlIncludesCredentials => s.url.includesCredentials
  | .urlPortNonNull => s.url.port.isSome
  | .bufferIsEmpty => s.buffer.isEmpty
  | .bufferIsNotEmpty => !s.buffer.isEmpty
  | .bufferIs str => String.ofList s.buffer == str
  | .bufferIsSpecialScheme => isSpecialScheme (String.ofList s.buffer)
  | .bufferIsNotSpecialScheme => !isSpecialScheme (String.ofList s.buffer)
  | .bufferIsWindowsDriveLetter => isWindowsDriveLetter (String.ofList s.buffer)
  | .flagAtSignSeen => s.atSignSeen
  | .flagInsideBracketsFalse => !s.insideBrackets
  | .encodingNotUTF8 => true
  | .and a b => evalParserCond cs base stateOverride s a && evalParserCond cs base stateOverride s b
  | .or a b => evalParserCond cs base stateOverride s a || evalParserCond cs base stateOverride s b
  | .briefOr alts => alts.any (evalParserCond cs base stateOverride s)

mutual
/-- Execute a single `ParserStmt` on `ExecEnv`. -/
def execStmt (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (stateOverride : Option ParserState) (env : ExecEnv) (stmt : ParserStmt) : ExecEnv :=
  match stmt with
  | .valError err =>
      { env with st := { env.st with errors := env.st.errors ++ [err] } }
  | .setState st' =>
      { env with st := { env.st with state := st' } }
  | .incPointer1 =>
      { env with ctrl := .skipOne }
  | .decPointer1 =>
      { env with ctrl := .reconsume }
  | .rewindPointerBufPlus1 =>
      { env with ctrl := .rewindBufPlus1 env.st.buffer.length }
  | .startOver =>
      { env with ctrl := .resetToStart }
  | .ret =>
      { env with ctrl := .stop, terminated := true }
  | .retFail =>
      { env with ctrl := .fail, terminated := true }
  | .assert _ => env
  | .clearBuffer =>
      { env with st := { env.st with buffer := [] } }
  | .appendCLowerToBuffer =>
      match cs[env.st.ptr]? with
      | some ch => { env with st := { env.st with buffer := env.st.buffer ++ [asciiLowerChar ch] } }
      | none => env
  | .appendCToBuffer =>
      match cs[env.st.ptr]? with
      | some ch => { env with st := { env.st with buffer := env.st.buffer ++ [ch] } }
      | none => env
  | .prependBufferStr str =>
      { env with st := { env.st with buffer := str.toList ++ env.st.buffer } }
  | .setFlagAtSignSeen b =>
      { env with st := { env.st with atSignSeen := b } }
  | .updateInsideBracketsFromC =>
      match cs[env.st.ptr]? with
      | some ch =>
          let inside' :=
            if ch == '[' then true
            else if ch == ']' then false
            else env.st.insideBrackets
          { env with st := { env.st with insideBrackets := inside' } }
      | none => env
  | .setUrlSchemeFromBuffer =>
      { env with st := { env.st with url := { env.st.url with scheme := String.ofList env.st.buffer } } }
  | .setUrlSchemeLit sch =>
      { env with st := { env.st with url := { env.st.url with scheme := sch } } }
  | .setUrlSchemeFromBase =>
      match base with
      | some b => { env with st := { env.st with url := { env.st.url with scheme := b.scheme } } }
      | none => { env with ctrl := .fail, terminated := true }
  | .setUrlHostEmpty =>
      { env with st := { env.st with url := { env.st.url with host := some .empty } } }
  | .setUrlHostFromBase =>
      match base with
      | some b => { env with st := { env.st with url := { env.st.url with host := b.host } } }
      | none => env
  | .setUrlPathEmpty =>
      { env with st := { env.st with url := { env.st.url with path := .list [] } } }
  | .setUrlPathFromBase =>
      match base with
      | some b => { env with st := { env.st with url := { env.st.url with path := b.path } } }
      | none => env
  | .setUrlPathOpaqueEmpty =>
      { env with st := { env.st with url := { env.st.url with path := .opaque "" } } }
  | .appendEmptyToUrlPath =>
      { env with st := { env.st with url := { env.st.url with path := appendPathSegment env.st.url.path "" } } }
  | .appendBasePath0ToUrlPath =>
      match base with
      | some b =>
          match b.path with
          | .list (p0 :: _) =>
              { env with st := { env.st with url := { env.st.url with path := appendPathSegment env.st.url.path p0 } } }
          | _ => env
      | none => env
  | .shortenUrlPath =>
      { env with st := { env.st with url := env.st.url.shortenPath } }
  | .setUrlQueryNull =>
      { env with st := { env.st with url := { env.st.url with query := none } } }
  | .setUrlQueryEmpty =>
      { env with st := { env.st with url := { env.st.url with query := some "" } } }
  | .setUrlQueryFromBase =>
      match base with
      | some b => { env with st := { env.st with url := { env.st.url with query := b.query } } }
      | none => env
  | .setUrlFragmentEmpty =>
      { env with st := { env.st with url := { env.st.url with fragment := some "" } } }
  | .cloneBaseIntoUrl includePathAndQuery =>
      match base with
      | none => { env with ctrl := .fail, terminated := true }
      | some b =>
          let u := env.st.url
          let u' :=
            if includePathAndQuery then
              { u with username := b.username, password := b.password,
                       host := b.host, port := b.port, path := b.path, query := b.query }
            else
              { u with username := b.username, password := b.password,
                       host := b.host, port := b.port }
          { env with st := { env.st with url := u' } }
  | .elideDefaultPortIfMatches =>
      let u := env.st.url
      let port1 := if defaultPort u.scheme == u.port then none else u.port
      { env with st := { env.st with url := { u with port := port1 } } }
  | .foldAtSignUserinfo =>
      let (pwdSeen', u', p') :=
        foldUserinfoBuffer false env.st.passwordTokenSeen
          env.st.url.username env.st.url.password env.st.buffer
      { env with st := { env.st with
          url := { env.st.url with username := u', password := p' }
          atSignSeen := true
          passwordTokenSeen := pwdSeen' } }
  | .parseHost isOpaqueCond nextState? localhostEmpty =>
      let isOp := evalParserCond cs base stateOverride env.st isOpaqueCond
      let hRes := hostFn uts (String.ofList env.st.buffer) isOp
      let errs1 := env.st.errors ++ hRes.errors
      match hRes.value with
      | none =>
          { env with st := { env.st with errors := errs1 }, ctrl := .fail, terminated := true }
      | some h =>
          let h' :=
            if localhostEmpty then
              match h with | .domain "localhost" => .empty | _ => h
            else h
          let st1 := { env.st with url := { env.st.url with host := some h' }, errors := errs1 }
          let st2 := match nextState? with | some ns => { st1 with state := ns } | none => st1
          { env with st := st2 }
  | .parsePortAndFinalize returnIfOverride =>
      match parsePortBuffer env.st.url.scheme env.st.buffer with
      | .error e =>
          { env with st := { env.st with errors := env.st.errors ++ [e] }, ctrl := .fail, terminated := true }
      | .ok portVal =>
          let st1 := { env.st with url := { env.st.url with port := portVal }, buffer := [] }
          if returnIfOverride && stateOverride.isSome then
            { env with st := st1, ctrl := .stop, terminated := true }
          else
            { env with st := st1 }
  | .applyPathDelimAndAdvance =>
      let c := cs[env.st.ptr]?
      let u1 := (applyPathSegment env.st.url env.st.buffer c).1
      { env with st := { env.st with url := u1 } }
  | .encodeAndAppendPathUnit =>
      match cs[env.st.ptr]? with
      | some ch =>
          let uErrs := validateURLUnitAt cs env.st.ptr ch
          let encCh := utf8PercentEncodeCharList inPathEncodeSet ch
          { env with st := { env.st with
              buffer := env.st.buffer ++ encCh
              errors := env.st.errors ++ uErrs } }
      | none => env
  | .encodeAndAppendOpaquePathSpace =>
      let nextDelim := cs[env.st.ptr + 1]? == some '?' || cs[env.st.ptr + 1]? == some '#'
      let piece := if nextDelim then "%20" else " "
      { env with st := { env.st with
          url := { env.st with url := env.st.url }.url |> fun u =>
            { u with path := appendOpaquePath u.path piece } } }
  | .encodeAndAppendOpaquePathChar =>
      match cs[env.st.ptr]? with
      | some ch =>
          let uErrs := validateURLUnitAt cs env.st.ptr ch
          let piece := String.ofList (utf8PercentEncodeCharList inC0EncodeSet ch)
          { env with st := { env.st with
              url := { env.st.url with path := appendOpaquePath env.st.url.path piece }
              errors := env.st.errors ++ uErrs } }
      | none => env
  | .forceEncodingUTF8 => env
  | .encodeAndAppendQueryFromBuffer =>
      let encoded := encodeQueryForScheme enc env.st.url.scheme (String.ofList env.st.buffer)
      let u1 := { env.st.url with query := some (env.st.url.query.getD "" ++ encoded) }
      { env with st := { env.st with url := u1 } }
  | .appendCToBufferValidated =>
      match cs[env.st.ptr]? with
      | some ch =>
          let uErrs := validateURLUnitAt cs env.st.ptr ch
          { env with st := { env.st with
              buffer := env.st.buffer ++ [ch]
              errors := env.st.errors ++ uErrs } }
      | none => env
  | .encodeAndAppendFragmentChar =>
      match cs[env.st.ptr]? with
      | some ch =>
          let uErrs := validateURLUnitAt cs env.st.ptr ch
          let piece := String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet ch)
          { env with st := { env.st with
              url := { env.st.url with fragment := some (env.st.url.fragment.getD "" ++ piece) }
              errors := env.st.errors ++ uErrs } }
      | none => env
  | .condChain arms fallback =>
      let (matched, env1) := execCondArms hostFn uts enc cs base stateOverride env arms
      if matched then env1
      else execStmts hostFn uts enc cs base stateOverride env fallback
  | .inlineDecPtrAndThen stmts =>
      let env1 := { env with ctrl := .reconsume }
      execStmts hostFn uts enc cs base stateOverride env1 stmts

def execCondArms (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (stateOverride : Option ParserState) (env : ExecEnv) :
    List (ParserCond × List ParserStmt) → Bool × ExecEnv
  | [] => (false, env)
  | (cond, body) :: rest =>
      if evalParserCond cs base stateOverride env.st cond then
        (true, execStmts hostFn uts enc cs base stateOverride env body)
      else
        execCondArms hostFn uts enc cs base stateOverride env rest

def execStmts (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (stateOverride : Option ParserState) (env : ExecEnv) : List ParserStmt → ExecEnv
  | [] => env
  | stmt :: rest =>
      if env.terminated then env
      else
        let env' := execStmt hostFn uts enc cs base stateOverride env stmt
        if env'.terminated then env'
        else execStmts hostFn uts enc cs base stateOverride env' rest
end

/-! ## All 20 State Definitions (`url/url.bs` lines 2347–3152) -/

def schemeStartDef : StateDef where
  states := [.schemeStart]
  steps :=
    [ .condChain
        [ ( .cIsASCIIAlpha
          , [ .appendCLowerToBuffer, .setState .scheme ] )
        , ( .stateOverrideNotGiven
          , [ .setState .noScheme, .decPointer1 ] )
        ]
        [ .retFail ]
    ]

def schemeDef : StateDef where
  states := [.scheme]
  steps :=
    [ .condChain
        [ ( .cIsASCIIAlnumOrPlusMinusDot
          , [ .appendCLowerToBuffer ] )
        , ( .cIs ':'
          , [ .condChain
                [ ( .stateOverrideGiven
                  , [ .condChain
                        [ ( .and .urlIsSpecial .bufferIsNotSpecialScheme, [.ret] ) ] []
                    , .condChain
                        [ ( .and .urlIsNotSpecial .bufferIsSpecialScheme, [.ret] ) ] []
                    , .condChain
                        [ ( .and (.or .urlIncludesCredentials .urlPortNonNull) (.bufferIs "file"), [.ret] ) ] []
                    , .condChain
                        [ ( .and (.urlSchemeIs "file") .urlHostIsEmpty, [.ret] ) ] []
                    ] ) ] []
            , .setUrlSchemeFromBuffer
            , .condChain
                [ ( .stateOverrideGiven
                  , [ .elideDefaultPortIfMatches, .ret ] ) ] []
            , .clearBuffer
            , .condChain
                [ ( .urlSchemeIs "file"
                  , [ .condChain
                        [ ( .remNotStartsWith "//", [.valError .specialSchemeMissingFollowingSolidus] ) ] []
                    , .setState .file
                    ] )
                , ( .and .urlIsSpecial (.and .baseNonNull .baseSchemeEqUrlScheme)
                  , [ .assert "base is special (and therefore does not have an opaque path)."
                    , .setState .specialRelativeOrAuthority
                    ] )
                , ( .urlIsSpecial
                  , [ .setState .specialAuthoritySlashes ] )
                , ( .remStartsWith "/"
                  , [ .setState .pathOrAuthority, .incPointer1 ] )
                ]
                [ .setUrlPathOpaqueEmpty, .setState .opaquePath ]
            ] )
        , ( .stateOverrideNotGiven
          , [ .clearBuffer, .setState .noScheme, .startOver ] )
        ]
        [ .retFail ]
    ]

def noSchemeDef : StateDef where
  states := [.noScheme]
  steps :=
    [ .condChain
        [ ( .or .baseIsNull (.and .baseHasOpaquePath (.cIsNot '#'))
          , [ .valError .missingSchemeNonRelativeURL, .retFail ] )
        , ( .and .baseHasOpaquePath (.cIs '#')
          , [ .setUrlSchemeFromBase
            , .setUrlPathFromBase
            , .setUrlQueryFromBase
            , .setUrlFragmentEmpty
            , .setState .fragment
            ] )
        , ( .baseSchemeIsNot "file"
          , [ .setState .relative, .decPointer1 ] )
        ]
        [ .setState .file, .decPointer1 ]
    ]

def specialRelativeOrAuthorityDef : StateDef where
  states := [.specialRelativeOrAuthority]
  steps :=
    [ .condChain
        [ ( .and (.cIs '/') (.remStartsWith "/")
          , [ .setState .specialAuthorityIgnoreSlashes, .incPointer1 ] )
        ]
        [ .valError .specialSchemeMissingFollowingSolidus
        , .setState .relative
        , .decPointer1
        ]
    ]

def pathOrAuthorityDef : StateDef where
  states := [.pathOrAuthority]
  steps :=
    [ .condChain
        [ ( .cIs '/'
          , [ .setState .authority ] )
        ]
        [ .setState .path, .decPointer1 ]
    ]

def relativeDef : StateDef where
  states := [.relative]
  steps :=
    [ .assert "base's scheme is not \"file\"."
    , .setUrlSchemeFromBase
    , .condChain
        [ ( .cIs '/'
          , [ .setState .relativeSlash ] )
        , ( .and .urlIsSpecial (.cIs '\\')
          , [ .valError .invalidReverseSolidus, .setState .relativeSlash ] )
        ]
        [ .cloneBaseIntoUrl true
        , .condChain
            [ ( .cIs '?'
              , [ .setUrlQueryEmpty, .setState .query ] )
            , ( .cIs '#'
              , [ .setUrlFragmentEmpty, .setState .fragment ] )
            , ( .cIsNotEOF
              , [ .setUrlQueryNull, .shortenUrlPath, .setState .path, .decPointer1 ] )
            ]
            []
        ]
    ]

def relativeSlashDef : StateDef where
  states := [.relativeSlash]
  steps :=
    [ .condChain
        [ ( .and .urlIsSpecial (.or (.cIs '/') (.cIs '\\'))
          , [ .condChain [ ( .cIs '\\', [ .valError .invalidReverseSolidus ] ) ] []
            , .setState .specialAuthorityIgnoreSlashes
            ] )
        , ( .cIs '/'
          , [ .setState .authority ] )
        ]
        [ .cloneBaseIntoUrl false
        , .setState .path
        , .decPointer1
        ]
    ]

def specialAuthoritySlashesDef : StateDef where
  states := [.specialAuthoritySlashes]
  steps :=
    [ .condChain
        [ ( .and (.cIs '/') (.remStartsWith "/")
          , [ .setState .specialAuthorityIgnoreSlashes, .incPointer1 ] )
        ]
        [ .valError .specialSchemeMissingFollowingSolidus
        , .setState .specialAuthorityIgnoreSlashes
        , .decPointer1
        ]
    ]

def specialAuthorityIgnoreSlashesDef : StateDef where
  states := [.specialAuthorityIgnoreSlashes]
  steps :=
    [ .condChain
        [ ( .and (.cIsNot '/') (.cIsNot '\\')
          , [ .setState .authority, .decPointer1 ] )
        ]
        [ .valError .specialSchemeMissingFollowingSolidus ]
    ]

def authorityDef : StateDef where
  states := [.authority]
  steps :=
    [ .condChain
        [ ( .cIs '@'
          , [ .valError .invalidCredentials
            , .condChain [ ( .flagAtSignSeen, [ .prependBufferStr "%40" ] ) ] []
            , .setFlagAtSignSeen true
            , .foldAtSignUserinfo
            , .clearBuffer
            ] )
        , ( .briefOr
              [ .or (.or .cIsEOF (.cIs '/')) (.or (.cIs '?') (.cIs '#'))
              , .and .urlIsSpecial (.cIs '\\')
              ]
          , [ .condChain
                [ ( .and .flagAtSignSeen .bufferIsEmpty
                  , [ .valError .hostMissing, .retFail ] )
                ] []
            , .rewindPointerBufPlus1
            , .clearBuffer
            , .setState .host
            ] )
        ]
        [ .appendCToBuffer ]
    ]

def hostDef : StateDef where
  states := [.host, .hostname]
  steps :=
    [ .condChain
        [ ( .and .stateOverrideGiven (.urlSchemeIs "file")
          , [ .decPointer1, .setState .fileHost ] )
        , ( .and (.cIs ':') .flagInsideBracketsFalse
          , [ .condChain [ ( .bufferIsEmpty, [ .valError .hostMissing, .retFail ] ) ] []
            , .condChain
                [ ( .and .stateOverrideGiven (.stateOverrideIs .hostname)
                  , [ .retFail ] )
                ] []
            , .parseHost .urlIsNotSpecial (some .port) false
            , .clearBuffer
            ] )
        , ( .briefOr
              [ .or (.or .cIsEOF (.cIs '/')) (.or (.cIs '?') (.cIs '#'))
              , .and .urlIsSpecial (.cIs '\\')
              ]
          , [ .inlineDecPtrAndThen
                [ .condChain
                    [ ( .and .urlIsSpecial .bufferIsEmpty
                      , [ .valError .hostMissing, .retFail ] )
                    , ( .and .stateOverrideGiven
                          (.and .bufferIsEmpty (.or .urlIncludesCredentials .urlPortNonNull))
                      , [ .retFail ] )
                    ] []
                , .parseHost .urlIsNotSpecial (some .pathStart) false
                , .clearBuffer
                , .condChain [ ( .stateOverrideGiven, [ .ret ] ) ] []
                ]
            ] )
        ]
        [ .updateInsideBracketsFromC, .appendCToBuffer ]
    ]

def portDef : StateDef where
  states := [.port]
  steps :=
    [ .condChain
        [ ( .cIsASCIIDigit
          , [ .appendCToBuffer ] )
        , ( .briefOr
              [ .or (.or .cIsEOF (.cIs '/')) (.or (.cIs '?') (.cIs '#'))
              , .and .urlIsSpecial (.cIs '\\')
              , .stateOverrideGiven
              ]
          , [ .condChain
                [ ( .bufferIsNotEmpty
                  , [ .parsePortAndFinalize true ] )
                ] []
            , .condChain [ ( .stateOverrideGiven, [ .retFail ] ) ] []
            , .setState .pathStart
            , .decPointer1
            ] )
        ]
        [ .valError .portInvalid, .retFail ]
    ]

def fileDef : StateDef where
  states := [.file]
  steps :=
    [ .setUrlSchemeLit "file"
    , .setUrlHostEmpty
    , .condChain
        [ ( .or (.cIs '/') (.cIs '\\')
          , [ .condChain [ ( .cIs '\\', [ .valError .invalidReverseSolidus ] ) ] []
            , .setState .fileSlash
            ] )
        , ( .and .baseNonNull (.baseSchemeIs "file")
          , [ .setUrlHostFromBase
            , .setUrlPathFromBase
            , .setUrlQueryFromBase
            , .condChain
                [ ( .cIs '?'
                  , [ .setUrlQueryEmpty, .setState .query ] )
                , ( .cIs '#'
                  , [ .setUrlFragmentEmpty, .setState .fragment ] )
                , ( .cIsNotEOF
                  , [ .setUrlQueryNull
                    , .condChain
                        [ ( .tailNotStartsWithDriveLetter
                          , [ .shortenUrlPath ] )
                        ]
                        [ .valError .fileInvalidWindowsDriveLetter
                        , .setUrlPathEmpty
                        ]
                    , .setState .path
                    , .decPointer1
                    ] )
                ]
                []
            ] )
        ]
        [ .setState .path, .decPointer1 ]
    ]

def fileSlashDef : StateDef where
  states := [.fileSlash]
  steps :=
    [ .condChain
        [ ( .or (.cIs '/') (.cIs '\\')
          , [ .condChain [ ( .cIs '\\', [ .valError .invalidReverseSolidus ] ) ] []
            , .setState .fileHost
            ] )
        ]
        [ .condChain
            [ ( .and .baseNonNull (.baseSchemeIs "file")
              , [ .setUrlHostFromBase
                , .condChain
                    [ ( .and .tailNotStartsWithDriveLetter .basePathNonEmptyAndFirstNormalizedDrive
                      , [ .appendBasePath0ToUrlPath ] )
                    ] []
                ] )
            ] []
        , .setState .path
        , .decPointer1
        ]
    ]

def fileHostDef : StateDef where
  states := [.fileHost]
  steps :=
    [ .condChain
        [ ( .or (.or (.or .cIsEOF (.cIs '/')) (.cIs '\\')) (.or (.cIs '?') (.cIs '#'))
          , [ .inlineDecPtrAndThen
                [ .condChain
                    [ ( .and .stateOverrideNotGiven .bufferIsWindowsDriveLetter
                      , [ .valError .fileInvalidWindowsDriveLetterHost, .setState .path ] )
                    , ( .bufferIsEmpty
                      , [ .setUrlHostEmpty
                        , .condChain [ ( .stateOverrideGiven, [ .ret ] ) ] []
                        , .setState .pathStart
                        ] )
                    ]
                    [ .parseHost .urlIsNotSpecial none true
                    , .condChain [ ( .stateOverrideGiven, [ .ret ] ) ] []
                    , .clearBuffer
                    , .setState .pathStart
                    ]
                ]
            ] )
        ]
        [ .appendCToBuffer ]
    ]

def pathStartDef : StateDef where
  states := [.pathStart]
  steps :=
    [ .condChain
        [ ( .urlIsSpecial
          , [ .condChain [ ( .cIs '\\', [ .valError .invalidReverseSolidus ] ) ] []
            , .setState .path
            , .condChain [ ( .and (.cIsNot '/') (.cIsNot '\\'), [ .decPointer1 ] ) ] []
            ] )
        , ( .and .stateOverrideNotGiven (.cIs '?')
          , [ .setUrlQueryEmpty, .setState .query ] )
        , ( .and .stateOverrideNotGiven (.cIs '#')
          , [ .setUrlFragmentEmpty, .setState .fragment ] )
        , ( .cIsNotEOF
          , [ .setState .path
            , .condChain [ ( .cIsNot '/', [ .decPointer1 ] ) ] []
            ] )
        , ( .and .stateOverrideGiven .urlHostIsNull
          , [ .appendEmptyToUrlPath ] )
        ]
        []
    ]

def pathDef : StateDef where
  states := [.path]
  steps :=
    [ .condChain
        [ ( .briefOr
              [ .or .cIsEOF (.cIs '/')
              , .and .urlIsSpecial (.cIs '\\')
              , .and .stateOverrideNotGiven (.or (.cIs '?') (.cIs '#'))
              ]
          , [ .condChain [ ( .and .urlIsSpecial (.cIs '\\'), [ .valError .invalidReverseSolidus ] ) ] []
            , .applyPathDelimAndAdvance
            , .clearBuffer
            , .condChain [ ( .cIs '?', [ .setUrlQueryEmpty, .setState .query ] ) ] []
            , .condChain [ ( .cIs '#', [ .setUrlFragmentEmpty, .setState .fragment ] ) ] []
            ] )
        ]
        [ .encodeAndAppendPathUnit ]
    ]

def opaquePathDef : StateDef where
  states := [.opaquePath]
  steps :=
    [ .condChain
        [ ( .cIs '?'
          , [ .setUrlQueryEmpty, .setState .query ] )
        , ( .cIs '#'
          , [ .setUrlFragmentEmpty, .setState .fragment ] )
        , ( .cIs ' '
          , [ .valError .invalidURLUnit, .encodeAndAppendOpaquePathSpace ] )
        , ( .cIsNotEOF
          , [ .encodeAndAppendOpaquePathChar ] )
        ]
        []
    ]

def queryDef : StateDef where
  states := [.query]
  steps :=
    [ .condChain
        [ ( .and .encodingNotUTF8 (.briefOr [ .urlIsNotSpecial, .or (.urlSchemeIs "ws") (.urlSchemeIs "wss") ])
          , [ .forceEncodingUTF8 ] )
        ] []
    , .condChain
        [ ( .briefOr
              [ .and .stateOverrideNotGiven (.cIs '#')
              , .cIsEOF
              ]
          , [ .encodeAndAppendQueryFromBuffer
            , .clearBuffer
            , .condChain [ ( .cIs '#', [ .setUrlFragmentEmpty, .setState .fragment ] ) ] []
            ] )
        , ( .cIsNotEOF
          , [ .appendCToBufferValidated ] )
        ]
        []
    ]

def fragmentDef : StateDef where
  states := [.fragment]
  steps :=
    [ .condChain
        [ ( .cIsNotEOF
          , [ .encodeAndAppendFragmentChar ] )
        ]
        []
    ]

/-- Ordered list of all 20 state blocks in `basic URL parser` (`url/url.bs` lines 2347–3152). -/
def basicURLParserStates : List StateDef :=
  [ schemeStartDef
  , schemeDef
  , noSchemeDef
  , specialRelativeOrAuthorityDef
  , pathOrAuthorityDef
  , relativeDef
  , relativeSlashDef
  , specialAuthoritySlashesDef
  , specialAuthorityIgnoreSlashesDef
  , authorityDef
  , hostDef
  , portDef
  , fileDef
  , fileSlashDef
  , fileHostDef
  , pathStartDef
  , pathDef
  , opaquePathDef
  , queryDef
  , fragmentDef
  ]

/-- Lookup the single-source `StateDef` for any `ParserState`. -/
def stateDef : ParserState → StateDef
  | .schemeStart => schemeStartDef
  | .scheme => schemeDef
  | .noScheme => noSchemeDef
  | .specialRelativeOrAuthority => specialRelativeOrAuthorityDef
  | .pathOrAuthority => pathOrAuthorityDef
  | .relative => relativeDef
  | .relativeSlash => relativeSlashDef
  | .specialAuthoritySlashes => specialAuthoritySlashesDef
  | .specialAuthorityIgnoreSlashes => specialAuthorityIgnoreSlashesDef
  | .authority => authorityDef
  | .host | .hostname => hostDef
  | .port => portDef
  | .file => fileDef
  | .fileSlash => fileSlashDef
  | .fileHost => fileHostDef
  | .pathStart => pathStartDef
  | .path => pathDef
  | .opaquePath => opaquePathDef
  | .query => queryDef
  | .fragment => fragmentDef

/-! ## Lowering `StateDef` to Executable Parsers & Termination Proof -/

def finishUrlStep (cs : List Char) (s : URLMachineState) (env : ExecEnv) : FullStepOutcome :=
  let s' := env.st
  match env.ctrl with
  | .advance =>
      if s.ptr < cs.length then .next { s' with ptr := s.ptr + 1 }
      else .done s'.url s'.errors
  | .reconsume => .next { s' with ptr := s.ptr }
  | .skipOne =>
      if s.ptr + 1 < cs.length then .next { s' with ptr := s.ptr + 2 }
      else .done s'.url s'.errors
  | .rewindBufPlus1 n => .next { s' with ptr := s.ptr - n }
  | .resetToStart => .next { s' with ptr := 0 }
  | .stop => .done s'.url s'.errors
  | .fail => .fail s'.url s'.errors

/-- Executes one step of the full state machine directly from `stateDef`. -/
def urlStepFull (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) : FullStepOutcome :=
  finishUrlStep cs s
    (execStmts hostFn uts enc cs base stateOverride { st := s } (stateDef s.state).steps)

/-- Non-override step is literally `urlStepFull none`. -/
def urlStep (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) : StepOutcome :=
  (urlStepFull none hostFn uts enc cs base s).toStepOutcome

/-- Abstract rank/control state for syntactic termination checking of `StateDef`:
    tracks upper bounds separately for advancing paths (`.advance` / `.skipOne`) and
    non-advancing paths (`.reconsume` / `.rewindBufPlus1` / `.resetToStart`). -/
private structure RankState where
  advRank? : Option Nat
  nonAdvRank? : Option Nat
  deriving DecidableEq

private def optNatMax : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

private def mergeRankState (a b : RankState) : RankState :=
  ⟨optNatMax a.advRank? b.advRank?, optNatMax a.nonAdvRank? b.nonAdvRank?⟩

mutual
private def checkStmtRank (rs : RankState) : ParserStmt → RankState
  | .valError _ => rs
  | .setState st' => ⟨rs.advRank?.map (fun _ => st'.rank), rs.nonAdvRank?.map (fun _ => st'.rank)⟩
  | .incPointer1 => ⟨optNatMax rs.advRank? rs.nonAdvRank?, none⟩
  | .decPointer1 => ⟨none, optNatMax rs.advRank? rs.nonAdvRank?⟩
  | .rewindPointerBufPlus1 => ⟨none, optNatMax rs.advRank? rs.nonAdvRank?⟩
  | .startOver => ⟨none, optNatMax rs.advRank? rs.nonAdvRank?⟩
  | .ret => ⟨none, none⟩
  | .retFail => ⟨none, none⟩
  | .assert _ => rs
  | .clearBuffer => rs
  | .appendCLowerToBuffer => rs
  | .appendCToBuffer => rs
  | .prependBufferStr _ => rs
  | .setFlagAtSignSeen _ => rs
  | .updateInsideBracketsFromC => rs
  | .setUrlSchemeFromBuffer => rs
  | .setUrlSchemeLit _ => rs
  | .setUrlSchemeFromBase => rs
  | .setUrlHostEmpty => rs
  | .setUrlHostFromBase => rs
  | .setUrlPathEmpty => rs
  | .setUrlPathFromBase => rs
  | .setUrlPathOpaqueEmpty => rs
  | .appendEmptyToUrlPath => rs
  | .appendBasePath0ToUrlPath => rs
  | .shortenUrlPath => rs
  | .setUrlQueryNull => rs
  | .setUrlQueryEmpty => rs
  | .setUrlQueryFromBase => rs
  | .setUrlFragmentEmpty => rs
  | .cloneBaseIntoUrl _ => rs
  | .elideDefaultPortIfMatches => rs
  | .foldAtSignUserinfo => rs
  | .parseHost _ nextState? _ =>
      match nextState? with
      | some ns => ⟨rs.advRank?.map (fun _ => ns.rank), rs.nonAdvRank?.map (fun _ => ns.rank)⟩
      | none => rs
  | .parsePortAndFinalize _ => rs
  | .applyPathDelimAndAdvance => rs
  | .encodeAndAppendPathUnit => rs
  | .encodeAndAppendOpaquePathSpace => rs
  | .encodeAndAppendOpaquePathChar => rs
  | .forceEncodingUTF8 => rs
  | .encodeAndAppendQueryFromBuffer => rs
  | .appendCToBufferValidated => rs
  | .encodeAndAppendFragmentChar => rs
  | .condChain arms fallback =>
      mergeRankState (checkArmsRank rs arms) (checkStmtsRank rs fallback)
  | .inlineDecPtrAndThen stmts =>
      checkStmtsRank ⟨none, optNatMax rs.advRank? rs.nonAdvRank?⟩ stmts

private def checkArmsRank (rs : RankState) :
    List (ParserCond × List ParserStmt) → RankState
  | [] => ⟨none, none⟩
  | (_, body) :: rest =>
      mergeRankState (checkStmtsRank rs body) (checkArmsRank rs rest)

private def checkStmtsRank (rs : RankState) : List ParserStmt → RankState
  | [] => rs
  | stmt :: rest =>
      let rs' := checkStmtRank rs stmt
      if rs'.advRank?.isNone && rs'.nonAdvRank?.isNone then rs'
      else checkStmtsRank rs' rest
end

private def checkStateRankOK (s0 : ParserState) : Bool :=
  let rs := checkStmtsRank ⟨some s0.rank, none⟩ (stateDef s0).steps
  rs.advRank?.all (· ≤ s0.rank) && rs.nonAdvRank?.all (· < s0.rank)

private def EnvRankInv (env : ExecEnv) (rs : RankState) (ptr0 : Nat) : Prop :=
  env.st.ptr = ptr0 ∧
  (env.terminated = true → env.ctrl = .stop ∨ env.ctrl = .fail) ∧
  (env.terminated = false →
    match env.ctrl with
    | .advance | .skipOne => ∃ r, rs.advRank? = some r ∧ env.st.state.rank ≤ r
    | .reconsume | .rewindBufPlus1 _ | .resetToStart =>
        ∃ r, rs.nonAdvRank? = some r ∧ env.st.state.rank ≤ r
    | .stop | .fail => False)

private theorem optNatMax_le_left {a b : Option Nat} {r rank : Nat}
    (h : a = some r) (hr : rank ≤ r) : ∃ r', optNatMax a b = some r' ∧ rank ≤ r' := by
  subst h
  cases b with
  | none => exact ⟨r, rfl, hr⟩
  | some b' => exact ⟨max r b', rfl, Nat.le_trans hr (Nat.le_max_left _ _)⟩

private theorem optNatMax_le_right {a b : Option Nat} {r rank : Nat}
    (h : b = some r) (hr : rank ≤ r) : ∃ r', optNatMax a b = some r' ∧ rank ≤ r' := by
  subst h
  cases a with
  | none => exact ⟨r, rfl, hr⟩
  | some a' => exact ⟨max a' r, rfl, Nat.le_trans hr (Nat.le_max_right _ _)⟩

private theorem envRankInv_none_weaken {env : ExecEnv} {a b : RankState} {ptr0 : Nat}
    (ht : env.terminated = true) (h : EnvRankInv env a ptr0) : EnvRankInv env b ptr0 :=
  ⟨h.1, h.2.1, fun hf => Bool.noConfusion (ht.symm.trans hf)⟩

private theorem envRankInv_merge_left {env : ExecEnv} {a b : RankState} {ptr0 : Nat}
    (h : EnvRankInv env a ptr0) : EnvRankInv env (mergeRankState a b) ptr0 := by
  refine ⟨h.1, h.2.1, fun hf => ?_⟩
  have hc := h.2.2 hf
  cases hctrl : env.ctrl <;> rw [hctrl] at hc
  · rcases hc with ⟨r, hr, hle⟩; exact optNatMax_le_left hr hle
  · rcases hc with ⟨r, hr, hle⟩; exact optNatMax_le_left hr hle
  · rcases hc with ⟨r, hr, hle⟩; exact optNatMax_le_left hr hle
  · rcases hc with ⟨r, hr, hle⟩; exact optNatMax_le_left hr hle
  · rcases hc with ⟨r, hr, hle⟩; exact optNatMax_le_left hr hle
  · exact hc
  · exact hc

private theorem envRankInv_merge_right {env : ExecEnv} {a b : RankState} {ptr0 : Nat}
    (h : EnvRankInv env b ptr0) : EnvRankInv env (mergeRankState a b) ptr0 := by
  refine ⟨h.1, h.2.1, fun hf => ?_⟩
  have hc := h.2.2 hf
  cases hctrl : env.ctrl <;> rw [hctrl] at hc
  · rcases hc with ⟨r, hr, hle⟩; exact optNatMax_le_right hr hle
  · rcases hc with ⟨r, hr, hle⟩; exact optNatMax_le_right hr hle
  · rcases hc with ⟨r, hr, hle⟩; exact optNatMax_le_right hr hle
  · rcases hc with ⟨r, hr, hle⟩; exact optNatMax_le_right hr hle
  · rcases hc with ⟨r, hr, hle⟩; exact optNatMax_le_right hr hle
  · exact hc
  · exact hc

private theorem envRankInv_terminated_of_none {env : ExecEnv} {rs : RankState} {ptr0 : Nat}
    (h : EnvRankInv env rs ptr0) (h1 : rs.advRank?.isNone = true) (h2 : rs.nonAdvRank?.isNone = true) :
    env.terminated = true := by
  by_cases ht : env.terminated = true
  · exact ht
  · exfalso
    have hc := h.2.2 (Bool.eq_false_iff.mpr ht)
    cases hctrl : env.ctrl <;> rw [hctrl] at hc
    · rcases hc with ⟨r, hr, _⟩; rw [hr] at h1; cases h1
    · rcases hc with ⟨r, hr, _⟩; rw [hr] at h2; cases h2
    · rcases hc with ⟨r, hr, _⟩; rw [hr] at h1; cases h1
    · rcases hc with ⟨r, hr, _⟩; rw [hr] at h2; cases h2
    · rcases hc with ⟨r, hr, _⟩; rw [hr] at h2; cases h2
    · exact hc
    · exact hc

private theorem envRankInv_setState {env : ExecEnv} {rs : RankState} {ptr0 : Nat}
    {st' : ParserState} (h : EnvRankInv env rs ptr0) (ht : env.terminated = false)
    (env' : ExecEnv) (hp : env'.st.ptr = env.st.ptr) (hs : env'.st.state = st')
    (hc : env'.ctrl = env.ctrl) (hterm : env'.terminated = env.terminated) :
    EnvRankInv env' ⟨rs.advRank?.map (fun _ => st'.rank), rs.nonAdvRank?.map (fun _ => st'.rank)⟩ ptr0 := by
  refine ⟨hp.trans h.1, ?_, fun _ => ?_⟩
  · intro ht'; rw [hterm, ht] at ht'; cases ht'
  have hold := h.2.2 ht
  rw [hc, hs]
  cases hctrl : env.ctrl <;> rw [hctrl] at hold
  · rcases hold with ⟨r, hr, _⟩; exact ⟨st'.rank, by simp [hr], Nat.le_refl _⟩
  · rcases hold with ⟨r, hr, _⟩; exact ⟨st'.rank, by simp [hr], Nat.le_refl _⟩
  · rcases hold with ⟨r, hr, _⟩; exact ⟨st'.rank, by simp [hr], Nat.le_refl _⟩
  · rcases hold with ⟨r, hr, _⟩; exact ⟨st'.rank, by simp [hr], Nat.le_refl _⟩
  · rcases hold with ⟨r, hr, _⟩; exact ⟨st'.rank, by simp [hr], Nat.le_refl _⟩
  · exact hold
  · exact hold

private theorem envRankInv_setCtrl_skipOne {env : ExecEnv} {rs : RankState} {ptr0 : Nat}
    (h : EnvRankInv env rs ptr0) (ht : env.terminated = false) :
    EnvRankInv { env with ctrl := .skipOne } ⟨optNatMax rs.advRank? rs.nonAdvRank?, none⟩ ptr0 := by
  refine ⟨h.1, fun ht' => Bool.noConfusion (ht.symm.trans ht'), fun _ => ?_⟩
  have hold := h.2.2 ht
  cases hctrl : env.ctrl <;> rw [hctrl] at hold
  · rcases hold with ⟨r, hr, hle⟩; exact optNatMax_le_left hr hle
  · rcases hold with ⟨r, hr, hle⟩; exact optNatMax_le_right hr hle
  · rcases hold with ⟨r, hr, hle⟩; exact optNatMax_le_left hr hle
  · rcases hold with ⟨r, hr, hle⟩; exact optNatMax_le_right hr hle
  · rcases hold with ⟨r, hr, hle⟩; exact optNatMax_le_right hr hle
  · exact False.elim hold
  · exact False.elim hold

private theorem envRankInv_setCtrl_nonAdv {env : ExecEnv} {rs : RankState} {ptr0 : Nat}
    (h : EnvRankInv env rs ptr0) (ht : env.terminated = false)
    (ctrl' : StepCtrl) (hctrl' : ctrl' = .reconsume ∨ (∃ n, ctrl' = .rewindBufPlus1 n) ∨ ctrl' = .resetToStart) :
    EnvRankInv { env with ctrl := ctrl' } ⟨none, optNatMax rs.advRank? rs.nonAdvRank?⟩ ptr0 := by
  refine ⟨h.1, fun ht' => Bool.noConfusion (ht.symm.trans ht'), fun _ => ?_⟩
  have hold := h.2.2 ht
  have hgoal : ∃ r, optNatMax rs.advRank? rs.nonAdvRank? = some r ∧ env.st.state.rank ≤ r := by
    cases hctrl : env.ctrl <;> rw [hctrl] at hold
    · rcases hold with ⟨r, hr, hle⟩; exact optNatMax_le_left hr hle
    · rcases hold with ⟨r, hr, hle⟩; exact optNatMax_le_right hr hle
    · rcases hold with ⟨r, hr, hle⟩; exact optNatMax_le_left hr hle
    · rcases hold with ⟨r, hr, hle⟩; exact optNatMax_le_right hr hle
    · rcases hold with ⟨r, hr, hle⟩; exact optNatMax_le_right hr hle
    · exact False.elim hold
    · exact False.elim hold
  rcases hctrl' with rfl | ⟨n, rfl⟩ | rfl
  · exact hgoal
  · exact hgoal
  · exact hgoal

private theorem all_states_rank_ok : ∀ s0 : ParserState, checkStateRankOK s0 = true := by
  intro s0
  cases s0 <;> decide

mutual
private theorem execStmt_rank_inv (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (ov : Option ParserState) (env : ExecEnv) (rs : RankState) (ptr0 : Nat)
    (hinv : EnvRankInv env rs ptr0) (ht : env.terminated = false) (stmt : ParserStmt) :
    EnvRankInv (execStmt hostFn uts enc cs base ov env stmt) (checkStmtRank rs stmt) ptr0 := by
  cases stmt with
  | valError _ | clearBuffer | prependBufferStr _ | setFlagAtSignSeen _
  | setUrlSchemeFromBuffer | setUrlSchemeLit _ | setUrlHostEmpty
  | setUrlPathEmpty | setUrlPathOpaqueEmpty | appendEmptyToUrlPath
  | shortenUrlPath | setUrlQueryNull | setUrlQueryEmpty | setUrlFragmentEmpty
  | elideDefaultPortIfMatches | foldAtSignUserinfo | applyPathDelimAndAdvance
  | encodeAndAppendOpaquePathSpace | forceEncodingUTF8 | encodeAndAppendQueryFromBuffer
  | assert _ =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      exact hinv
  | setState st' =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      exact envRankInv_setState hinv ht _ rfl rfl rfl rfl
  | incPointer1 =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      exact envRankInv_setCtrl_skipOne hinv ht
  | decPointer1 =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      exact envRankInv_setCtrl_nonAdv hinv ht .reconsume (Or.inl rfl)
  | rewindPointerBufPlus1 =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      exact envRankInv_setCtrl_nonAdv hinv ht _ (Or.inr (Or.inl ⟨_, rfl⟩))
  | startOver =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      exact envRankInv_setCtrl_nonAdv hinv ht .resetToStart (Or.inr (Or.inr rfl))
  | ret =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      exact ⟨hinv.1, fun _ => Or.inl rfl, fun hf => Bool.noConfusion hf⟩
  | retFail =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      exact ⟨hinv.1, fun _ => Or.inr rfl, fun hf => Bool.noConfusion hf⟩
  | appendCLowerToBuffer | appendCToBuffer | updateInsideBracketsFromC
  | encodeAndAppendPathUnit | encodeAndAppendOpaquePathChar
  | appendCToBufferValidated | encodeAndAppendFragmentChar =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      cases cs[env.st.ptr]? <;> dsimp only <;> exact hinv
  | setUrlHostFromBase | setUrlPathFromBase | setUrlQueryFromBase =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      cases base <;> dsimp only <;> exact hinv
  | appendBasePath0ToUrlPath =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      repeat (first | split | exact hinv)
  | setUrlSchemeFromBase =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      cases base with
      | none => exact ⟨hinv.1, fun _ => Or.inr rfl, fun hf => Bool.noConfusion hf⟩
      | some _ => exact hinv
  | cloneBaseIntoUrl incl =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      cases base with
      | none => exact ⟨hinv.1, fun _ => Or.inr rfl, fun hf => Bool.noConfusion hf⟩
      | some _ => cases incl <;> exact hinv
  | parseHost isOp ns? lhEmpty =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      cases (hostFn uts (String.ofList env.st.buffer) (evalParserCond cs base ov env.st isOp)).value with
      | none =>
          cases ns? <;> exact ⟨hinv.1, fun _ => Or.inr rfl, fun hf => Bool.noConfusion hf⟩
      | some h =>
          cases ns? with
          | none =>
              dsimp only
              exact hinv
          | some ns =>
              dsimp only
              exact envRankInv_setState hinv ht _ rfl rfl rfl rfl
  | parsePortAndFinalize retOv =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      cases parsePortBuffer env.st.url.scheme env.st.buffer with
      | error _ => exact ⟨hinv.1, fun _ => Or.inr rfl, fun hf => Bool.noConfusion hf⟩
      | ok _ =>
          dsimp only
          by_cases hret : (retOv && ov.isSome) = true
          · simp only [hret, ↓reduceIte]
            exact ⟨hinv.1, fun _ => Or.inl rfl, fun hf => Bool.noConfusion hf⟩
          · simp only [hret, Bool.false_eq_true, ↓reduceIte]
            exact hinv
  | condChain arms fallback =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      have har := execArms_rank_inv hostFn uts enc cs base ov env rs ptr0 hinv ht arms
      have hfb := execStmts_rank_inv hostFn uts enc cs base ov env rs ptr0 hinv ht fallback
      cases hres : execCondArms hostFn uts enc cs base ov env arms with
      | mk matched env1 =>
          rw [hres] at har
          cases matched with
          | true =>
              simp only [↓reduceIte]
              exact envRankInv_merge_left (har rfl)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact envRankInv_merge_right hfb
  | inlineDecPtrAndThen stmts =>
      rw [execStmt.eq_def, checkStmtRank.eq_def]
      dsimp only
      have hinv1 := envRankInv_setCtrl_nonAdv hinv ht .reconsume (Or.inl rfl)
      exact execStmts_rank_inv hostFn uts enc cs base ov { env with ctrl := .reconsume }
        ⟨none, optNatMax rs.advRank? rs.nonAdvRank?⟩ ptr0 hinv1 ht stmts

private theorem execArms_rank_inv (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (ov : Option ParserState) (env : ExecEnv) (rs : RankState) (ptr0 : Nat)
    (hinv : EnvRankInv env rs ptr0) (ht : env.terminated = false)
    (arms : List (ParserCond × List ParserStmt)) :
    (let res := execCondArms hostFn uts enc cs base ov env arms
     res.1 = true → EnvRankInv res.2 (checkArmsRank rs arms) ptr0) := by
  cases arms with
  | nil =>
      rw [execCondArms.eq_def]
      dsimp only [checkArmsRank]
      intro h; cases h
  | cons arm rest =>
      rcases arm with ⟨cond, body⟩
      rw [execCondArms.eq_def, checkArmsRank.eq_def]
      dsimp only
      by_cases hcond : evalParserCond cs base ov env.st cond = true
      · simp only [hcond, ↓reduceIte]
        intro _
        exact envRankInv_merge_left (execStmts_rank_inv hostFn uts enc cs base ov env rs ptr0 hinv ht body)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        intro hm
        exact envRankInv_merge_right (execArms_rank_inv hostFn uts enc cs base ov env rs ptr0 hinv ht rest hm)

private theorem execStmts_rank_inv (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (ov : Option ParserState) (env : ExecEnv) (rs : RankState) (ptr0 : Nat)
    (hinv : EnvRankInv env rs ptr0) (ht : env.terminated = false)
    (stmts : List ParserStmt) :
    EnvRankInv (execStmts hostFn uts enc cs base ov env stmts) (checkStmtsRank rs stmts) ptr0 := by
  cases stmts with
  | nil =>
      rw [execStmts.eq_def, checkStmtsRank.eq_def]
      dsimp only
      exact hinv
  | cons stmt rest =>
      rw [execStmts.eq_def, checkStmtsRank.eq_def]
      dsimp only
      simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hstep := execStmt_rank_inv hostFn uts enc cs base ov env rs ptr0 hinv ht stmt
      by_cases hnone : ((checkStmtRank rs stmt).advRank?.isNone && (checkStmtRank rs stmt).nonAdvRank?.isNone) = true
      · simp only [hnone, ↓reduceIte]
        have hband := Bool.and_eq_true _ _ |>.mp hnone
        have hterm := envRankInv_terminated_of_none hstep hband.1 hband.2
        simp only [hterm, ↓reduceIte]
        exact hstep
      · have hnf : ((checkStmtRank rs stmt).advRank?.isNone && (checkStmtRank rs stmt).nonAdvRank?.isNone) = false :=
          Bool.eq_false_iff.mpr hnone
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        by_cases hterm : (execStmt hostFn uts enc cs base ov env stmt).terminated = true
        · simp only [hterm, ↓reduceIte]
          exact envRankInv_none_weaken hterm hstep
        · have htf : (execStmt hostFn uts enc cs base ov env stmt).terminated = false :=
            Bool.eq_false_iff.mpr hterm
          simp only [htf, Bool.false_eq_true, ↓reduceIte]
          exact execStmts_rank_inv hostFn uts enc cs base ov
            (execStmt hostFn uts enc cs base ov env stmt) (checkStmtRank rs stmt) ptr0 hstep htf rest
end

private theorem urlStepFull_next_decreases
    (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s s' : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  have hinit : EnvRankInv { st := s } ⟨some s.state.rank, none⟩ s.ptr :=
    ⟨rfl, fun h => Bool.noConfusion h, fun _ => ⟨s.state.rank, rfl, Nat.le_refl _⟩⟩
  have hinv := execStmts_rank_inv hostFn uts enc cs base stateOverride { st := s }
    ⟨some s.state.rank, none⟩ s.ptr hinit rfl (stateDef s.state).steps
  have hok := all_states_rank_ok s.state
  unfold checkStateRankOK at hok
  dsimp only at hok
  have hoks := Bool.and_eq_true _ _ |>.mp hok
  rw [urlStepFull] at hstep
  unfold finishUrlStep at hstep
  dsimp only at hstep
  generalize henv : execStmts hostFn uts enc cs base stateOverride { st := s } (stateDef s.state).steps = env at hinv hstep
  by_cases hterm : env.terminated = true
  · have hctrl := hinv.2.1 hterm
    rcases hctrl with hctrl | hctrl <;> (rw [hctrl] at hstep; dsimp only at hstep; cases hstep)
  · have htf : env.terminated = false := Bool.eq_false_iff.mpr hterm
    have hc := hinv.2.2 htf
    cases hctrl : env.ctrl <;> rw [hctrl] at hc hstep <;> dsimp only at hstep
    · rcases hc with ⟨r, hr, hle⟩
      have hadvOk : r ≤ s.state.rank := by
        have h1 := hoks.1
        rw [hr] at h1
        exact decide_eq_true_eq.mp h1
      split at hstep
      · next hlt =>
        cases hstep; dsimp only
        refine ⟨by omega, ?_⟩
        by_cases hltR : env.st.state.rank < s.state.rank
        · exact Or.inl hltR
        · exact Or.inr ⟨by omega, by omega⟩
      · cases hstep
    · rcases hc with ⟨r, hr, hle⟩
      have hnonAdvOk : r < s.state.rank := by
        have h2 := hoks.2
        rw [hr] at h2
        exact decide_eq_true_eq.mp h2
      cases hstep; dsimp only
      exact ⟨hptr, Or.inl (by omega)⟩
    · rcases hc with ⟨r, hr, hle⟩
      have hadvOk : r ≤ s.state.rank := by
        have h1 := hoks.1
        rw [hr] at h1
        exact decide_eq_true_eq.mp h1
      split at hstep
      · next hlt =>
        cases hstep; dsimp only
        refine ⟨by omega, ?_⟩
        by_cases hltR : env.st.state.rank < s.state.rank
        · exact Or.inl hltR
        · exact Or.inr ⟨by omega, by omega⟩
      · cases hstep
    · rcases hc with ⟨r, hr, hle⟩
      have hnonAdvOk : r < s.state.rank := by
        have h2 := hoks.2
        rw [hr] at h2
        exact decide_eq_true_eq.mp h2
      cases hstep; dsimp only
      exact ⟨by omega, Or.inl (by omega)⟩
    · rcases hc with ⟨r, hr, hle⟩
      have hnonAdvOk : r < s.state.rank := by
        have h2 := hoks.2
        rw [hr] at h2
        exact decide_eq_true_eq.mp h2
      cases hstep; dsimp only
      exact ⟨Nat.zero_le _, Or.inl (by omega)⟩
    · exact False.elim hc
    · exact False.elim hc

private theorem urlStep_next_decreases
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s s' : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hstep : urlStep hostFn uts enc cs base s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  unfold urlStep at hstep
  have hfull : urlStepFull none hostFn uts enc cs base s = .next s' := by
    cases h : urlStepFull none hostFn uts enc cs base s <;> simp_all [FullStepOutcome.toStepOutcome]
  exact urlStepFull_next_decreases none hostFn uts enc cs base s s' hptr hfull

/-! ## Execution Loops (`basicURLParserLoop` & `basicURLParserFullLoop`) -/

/-- Bounded execution loop of `basic URL parser`, terminating by `(s.state.rank, cs.length - s.ptr)`. -/
def basicURLParserLoop (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) : ParseOutcome URLRecord :=
  match hstep : urlStep hostFn uts enc cs base s with
  | .done u errs => { value := some u, errors := errs }
  | .fail errs => { value := none, errors := errs }
  | .next s' =>
      have hdec := urlStep_next_decreases hostFn uts enc cs base s s' hptr hstep
      basicURLParserLoop hostFn uts enc cs base s' hdec.1
termination_by (s.state.rank, cs.length - s.ptr)
decreasing_by
  rcases hdec.2 with hlt | ⟨heq, hrem⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]; exact Prod.Lex.right _ hrem

/-- Runs `basic URL parser` (`url/url.bs:2292–3156`) parameterized by `hostFn`, `uts`, and `enc`. -/
def basicURLParserWith (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord := none) :
    ParseOutcome URLRecord :=
  let (cs, preErrs) := preprocessInputList input.toList
  let init : URLMachineState := {
    url := {},
    state := .schemeStart,
    buffer := [],
    atSignSeen := false,
    insideBrackets := false,
    passwordTokenSeen := false,
    ptr := 0,
    errors := preErrs
  }
  basicURLParserLoop hostFn uts enc cs base init (Nat.zero_le _)

def basicURLParser_unmodified (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  basicURLParserWith hostParser_unmodified uts enc input base

def basicURLParser_patched (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  basicURLParserWith hostParser_patched uts enc input base

/-- Bounded execution loop of `basic URL parser` supporting `url` and `state override`,
    returning `(url, errors, failed)` where `url` retains all mutations up to termination. -/
def basicURLParserFullLoop (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) : URLRecord × List ValidationError × Bool :=
  match hstep : urlStepFull stateOverride hostFn uts enc cs base s with
  | .done u errs => (u, errs, false)
  | .fail u errs => (u, errs, true)
  | .next s' =>
      have hdec := urlStepFull_next_decreases stateOverride hostFn uts enc cs base s s' hptr hstep
      basicURLParserFullLoop stateOverride hostFn uts enc cs base s' hdec.1
termination_by (s.state.rank, cs.length - s.ptr)
decreasing_by
  rcases hdec.2 with hlt | ⟨heq, hrem⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]; exact Prod.Lex.right _ hrem

/-- Full WHATWG `basic URL parser` (`url/url.bs:2292–3156`) parameterized by `hostFn`,
    supporting optional `url` and `stateOverride`. Returns `(url, errors, failed)`. -/
def basicURLParserFullWith (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) (url : Option URLRecord := none)
    (stateOverride : Option ParserState := none) : URLRecord × List ValidationError × Bool :=
  let (cs, preErrs) := preprocessInputListWith url.isNone input.toList
  let init : URLMachineState := {
    url := url.getD {},
    state := stateOverride.getD .schemeStart,
    buffer := [],
    atSignSeen := false,
    insideBrackets := false,
    passwordTokenSeen := false,
    ptr := 0,
    errors := preErrs
  }
  basicURLParserFullLoop stateOverride hostFn uts enc cs base init (Nat.zero_le _)

/-- Patched full WHATWG `basic URL parser` (`url/url.bs:2292–3156`) using `hostParser_patched`. -/
def basicURLParserFull (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) (url : Option URLRecord := none)
    (stateOverride : Option ParserState := none) : URLRecord × List ValidationError × Bool :=
  basicURLParserFullWith hostParser_patched uts enc input base url stateOverride

private theorem fullLoop_done {stateOverride : Option ParserState}
    {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .done u errs) :
    basicURLParserFullLoop stateOverride hostFn uts enc cs base s hptr = (u, errs, false) := by
  rw [basicURLParserFullLoop.eq_def]; split <;> simp_all

private theorem fullLoop_fail {stateOverride : Option ParserState}
    {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .fail u errs) :
    basicURLParserFullLoop stateOverride hostFn uts enc cs base s hptr = (u, errs, true) := by
  rw [basicURLParserFullLoop.eq_def]; split <;> simp_all

private theorem fullLoop_next {stateOverride : Option ParserState}
    {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s s' : URLMachineState} {hptr : s.ptr ≤ cs.length}
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .next s') (hptr' : s'.ptr ≤ cs.length) :
    basicURLParserFullLoop stateOverride hostFn uts enc cs base s hptr =
      basicURLParserFullLoop stateOverride hostFn uts enc cs base s' hptr' := by
  rw [basicURLParserFullLoop.eq_def]; split <;> simp_all

private theorem loop_done_raw {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStep hostFn uts enc cs base s = .done u errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := some u, errors := errs } := by
  rw [basicURLParserLoop.eq_def]; split <;> simp_all

private theorem loop_fail_raw {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {errs : List ValidationError}
    (hstep : urlStep hostFn uts enc cs base s = .fail errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := none, errors := errs } := by
  rw [basicURLParserLoop.eq_def]; split <;> simp_all

private theorem loop_next_raw {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s s' : URLMachineState} {hptr : s.ptr ≤ cs.length}
    (hstep : urlStep hostFn uts enc cs base s = .next s') (hptr' : s'.ptr ≤ cs.length) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      basicURLParserLoop hostFn uts enc cs base s' hptr' := by
  rw [basicURLParserLoop.eq_def]; split <;> simp_all

private theorem basicURLParserFullLoop_none
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) :
    (let (res, errs, failed) := basicURLParserFullLoop none hostFn uts enc cs base s hptr
     ⟨if failed then none else some res, errs⟩) =
      basicURLParserLoop hostFn uts enc cs base s hptr := by
  cases h : urlStepFull none hostFn uts enc cs base s with
  | done u errs =>
      have hstep : urlStep hostFn uts enc cs base s = .done u errs := by
        simp [urlStep, h, FullStepOutcome.toStepOutcome]
      rw [fullLoop_done h, loop_done_raw hstep]
      rfl
  | fail u errs =>
      have hstep : urlStep hostFn uts enc cs base s = .fail errs := by
        simp [urlStep, h, FullStepOutcome.toStepOutcome]
      rw [fullLoop_fail h, loop_fail_raw hstep]
      rfl
  | next s' =>
      have hdec := urlStepFull_next_decreases none hostFn uts enc cs base s s' hptr h
      have hstep : urlStep hostFn uts enc cs base s = .next s' := by
        simp [urlStep, h, FullStepOutcome.toStepOutcome]
      rw [fullLoop_next h hdec.1, loop_next_raw hstep hdec.1]
      exact basicURLParserFullLoop_none hostFn uts enc cs base s' hdec.1
termination_by (s.state.rank, cs.length - s.ptr)
decreasing_by
  rcases hdec.2 with hlt | ⟨heq, hrem⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]; exact Prod.Lex.right _ hrem

/-- Exact equivalence when `url = none` and `stateOverride = none`:
    `basicURLParserFullWith` coincides with `basicURLParserWith`. -/
theorem basicURLParserFull_no_override
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord) :
    (let (res, errs, failed) := basicURLParserFullWith hostFn uts enc input base none none
     ⟨if failed then none else some res, errs⟩) =
      basicURLParserWith hostFn uts enc input base := by
  unfold basicURLParserFullWith basicURLParserWith preprocessInputList
  dsimp only [Option.isNone, Option.getD]
  let p := preprocessInputListWith true input.toList
  let init : URLMachineState := {
    url := {},
    state := .schemeStart,
    buffer := [],
    atSignSeen := false,
    insideBrackets := false,
    passwordTokenSeen := false,
    ptr := 0,
    errors := p.snd
  }
  exact basicURLParserFullLoop_none hostFn uts enc p.fst base init (Nat.zero_le _)

end URL
