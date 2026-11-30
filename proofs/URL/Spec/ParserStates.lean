import URL.Spec.HostParser

/-!
# Basic URL Parser State Machine (`URL/Spec/ParserStates.lean`)

Pure normative step-by-step formalization of WHATWG `basic URL parser` (`url.bs` lines 2292-3156),
covering input preprocessing, `PtrAction` pointer transitions, all 20 `<dd>` states, and all 19
`state override` branches. Termination proofs live in `URL/Spec/ParserTermination.lean` and loop
wrappers live in `URL/Spec/Parser.lean`.
-/

namespace URL

/-! ## Input Preprocessing & State-Machine Types (`url.bs` lines 2311-2345) -/

-- #region basic-url-parser-preamble
/-- `url.bs` lines 2312-2326: preprocess input with optional outer C0/space stripping
    (`url` not given), always checking/stripping ASCII tab/newline, collecting `invalid-URL-unit`. -/
def preprocessURLInputWith (stripOuterC0 : Bool) (rawInput : String) :
    List Char × List ValidationError :=
  let cs0 := rawInput.toList
  let (cs1, errs0) :=
    if stripOuterC0 then
      let e := if hasLeadingOrTrailingC0OrSpace cs0 then [.invalidURLUnit] else []
      (stripC0OrSpace cs0, e)
    else
      (cs0, [])
  let errs1 := if cs1.any isAsciiTabOrNewline then errs0 ++ [.invalidURLUnit] else errs0
  (removeAsciiTabOrNewline cs1, errs1)

/-- `url.bs` lines 2312-2326 when `url` is not given. -/
def preprocessURLInput (rawInput : String) : List Char × List ValidationError :=
  preprocessURLInputWith true rawInput

/-- All 21 states of `basic URL parser` (`url.bs` lines 2347-3152; including `hostname`). -/
inductive ParserState : Type
  | schemeStart
  | scheme
  | noScheme
  | specialRelativeOrAuthority
  | pathOrAuthority
  | relative
  | relativeSlash
  | specialAuthoritySlashes
  | specialAuthorityIgnoreSlashes
  | authority
  | host
  | hostname
  | port
  | file
  | fileSlash
  | fileHost
  | pathStart
  | path
  | opaquePath
  | query
  | fragment
  deriving DecidableEq, Repr

/-- Pointer action produced by one run of the state machine (`url.bs` step 9, lines 2341-2345). -/
inductive PtrAction : Type
  | advance
  | reconsume
  | skipOne
  | rewind (n : Nat)
  | resetToStart
  | fail
  | stop (failed : Bool)
  deriving DecidableEq, Repr

/-- Mutable state bundled across runs of `basic URL parser` (`url.bs` lines 2328-2340). -/
structure ParserMachineState where
  state : ParserState := .schemeStart
  ptr : Nat := 0
  url : URLRecord := {}
  buffer : String := ""
  atSignSeen : Bool := false
  insideBrackets : Bool := false
  passwordTokenSeen : Bool := false
  errs : List ValidationError := []
  deriving DecidableEq, Repr
-- #endregion basic-url-parser-preamble

namespace ParserState

/-- Strictly decreasing topological rank across all cross-state transitions
    (note `host.rank = hostname.rank = 9 > 5 = fileHost.rank`). -/
def rank : ParserState → Nat
  | .schemeStart => 19
  | .scheme => 18
  | .noScheme => 17
  | .specialRelativeOrAuthority => 16
  | .pathOrAuthority => 15
  | .relative => 14
  | .relativeSlash => 13
  | .specialAuthoritySlashes => 12
  | .specialAuthorityIgnoreSlashes => 11
  | .authority => 10
  | .host => 9
  | .hostname => 9
  | .port => 8
  | .file => 7
  | .fileSlash => 6
  | .fileHost => 5
  | .pathStart => 4
  | .path => 3
  | .opaquePath => 2
  | .query => 1
  | .fragment => 0

end ParserState

/-! ## Pure State-Step Helpers -/

/-- Shared `invalid-URL-unit` check for non-EOF code point `c` and `remaining`. -/
def checkURLUnit (c : Char) (remaining : List Char) : List ValidationError :=
  if c == '%' then
    match remaining with
    | h1 :: h2 :: _ => if isAsciiHexDigit h1 && isAsciiHexDigit h2 then [] else [.invalidURLUnit]
    | _ => [.invalidURLUnit]
  else if !isURLCodePoint c then [.invalidURLUnit]
  else []

/-- `url.bs` lines 2608-2623: split and percent-encode accumulated `userinfo` buffer. -/
def encodeUserinfoLoop (chars : List Char) (pwSeen : Bool) (u p : String) :
    Bool × String × String :=
  match chars with
  | [] => (pwSeen, u, p)
  | ch :: rest =>
    if ch == ':' && !pwSeen then
      encodeUserinfoLoop rest true u p
    else
      let enc := utf8PercentEncodeChar ch inUserinfoEncodeSet
      if pwSeen then encodeUserinfoLoop rest true u (p ++ enc)
      else encodeUserinfoLoop rest false (u ++ enc) p

/-- Append a segment to a non-opaque `URLRecord.path`. -/
def appendPathSegment (u : URLRecord) (seg : String) : URLRecord :=
  match u.path with
  | .segments segs => { u with path := .segments (segs ++ [seg]) }
  | .opaque _ => u

/-- Append a string chunk to an opaque `URLRecord.path`. -/
def appendOpaquePath (u : URLRecord) (s : String) : URLRecord :=
  match u.path with
  | .opaque p => { u with path := .opaque (p ++ s) }
  | .segments _ => u

/-- Append a string chunk to `URLRecord.query`. -/
def appendQuery (u : URLRecord) (s : String) : URLRecord :=
  { u with query := some (u.query.getD "" ++ s) }

/-- Append a string chunk to `URLRecord.fragment`. -/
def appendFragment (u : URLRecord) (s : String) : URLRecord :=
  { u with fragment := some (u.fragment.getD "" ++ s) }

/-- Check if a list of chars begins with `'/'`. -/
def startsWithSlash : List Char → Bool
  | '/' :: _ => true
  | _ => false

/-- Check if a list of chars begins with `"//"`. -/
def startsWithDoubleSlash : List Char → Bool
  | '/' :: '/' :: _ => true
  | _ => false

/-- Single-step progress condition guaranteeing well-founded termination. -/
def StepRankOK (s0 : ParserState) (res : ParserMachineState × PtrAction) : Prop :=
  match res.2 with
  | .advance => res.1.state.rank ≤ s0.rank
  | .reconsume => res.1.state.rank < s0.rank
  | .skipOne => res.1.state.rank < s0.rank
  | .rewind _ => res.1.state.rank < s0.rank
  | .resetToStart => res.1.state.rank < s0.rank
  | .fail => True
  | .stop _ => True

/-! ## Per-State Transition Functions (`url.bs` lines 2347-3152) -/

-- #region state-scheme-start
/-- `scheme start state` (`url.bs` lines 2347-2363). -/
def stepSchemeStart (c : Option Char) (st : ParserMachineState) : ParserMachineState × PtrAction :=
  match c with
  | some ch =>
    if isAsciiAlpha ch then
      ({ st with
          buffer := st.buffer ++ String.singleton (asciiLowerChar ch)
          state := .scheme }, .advance)
    else
      ({ st with state := .noScheme }, .reconsume)
  | none =>
    ({ st with state := .noScheme }, .reconsume)

/-- `scheme start state` with optional `state override` (`url.bs` lines 2354-2363). -/
def stepSchemeStartFull (stateOverride : Option ParserState) (c : Option Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  let res := stepSchemeStart c st
  if stateOverride.isSome && res.2 == .reconsume then (st, .fail) else res
-- #endregion state-scheme-start

-- #region state-scheme
/-- `scheme state` (`url.bs` lines 2365-2449). -/
def stepScheme (c : Option Char) (remaining : List Char) (base : Option URLRecord)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  match c with
  | some ch =>
    if isSchemeContChar ch then
      ({ st with buffer := st.buffer ++ String.singleton (asciiLowerChar ch) }, .advance)
    else if ch == ':' then
      let url1 := { st.url with scheme := st.buffer }
      if url1.scheme == "file" then
        let errs1 :=
          if !startsWithDoubleSlash remaining then
            st.errs ++ [.specialSchemeMissingFollowingSolidus]
          else st.errs
        ({ st with url := url1, buffer := "", state := .file, errs := errs1 }, .advance)
      else if url1.isSpecial && (match base with | some b => b.scheme == url1.scheme | none => false) then
        ({ st with url := url1, buffer := "", state := .specialRelativeOrAuthority }, .advance)
      else if url1.isSpecial then
        ({ st with url := url1, buffer := "", state := .specialAuthoritySlashes }, .advance)
      else if startsWithSlash remaining then
        ({ st with url := url1, buffer := "", state := .pathOrAuthority }, .skipOne)
      else
        ({ st with
            url := { url1 with path := .opaque "" }
            buffer := ""
            state := .opaquePath }, .advance)
    else
      ({ st with buffer := "", state := .noScheme }, .resetToStart)
  | none =>
    ({ st with buffer := "", state := .noScheme }, .resetToStart)

/-- `scheme state` with optional `state override` (`url.bs` lines 2376-2449). -/
def stepSchemeFull (stateOverride : Option ParserState) (c : Option Char)
    (remaining : List Char) (base : Option URLRecord)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if stateOverride.isNone then
    stepScheme c remaining base st
  else
    match c with
    | some ch =>
      if isSchemeContChar ch then
        stepScheme c remaining base st
      else if ch == ':' then
        let nextIsSpecial := isSpecialScheme st.buffer
        if (st.url.isSpecial && !nextIsSpecial) ||
           (!st.url.isSpecial && nextIsSpecial) ||
           ((st.url.includesCredentials || st.url.port.isSome) && st.buffer == "file") ||
           (st.url.scheme == "file" && st.url.host == some .empty) then
          (st, .stop false)
        else
          let url1 := { st.url with scheme := st.buffer }
          let url2 :=
            if defaultPort url1.scheme == url1.port then { url1 with port := none } else url1
          ({ st with url := url2, buffer := "" }, .stop false)
      else
        (st, .fail)
    | none =>
      (st, .fail)
-- #endregion state-scheme

-- #region state-no-scheme
/-- `no scheme state` (`url.bs` lines 2451-2473). -/
def stepNoScheme (c : Option Char) (base : Option URLRecord)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  match base with
  | none =>
    ({ st with errs := st.errs ++ [.missingSchemeNonRelativeURL] }, .fail)
  | some b =>
    if b.hasOpaquePath && c != some '#' then
      ({ st with errs := st.errs ++ [.missingSchemeNonRelativeURL] }, .fail)
    else if b.hasOpaquePath && c == some '#' then
      ({ st with
          url := { st.url with
            scheme := b.scheme
            path := b.path
            query := b.query
            fragment := some "" }
          state := .fragment }, .advance)
    else if b.scheme != "file" then
      ({ st with state := .relative }, .reconsume)
    else
      ({ st with state := .file }, .reconsume)
-- #endregion state-no-scheme

-- #region state-special-relative-or-authority
/-- `special relative or authority state` (`url.bs` lines 2475-2484). -/
def stepSpecialRelativeOrAuthority (c : Option Char) (remaining : List Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if c == some '/' && startsWithSlash remaining then
    ({ st with state := .specialAuthorityIgnoreSlashes }, .skipOne)
  else
    ({ st with
        errs := st.errs ++ [.specialSchemeMissingFollowingSolidus]
        state := .relative }, .reconsume)
-- #endregion state-special-relative-or-authority

-- #region state-path-or-authority
/-- `path or authority state` (`url.bs` lines 2486-2493). -/
def stepPathOrAuthority (c : Option Char) (st : ParserMachineState) :
    ParserMachineState × PtrAction :=
  if c == some '/' then
    ({ st with state := .authority }, .advance)
  else
    ({ st with state := .path }, .reconsume)
-- #endregion state-path-or-authority

-- #region state-relative
/-- `relative state` (`url.bs` lines 2495-2542). -/
def stepRelative (c : Option Char) (base : Option URLRecord)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  match base with
  | none =>
    ({ st with errs := st.errs ++ [.missingSchemeNonRelativeURL] }, .fail)
  | some b =>
    let url1 := { st.url with scheme := b.scheme }
    if c == some '/' then
      ({ st with url := url1, state := .relativeSlash }, .advance)
    else if url1.isSpecial && c == some '\\' then
      ({ st with
          url := url1
          errs := st.errs ++ [.invalidReverseSolidus]
          state := .relativeSlash }, .advance)
    else
      let url2 := { url1 with
        username := b.username
        password := b.password
        host := b.host
        port := b.port
        path := b.path
        query := b.query }
      if c == some '?' then
        ({ st with url := { url2 with query := some "" }, state := .query }, .advance)
      else if c == some '#' then
        ({ st with url := { url2 with fragment := some "" }, state := .fragment }, .advance)
      else if c.isSome then
        ({ st with
            url := ({ url2 with query := none }).shortenPath
            state := .path }, .reconsume)
      else
        ({ st with url := url2 }, .advance)
-- #endregion state-relative

-- #region state-relative-slash
/-- `relative slash state` (`url.bs` lines 2544-2570). -/
def stepRelativeSlash (c : Option Char) (base : Option URLRecord)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if st.url.isSpecial && (c == some '/' || c == some '\\') then
    let errs1 := if c == some '\\' then st.errs ++ [.invalidReverseSolidus] else st.errs
    ({ st with state := .specialAuthorityIgnoreSlashes, errs := errs1 }, .advance)
  else if c == some '/' then
    ({ st with state := .authority }, .advance)
  else
    match base with
    | none =>
      ({ st with errs := st.errs ++ [.missingSchemeNonRelativeURL] }, .fail)
    | some b =>
      ({ st with
          url := { st.url with
            username := b.username
            password := b.password
            host := b.host
            port := b.port }
          state := .path }, .reconsume)
-- #endregion state-relative-slash

-- #region state-special-authority-slashes
/-- `special authority slashes state` (`url.bs` lines 2572-2582). -/
def stepSpecialAuthoritySlashes (c : Option Char) (remaining : List Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if c == some '/' && startsWithSlash remaining then
    ({ st with state := .specialAuthorityIgnoreSlashes }, .skipOne)
  else
    ({ st with
        errs := st.errs ++ [.specialSchemeMissingFollowingSolidus]
        state := .specialAuthorityIgnoreSlashes }, .reconsume)
-- #endregion state-special-authority-slashes

-- #region state-special-authority-ignore-slashes
/-- `special authority ignore slashes state` (`url.bs` lines 2584-2591). -/
def stepSpecialAuthorityIgnoreSlashes (c : Option Char) (st : ParserMachineState) :
    ParserMachineState × PtrAction :=
  if c != some '/' && c != some '\\' then
    ({ st with state := .authority }, .reconsume)
  else
    ({ st with errs := st.errs ++ [.specialSchemeMissingFollowingSolidus] }, .advance)
-- #endregion state-special-authority-ignore-slashes

-- #region state-authority
/-- `authority state` (`url.bs` lines 2593-2651). -/
def stepAuthority (c : Option Char) (st : ParserMachineState) :
    ParserMachineState × PtrAction :=
  if c == some '@' then
    let errs1 := st.errs ++ [.invalidCredentials]
    let bufChars := if st.atSignSeen then "%40".toList ++ st.buffer.toList else st.buffer.toList
    let (pwSeen', u', p') :=
      encodeUserinfoLoop bufChars st.passwordTokenSeen st.url.username st.url.password
    ({ st with
        url := { st.url with username := u', password := p' }
        buffer := ""
        atSignSeen := true
        passwordTokenSeen := pwSeen'
        errs := errs1 }, .advance)
  else if c == none || c == some '/' || c == some '?' || c == some '#' ||
      (st.url.isSpecial && c == some '\\') then
    if st.atSignSeen && st.buffer == "" then
      ({ st with errs := st.errs ++ [.hostMissing] }, .fail)
    else
      let rewindLen := st.buffer.toList.length
      ({ st with buffer := "", state := .host }, .rewind rewindLen)
  else
    match c with
    | some ch => ({ st with buffer := st.buffer ++ String.singleton ch }, .advance)
    | none => (st, .advance)
-- #endregion state-authority

-- #region state-host
/-- `host state` / `hostname state` (`url.bs` lines 2653-2726). -/
def stepHost (u : UTS46) (checkInputForIPv4 : Bool) (c : Option Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if c == some ':' && !st.insideBrackets then
    if st.buffer == "" then
      ({ st with errs := st.errs ++ [.hostMissing] }, .fail)
    else
      match hostParserCore u checkInputForIPv4 st.buffer (!st.url.isSpecial) with
      | .error hErrs => ({ st with errs := st.errs ++ hErrs }, .fail)
      | .ok (h, hErrs) =>
        ({ st with
            url := { st.url with host := some h }
            buffer := ""
            state := .port
            errs := st.errs ++ hErrs }, .advance)
  else if c == none || c == some '/' || c == some '?' || c == some '#' ||
      (st.url.isSpecial && c == some '\\') then
    if st.url.isSpecial && st.buffer == "" then
      ({ st with errs := st.errs ++ [.hostMissing] }, .fail)
    else
      match hostParserCore u checkInputForIPv4 st.buffer (!st.url.isSpecial) with
      | .error hErrs => ({ st with errs := st.errs ++ hErrs }, .fail)
      | .ok (h, hErrs) =>
        ({ st with
            url := { st.url with host := some h }
            buffer := ""
            state := .pathStart
            errs := st.errs ++ hErrs }, .reconsume)
  else
    match c with
    | some ch =>
      let inside' :=
        if ch == '[' then true
        else if ch == ']' then false
        else st.insideBrackets
      ({ st with
          buffer := st.buffer ++ String.singleton ch
          insideBrackets := inside' }, .advance)
    | none => (st, .advance)

/-- `host state` / `hostname state` with optional `state override` (`url.bs` lines 2657-2714). -/
def stepHostFull (u : UTS46) (checkInputForIPv4 : Bool)
    (stateOverride : Option ParserState) (c : Option Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if stateOverride.isNone then
    stepHost u checkInputForIPv4 c st
  else if st.url.scheme == "file" then
    ({ st with state := .fileHost }, .reconsume)
  else if c == some ':' && !st.insideBrackets then
    if st.buffer == "" then
      ({ st with errs := st.errs ++ [.hostMissing] }, .fail)
    else if stateOverride == some .hostname then
      (st, .fail)
    else
      stepHost u checkInputForIPv4 c st
  else if c == none || c == some '/' || c == some '?' || c == some '#' ||
      (st.url.isSpecial && c == some '\\') then
    if st.url.isSpecial && st.buffer == "" then
      ({ st with errs := st.errs ++ [.hostMissing] }, .fail)
    else if st.buffer == "" && (st.url.includesCredentials || st.url.port.isSome) then
      (st, .fail)
    else
      let (st', act) := stepHost u checkInputForIPv4 c st
      match act with
      | .reconsume => (st', .stop false)
      | _ => (st', act)
  else
    stepHost u checkInputForIPv4 c st
-- #endregion state-host

-- #region state-port
/-- `port state` (`url.bs` lines 2728-2773). -/
def stepPort (c : Option Char) (st : ParserMachineState) : ParserMachineState × PtrAction :=
  let finishPort :=
    if st.buffer != "" then
      let portVal := parseDecimalDigits st.buffer.toList
      if portVal ≥ 65536 then
        ({ st with errs := st.errs ++ [.portOutOfRange] }, .fail)
      else
        let newPort := if defaultPort st.url.scheme == some portVal then none else some portVal
        ({ st with
            url := { st.url with port := newPort }
            buffer := ""
            state := .pathStart }, .reconsume)
    else
      ({ st with state := .pathStart }, .reconsume)
  match c with
  | some ch =>
    if isAsciiDigit ch then
      ({ st with buffer := st.buffer ++ String.singleton ch }, .advance)
    else if ch == '/' || ch == '?' || ch == '#' || (st.url.isSpecial && ch == '\\') then
      finishPort
    else
      ({ st with errs := st.errs ++ [.portInvalid] }, .fail)
  | none =>
    finishPort

/-- Shared `port state` finalizer when `state override` is given (`url.bs` lines 2739-2767). -/
def finishPortOverride (st : ParserMachineState) : ParserMachineState × PtrAction :=
  let (st', act) := stepPort none st
  match act with
  | .reconsume => if st.buffer != "" then (st', .stop false) else (st', .fail)
  | _ => (st', act)

/-- `port state` with optional `state override` (`url.bs` lines 2739-2773). -/
def stepPortFull (stateOverride : Option ParserState) (c : Option Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if stateOverride.isNone then
    stepPort c st
  else
    match c with
    | some ch =>
      if isAsciiDigit ch then
        stepPort c st
      else
        finishPortOverride st
    | none =>
      finishPortOverride st
-- #endregion state-port

-- #region state-file
/-- `file state` (`url.bs` lines 2775-2836). -/
def stepFile (c : Option Char) (tailFromPtr : List Char) (base : Option URLRecord)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  let url1 := { st.url with scheme := "file", host := some .empty }
  if c == some '/' || c == some '\\' then
    let errs1 := if c == some '\\' then st.errs ++ [.invalidReverseSolidus] else st.errs
    ({ st with url := url1, state := .fileSlash, errs := errs1 }, .advance)
  else
    match base with
    | some b =>
      if b.scheme == "file" then
        let url2 := { url1 with host := b.host, path := b.path, query := b.query }
        if c == some '?' then
          ({ st with url := { url2 with query := some "" }, state := .query }, .advance)
        else if c == some '#' then
          ({ st with url := { url2 with fragment := some "" }, state := .fragment }, .advance)
        else if c.isSome then
          let url3 := { url2 with query := none }
          if !startsWithWindowsDriveLetterChars tailFromPtr then
            ({ st with url := url3.shortenPath, state := .path }, .reconsume)
          else
            ({ st with
                url := { url3 with path := .segments [] }
                state := .path
                errs := st.errs ++ [.fileInvalidWindowsDriveLetter] }, .reconsume)
        else
          ({ st with url := url2 }, .advance)
      else
        ({ st with url := url1, state := .path }, .reconsume)
    | none =>
      ({ st with url := url1, state := .path }, .reconsume)
-- #endregion state-file

-- #region state-file-slash
/-- `file slash state` (`url.bs` lines 2838-2875). -/
def stepFileSlash (c : Option Char) (tailFromPtr : List Char) (base : Option URLRecord)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if c == some '/' || c == some '\\' then
    let errs1 := if c == some '\\' then st.errs ++ [.invalidReverseSolidus] else st.errs
    ({ st with state := .fileHost, errs := errs1 }, .advance)
  else
    let url1 :=
      match base with
      | some b =>
        if b.scheme == "file" then
          let driveAppend :=
            if !startsWithWindowsDriveLetterChars tailFromPtr then
              match b.pathList.head? with
              | some h0 => if isNormalizedWindowsDriveLetter h0 then [h0] else []
              | none => []
            else []
          { st.url with
              host := b.host
              path := match st.url.path with
                | .segments segs => .segments (segs ++ driveAppend)
                | .opaque _ => st.url.path }
        else st.url
      | none => st.url
    ({ st with url := url1, state := .path }, .reconsume)
-- #endregion state-file-slash

-- #region state-file-host
/-- `file host state` (`url.bs` lines 2877-2926). -/
def stepFileHost (u : UTS46) (checkInputForIPv4 : Bool) (c : Option Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if c == none || c == some '/' || c == some '\\' || c == some '?' || c == some '#' then
    if isWindowsDriveLetter st.buffer then
      ({ st with
          errs := st.errs ++ [.fileInvalidWindowsDriveLetterHost]
          state := .path }, .reconsume)
    else if st.buffer == "" then
      ({ st with url := { st.url with host := some .empty }, state := .pathStart }, .reconsume)
    else
      match hostParserCore u checkInputForIPv4 st.buffer false with
      | .error hErrs => ({ st with errs := st.errs ++ hErrs }, .fail)
      | .ok (h, hErrs) =>
        let h' := match h with | .domain "localhost" => .empty | _ => h
        ({ st with
            url := { st.url with host := some h' }
            buffer := ""
            state := .pathStart
            errs := st.errs ++ hErrs }, .reconsume)
  else
    match c with
    | some ch => ({ st with buffer := st.buffer ++ String.singleton ch }, .advance)
    | none => (st, .advance)

/-- `file host state` with optional `state override` (`url.bs` lines 2886-2923). -/
def stepFileHostFull (u : UTS46) (checkInputForIPv4 : Bool)
    (stateOverride : Option ParserState) (c : Option Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if stateOverride.isNone then
    stepFileHost u checkInputForIPv4 c st
  else if c == none || c == some '/' || c == some '\\' || c == some '?' || c == some '#' then
    if st.buffer == "" then
      ({ st with url := { st.url with host := some .empty } }, .stop false)
    else
      match hostParserCore u checkInputForIPv4 st.buffer false with
      | .error hErrs => ({ st with errs := st.errs ++ hErrs }, .fail)
      | .ok (h, hErrs) =>
        let h' := match h with | .domain "localhost" => .empty | _ => h
        ({ st with
            url := { st.url with host := some h' }
            buffer := ""
            errs := st.errs ++ hErrs }, .stop false)
  else
    stepFileHost u checkInputForIPv4 c st
-- #endregion state-file-host

-- #region state-path-start
/-- `path start state` (`url.bs` lines 2928-2963). -/
def stepPathStart (c : Option Char) (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if st.url.isSpecial then
    let errs1 := if c == some '\\' then st.errs ++ [.invalidReverseSolidus] else st.errs
    if c == some '/' || c == some '\\' then
      ({ st with state := .path, errs := errs1 }, .advance)
    else
      ({ st with state := .path, errs := errs1 }, .reconsume)
  else if c == some '?' then
    ({ st with url := { st.url with query := some "" }, state := .query }, .advance)
  else if c == some '#' then
    ({ st with url := { st.url with fragment := some "" }, state := .fragment }, .advance)
  else if c.isSome then
    if c == some '/' then
      ({ st with state := .path }, .advance)
    else
      ({ st with state := .path }, .reconsume)
  else
    (st, .advance)

/-- `path start state` with optional `state override` (`url.bs` lines 2943-2963). -/
def stepPathStartFull (stateOverride : Option ParserState) (c : Option Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if stateOverride.isNone || st.url.isSpecial then
    stepPathStart c st
  else
    match c with
    | some ch =>
      if ch == '/' then
        ({ st with state := .path }, .advance)
      else
        ({ st with state := .path }, .reconsume)
    | none =>
      if st.url.host.isNone then
        ({ st with url := appendPathSegment st.url "" }, .advance)
      else
        (st, .advance)
-- #endregion state-path-start

-- #region state-path
/-- `path state` (`url.bs` lines 2965-3039). -/
def stepPath (c : Option Char) (remaining : List Char) (st : ParserMachineState) :
    ParserMachineState × PtrAction :=
  if c == none || c == some '/' || (st.url.isSpecial && c == some '\\') ||
      c == some '?' || c == some '#' then
    let errs1 :=
      if st.url.isSpecial && c == some '\\' then st.errs ++ [.invalidReverseSolidus]
      else st.errs
    let isSlashOrBS := c == some '/' || (st.url.isSpecial && c == some '\\')
    let url1 :=
      if isDoubleDotSegment st.buffer then
        let uShort := st.url.shortenPath
        if !isSlashOrBS then appendPathSegment uShort "" else uShort
      else if isSingleDotSegment st.buffer && !isSlashOrBS then
        appendPathSegment st.url ""
      else if !isSingleDotSegment st.buffer then
        let seg :=
          if st.url.scheme == "file" && st.url.pathList.isEmpty && isWindowsDriveLetter st.buffer then
            normalizeWindowsDriveLetter st.buffer
          else st.buffer
        appendPathSegment st.url seg
      else
        st.url
    if c == some '?' then
      ({ st with
          url := { url1 with query := some "" }
          buffer := ""
          state := .query
          errs := errs1 }, .advance)
    else if c == some '#' then
      ({ st with
          url := { url1 with fragment := some "" }
          buffer := ""
          state := .fragment
          errs := errs1 }, .advance)
    else
      ({ st with url := url1, buffer := "", errs := errs1 }, .advance)
  else
    match c with
    | some ch =>
      let errs1 := st.errs ++ checkURLUnit ch remaining
      ({ st with
          buffer := st.buffer ++ utf8PercentEncodeChar ch inPathEncodeSet
          errs := errs1 }, .advance)
    | none => (st, .advance)

/-- `path state` with optional `state override` (`url.bs` lines 2974-3039). -/
def stepPathFull (stateOverride : Option ParserState) (c : Option Char)
    (remaining : List Char) (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if stateOverride.isSome && (c == some '?' || c == some '#') then
    match c with
    | some ch =>
      let errs1 := st.errs ++ checkURLUnit ch remaining
      ({ st with
          buffer := st.buffer ++ utf8PercentEncodeChar ch inPathEncodeSet
          errs := errs1 }, .advance)
    | none => (st, .advance)
  else
    stepPath c remaining st
-- #endregion state-path

-- #region state-opaque-path
/-- `opaque path state` (`url.bs` lines 3041-3076). -/
def stepOpaquePath (c : Option Char) (remaining : List Char) (st : ParserMachineState) :
    ParserMachineState × PtrAction :=
  if c == some '?' then
    ({ st with url := { st.url with query := some "" }, state := .query }, .advance)
  else if c == some '#' then
    ({ st with url := { st.url with fragment := some "" }, state := .fragment }, .advance)
  else if c == some ' ' then
    let errs1 := st.errs ++ [.invalidURLUnit]
    let add :=
      match remaining.head? with
      | some '?' => "%20"
      | some '#' => "%20"
      | _ => " "
    ({ st with url := appendOpaquePath st.url add, errs := errs1 }, .advance)
  else
    match c with
    | some ch =>
      let errs1 := st.errs ++ checkURLUnit ch remaining
      ({ st with
          url := appendOpaquePath st.url (utf8PercentEncodeChar ch inC0ControlEncodeSet)
          errs := errs1 }, .advance)
    | none => (st, .advance)
-- #endregion state-opaque-path

-- #region state-query
/-- `query state` (`url.bs` lines 3078-3132). -/
def stepQuery (q : QueryEncoder) (c : Option Char) (remaining : List Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if c == some '#' || c == none then
    let enc := q.encodeQuery st.url.isSpecial st.buffer
    let url1 := appendQuery st.url enc
    if c == some '#' then
      ({ st with
          url := { url1 with fragment := some "" }
          buffer := ""
          state := .fragment }, .advance)
    else
      ({ st with url := url1, buffer := "" }, .advance)
  else
    match c with
    | some ch =>
      let errs1 := st.errs ++ checkURLUnit ch remaining
      ({ st with buffer := st.buffer ++ String.singleton ch, errs := errs1 }, .advance)
    | none => (st, .advance)

/-- `query state` with optional `state override` (`url.bs` lines 3096-3132). -/
def stepQueryFull (q : QueryEncoder) (stateOverride : Option ParserState)
    (c : Option Char) (remaining : List Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  if stateOverride.isSome && c == some '#' then
    let errs1 := st.errs ++ checkURLUnit '#' remaining
    ({ st with buffer := st.buffer ++ "#", errs := errs1 }, .advance)
  else
    stepQuery q c remaining st
-- #endregion state-query

-- #region state-fragment
/-- `fragment state` (`url.bs` lines 3134-3151). -/
def stepFragment (c : Option Char) (remaining : List Char)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  match c with
  | some ch =>
    let errs1 := st.errs ++ checkURLUnit ch remaining
    ({ st with
        url := appendFragment st.url (utf8PercentEncodeChar ch inFragmentEncodeSet)
        errs := errs1 }, .advance)
  | none => (st, .advance)
-- #endregion state-fragment

/-! ## Unified State Dispatch -/

/-- Unified dispatch for a single state-machine step (no `state override`). -/
def parserStep (u : UTS46) (q : QueryEncoder) (checkInputForIPv4 : Bool)
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState) :
    ParserMachineState × PtrAction :=
  let c := cs[st.ptr]?
  let remaining := cs.drop (st.ptr + 1)
  match st.state with
  | .schemeStart => stepSchemeStart c st
  | .scheme => stepScheme c remaining base st
  | .noScheme => stepNoScheme c base st
  | .specialRelativeOrAuthority => stepSpecialRelativeOrAuthority c remaining st
  | .pathOrAuthority => stepPathOrAuthority c st
  | .relative => stepRelative c base st
  | .relativeSlash => stepRelativeSlash c base st
  | .specialAuthoritySlashes => stepSpecialAuthoritySlashes c remaining st
  | .specialAuthorityIgnoreSlashes => stepSpecialAuthorityIgnoreSlashes c st
  | .authority => stepAuthority c st
  | .host | .hostname => stepHost u checkInputForIPv4 c st
  | .port => stepPort c st
  | .file => stepFile c (cs.drop st.ptr) base st
  | .fileSlash => stepFileSlash c (cs.drop st.ptr) base st
  | .fileHost => stepFileHost u checkInputForIPv4 c st
  | .pathStart => stepPathStart c st
  | .path => stepPath c remaining st
  | .opaquePath => stepOpaquePath c remaining st
  | .query => stepQuery q c remaining st
  | .fragment => stepFragment c remaining st

/-- Unified dispatch for a single full state-machine step with optional `state override`. -/
def parserStepFull (u : UTS46) (q : QueryEncoder) (checkInputForIPv4 : Bool)
    (cs : List Char) (base : Option URLRecord) (stateOverride : Option ParserState)
    (st : ParserMachineState) : ParserMachineState × PtrAction :=
  let c := cs[st.ptr]?
  let remaining := cs.drop (st.ptr + 1)
  match st.state with
  | .schemeStart => stepSchemeStartFull stateOverride c st
  | .scheme => stepSchemeFull stateOverride c remaining base st
  | .noScheme => stepNoScheme c base st
  | .specialRelativeOrAuthority => stepSpecialRelativeOrAuthority c remaining st
  | .pathOrAuthority => stepPathOrAuthority c st
  | .relative => stepRelative c base st
  | .relativeSlash => stepRelativeSlash c base st
  | .specialAuthoritySlashes => stepSpecialAuthoritySlashes c remaining st
  | .specialAuthorityIgnoreSlashes => stepSpecialAuthorityIgnoreSlashes c st
  | .authority => stepAuthority c st
  | .host | .hostname => stepHostFull u checkInputForIPv4 stateOverride c st
  | .port => stepPortFull stateOverride c st
  | .file => stepFile c (cs.drop st.ptr) base st
  | .fileSlash => stepFileSlash c (cs.drop st.ptr) base st
  | .fileHost => stepFileHostFull u checkInputForIPv4 stateOverride c st
  | .pathStart => stepPathStartFull stateOverride c st
  | .path => stepPathFull stateOverride c remaining st
  | .opaquePath => stepOpaquePath c remaining st
  | .query => stepQueryFull q stateOverride c remaining st
  | .fragment => stepFragment c remaining st

end URL
