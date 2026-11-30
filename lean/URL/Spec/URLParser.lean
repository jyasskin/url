import URL.Spec.URLGrammar
import URL.Spec.Dialect

/-!
Normative specification for:
- `basic URL parser` (`#concept-basic-url-parser`, all 20 states + all 19 `state override` branches)
- `set the username` (`#set-the-username`) and `set the password` (`#set-the-password`)
- `URL` attribute setters (`#urlutils-members`)
-/

namespace URL.Spec

/-! ## Basic URL Parser States (`#basic-url-parser`) -/

-- #region scheme-start-state
/-- `scheme start state` (`#scheme-start-state`). -/
def schemeStartState (c : Option Char) (stateOverride : Option ParserState) : StepM Unit := do
  match c with
  | some ch =>
      if isASCIIAlpha ch then
        appendBuffer (asciiLowerChar ch)
        transitionTo .scheme
      else if stateOverride.isNone then
        reconsumeIn .noScheme
      else
        fail
  | none =>
      if stateOverride.isNone then
        reconsumeIn .noScheme
      else
        fail
-- #endregion scheme-start-state

-- #region scheme-state
/-- `scheme state` (`#scheme-state`). -/
def schemeState (c : Option Char) (remaining : List Char) (base : Option URLRecord)
    (stateOverride : Option ParserState) : StepM Unit := do
  match c with
  | some ch =>
      if isSchemeContChar ch then
        appendBuffer (asciiLowerChar ch)
        stay
      else if ch == ':' then
        let schemeStr ← getBufferString
        if stateOverride.isSome then
          let url ← getURL
          if (url.isSpecial && !isSpecialScheme schemeStr) ||
             (!url.isSpecial && isSpecialScheme schemeStr) ||
             ((url.includesCredentials || url.port.isSome) && schemeStr == "file") ||
             (url.scheme == "file" && url.host == some .empty) then
            finish
          setScheme schemeStr
          if defaultPort schemeStr == url.port then
            setPort none
          finish
        setScheme schemeStr
        clearBuffer
        let url ← getURL
        if url.scheme == "file" then
          if !remainingStartsWithDoubleSlash remaining then
            validationError .specialSchemeMissingFollowingSolidus
          transitionTo .file
        else if url.isSpecial then
          match base with
          | some b =>
              if b.scheme == url.scheme then
                transitionTo .specialRelativeOrAuthority
              else
                transitionTo .specialAuthoritySlashes
          | none => transitionTo .specialAuthoritySlashes
        else if remainingStartsWith '/' remaining then
          skipOneTo .pathOrAuthority
        else
          setOpaquePath ""
          transitionTo .opaquePath
      else if stateOverride.isNone then
        clearBuffer
        startOverIn .noScheme
      else
        fail
  | none =>
      if stateOverride.isNone then
        clearBuffer
        startOverIn .noScheme
      else
        fail
-- #endregion scheme-state

-- #region no-scheme-state
/-- `no scheme state` (`#no-scheme-state`). -/
def noSchemeState (c : Option Char) (base : Option URLRecord) : StepM Unit := do
  match base with
  | none =>
      validationError .missingSchemeNonRelativeURL
      fail
  | some b =>
      if b.opaquePath then
        if c == some '#' then
          setURL { scheme := b.scheme, path := b.path, query := b.query, fragment := some "" }
          transitionTo .fragment
        else
          validationError .missingSchemeNonRelativeURL
          fail
      else if b.scheme != "file" then
        reconsumeIn .relative
      else
        reconsumeIn .file
-- #endregion no-scheme-state

-- #region special-relative-or-authority-state
/-- `special relative or authority state` (`#special-relative-or-authority-state`). -/
def specialRelativeOrAuthorityState (c : Option Char) (remaining : List Char) : StepM Unit := do
  if c == some '/' && remainingStartsWith '/' remaining then
    skipOneTo .specialAuthorityIgnoreSlashes
  else
    validationError .specialSchemeMissingFollowingSolidus
    reconsumeIn .relative
-- #endregion special-relative-or-authority-state

-- #region path-or-authority-state
/-- `path or authority state` (`#path-or-authority-state`). -/
def pathOrAuthorityState (c : Option Char) : StepM Unit := do
  if c == some '/' then
    transitionTo .authority
  else
    reconsumeIn .path
-- #endregion path-or-authority-state

-- #region relative-state
/-- `relative state` (`#relative-state`). -/
def relativeState (c : Option Char) (base : Option URLRecord) : StepM Unit := do
  match base with
  | none => fail
  | some b =>
      setScheme b.scheme
      let url ← getURL
      if c == some '/' then
        transitionTo .relativeSlash
      else if url.isSpecial && c == some '\\' then
        validationError .invalidReverseSolidus
        transitionTo .relativeSlash
      else
        copyAuthorityPathQueryFrom b
        if c == some '?' then
          setQuery (some "")
          transitionTo .query
        else if c == some '#' then
          setFragment (some "")
          transitionTo .fragment
        else if c.isSome then
          setQuery none
          shortenURLPath
          reconsumeIn .path
        else
          finish
-- #endregion relative-state

-- #region relative-slash-state
/-- `relative slash state` (`#relative-slash-state`). -/
def relativeSlashState (c : Option Char) (base : Option URLRecord) : StepM Unit := do
  let url ← getURL
  if url.isSpecial && (c == some '/' || c == some '\\') then
    if c == some '\\' then
      validationError .invalidReverseSolidus
    transitionTo .specialAuthorityIgnoreSlashes
  else if c == some '/' then
    transitionTo .authority
  else
    match base with
    | none => fail
    | some b =>
        copyAuthorityFrom b
        reconsumeIn .path
-- #endregion relative-slash-state

-- #region special-authority-slashes-state
/-- `special authority slashes state` (`#special-authority-slashes-state`). -/
def specialAuthoritySlashesState (c : Option Char) (remaining : List Char) : StepM Unit := do
  if c == some '/' && remainingStartsWith '/' remaining then
    skipOneTo .specialAuthorityIgnoreSlashes
  else
    validationError .specialSchemeMissingFollowingSolidus
    reconsumeIn .specialAuthorityIgnoreSlashes
-- #endregion special-authority-slashes-state

-- #region special-authority-ignore-slashes-state
/-- `special authority ignore slashes state` (`#special-authority-ignore-slashes-state`). -/
def specialAuthorityIgnoreSlashesState (c : Option Char) : StepM Unit := do
  if c != some '/' && c != some '\\' then
    reconsumeIn .authority
  else
    validationError .specialSchemeMissingFollowingSolidus
    stay
-- #endregion special-authority-ignore-slashes-state

def foldUserinfoBuffer (atSignSeen passwordTokenSeen : Bool) (username password : String)
    (buf : List Char) : Bool × String × String :=
  let raw := if atSignSeen then ['%', '4', '0'] ++ buf else buf
  raw.foldl
    (fun (pwdSeen, u, p) cp =>
      if cp == ':' && !pwdSeen then
        (true, u, p)
      else
        let enc := utf8PercentEncodeChar cp inUserinfoEncodeSet
        if pwdSeen then (true, u, p ++ enc) else (false, u ++ enc, p))
    (passwordTokenSeen, username, password)

-- #region authority-state
/-- `authority state` (`#authority-state`). -/
def authorityState (c : Option Char) : StepM Unit := do
  let url ← getURL
  let buf ← getBuffer
  if c == some '@' then
    validationError .invalidCredentials
    let (pwdSeen', u', p') :=
      foldUserinfoBuffer (← getAtSignSeen) (← getPasswordTokenSeen) url.username url.password buf
    setAtSignSeen true
    setPasswordTokenSeen pwdSeen'
    modifyURL fun u => { u with username := u', password := p' }
    clearBuffer
    stay
  else if c == none || c == some '/' || c == some '?' || c == some '#' ||
      (url.isSpecial && c == some '\\') then
    if (← getAtSignSeen) && buf.isEmpty then
      validationError .hostMissing
      fail
    rewindBufferTo .host
  else
    if let some ch := c then
      appendBuffer ch
    stay
-- #endregion authority-state

-- #region host-state
/-- `host state` and `hostname state` (`#host-state`, `#hostname-state`). -/
def hostState (oracle : DomainOracle) (c : Option Char)
    (stateOverride : Option ParserState) : StepM Unit := do
  let url ← getURL
  let buf ← getBuffer
  if stateOverride.isSome && url.scheme == "file" then
    reconsumeIn .fileHost
  else if c == some ':' && !(← getInsideBrackets) then
    if buf.isEmpty then
      validationError .hostMissing
      fail
    if stateOverride == some .hostname then
      fail
    let host ← parseHostOrFail oracle (String.ofList buf) (!url.isSpecial)
    setHost (some host)
    clearBuffer
    transitionTo .port
  else if c == none || c == some '/' || c == some '?' || c == some '#' ||
      (url.isSpecial && c == some '\\') then
    if url.isSpecial && buf.isEmpty then
      validationError .hostMissing
      fail
    if stateOverride.isSome && buf.isEmpty && (url.includesCredentials || url.port.isSome) then
      fail
    let host ← parseHostOrFail oracle (String.ofList buf) (!url.isSpecial)
    setHost (some host)
    clearBuffer
    if stateOverride.isSome then
      finish
    reconsumeIn .pathStart
  else
    if let some ch := c then
      if ch == '[' then setInsideBrackets true
      else if ch == ']' then setInsideBrackets false
      appendBuffer ch
    stay
-- #endregion host-state

-- #region port-state
/-- `port state` (`#port-state`). -/
def portState (c : Option Char) (stateOverride : Option ParserState) : StepM Unit := do
  let url ← getURL
  let buf ← getBuffer
  match c with
  | some ch =>
      if isASCIIDigit ch then
        appendBuffer ch
        stay
      else if ch == '/' || ch == '?' || ch == '#' ||
          (url.isSpecial && ch == '\\') || stateOverride.isSome then
        if !buf.isEmpty then
          let portVal := parseDecNatList buf
          if portVal ≥ 65536 then
            validationError .portOutOfRange
            fail
          let p16 := UInt16.ofNat portVal
          setPort (if defaultPort url.scheme == some p16 then none else some p16)
          clearBuffer
          if stateOverride.isSome then
            finish
        if stateOverride.isSome then
          fail
        reconsumeIn .pathStart
      else
        validationError .portInvalid
        fail
  | none =>
      if !buf.isEmpty then
        let portVal := parseDecNatList buf
        if portVal ≥ 65536 then
          validationError .portOutOfRange
          fail
        let p16 := UInt16.ofNat portVal
        setPort (if defaultPort url.scheme == some p16 then none else some p16)
        clearBuffer
        if stateOverride.isSome then
          finish
      if stateOverride.isSome then
        fail
      reconsumeIn .pathStart
-- #endregion port-state

-- #region file-state
/-- `file state` (`#file-state`). -/
def fileState (c : Option Char) (tailFromPtr : List Char) (base : Option URLRecord) : StepM Unit := do
  setScheme "file"
  setHost (some .empty)
  if c == some '/' || c == some '\\' then
    if c == some '\\' then
      validationError .invalidReverseSolidus
    transitionTo .fileSlash
  else
    match base with
    | some b =>
        if b.scheme == "file" then
          modifyURL fun u => { u with host := b.host, path := b.path, query := b.query }
          if c == some '?' then
            setQuery (some "")
            transitionTo .query
          else if c == some '#' then
            setFragment (some "")
            transitionTo .fragment
          else if c.isSome then
            setQuery none
            if !startsWithWindowsDriveLetterList tailFromPtr then
              shortenURLPath
            else
              validationError .fileInvalidWindowsDriveLetter
              setPath (.list [])
            reconsumeIn .path
          else
            finish
        else
          reconsumeIn .path
    | none => reconsumeIn .path
-- #endregion file-state

-- #region file-slash-state
/-- `file slash state` (`#file-slash-state`). -/
def fileSlashState (c : Option Char) (tailFromPtr : List Char)
    (base : Option URLRecord) : StepM Unit := do
  if c == some '/' || c == some '\\' then
    if c == some '\\' then
      validationError .invalidReverseSolidus
    transitionTo .fileHost
  else
    if let some b := base then
      if b.scheme == "file" then
        setHost b.host
        if !startsWithWindowsDriveLetterList tailFromPtr then
          if let .list (p0 :: _) := b.path then
            if isNormalizedWindowsDriveLetter p0 then
              appendPathSegment p0
    reconsumeIn .path
-- #endregion file-slash-state

-- #region file-host-state
/-- `file host state` (`#file-host-state`). -/
def fileHostState (oracle : DomainOracle) (c : Option Char)
    (stateOverride : Option ParserState) : StepM Unit := do
  let buf ← getBuffer
  if c == none || c == some '/' || c == some '\\' || c == some '?' || c == some '#' then
    let bufStr := String.ofList buf
    if stateOverride.isNone && isWindowsDriveLetter bufStr then
      validationError .fileInvalidWindowsDriveLetterHost
      reconsumeIn .path
    else if buf.isEmpty then
      setHost (some .empty)
      if stateOverride.isSome then
        finish
      reconsumeIn .pathStart
    else
      let host ← parseHostOrFail oracle bufStr false
      let host := match host with | .domain "localhost" => .empty | _ => host
      setHost (some host)
      if stateOverride.isSome then
        finish
      clearBuffer
      reconsumeIn .pathStart
  else
    if let some ch := c then
      appendBuffer ch
    stay
-- #endregion file-host-state

-- #region path-start-state
/-- `path start state` (`#path-start-state`). -/
def pathStartState (c : Option Char) (stateOverride : Option ParserState) : StepM Unit := do
  let url ← getURL
  if url.isSpecial then
    if c == some '\\' then
      validationError .invalidReverseSolidus
    if c == some '/' || c == some '\\' then
      transitionTo .path
    else
      reconsumeIn .path
  else if stateOverride.isNone && c == some '?' then
    setQuery (some "")
    transitionTo .query
  else if stateOverride.isNone && c == some '#' then
    setFragment (some "")
    transitionTo .fragment
  else if c.isSome then
    if c == some '/' then
      transitionTo .path
    else
      reconsumeIn .path
  else
    if stateOverride.isSome && url.host.isNone then
      appendPathSegment ""
    finish
-- #endregion path-start-state

-- #region path-state
/-- `path state` (`#path-state`). -/
def pathState (c : Option Char) (remaining : List Char)
    (stateOverride : Option ParserState) : StepM Unit := do
  let url ← getURL
  let buf ← getBuffer
  if c == none || c == some '/' || (url.isSpecial && c == some '\\') ||
      (stateOverride.isNone && (c == some '?' || c == some '#')) then
    let isBackslash := url.isSpecial && c == some '\\'
    if isBackslash then
      validationError .invalidReverseSolidus
    let isSlashOrBackslash := c == some '/' || isBackslash
    let seg := String.ofList buf
    if isDoubleDotSegment seg then
      shortenURLPath
      if !isSlashOrBackslash then
        appendPathSegment ""
    else if isSingleDotSegment seg && !isSlashOrBackslash then
      appendPathSegment ""
    else if !isSingleDotSegment seg then
      let seg :=
        if url.scheme == "file" && url.path == .list [] && isWindowsDriveLetter seg then
          normalizeWindowsDriveLetter seg
        else
          seg
      appendPathSegment seg
    clearBuffer
    if c == some '?' then
      setQuery (some "")
      transitionTo .query
    else if c == some '#' then
      setFragment (some "")
      transitionTo .fragment
    else if c.isNone then
      finish
    else
      stay
  else
    if let some ch := c then
      validateURLUnit ch remaining
      appendBufferStr (utf8PercentEncodeChar ch inPathEncodeSet)
    stay
-- #endregion path-state

-- #region opaque-path-state
/-- `opaque path state` (`#cannot-be-a-base-url-path-state`). -/
def opaquePathState (c : Option Char) (remaining : List Char) : StepM Unit := do
  match c with
  | some '?' =>
      setQuery (some "")
      transitionTo .query
  | some '#' =>
      setFragment (some "")
      transitionTo .fragment
  | some ' ' =>
      validationError .invalidURLUnit
      if remainingStartsWith '?' remaining || remainingStartsWith '#' remaining then
        appendOpaquePath "%20"
      else
        appendOpaquePath " "
      stay
  | some ch =>
      validateURLUnit ch remaining
      appendOpaquePath (utf8PercentEncodeChar ch inC0ControlEncodeSet)
      stay
  | none => finish
-- #endregion opaque-path-state

-- #region query-state
/-- `query state` (`#query-state`). -/
def queryState (codec : QueryCodec) (c : Option Char) (remaining : List Char)
    (stateOverride : Option ParserState) : StepM Unit := do
  let url ← getURL
  let buf ← getBuffer
  if (stateOverride.isNone && c == some '#') || c.isNone then
    let encoded := encodeQueryForScheme codec url.scheme (String.ofList buf)
    appendQuery encoded
    clearBuffer
    if c == some '#' then
      setFragment (some "")
      transitionTo .fragment
    finish
  else
    if let some ch := c then
      validateURLUnit ch remaining
      appendBuffer ch
    stay
-- #endregion query-state

-- #region fragment-state
/-- `fragment state` (`#fragment-state`). -/
def fragmentState (c : Option Char) (remaining : List Char) : StepM Unit := do
  match c with
  | some ch =>
      validateURLUnit ch remaining
      appendFragment (utf8PercentEncodeChar ch inFragmentEncodeSet)
      stay
  | none => finish
-- #endregion fragment-state

/-! ## State Machine Driver (`#basic-url-parser`) -/

def dispatchState (oracle : DomainOracle) (codec : QueryCodec) (cs : List Char) (ptr : Nat)
    (base : Option URLRecord) (stateOverride : Option ParserState) : StepM Unit := do
  let c := cs[ptr]?
  let remaining := cs.drop (ptr + 1)
  match (← get).state with
  | .schemeStart => schemeStartState c stateOverride
  | .scheme => schemeState c remaining base stateOverride
  | .noScheme => noSchemeState c base
  | .specialRelativeOrAuthority => specialRelativeOrAuthorityState c remaining
  | .pathOrAuthority => pathOrAuthorityState c
  | .relative => relativeState c base
  | .relativeSlash => relativeSlashState c base
  | .specialAuthoritySlashes => specialAuthoritySlashesState c remaining
  | .specialAuthorityIgnoreSlashes => specialAuthorityIgnoreSlashesState c
  | .authority => authorityState c
  | .host | .hostname => hostState oracle c stateOverride
  | .port => portState c stateOverride
  | .file => fileState c (cs.drop ptr) base
  | .fileSlash => fileSlashState c (cs.drop ptr) base
  | .fileHost => fileHostState oracle c stateOverride
  | .pathStart => pathStartState c stateOverride
  | .path => pathState c remaining stateOverride
  | .opaquePath => opaquePathState c remaining
  | .query => queryState codec c remaining stateOverride
  | .fragment => fragmentState c remaining

def preprocessInputWith (stripOuterC0 : Bool) (rawInput : String) :
    List Char × List ValidationError :=
  let cs0 := rawInput.toList
  let (cs1, errs0) :=
    if stripOuterC0 then
      let hasEdge :=
        match cs0.head?, cs0.getLast? with
        | some h, some t => isC0OrSpace h || isC0OrSpace t
        | _, _ => false
      let e := if hasEdge then [ValidationError.invalidURLUnit] else []
      (trimC0SpaceList cs0, e)
    else
      (cs0, [])
  let errs1 := if cs1.any isASCIITabOrNewline then errs0 ++ [.invalidURLUnit] else errs0
  (stripTabNLList cs1, errs1)

def stepMachine (oracle : DomainOracle) (codec : QueryCodec) (cs : List Char)
    (base : Option URLRecord) (stateOverride : Option ParserState)
    (st : URLMachineState) (ptr : Nat) :
    URLRecord × List ValidationError × Bool ⊕ URLMachineState × Nat :=
  let (res, st') := ((dispatchState oracle codec cs ptr base stateOverride).run).run st
  match res with
  | .ok () =>
      if ptr < cs.length then .inr (st', ptr + 1)
      else .inl (st'.url, st'.errors, false)
  | .error .stay =>
      if ptr < cs.length then .inr (st', ptr + 1)
      else .inl (st'.url, st'.errors, false)
  | .error (.advanceTo nextState) =>
      .inr ({ st' with state := nextState }, min (ptr + 1) cs.length)
  | .error (.reconsumeIn nextState) =>
      .inr ({ st' with state := nextState }, ptr)
  | .error (.skipOneTo nextState) =>
      .inr ({ st' with state := nextState }, min (ptr + 2) cs.length)
  | .error (.rewindBufferTo nextState) =>
      .inr ({ st' with buffer := [], state := nextState }, ptr - st.buffer.length)
  | .error (.startOverIn nextState) =>
      .inr ({ st' with buffer := [], state := nextState }, 0)
  | .error .finish =>
      .inl (st'.url, st'.errors, false)
  | .error .fail =>
      .inl (st'.url, st'.errors, true)

def runMachineFuel (oracle : DomainOracle) (codec : QueryCodec) (cs : List Char)
    (base : Option URLRecord) (stateOverride : Option ParserState) :
    Nat → URLMachineState → Nat → URLRecord × List ValidationError × Bool
  | 0, st, _ => (st.url, st.errors, true)
  | fuel + 1, st, ptr =>
      match stepMachine oracle codec cs base stateOverride st ptr with
      | .inl done => done
      | .inr (st', ptr') => runMachineFuel oracle codec cs base stateOverride fuel st' ptr'

-- #region basic-url-parser-setup
/-- Full WHATWG `basic URL parser` (`#concept-basic-url-parser`).
    Returns `(resultingUrl, validationErrors, failed)`, retaining any in-place mutations to `url`. -/
def basicURLParserFull (oracle : DomainOracle) (codec : QueryCodec)
    (input : String) (base : Option URLRecord := none)
    (url : Option URLRecord := none) (stateOverride : Option ParserState := none) :
    URLRecord × List ValidationError × Bool :=
  let (cs, preErrors) := preprocessInputWith url.isNone input
  let initialState : URLMachineState :=
    { url := url.getD {}
      state := stateOverride.getD .schemeStart
      errors := preErrors }
  let maxSteps := 22 * (cs.length + 1)
  runMachineFuel oracle codec cs base stateOverride maxSteps initialState 0
-- #endregion basic-url-parser-setup

/-- Convenience wrapper for `basic URL parser` without `url` or `state override`. -/
def basicURLParser (oracle : DomainOracle) (codec : QueryCodec)
    (input : String) (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  let (res, errs, failed) := basicURLParserFull oracle codec input base none none
  ⟨if failed then none else some res, errs⟩

/-! ## Username / Password Helpers and `URL` Attribute Setters -/

-- #region set-the-username
/-- `set the username` (`#set-the-username`). -/
def setUsername (url : URLRecord) (username : String) : URLRecord :=
  { url with username := utf8PercentEncodeString username inUserinfoEncodeSet }
-- #endregion set-the-username

-- #region set-the-password
/-- `set the password` (`#set-the-password`). -/
def setPassword (url : URLRecord) (password : String) : URLRecord :=
  { url with password := utf8PercentEncodeString password inUserinfoEncodeSet }
-- #endregion set-the-password

def stripLeadingChar (ch : Char) (s : String) : String :=
  match s.toList with
  | c :: rest => if c == ch then String.ofList rest else s
  | [] => s

-- #region setter-href
/-- `URL.href` setter URL-record update (`#href-setter`). -/
def setHref (oracle : DomainOracle) (codec : QueryCodec)
    (givenValue : String) : Except (List ValidationError) (URLRecord × List ValidationError) :=
  let res := basicURLParser oracle codec givenValue none
  match res.value with
  | none => .error res.errors
  | some parsedURL => .ok (parsedURL, res.errors)
-- #endregion setter-href

-- #region setter-protocol
/-- `URL.protocol` setter (`#protocol-setter`). -/
def setProtocol (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  let (res, errs, _) := basicURLParserFull oracle codec (givenValue ++ ":") none (some url) (some .schemeStart)
  (res, errs)
-- #endregion setter-protocol

-- #region setter-username
/-- `URL.username` setter (`#username-setter`). -/
def setUsernameAttr (url : URLRecord) (givenValue : String) : URLRecord :=
  if cannotHaveUsernamePasswordPort url then url
  else setUsername url givenValue
-- #endregion setter-username

-- #region setter-password
/-- `URL.password` setter (`#password-setter`). -/
def setPasswordAttr (url : URLRecord) (givenValue : String) : URLRecord :=
  if cannotHaveUsernamePasswordPort url then url
  else setPassword url givenValue
-- #endregion setter-password

-- #region setter-host
/-- `URL.host` setter (`#host-setter`). -/
def setHostAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if url.opaquePath then (url, [])
  else
    let (res, errs, _) := basicURLParserFull oracle codec givenValue none (some url) (some .host)
    (res, errs)
-- #endregion setter-host

-- #region setter-hostname
/-- `URL.hostname` setter (`#hostname-setter`). -/
def setHostnameAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if url.opaquePath then (url, [])
  else
    let (res, errs, _) := basicURLParserFull oracle codec givenValue none (some url) (some .hostname)
    (res, errs)
-- #endregion setter-hostname

-- #region setter-port
/-- `URL.port` setter (`#port-setter`). -/
def setPortAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if cannotHaveUsernamePasswordPort url then (url, [])
  else if givenValue == "" then ({ url with port := none }, [])
  else
    let (res, errs, _) := basicURLParserFull oracle codec givenValue none (some url) (some .port)
    (res, errs)
-- #endregion setter-port

-- #region setter-pathname
/-- `URL.pathname` setter (`#pathname-setter`). -/
def setPathnameAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if url.opaquePath then (url, [])
  else
    let emptied := { url with path := .list [] }
    let (res, errs, _) := basicURLParserFull oracle codec givenValue none (some emptied) (some .pathStart)
    (res, errs)
-- #endregion setter-pathname

-- #region setter-search
/-- `URL.search` setter URL-record update (`#search-setter`). -/
def setSearchAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if givenValue == "" then ({ url with query := none }, [])
  else
    let input := stripLeadingChar '?' givenValue
    let cleared := { url with query := some "" }
    let (res, errs, _) := basicURLParserFull oracle codec input none (some cleared) (some .query)
    (res, errs)
-- #endregion setter-search

-- #region setter-hash
/-- `URL.hash` setter (`#hash-setter`). -/
def setHashAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if givenValue == "" then ({ url with fragment := none }, [])
  else
    let input := stripLeadingChar '#' givenValue
    let cleared := { url with fragment := some "" }
    let (res, errs, _) := basicURLParserFull oracle codec input none (some cleared) (some .fragment)
    (res, errs)
-- #endregion setter-hash

/-- Dispatch any `URL` attribute setter (`#urlutils-members`). -/
def applyURLSetter (oracle : DomainOracle) (codec : QueryCodec) (setter newValue : String)
    (u0 : URLRecord) : Except (List ValidationError) (URLRecord × List ValidationError) :=
  match setter with
  | "href" => setHref oracle codec newValue
  | "protocol" => .ok (setProtocol oracle codec u0 newValue)
  | "username" => .ok (setUsernameAttr u0 newValue, [])
  | "password" => .ok (setPasswordAttr u0 newValue, [])
  | "host" => .ok (setHostAttr oracle codec u0 newValue)
  | "hostname" => .ok (setHostnameAttr oracle codec u0 newValue)
  | "port" => .ok (setPortAttr oracle codec u0 newValue)
  | "pathname" => .ok (setPathnameAttr oracle codec u0 newValue)
  | "search" => .ok (setSearchAttr oracle codec u0 newValue)
  | "hash" => .ok (setHashAttr oracle codec u0 newValue)
  | _ => .error []

end URL.Spec
