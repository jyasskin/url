import URL.Spec.HostParser

/-!
Readable Lean 4 surface dialect (`StepM`) for the WHATWG `basic URL parser` state machine.
Models the spec's mutable machine variables (`url`, `state`, `buffer`, `atSignSeen`,
`insideBrackets`, `passwordTokenSeen`, `errors`) and explicit pointer control actions
(`transitionTo`, `reconsumeIn`, `skipOneTo`, `rewindBufferTo`, `startOverIn`, `stay`,
`finish`, `fail`).
-/

namespace URL.Spec

/-- All 21 states of `basic URL parser` (`#basic-url-parser`). -/
inductive ParserState where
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
  deriving DecidableEq, Repr, Inhabited

/-- Mutable state carried by `basic URL parser`. -/
structure URLMachineState where
  url : URLRecord := {}
  state : ParserState := .schemeStart
  buffer : List Char := []
  atSignSeen : Bool := false
  insideBrackets : Bool := false
  passwordTokenSeen : Bool := false
  errors : List ValidationError := []
  deriving DecidableEq, Repr, Inhabited

/-- Explicit pointer and control-flow action emitted by a single state execution. -/
inductive StepAction where
  | stay
  | advanceTo (nextState : ParserState)
  | reconsumeIn (nextState : ParserState)
  | skipOneTo (nextState : ParserState)
  | rewindBufferTo (nextState : ParserState)
  | startOverIn (nextState : ParserState)
  | finish
  | fail
  deriving DecidableEq, Repr

/-- Monadic step DSL combining mutable `URLMachineState` with immediate control-flow exit. -/
abbrev StepM := ExceptT StepAction (StateM URLMachineState)

/-! ## Spec Action Combinators -/

def stay : StepM α := throw .stay
def transitionTo (s : ParserState) : StepM α := throw (.advanceTo s)
def reconsumeIn (s : ParserState) : StepM α := throw (.reconsumeIn s)
def skipOneTo (s : ParserState) : StepM α := throw (.skipOneTo s)
def rewindBufferTo (s : ParserState) : StepM α := throw (.rewindBufferTo s)
def startOverIn (s : ParserState) : StepM α := throw (.startOverIn s)
def finish : StepM α := throw .finish
def fail : StepM α := throw .fail

def validationError (err : ValidationError) : StepM Unit :=
  modify fun s => { s with errors := s.errors ++ [err] }

/-! ## Machine State Accessors & Mutators -/

def getURL : StepM URLRecord := return (← get).url
def setURL (u : URLRecord) : StepM Unit := modify fun s => { s with url := u }
def modifyURL (f : URLRecord → URLRecord) : StepM Unit := modify fun s => { s with url := f s.url }

def getBuffer : StepM (List Char) := return (← get).buffer
def getBufferString : StepM String := return String.ofList (← get).buffer
def setBuffer (cs : List Char) : StepM Unit := modify fun s => { s with buffer := cs }
def clearBuffer : StepM Unit := modify fun s => { s with buffer := [] }
def appendBuffer (c : Char) : StepM Unit := modify fun s => { s with buffer := s.buffer ++ [c] }
def appendBufferStr (str : String) : StepM Unit :=
  modify fun s => { s with buffer := s.buffer ++ str.toList }

def getAtSignSeen : StepM Bool := return (← get).atSignSeen
def setAtSignSeen (b : Bool) : StepM Unit := modify fun s => { s with atSignSeen := b }
def getInsideBrackets : StepM Bool := return (← get).insideBrackets
def setInsideBrackets (b : Bool) : StepM Unit := modify fun s => { s with insideBrackets := b }
def getPasswordTokenSeen : StepM Bool := return (← get).passwordTokenSeen
def setPasswordTokenSeen (b : Bool) : StepM Unit := modify fun s => { s with passwordTokenSeen := b }

def setScheme (scheme : String) : StepM Unit := modifyURL fun u => { u with scheme := scheme }
def setHost (host : Option Host) : StepM Unit := modifyURL fun u => { u with host := host }
def setPort (port : Option UInt16) : StepM Unit := modifyURL fun u => { u with port := port }
def setQuery (query : Option String) : StepM Unit := modifyURL fun u => { u with query := query }
def setFragment (frag : Option String) : StepM Unit := modifyURL fun u => { u with fragment := frag }
def setPath (path : URLPath) : StepM Unit := modifyURL fun u => { u with path := path }
def setOpaquePath (seg : String) : StepM Unit := modifyURL fun u => { u with path := .opaque seg }
def shortenURLPath : StepM Unit := modifyURL URLRecord.shortenPath

def appendPathSegment (seg : String) : StepM Unit :=
  modifyURL fun u =>
    match u.path with
    | .list segs => { u with path := .list (segs ++ [seg]) }
    | .opaque s => { u with path := .opaque s }

def appendOpaquePath (chunk : String) : StepM Unit :=
  modifyURL fun u =>
    match u.path with
    | .opaque cur => { u with path := .opaque (cur ++ chunk) }
    | .list _ => { u with path := .opaque chunk }

def appendQuery (chunk : String) : StepM Unit :=
  modifyURL fun u => { u with query := some (u.query.getD "" ++ chunk) }

def appendFragment (chunk : String) : StepM Unit :=
  modifyURL fun u => { u with fragment := some (u.fragment.getD "" ++ chunk) }

def copyAuthorityFrom (base : URLRecord) : StepM Unit :=
  modifyURL fun u =>
    { u with
      username := base.username
      password := base.password
      host := base.host
      port := base.port }

def copyAuthorityPathQueryFrom (base : URLRecord) : StepM Unit :=
  modifyURL fun u =>
    { u with
      username := base.username
      password := base.password
      host := base.host
      port := base.port
      path := base.path
      query := base.query }

/-! ## Domain-Specific Spec Helpers -/

def remainingStartsWith (ch : Char) (remaining : List Char) : Bool :=
  remaining.head? == some ch

def remainingStartsWithDoubleSlash (remaining : List Char) : Bool :=
  match remaining with
  | '/' :: '/' :: _ => true
  | _ => false

def parseHostOrFail (oracle : DomainOracle) (input : String) (isOpaque : Bool) : StepM Host := do
  let outcome := hostParser oracle input isOpaque
  modify fun s => { s with errors := s.errors ++ outcome.errors }
  match outcome.value with
  | some h => return h
  | none => fail

def validateURLUnit (ch : Char) (remaining : List Char) : StepM Unit := do
  if !isURLCodePoint ch && ch != '%' then
    validationError .invalidURLUnit
  else if ch == '%' then
    match remaining with
    | h1 :: h2 :: _ =>
        if !(isASCIIHexDigit h1 && isASCIIHexDigit h2) then
          validationError .invalidURLUnit
    | _ => validationError .invalidURLUnit

def encodeQueryForScheme (codec : QueryCodec) (scheme query : String) : String :=
  if isSpecialScheme scheme && scheme != "ws" && scheme != "wss" then
    codec.encodeQuery true query
  else
    utf8PercentEncodeString query (if isSpecialScheme scheme then inSpecialQueryEncodeSet else inQueryEncodeSet)

end URL.Spec
