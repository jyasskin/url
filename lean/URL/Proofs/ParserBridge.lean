import URL.Spec.URLParser
import URL.Proofs.UTS46
import URL.Proofs.InfraLemmas
import URL.Proofs.HostBridge

/-!
Bridges the readable monadic state machine `URL.Spec.basicURLParser` /
`URL.Spec.basicURLParserFull` (`StepM` over `URL.Spec.URLMachineState`) to:
1. Algebraic step-level reference functions (`urlStep`, `basicURLParserLoop`,
   `basicURLParserWith`) consumed by `URL.Proofs.PhaseParser`.
2. Strict termination proof showing `maxSteps = 22 * (cs.length + 1)` in
   `URL.Spec.basicURLParserFull` never exhausts fuel for any `stateOverride`.
-/

namespace URL.Spec

def ParserState.rank : ParserState → Nat
  | .schemeStart => 20
  | .scheme => 19
  | .noScheme => 18
  | .specialRelativeOrAuthority => 17
  | .relative => 16
  | .relativeSlash => 15
  | .specialAuthoritySlashes => 14
  | .specialAuthorityIgnoreSlashes => 13
  | .pathOrAuthority => 12
  | .authority => 11
  | .host => 10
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

end URL.Spec

namespace URL.Proofs

open URL.Spec

/-! ## Reference Helpers & `RefMachineState` (compatible with `PhaseParser`) -/

def preprocessInputList (cs : List Char) : List Char × List ValidationError :=
  let hasEdge :=
    match cs.head?, cs.getLast? with
    | some h, some t => isC0OrSpace h || isC0OrSpace t
    | _, _ => false
  let errs0 := if hasEdge then [ValidationError.invalidURLUnit] else []
  let trimmed := trimC0SpaceList cs
  let errs1 := if trimmed.any isASCIITabOrNewline then errs0 ++ [.invalidURLUnit] else errs0
  (stripTabNLList trimmed, errs1)

theorem preprocessInputWith_true_eq (input : String) :
    preprocessInputWith true input = preprocessInputList input.toList := by
  rfl

def hasTwoHexAfter (cs : List Char) (idx : Nat) : Bool :=
  match cs[idx]?, cs[idx + 1]? with
  | some h1, some h2 => isASCIIHexDigit h1 && isASCIIHexDigit h2
  | _, _ => false

def validateURLUnitAt (cs : List Char) (ptr : Nat) (ch : Char) : List ValidationError :=
  if !isURLCodePoint ch && ch != '%' then [.invalidURLUnit]
  else if ch == '%' && !hasTwoHexAfter cs (ptr + 1) then [.invalidURLUnit]
  else []

def appendPathSegmentRef (p : URLPath) (seg : String) : URLPath :=
  match p with
  | .list segs => .list (segs ++ [seg])
  | .opaque s => .opaque s

def appendOpaquePathRef (p : URLPath) (s : String) : URLPath :=
  match p with
  | .opaque cur => .opaque (cur ++ s)
  | .list _ => .opaque s

def parsePortBuffer (scheme : String) (buf : List Char) :
    Except ValidationError (Option UInt16) :=
  let portVal := parseDecNatList buf
  if portVal ≥ 65536 then .error .portOutOfRange
  else
    let p16 := UInt16.ofNat portVal
    .ok (if defaultPort scheme == some p16 then none else some p16)

def applyPathSegment (url : URLRecord) (buf : List Char) (c : Option Char) :
    URLRecord × List ValidationError :=
  let isBackslash := url.isSpecial && c == some '\\'
  let errs := if isBackslash then [ValidationError.invalidReverseSolidus] else []
  let isSlashOrBackslash := c == some '/' || isBackslash
  let seg := String.ofList buf
  if isDoubleDotSegment seg then
    let u1 := url.shortenPath
    let u2 := if !isSlashOrBackslash then { u1 with path := appendPathSegmentRef u1.path "" } else u1
    (u2, errs)
  else if isSingleDotSegment seg && !isSlashOrBackslash then
    ({ url with path := appendPathSegmentRef url.path "" }, errs)
  else if !isSingleDotSegment seg then
    let seg' :=
      if url.scheme == "file" && url.path == .list [] && isWindowsDriveLetter seg then
        normalizeWindowsDriveLetter seg
      else seg
    ({ url with path := appendPathSegmentRef url.path seg' }, errs)
  else
    (url, errs)

def fileLocalhost : Host → Host
  | .domain "localhost" => .empty
  | h => h

structure RefMachineState where
  url : URLRecord := {}
  state : ParserState := .schemeStart
  buffer : List Char := []
  atSignSeen : Bool := false
  insideBrackets : Bool := false
  passwordTokenSeen : Bool := false
  ptr : Nat := 0
  errors : List ValidationError := []
  deriving DecidableEq, Repr, Inhabited

inductive StepOutcome where
  | next (s : RefMachineState)
  | done (url : URLRecord) (errors : List ValidationError)
  | fail (errors : List ValidationError)
  deriving DecidableEq, Repr

/-! ## Reference Single-Step State Functions (`stateOverride = none`) -/

def stepSchemeStart (cs : List Char) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if isASCIIAlpha ch then
        .next { s with buffer := s.buffer ++ [asciiLowerChar ch], state := .scheme, ptr := s.ptr + 1 }
      else
        .next { s with state := .noScheme }
  | none =>
      .next { s with state := .noScheme }

def stepScheme (cs : List Char) (base : Option URLRecord) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if isSchemeContChar ch then
        .next { s with buffer := s.buffer ++ [asciiLowerChar ch], ptr := s.ptr + 1 }
      else if ch == ':' then
        let schemeStr := String.ofList s.buffer
        let u1 := { s.url with scheme := schemeStr }
        if u1.scheme == "file" then
          let hasSlashes := cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/'
          let errs1 := if !hasSlashes then s.errors ++ [.specialSchemeMissingFollowingSolidus] else s.errors
          .next { s with url := u1, buffer := [], state := .file, ptr := min (s.ptr + 1) cs.length, errors := errs1 }
        else if u1.isSpecial then
          let nextSt :=
            match base with
            | some b => if b.scheme == u1.scheme then .specialRelativeOrAuthority else .specialAuthoritySlashes
            | none => .specialAuthoritySlashes
          .next { s with url := u1, buffer := [], state := nextSt, ptr := min (s.ptr + 1) cs.length }
        else if cs[s.ptr + 1]? == some '/' then
          .next { s with url := u1, buffer := [], state := .pathOrAuthority, ptr := min (s.ptr + 2) cs.length }
        else
          let uo := { u1 with path := .opaque "" }
          .next { s with url := uo, buffer := [], state := .opaquePath, ptr := min (s.ptr + 1) cs.length }
      else
        .next { s with buffer := [], state := .noScheme, ptr := 0 }
  | none =>
      .next { s with buffer := [], state := .noScheme, ptr := 0 }

def stepNoScheme (cs : List Char) (base : Option URLRecord) (s : RefMachineState) : StepOutcome :=
  match base with
  | none => .fail (s.errors ++ [.missingSchemeNonRelativeURL])
  | some b =>
      if b.opaquePath then
        if cs[s.ptr]? == some '#' then
          let u' := { scheme := b.scheme, path := b.path, query := b.query, fragment := some "" }
          .next { s with url := u', state := .fragment, ptr := min (s.ptr + 1) cs.length }
        else
          .fail (s.errors ++ [.missingSchemeNonRelativeURL])
      else if b.scheme != "file" then
        .next { s with state := .relative }
      else
        .next { s with state := .file }

def stepSpecialRelativeOrAuthority (cs : List Char) (s : RefMachineState) : StepOutcome :=
  if cs[s.ptr]? == some '/' && cs[s.ptr + 1]? == some '/' then
    .next { s with state := .specialAuthorityIgnoreSlashes, ptr := min (s.ptr + 2) cs.length }
  else
    .next { s with state := .relative, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }

def stepPathOrAuthority (cs : List Char) (s : RefMachineState) : StepOutcome :=
  if cs[s.ptr]? == some '/' then
    .next { s with state := .authority, ptr := min (s.ptr + 1) cs.length }
  else
    .next { s with state := .path }

def stepRelative (cs : List Char) (base : Option URLRecord) (s : RefMachineState) : StepOutcome :=
  match base with
  | none => .fail s.errors
  | some b =>
      let u1 := { s.url with scheme := b.scheme }
      match cs[s.ptr]? with
      | some '/' => .next { s with url := u1, state := .relativeSlash, ptr := s.ptr + 1 }
      | some '\\' =>
          if u1.isSpecial then
            .next
              { s with
                url := u1, state := .relativeSlash, ptr := s.ptr + 1,
                errors := s.errors ++ [.invalidReverseSolidus] }
          else
            let u2 :=
              { u1 with
                username := b.username, password := b.password, host := b.host,
                port := b.port, path := b.path, query := none }
            .next { s with url := u2.shortenPath, state := .path }
      | some '?' =>
          let u2 :=
            { u1 with
              username := b.username, password := b.password, host := b.host,
              port := b.port, path := b.path, query := some "" }
          .next { s with url := u2, state := .query, ptr := s.ptr + 1 }
      | some '#' =>
          let u2 :=
            { u1 with
              username := b.username, password := b.password, host := b.host,
              port := b.port, path := b.path, query := b.query, fragment := some "" }
          .next { s with url := u2, state := .fragment, ptr := s.ptr + 1 }
      | some _ =>
          let u2 :=
            { u1 with
              username := b.username, password := b.password, host := b.host,
              port := b.port, path := b.path, query := none }
          .next { s with url := u2.shortenPath, state := .path }
      | none =>
          let u2 :=
            { u1 with
              username := b.username, password := b.password, host := b.host,
              port := b.port, path := b.path, query := b.query }
          .done u2 s.errors

def stepRelativeSlash (cs : List Char) (base : Option URLRecord) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '/' =>
      if s.url.isSpecial then .next { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 1 }
      else .next { s with state := .authority, ptr := s.ptr + 1 }
  | some '\\' =>
      if s.url.isSpecial then
        .next
          { s with
            state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 1,
            errors := s.errors ++ [.invalidReverseSolidus] }
      else
        match base with
        | none => .fail s.errors
        | some b =>
            let u1 := { s.url with username := b.username, password := b.password, host := b.host, port := b.port }
            .next { s with url := u1, state := .path }
  | _ =>
      match base with
      | none => .fail s.errors
      | some b =>
          let u1 := { s.url with username := b.username, password := b.password, host := b.host, port := b.port }
          .next { s with url := u1, state := .path }

def stepSpecialAuthoritySlashes (cs : List Char) (s : RefMachineState) : StepOutcome :=
  if cs[s.ptr]? == some '/' && cs[s.ptr + 1]? == some '/' then
    .next { s with state := .specialAuthorityIgnoreSlashes, ptr := min (s.ptr + 2) cs.length }
  else
    .next
      { s with
        state := .specialAuthorityIgnoreSlashes,
        errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }

def stepSpecialAuthorityIgnoreSlashes (cs : List Char) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '/' => .next { s with ptr := s.ptr + 1, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }
  | some '\\' => .next { s with ptr := s.ptr + 1, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }
  | _ => .next { s with state := .authority }

def stepAuthority (cs : List Char) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '@' =>
      let f := foldUserinfoBuffer s.atSignSeen s.passwordTokenSeen s.url.username s.url.password s.buffer
      .next
        { s with
          url := { s.url with username := f.2.1, password := f.2.2 },
          buffer := [], atSignSeen := true, passwordTokenSeen := f.1,
          ptr := s.ptr + 1, errors := s.errors ++ [.invalidCredentials] }
  | some c =>
      if c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\') then
        if s.atSignSeen && s.buffer.isEmpty then .fail (s.errors ++ [.hostMissing])
        else .next { s with buffer := [], state := .host, ptr := s.ptr - s.buffer.length }
      else
        .next { s with buffer := s.buffer ++ [c], ptr := s.ptr + 1 }
  | none =>
      if s.atSignSeen && s.buffer.isEmpty then .fail (s.errors ++ [.hostMissing])
      else .next { s with buffer := [], state := .host, ptr := s.ptr - s.buffer.length }

def stepHost (hostFn : UTS46 → String → Bool → ParseOutcome Host) (uts : UTS46)
    (cs : List Char) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ':' =>
      if !s.insideBrackets then
        if s.buffer.isEmpty then .fail (s.errors ++ [.hostMissing])
        else
          let res := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
          let errs' := s.errors ++ res.errors
          match res.value with
          | none => .fail errs'
          | some h =>
              .next
                { s with
                  url := { s.url with host := some h }, buffer := [], state := .port,
                  ptr := s.ptr + 1, errors := errs' }
      else
        .next { s with buffer := s.buffer ++ [':'], ptr := s.ptr + 1 }
  | some ch =>
      if ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') then
        if s.url.isSpecial && s.buffer.isEmpty then .fail (s.errors ++ [.hostMissing])
        else
          let res := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
          let errs' := s.errors ++ res.errors
          match res.value with
          | none => .fail errs'
          | some h =>
              .next
                { s with
                  url := { s.url with host := some h }, buffer := [], state := .pathStart,
                  errors := errs' }
      else
        let inBr' := if ch == '[' then true else if ch == ']' then false else s.insideBrackets
        .next { s with buffer := s.buffer ++ [ch], insideBrackets := inBr', ptr := s.ptr + 1 }
  | none =>
      if s.url.isSpecial && s.buffer.isEmpty then .fail (s.errors ++ [.hostMissing])
      else
        let res := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
        let errs' := s.errors ++ res.errors
        match res.value with
        | none => .fail errs'
        | some h =>
            .next
              { s with
                url := { s.url with host := some h }, buffer := [], state := .pathStart,
                errors := errs' }

def stepPort (cs : List Char) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if isASCIIDigit ch then
        .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
      else if ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') then
        if !s.buffer.isEmpty then
          match parsePortBuffer s.url.scheme s.buffer with
          | .error e => .fail (s.errors ++ [e])
          | .ok p? => .next { s with url := { s.url with port := p? }, buffer := [], state := .pathStart }
        else
          .next { s with state := .pathStart }
      else
        .fail (s.errors ++ [.portInvalid])
  | none =>
      if !s.buffer.isEmpty then
        match parsePortBuffer s.url.scheme s.buffer with
        | .error e => .fail (s.errors ++ [e])
        | .ok p? => .next { s with url := { s.url with port := p? }, buffer := [], state := .pathStart }
      else
        .next { s with state := .pathStart }

def stepFile (cs : List Char) (base : Option URLRecord) (s : RefMachineState) : StepOutcome :=
  let u1 := { s.url with scheme := "file", host := some .empty }
  match cs[s.ptr]? with
  | some '/' => .next { s with url := u1, state := .fileSlash, ptr := s.ptr + 1 }
  | some '\\' =>
      .next
        { s with
          url := u1, state := .fileSlash, ptr := s.ptr + 1,
          errors := s.errors ++ [.invalidReverseSolidus] }
  | c =>
      match base with
      | some b =>
          if b.scheme == "file" then
            let u2 := { u1 with host := b.host, path := b.path, query := b.query }
            match c with
            | some '?' => .next { s with url := { u2 with query := some "" }, state := .query, ptr := s.ptr + 1 }
            | some '#' => .next { s with url := { u2 with fragment := some "" }, state := .fragment, ptr := s.ptr + 1 }
            | some _ =>
                let u3 := { u2 with query := none }
                if !startsWithWindowsDriveLetterList (cs.drop s.ptr) then
                  .next { s with url := u3.shortenPath, state := .path }
                else
                  .next
                    { s with
                      url := { u3 with path := .list [] }, state := .path,
                      errors := s.errors ++ [.fileInvalidWindowsDriveLetter] }
            | none => .done u2 s.errors
          else .next { s with url := u1, state := .path }
      | none => .next { s with url := u1, state := .path }

def stepFileSlash (cs : List Char) (base : Option URLRecord) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '/' => .next { s with state := .fileHost, ptr := s.ptr + 1 }
  | some '\\' => .next { s with state := .fileHost, ptr := s.ptr + 1, errors := s.errors ++ [.invalidReverseSolidus] }
  | _ =>
      let u' :=
        match base with
        | some b =>
            if b.scheme == "file" then
              let u1 := { s.url with host := b.host }
              if !startsWithWindowsDriveLetterList (cs.drop s.ptr) then
                match b.path with
                | .list (p0 :: _) =>
                    if isNormalizedWindowsDriveLetter p0 then
                      { u1 with path := appendPathSegmentRef u1.path p0 }
                    else u1
                | _ => u1
              else u1
            else s.url
        | none => s.url
      .next { s with url := u', state := .path }

def stepFileHost (hostFn : UTS46 → String → Bool → ParseOutcome Host) (uts : UTS46)
    (cs : List Char) (s : RefMachineState) : StepOutcome :=
  let finishFileHost :=
    let bufStr := String.ofList s.buffer
    if isWindowsDriveLetter bufStr then
      .next { s with state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
    else if s.buffer.isEmpty then
      .next { s with url := { s.url with host := some .empty }, state := .pathStart }
    else
      let res := hostFn uts bufStr false
      let errs' := s.errors ++ res.errors
      match res.value with
      | none => .fail errs'
      | some h =>
          .next
            { s with
              url := { s.url with host := some (fileLocalhost h) }, buffer := [],
              state := .pathStart, errors := errs' }
  match cs[s.ptr]? with
  | none => finishFileHost
  | some ch =>
      if ch == '/' || ch == '\\' || ch == '?' || ch == '#' then finishFileHost
      else .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }

def stepPathStart (cs : List Char) (s : RefMachineState) : StepOutcome :=
  if s.url.isSpecial then
    match cs[s.ptr]? with
    | some '/' => .next { s with state := .path, ptr := s.ptr + 1 }
    | some '\\' => .next { s with state := .path, ptr := s.ptr + 1, errors := s.errors ++ [.invalidReverseSolidus] }
    | _ => .next { s with state := .path }
  else
    match cs[s.ptr]? with
    | some '?' => .next { s with url := { s.url with query := some "" }, state := .query, ptr := s.ptr + 1 }
    | some '#' => .next { s with url := { s.url with fragment := some "" }, state := .fragment, ptr := s.ptr + 1 }
    | some '/' => .next { s with state := .path, ptr := s.ptr + 1 }
    | some _ => .next { s with state := .path }
    | none => .done s.url s.errors

def stepPath (cs : List Char) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | none =>
      let (u', errs1) := applyPathSegment s.url s.buffer none
      .done u' (s.errors ++ errs1)
  | some ch =>
      if ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') then
        let (u', errs1) := applyPathSegment s.url s.buffer (some ch)
        if ch == '?' then
          .next
            { s with
              url := { u' with query := some "" }, buffer := [], state := .query,
              ptr := s.ptr + 1, errors := s.errors ++ errs1 }
        else if ch == '#' then
          .next
            { s with
              url := { u' with fragment := some "" }, buffer := [], state := .fragment,
              ptr := s.ptr + 1, errors := s.errors ++ errs1 }
        else
          .next { s with url := u', buffer := [], ptr := s.ptr + 1, errors := s.errors ++ errs1 }
      else
        let errs1 := validateURLUnitAt cs s.ptr ch
        let encStr := utf8PercentEncodeChar ch inPathEncodeSet
        .next { s with buffer := s.buffer ++ encStr.toList, ptr := s.ptr + 1, errors := s.errors ++ errs1 }

def stepOpaquePath (cs : List Char) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '?' => .next { s with url := { s.url with query := some "" }, state := .query, ptr := s.ptr + 1 }
  | some '#' => .next { s with url := { s.url with fragment := some "" }, state := .fragment, ptr := s.ptr + 1 }
  | some ' ' =>
      let chunk :=
        if cs[s.ptr + 1]? == some '?' || cs[s.ptr + 1]? == some '#' then "%20" else " "
      .next
        { s with
          url := { s.url with path := appendOpaquePathRef s.url.path chunk },
          ptr := s.ptr + 1, errors := s.errors ++ [.invalidURLUnit] }
  | some ch =>
      let errs1 := validateURLUnitAt cs s.ptr ch
      let encStr := utf8PercentEncodeChar ch inC0ControlEncodeSet
      .next
        { s with
          url := { s.url with path := appendOpaquePathRef s.url.path encStr },
          ptr := s.ptr + 1, errors := s.errors ++ errs1 }
  | none => .done s.url s.errors

def stepQuery (enc : QueryEncoder) (cs : List Char) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '#' =>
      let encoded := encodeQueryForScheme enc.toCodec s.url.scheme (String.ofList s.buffer)
      let u' := { s.url with query := some (s.url.query.getD "" ++ encoded), fragment := some "" }
      .next { s with url := u', buffer := [], state := .fragment, ptr := s.ptr + 1 }
  | some ch =>
      let errs1 := validateURLUnitAt cs s.ptr ch
      .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1, errors := s.errors ++ errs1 }
  | none =>
      let encoded := encodeQueryForScheme enc.toCodec s.url.scheme (String.ofList s.buffer)
      let u' := { s.url with query := some (s.url.query.getD "" ++ encoded) }
      .done u' s.errors

def stepFragment (cs : List Char) (s : RefMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      let errs1 := validateURLUnitAt cs s.ptr ch
      let encStr := utf8PercentEncodeChar ch inFragmentEncodeSet
      .next
        { s with
          url := { s.url with fragment := some (s.url.fragment.getD "" ++ encStr) },
          ptr := s.ptr + 1, errors := s.errors ++ errs1 }
  | none => .done s.url s.errors

def urlStep (hostFn : UTS46 → String → Bool → ParseOutcome Host) (uts : UTS46)
    (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : RefMachineState) : StepOutcome :=
  match s.state with
  | .schemeStart => stepSchemeStart cs s
  | .scheme => stepScheme cs base s
  | .noScheme => stepNoScheme cs base s
  | .specialRelativeOrAuthority => stepSpecialRelativeOrAuthority cs s
  | .pathOrAuthority => stepPathOrAuthority cs s
  | .relative => stepRelative cs base s
  | .relativeSlash => stepRelativeSlash cs base s
  | .specialAuthoritySlashes => stepSpecialAuthoritySlashes cs s
  | .specialAuthorityIgnoreSlashes => stepSpecialAuthorityIgnoreSlashes cs s
  | .authority => stepAuthority cs s
  | .host | .hostname => stepHost hostFn uts cs s
  | .port => stepPort cs s
  | .file => stepFile cs base s
  | .fileSlash => stepFileSlash cs base s
  | .fileHost => stepFileHost hostFn uts cs s
  | .pathStart => stepPathStart cs s
  | .path => stepPath cs s
  | .opaquePath => stepOpaquePath cs s
  | .query => stepQuery enc cs s
  | .fragment => stepFragment cs s

/-! ## Reference Termination & `basicURLParserLoop` -/

private theorem getElem?_some_lt {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp h).1

private theorem stepHost_next_decreases (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s s' : RefMachineState)
    (hptr : s.ptr ≤ cs.length) (h : stepHost hostFn uts cs s = .next s')
    (hst : s.state = .host ∨ s.state = .hostname) :
    s'.ptr ≤ cs.length ∧
    s'.state.rank * (cs.length + 1) + (cs.length - s'.ptr) <
      s.state.rank * (cs.length + 1) + (cs.length - s.ptr) := by
  unfold stepHost at h
  cases h0 : cs[s.ptr]? with
  | none =>
      rw [h0] at h;       by_cases hsp : (s.url.isSpecial && s.buffer.isEmpty) = true
      · simp [hsp] at h
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
        cases hres : hostFn uts (String.ofList s.buffer) (!s.url.isSpecial) with
        | mk hv herr =>
            rw [hres] at h
            cases hv with
            | none => cases h
            | some hh =>
                cases h
                rcases hst with h1 | h1 <;> exact ⟨hptr, by simp only [h1, ParserState.rank]; omega⟩
  | some ch =>
      have hlt : s.ptr < cs.length := getElem?_some_lt h0
      rw [h0] at h
      dsimp only at h
      by_cases hcol : ch = ':'
      · subst hcol
        by_cases hin : (!s.insideBrackets) = true
        · simp only [hin, ↓reduceIte] at h
          by_cases hemp : s.buffer.isEmpty = true
          · simp [hemp] at h
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
            cases hres : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
            | none => simp [hres] at h
            | some hh =>
                simp only [hres] at h; cases h; dsimp only
                rcases hst with h1 | h1 <;> exact ⟨by omega, by simp only [h1, ParserState.rank]; omega⟩
        · simp only [hin, Bool.false_eq_true, ↓reduceIte] at h; cases h; dsimp only
          rcases hst with h1 | h1 <;> exact ⟨by omega, by simp only [h1, ParserState.rank]; omega⟩
      · split at h
        · next he => exact False.elim (hcol (Option.some.inj he))
        · next ch' _ he =>
          cases he
          by_cases hdel : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
          · simp only [hdel, ↓reduceIte] at h
            by_cases hsp : (s.url.isSpecial && s.buffer.isEmpty) = true
            · simp [hsp] at h
            · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
              cases hres : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
              | none => simp [hres] at h
              | some hh =>
                  simp only [hres] at h; cases h; dsimp only
                  rcases hst with h1 | h1 <;> exact ⟨hptr, by simp only [h1, ParserState.rank]; omega⟩
          · simp only [hdel, Bool.false_eq_true, ↓reduceIte] at h; cases h; dsimp only
            rcases hst with h1 | h1 <;> exact ⟨by omega, by simp only [h1, ParserState.rank]; omega⟩
        · next he => cases he

private theorem stepFileHost_next_decreases (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s s' : RefMachineState)
    (hptr : s.ptr ≤ cs.length) (h : stepFileHost hostFn uts cs s = .next s') (hst : s.state = .fileHost) :
    s'.ptr ≤ cs.length ∧
    s'.state.rank * (cs.length + 1) + (cs.length - s'.ptr) <
      s.state.rank * (cs.length + 1) + (cs.length - s.ptr) := by
  unfold stepFileHost at h
  have hfin : ∀ {r : StepOutcome},
      (r = (if isWindowsDriveLetter (String.ofList s.buffer) then
          .next { s with state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
        else if s.buffer.isEmpty then
          .next { s with url := { s.url with host := some .empty }, state := .pathStart }
        else
          let res := hostFn uts (String.ofList s.buffer) false
          match res.value with
          | none => .fail (s.errors ++ res.errors)
          | some hh => .next
              { s with
                url := { s.url with host := some (fileLocalhost hh) }, buffer := [],
                state := .pathStart, errors := s.errors ++ res.errors })) →
      r = .next s' →
      s'.ptr ≤ cs.length ∧
      s'.state.rank * (cs.length + 1) + (cs.length - s'.ptr) <
        s.state.rank * (cs.length + 1) + (cs.length - s.ptr) := by
    intro r hr hnext
    rw [hr] at hnext
    by_cases hwd : isWindowsDriveLetter (String.ofList s.buffer) = true
    · simp only [hwd, ↓reduceIte] at hnext; cases hnext
      exact ⟨hptr, by simp only [hst, ParserState.rank]; omega⟩
    · simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hnext
      by_cases hemp : s.buffer.isEmpty = true
      · simp only [hemp, ↓reduceIte] at hnext; cases hnext
        exact ⟨hptr, by simp only [hst, ParserState.rank]; omega⟩
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hnext
        cases hres : (hostFn uts (String.ofList s.buffer) false).value with
        | none => simp [hres] at hnext
        | some hh =>
            simp only [hres] at hnext; cases hnext
            exact ⟨hptr, by simp only [hst, ParserState.rank]; omega⟩
  cases h0 : cs[s.ptr]? with
  | none => rw [h0] at h; exact hfin rfl h
  | some ch =>
      have hlt : s.ptr < cs.length := getElem?_some_lt h0
      rw [h0] at h
      by_cases hd : (ch == '/' || ch == '\\' || ch == '?' || ch == '#') = true
      · simp only [hd, ↓reduceIte] at h; exact hfin rfl h
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        cases h; dsimp only; exact ⟨by omega, by simp only [hst, ParserState.rank]; omega⟩

private theorem stepScheme_next_decreases (cs : List Char) (base : Option URLRecord)
    (s s' : RefMachineState) (h : stepScheme cs base s = .next s') (hst : s.state = .scheme) :
    s'.ptr ≤ cs.length ∧
    s'.state.rank * (cs.length + 1) + (cs.length - s'.ptr) <
      s.state.rank * (cs.length + 1) + (cs.length - s.ptr) := by
  unfold stepScheme at h
  cases h0 : cs[s.ptr]? with
  | none =>
      rw [h0] at h; cases h
      exact ⟨Nat.zero_le _, by simp only [hst, ParserState.rank]; omega⟩
  | some ch =>
      have hlt := getElem?_some_lt h0
      rw [h0] at h
      dsimp only at h
      by_cases hcont : isSchemeContChar ch = true
      · simp only [hcont, ↓reduceIte] at h; cases h; dsimp only
        exact ⟨by omega, by simp only [hst, ParserState.rank]; omega⟩
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hcol : (ch == ':') = true
        · simp only [hcol, ↓reduceIte] at h
          let u1 := { s.url with scheme := String.ofList s.buffer }
          by_cases hf : (u1.scheme == "file") = true
          · change (if (u1.scheme == "file") = true then _ else _) = _ at h
            simp only [hf, ↓reduceIte] at h; cases h; dsimp only
            exact ⟨Nat.min_le_right _ _, by simp only [hst, ParserState.rank]; omega⟩
          · change (if (u1.scheme == "file") = true then _ else _) = _ at h
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hsp : u1.isSpecial = true
            · change (if u1.isSpecial = true then _ else _) = _ at h
              simp only [hsp, ↓reduceIte] at h; cases h; dsimp only
              exact ⟨Nat.min_le_right _ _, by
                cases base <;> dsimp only <;> (try split) <;> simp only [hst, ParserState.rank] <;> omega⟩
            · change (if u1.isSpecial = true then _ else _) = _ at h
              simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hsl : (cs[s.ptr + 1]? == some '/') = true
              · simp only [hsl, ↓reduceIte] at h; cases h
                exact ⟨Nat.min_le_right _ _, by simp only [hst, ParserState.rank]; omega⟩
              · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h; cases h
                exact ⟨Nat.min_le_right _ _, by simp only [hst, ParserState.rank]; omega⟩
        · simp only [hcol, Bool.false_eq_true, ↓reduceIte] at h; cases h
          exact ⟨Nat.zero_le _, by simp only [hst, ParserState.rank]; omega⟩

private theorem stepFile_next_decreases (cs : List Char) (base : Option URLRecord)
    (s s' : RefMachineState) (hptr : s.ptr ≤ cs.length) (h : stepFile cs base s = .next s')
    (hst : s.state = .file) :
    s'.ptr ≤ cs.length ∧
    s'.state.rank * (cs.length + 1) + (cs.length - s'.ptr) <
      s.state.rank * (cs.length + 1) + (cs.length - s.ptr) := by
  unfold stepFile at h
  cases h0 : cs[s.ptr]? with
  | none =>
      rw [h0] at h;       cases base with
      | none => cases h; exact ⟨hptr, by simp only [hst, ParserState.rank]; omega⟩
      | some b =>
          by_cases hbf : (b.scheme == "file") = true
          · simp [hbf] at h
          · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h; cases h
            exact ⟨hptr, by simp only [hst, ParserState.rank]; omega⟩
  | some ch =>
      have hlt := getElem?_some_lt h0
      rw [h0] at h; dsimp only at h
      by_cases hsl : ch = '/'
      · subst hsl; cases h; dsimp only; exact ⟨by omega, by simp only [hst, ParserState.rank]; omega⟩
      · by_cases hbsl : ch = '\\'
        · subst hbsl; cases h; dsimp only; exact ⟨by omega, by simp only [hst, ParserState.rank]; omega⟩
        · split at h
          · next he => exact False.elim (hsl (Option.some.inj he))
          · next he => exact False.elim (hbsl (Option.some.inj he))
          cases base with
          | none => cases h; exact ⟨hptr, by simp only [hst, ParserState.rank]; omega⟩
          | some b =>
              by_cases hbf : (b.scheme == "file") = true
              · simp only [hbf, ↓reduceIte] at h
                by_cases hq : ch = '?'
                · subst hq; simp only at h; cases h; dsimp only; exact ⟨by omega, by simp only [hst, ParserState.rank]; omega⟩
                · by_cases hhash : ch = '#'
                  · subst hhash; simp only at h; cases h; dsimp only; exact ⟨by omega, by simp only [hst, ParserState.rank]; omega⟩
                  · split at h
                    · next he => exact False.elim (hq (Option.some.inj he))
                    · next he => exact False.elim (hhash (Option.some.inj he))
                    · by_cases hwdl : (!startsWithWindowsDriveLetterList (cs.drop s.ptr)) = true
                      · simp only [hwdl, ↓reduceIte] at h; cases h; dsimp only; exact ⟨hptr, by simp only [hst, ParserState.rank]; omega⟩
                      · simp only [hwdl, Bool.false_eq_true, ↓reduceIte] at h; cases h; dsimp only; exact ⟨hptr, by simp only [hst, ParserState.rank]; omega⟩
                    · next he => cases he
              · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h; cases h
                exact ⟨hptr, by simp only [hst, ParserState.rank]; omega⟩

private theorem urlStep_next_decreases (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s s' : RefMachineState) (hptr : s.ptr ≤ cs.length)
    (h : urlStep hostFn uts enc cs base s = .next s') :
    s'.ptr ≤ cs.length ∧
    s'.state.rank * (cs.length + 1) + (cs.length - s'.ptr) <
      s.state.rank * (cs.length + 1) + (cs.length - s.ptr) := by
  unfold urlStep at h
  cases hst : s.state with
  | schemeStart =>
      rw [hst] at h; unfold stepSchemeStart at h
      cases h0 : cs[s.ptr]? with
      | none => rw [h0] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
      | some ch =>
          have hlt := getElem?_some_lt h0
          rw [h0] at h; dsimp only at h; by_cases ha : isASCIIAlpha ch = true
          · simp only [ha, ↓reduceIte] at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
          · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
  | scheme => rw [hst] at h; simpa [hst] using stepScheme_next_decreases cs base s s' h hst
  | noScheme =>
      rw [hst] at h; unfold stepNoScheme at h
      cases base with
      | none => cases h
      | some b =>
          dsimp only at h
          by_cases hop : b.opaquePath = true
          · simp only [hop, ↓reduceIte] at h
            by_cases hsh : (cs[s.ptr]? == some '#') = true
            · simp only [hsh, ↓reduceIte] at h; cases h; dsimp only; exact ⟨Nat.min_le_right _ _, by simp only [ParserState.rank]; omega⟩
            · simp only [hsh, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [hop, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hnf : (b.scheme != "file") = true
            · simp only [hnf, ↓reduceIte] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
            · simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
  | specialRelativeOrAuthority =>
      rw [hst] at h; unfold stepSpecialRelativeOrAuthority at h
      by_cases hss : (cs[s.ptr]? == some '/' && cs[s.ptr + 1]? == some '/') = true
      · simp only [hss, ↓reduceIte] at h; cases h; dsimp only; exact ⟨Nat.min_le_right _ _, by simp only [ParserState.rank]; omega⟩
      · simp only [hss, Bool.false_eq_true, ↓reduceIte] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
  | pathOrAuthority =>
      rw [hst] at h; unfold stepPathOrAuthority at h
      by_cases hsl : (cs[s.ptr]? == some '/') = true
      · simp only [hsl, ↓reduceIte] at h; cases h; dsimp only; exact ⟨Nat.min_le_right _ _, by simp only [ParserState.rank]; omega⟩
      · simp only [hsl, Bool.false_eq_true, ↓reduceIte] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
  | relative =>
      rw [hst] at h; dsimp only at h; unfold stepRelative at h
      cases base with
      | none => cases h
      | some b =>
          cases h0 : cs[s.ptr]? with
          | none => rw [h0] at h; cases h
          | some ch =>
              have hlt := getElem?_some_lt h0
              rw [h0] at h; dsimp only at h
              by_cases hsl : ch = '/'
              · subst hsl; cases h; dsimp only; exact ⟨by omega, by simp only [ParserState.rank]; omega⟩
              · by_cases hbsl : ch = '\\'
                · subst hbsl
                  by_cases hsp : ({ s.url with scheme := b.scheme } : URLRecord).isSpecial = true
                  · simp only [hsp, ↓reduceIte] at h; cases h; dsimp only; exact ⟨by omega, by simp only [ParserState.rank]; omega⟩
                  · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h; cases h; dsimp only; exact ⟨hptr, by simp only [ParserState.rank]; omega⟩
                · by_cases hq : ch = '?'
                  · subst hq; cases h; dsimp only; exact ⟨by omega, by simp only [ParserState.rank]; omega⟩
                  · by_cases hsh : ch = '#'
                    · subst hsh; cases h; dsimp only; exact ⟨by omega, by simp only [ParserState.rank]; omega⟩
                    · split at h
                      · next he => exact False.elim (hsl (Option.some.inj he))
                      · next he => exact False.elim (hbsl (Option.some.inj he))
                      · next he => exact False.elim (hq (Option.some.inj he))
                      · next he => exact False.elim (hsh (Option.some.inj he))
                      · cases h; dsimp only; exact ⟨hptr, by simp only [ParserState.rank]; omega⟩
                      · next he => cases he
  | relativeSlash =>
      rw [hst] at h; dsimp only at h; unfold stepRelativeSlash at h
      cases h0 : cs[s.ptr]? with
      | none =>
          rw [h0] at h; dsimp only at h
          cases base with | none => cases h | some b => cases h; dsimp only; exact ⟨hptr, by simp only [ParserState.rank]; omega⟩
      | some ch =>
          have hlt := getElem?_some_lt h0
          rw [h0] at h
          by_cases hsl : ch = '/'
          · subst hsl
            by_cases hsp : s.url.isSpecial = true
            · simp only [hsp, ↓reduceIte] at h; cases h; dsimp only; exact ⟨by omega, by simp only [ParserState.rank]; omega⟩
            · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h; cases h; dsimp only; exact ⟨by omega, by simp only [ParserState.rank]; omega⟩
          · by_cases hbsl : ch = '\\'
            · subst hbsl
              by_cases hsp : s.url.isSpecial = true
              · simp only [hsp, ↓reduceIte] at h; cases h; dsimp only; exact ⟨by omega, by simp only [ParserState.rank]; omega⟩
              · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
                cases base with | none => cases h | some b => cases h; dsimp only; exact ⟨hptr, by simp only [ParserState.rank]; omega⟩
            · split at h
              · next he => exact False.elim (hsl (Option.some.inj he))
              · next he => exact False.elim (hbsl (Option.some.inj he))
              · cases base with | none => cases h | some b => cases h; dsimp only; exact ⟨hptr, by simp only [ParserState.rank]; omega⟩
  | specialAuthoritySlashes =>
      rw [hst] at h; unfold stepSpecialAuthoritySlashes at h
      by_cases hss : (cs[s.ptr]? == some '/' && cs[s.ptr + 1]? == some '/') = true
      · simp only [hss, ↓reduceIte] at h; cases h; dsimp only; exact ⟨Nat.min_le_right _ _, by simp only [ParserState.rank]; omega⟩
      · simp only [hss, Bool.false_eq_true, ↓reduceIte] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
  | specialAuthorityIgnoreSlashes =>
      rw [hst] at h; dsimp only at h; unfold stepSpecialAuthorityIgnoreSlashes at h
      cases h0 : cs[s.ptr]? with
      | none => rw [h0] at h; cases h; dsimp only; exact ⟨hptr, by simp only [ParserState.rank]; omega⟩
      | some ch =>
          have hlt := getElem?_some_lt h0
          rw [h0] at h
          by_cases hsl : ch = '/'
          · subst hsl; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
          · by_cases hbsl : ch = '\\'
            · subst hbsl; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
            · split at h
              · next he => exact False.elim (hsl (Option.some.inj he))
              · next he => exact False.elim (hbsl (Option.some.inj he))
              · cases h; dsimp only; exact ⟨hptr, by simp only [ParserState.rank]; omega⟩
  | authority =>
      rw [hst] at h; unfold stepAuthority at h
      cases h0 : cs[s.ptr]? with
      | none =>
          rw [h0] at h
          by_cases hae : (s.atSignSeen && s.buffer.isEmpty) = true
          · simp [hae] at h
          · simp only [hae, Bool.false_eq_true, ↓reduceIte] at h; cases h
            exact ⟨Nat.le_trans (Nat.sub_le _ _) hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
      | some ch =>
          have hlt := getElem?_some_lt h0
          rw [h0] at h;           by_cases hat : ch = '@'
          · subst hat; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
          · dsimp only at h
            split at h
            · next he => exact False.elim (hat (Option.some.inj he))
            · next c' _ he =>
                cases he
                by_cases hdel : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
                · simp only [hdel, ↓reduceIte] at h
                  by_cases hae : (s.atSignSeen && s.buffer.isEmpty) = true
                  · simp [hae] at h
                  · simp only [hae, Bool.false_eq_true, ↓reduceIte] at h; cases h
                    exact ⟨Nat.le_trans (Nat.sub_le _ _) hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
                · simp only [hdel, Bool.false_eq_true, ↓reduceIte] at h; cases h
                  dsimp only
                  exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
            · next he => cases he
  | host => rw [hst] at h; simpa [hst] using stepHost_next_decreases hostFn uts cs s s' hptr h (.inl hst)
  | hostname => rw [hst] at h; simpa [hst] using stepHost_next_decreases hostFn uts cs s s' hptr h (.inr hst)
  | port =>
      rw [hst] at h; unfold stepPort at h
      cases h0 : cs[s.ptr]? with
      | none =>
          rw [h0] at h
          by_cases hemp : (!s.buffer.isEmpty) = true
          · simp only [hemp, ↓reduceIte] at h
            cases hp : parsePortBuffer s.url.scheme s.buffer with
            | error e => simp [hp] at h
            | ok p? => simp only [hp] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h; cases h
            exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
      | some ch =>
          have hlt := getElem?_some_lt h0
          rw [h0] at h;           by_cases hdig : isASCIIDigit ch = true
          · simp only [hdig, ↓reduceIte] at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
          · simp only [hdig, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hdel : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
            · simp only [hdel, ↓reduceIte] at h
              by_cases hemp : (!s.buffer.isEmpty) = true
              · simp only [hemp, ↓reduceIte] at h
                cases hp : parsePortBuffer s.url.scheme s.buffer with
                | error e => simp [hp] at h
                | ok p? => simp only [hp] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
              · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h; cases h
                exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
            · simp only [hdel, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | file => rw [hst] at h; simpa [hst] using stepFile_next_decreases cs base s s' hptr h hst
  | fileSlash =>
      rw [hst] at h; unfold stepFileSlash at h
      cases h0 : cs[s.ptr]? with
      | none => rw [h0] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
      | some ch =>
          have hlt := getElem?_some_lt h0
          rw [h0] at h;           by_cases hsl : ch = '/'
          · subst hsl; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
          · by_cases hbsl : ch = '\\'
            · subst hbsl; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
            · dsimp only at h
              split at h
              · next he => exact False.elim (hsl (Option.some.inj he))
              · next he => exact False.elim (hbsl (Option.some.inj he))
              · cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
  | fileHost => rw [hst] at h; simpa [hst] using stepFileHost_next_decreases hostFn uts cs s s' hptr h hst
  | pathStart =>
      rw [hst] at h; unfold stepPathStart at h
      by_cases hsp : s.url.isSpecial = true
      · simp only [hsp, ↓reduceIte] at h
        cases h0 : cs[s.ptr]? with
        | none => rw [h0] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
        | some ch =>
            have hlt := getElem?_some_lt h0
            rw [h0] at h;             by_cases hsl : ch = '/'
            · subst hsl; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
            · by_cases hbsl : ch = '\\'
              · subst hbsl; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
              · split at h
                · next he => exact False.elim (hsl (Option.some.inj he))
                · next he => exact False.elim (hbsl (Option.some.inj he))
                · cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
        cases h0 : cs[s.ptr]? with
        | none => rw [h0] at h; cases h
        | some ch =>
            have hlt := getElem?_some_lt h0
            rw [h0] at h;             by_cases hq : ch = '?'
            · subst hq; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
            · by_cases hsh : ch = '#'
              · subst hsh; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
              · by_cases hsl : ch = '/'
                · subst hsl; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
                · have hnot : ∀ (a b c r d : StepOutcome), (match some ch with
                      | some '?' => a
                      | some '#' => b
                      | some '/' => c
                      | some _ => r
                      | none => d) = r := by
                    intro a b c r d; split
                    · next he => exact False.elim (hq (Option.some.inj he))
                    · next he => exact False.elim (hsh (Option.some.inj he))
                    · next he => exact False.elim (hsl (Option.some.inj he))
                    · rfl
                    · next he => cases he
                  rw [hnot] at h; cases h; dsimp only; exact ⟨hptr, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
  | path =>
      rw [hst] at h; unfold stepPath at h
      cases h0 : cs[s.ptr]? with
      | none => rw [h0] at h; cases h
      | some ch =>
          have hlt := getElem?_some_lt h0
          rw [h0] at h;           by_cases hdel : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
          · simp only [hdel, ↓reduceIte] at h
            by_cases hq : ch = '?'
            · subst hq; simp only [beq_self_eq_true, ↓reduceIte] at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
            · by_cases hsh : ch = '#'
              · subst hsh; simp only [beq_self_eq_true, ↓reduceIte] at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
              · simp only [beq_false_of_ne hq, beq_false_of_ne hsh, Bool.false_eq_true, ↓reduceIte] at h
                cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
          · simp only [hdel, Bool.false_eq_true, ↓reduceIte] at h; cases h; dsimp only
            exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
  | opaquePath =>
      rw [hst] at h; unfold stepOpaquePath at h
      cases h0 : cs[s.ptr]? with
      | none => rw [h0] at h; cases h
      | some ch =>
          have hlt := getElem?_some_lt h0
          rw [h0] at h;           by_cases hq : ch = '?'
          · subst hq; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
          · by_cases hsh : ch = '#'
            · subst hsh; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
            · by_cases hsp : ch = ' '
              · subst hsp; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
              · have hnot : ∀ (a b c d : StepOutcome) (f : Char → StepOutcome),
                    (match some ch with
                    | some '?' => a
                    | some '#' => b
                    | some ' ' => c
                    | some val => f val
                    | none => d) = f ch := by
                  intro a b c d f; split
                  · next he => exact False.elim (hq (Option.some.inj he))
                  · next he => exact False.elim (hsh (Option.some.inj he))
                  · next he => exact False.elim (hsp (Option.some.inj he))
                  · next c' _ he => cases he; rfl
                  · next he => cases he
                rw [hnot] at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
  | query =>
      rw [hst] at h; unfold stepQuery at h
      cases h0 : cs[s.ptr]? with
      | none => rw [h0] at h; cases h
      | some ch =>
          have hlt := getElem?_some_lt h0
          rw [h0] at h;           by_cases hsh : ch = '#'
          · subst hsh; simp only at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
          · have hnot : ∀ (a d : StepOutcome) (f : Char → StepOutcome),
                (match some ch with | some '#' => a | some val => f val | none => d) = f ch := by
              intro a d f; split
              · next he => exact False.elim (hsh (Option.some.inj he))
              · next c' _ he => cases he; rfl
              · next he => cases he
            rw [hnot] at h; cases h; dsimp only; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩
  | fragment =>
      rw [hst] at h; unfold stepFragment at h
      cases h0 : cs[s.ptr]? with
      | none => rw [h0] at h; cases h
      | some ch => rw [h0] at h; cases h; dsimp only; have hlt := getElem?_some_lt h0; exact ⟨by omega, by (try rw [hst]); simp only [ParserState.rank]; omega⟩

def basicURLParserLoop (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : RefMachineState) (hptr : s.ptr ≤ cs.length) : ParseOutcome URLRecord :=
  match hres : urlStep hostFn uts enc cs base s with
  | .done u errs => ⟨some u, errs⟩
  | .fail errs => ⟨none, errs⟩
  | .next s' =>
      have hdec := urlStep_next_decreases hostFn uts enc cs base s s' hptr hres
      basicURLParserLoop hostFn uts enc cs base s' hdec.1
termination_by s.state.rank * (cs.length + 1) + (cs.length - s.ptr)

def basicURLParserWith (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord := none) :
    ParseOutcome URLRecord :=
  let (cs, preErrs) := preprocessInputList input.toList
  let init : RefMachineState :=
    { url := {}, state := .schemeStart, buffer := [], atSignSeen := false,
      insideBrackets := false, passwordTokenSeen := false, ptr := 0, errors := preErrs }
  basicURLParserLoop hostFn uts enc cs base init (Nat.zero_le _)

def basicURLParser_unmodified (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  basicURLParserWith hostParser_unmodified uts enc input base

def basicURLParser_patched (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  basicURLParserWith (fun u s b => hostParser u.toOracle s b) uts enc input base

/-! ## Bridging `StepM` / `URL.Spec.basicURLParserFull` to `urlStep` & `basicURLParserLoop` -/

def toSpecState (s : RefMachineState) : URL.Spec.URLMachineState :=
  { url := s.url
    state := s.state
    buffer := s.buffer
    atSignSeen := s.atSignSeen
    insideBrackets := s.insideBrackets
    passwordTokenSeen := s.passwordTokenSeen
    errors := s.errors }

def outcomeOfStepMachine :
    URLRecord × List ValidationError × Bool ⊕ URL.Spec.URLMachineState × Nat → StepOutcome
  | .inl (u, errs, false) => .done u errs
  | .inl (_, errs, true) => .fail errs
  | .inr (st, ptr) =>
      .next
        { url := st.url
          state := st.state
          buffer := st.buffer
          atSignSeen := st.atSignSeen
          insideBrackets := st.insideBrackets
          passwordTokenSeen := st.passwordTokenSeen
          ptr := ptr
          errors := st.errors }

/-! ### `StepM` Execution Combinators -/

private theorem stepM_bind {α β : Type} (m : StepM α) (f : α → StepM β) (st : URLMachineState) :
    ((m >>= f).run).run st =
      match (m.run).run st with
      | (.ok a, st') => ((f a).run).run st'
      | (.error e, st') => (.error e, st') := by
  cases h : ((m.run).run st) with
  | mk res st' =>
      simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run,
        StateT.bind, StateT.run, Pure.pure] at h ⊢
      rw [h]
      cases res <;> rfl

private theorem stepM_pure {α : Type} (a : α) (st : URLMachineState) :
    ((pure a : StepM α).run).run st = (.ok a, st) := by
  cases st; rfl

private theorem stepM_ite {α : Type} (p : Prop) [Decidable p] (t e : StepM α) (st : URLMachineState) :
    ((if p then t else e).run).run st = if p then (t.run).run st else (e.run).run st := by
  split <;> rfl

private theorem stepM_stay {α : Type} (st : URLMachineState) :
    ((stay : StepM α).run).run st = (.error .stay, st) := rfl

private theorem stepM_transitionTo {α : Type} (s : ParserState) (st : URLMachineState) :
    ((transitionTo s : StepM α).run).run st = (.error (.advanceTo s), st) := rfl

private theorem stepM_reconsumeIn {α : Type} (s : ParserState) (st : URLMachineState) :
    ((reconsumeIn s : StepM α).run).run st = (.error (.reconsumeIn s), st) := rfl

private theorem stepM_skipOneTo {α : Type} (s : ParserState) (st : URLMachineState) :
    ((skipOneTo s : StepM α).run).run st = (.error (.skipOneTo s), st) := rfl

private theorem stepM_rewindBufferTo {α : Type} (s : ParserState) (st : URLMachineState) :
    ((rewindBufferTo s : StepM α).run).run st = (.error (.rewindBufferTo s), st) := rfl

private theorem stepM_startOverIn {α : Type} (s : ParserState) (st : URLMachineState) :
    ((startOverIn s : StepM α).run).run st = (.error (.startOverIn s), st) := rfl

private theorem stepM_finish {α : Type} (st : URLMachineState) :
    ((finish : StepM α).run).run st = (.error .finish, st) := rfl

private theorem stepM_fail {α : Type} (st : URLMachineState) :
    ((fail : StepM α).run).run st = (.error .fail, st) := rfl

private theorem stepM_validationError (err : ValidationError) (st : URLMachineState) :
    ((validationError err).run).run st = (.ok (), { st with errors := st.errors ++ [err] }) := rfl

private theorem stepM_getURL (st : URLMachineState) :
    ((getURL).run).run st = (.ok st.url, st) := rfl

private theorem stepM_setURL (u : URLRecord) (st : URLMachineState) :
    ((setURL u).run).run st = (.ok (), { st with url := u }) := rfl

private theorem stepM_modifyURL (f : URLRecord → URLRecord) (st : URLMachineState) :
    ((modifyURL f).run).run st = (.ok (), { st with url := f st.url }) := rfl

private theorem stepM_getBuffer (st : URLMachineState) :
    ((getBuffer).run).run st = (.ok st.buffer, st) := rfl

private theorem stepM_getBufferString (st : URLMachineState) :
    ((getBufferString).run).run st = (.ok (String.ofList st.buffer), st) := rfl

private theorem stepM_clearBuffer (st : URLMachineState) :
    ((clearBuffer).run).run st = (.ok (), { st with buffer := [] }) := rfl

private theorem stepM_appendBuffer (c : Char) (st : URLMachineState) :
    ((appendBuffer c).run).run st = (.ok (), { st with buffer := st.buffer ++ [c] }) := rfl

private theorem stepM_appendBufferStr (str : String) (st : URLMachineState) :
    ((appendBufferStr str).run).run st = (.ok (), { st with buffer := st.buffer ++ str.toList }) := rfl

private theorem stepM_getAtSignSeen (st : URLMachineState) :
    ((getAtSignSeen).run).run st = (.ok st.atSignSeen, st) := rfl

private theorem stepM_setAtSignSeen (b : Bool) (st : URLMachineState) :
    ((setAtSignSeen b).run).run st = (.ok (), { st with atSignSeen := b }) := rfl

private theorem stepM_getInsideBrackets (st : URLMachineState) :
    ((getInsideBrackets).run).run st = (.ok st.insideBrackets, st) := rfl

private theorem stepM_setInsideBrackets (b : Bool) (st : URLMachineState) :
    ((setInsideBrackets b).run).run st = (.ok (), { st with insideBrackets := b }) := rfl

private theorem stepM_getPasswordTokenSeen (st : URLMachineState) :
    ((getPasswordTokenSeen).run).run st = (.ok st.passwordTokenSeen, st) := rfl

private theorem stepM_setPasswordTokenSeen (b : Bool) (st : URLMachineState) :
    ((setPasswordTokenSeen b).run).run st = (.ok (), { st with passwordTokenSeen := b }) := rfl

private theorem stepM_setScheme (scheme : String) (st : URLMachineState) :
    ((setScheme scheme).run).run st = (.ok (), { st with url := { st.url with scheme := scheme } }) := rfl

private theorem stepM_setHost (host : Option Host) (st : URLMachineState) :
    ((setHost host).run).run st = (.ok (), { st with url := { st.url with host := host } }) := rfl

private theorem stepM_setPort (port : Option UInt16) (st : URLMachineState) :
    ((setPort port).run).run st = (.ok (), { st with url := { st.url with port := port } }) := rfl

private theorem stepM_setQuery (query : Option String) (st : URLMachineState) :
    ((setQuery query).run).run st = (.ok (), { st with url := { st.url with query := query } }) := rfl

private theorem stepM_setFragment (frag : Option String) (st : URLMachineState) :
    ((setFragment frag).run).run st = (.ok (), { st with url := { st.url with fragment := frag } }) := rfl

private theorem stepM_setPath (path : URLPath) (st : URLMachineState) :
    ((setPath path).run).run st = (.ok (), { st with url := { st.url with path := path } }) := rfl

private theorem stepM_setOpaquePath (seg : String) (st : URLMachineState) :
    ((setOpaquePath seg).run).run st = (.ok (), { st with url := { st.url with path := .opaque seg } }) := rfl

private theorem stepM_shortenURLPath (st : URLMachineState) :
    ((shortenURLPath).run).run st = (.ok (), { st with url := st.url.shortenPath }) := rfl

private theorem stepM_appendPathSegment (seg : String) (st : URLMachineState) :
    ((appendPathSegment seg).run).run st =
      (.ok (), { st with url := { st.url with path := appendPathSegmentRef st.url.path seg } }) := by
  rcases st with ⟨u, st0, buf, a1, i1, p1, e1⟩
  rcases u with ⟨sc, un, pw, ho, po, pa, qu, fr⟩
  cases pa <;> rfl

private theorem stepM_appendOpaquePath (chunk : String) (st : URLMachineState) :
    ((appendOpaquePath chunk).run).run st =
      (.ok (), { st with url := { st.url with path := appendOpaquePathRef st.url.path chunk } }) := by
  rcases st with ⟨u, st0, buf, a1, i1, p1, e1⟩
  rcases u with ⟨sc, un, pw, ho, po, pa, qu, fr⟩
  cases pa <;> rfl

private theorem stepM_appendQuery (chunk : String) (st : URLMachineState) :
    ((appendQuery chunk).run).run st =
      (.ok (), { st with url := { st.url with query := some (st.url.query.getD "" ++ chunk) } }) := rfl

private theorem stepM_appendFragment (chunk : String) (st : URLMachineState) :
    ((appendFragment chunk).run).run st =
      (.ok (), { st with url := { st.url with fragment := some (st.url.fragment.getD "" ++ chunk) } }) := rfl

private theorem stepM_copyAuthorityFrom (b : URLRecord) (st : URLMachineState) :
    ((copyAuthorityFrom b).run).run st =
      (.ok (), { st with url := { st.url with
        username := b.username, password := b.password, host := b.host, port := b.port } }) := rfl

private theorem stepM_copyAuthorityPathQueryFrom (b : URLRecord) (st : URLMachineState) :
    ((copyAuthorityPathQueryFrom b).run).run st =
      (.ok (), { st with url := { st.url with
        username := b.username, password := b.password, host := b.host, port := b.port,
        path := b.path, query := b.query } }) := rfl

private theorem stepM_parseHostOrFail (oracle : DomainOracle) (input : String) (isOpaque : Bool)
    (st : URLMachineState) :
    ((parseHostOrFail oracle input isOpaque).run).run st =
      let outcome := hostParser oracle input isOpaque
      let st' := { st with errors := st.errors ++ outcome.errors }
      match outcome.value with
      | some h => (.ok h, st')
      | none => (.error .fail, st') := by
  unfold parseHostOrFail
  rw [stepM_bind]
  have hmod : ((modify fun s => { s with errors := s.errors ++ (hostParser oracle input isOpaque).errors } :
      StepM Unit).run).run st =
      (.ok (), { st with errors := st.errors ++ (hostParser oracle input isOpaque).errors }) := rfl
  rw [hmod]
  dsimp only
  cases hv : (hostParser oracle input isOpaque).value with
  | none => simp; rfl
  | some h => simp; rfl

private theorem head?_drop (cs : List Char) (idx : Nat) :
    (cs.drop idx).head? = cs[idx]? := by
  induction idx generalizing cs with
  | zero => cases cs <;> simp
  | succ n ih =>
      cases cs with
      | nil => simp
      | cons _ xs => simp [ih xs]

private theorem remainingStartsWith_drop (ch : Char) (cs : List Char) (idx : Nat) :
    remainingStartsWith ch (cs.drop idx) = (cs[idx]? == some ch) := by
  simp only [remainingStartsWith, head?_drop]

private theorem remainingStartsWithDoubleSlash_drop (cs : List Char) (idx : Nat) :
    remainingStartsWithDoubleSlash (cs.drop idx) =
      (cs[idx]? == some '/' && cs[idx + 1]? == some '/') := by
  induction idx generalizing cs with
  | zero =>
      cases cs with
      | nil => rfl
      | cons a rest =>
          cases rest with
          | nil => simp [remainingStartsWithDoubleSlash]
          | cons b _ =>
              by_cases ha : a = '/' <;> by_cases hb : b = '/' <;>
                simp [remainingStartsWithDoubleSlash, ha, hb]
  | succ n ih =>
      cases cs with
      | nil => simp [remainingStartsWithDoubleSlash]
      | cons _ xs =>
          simp only [List.drop_succ_cons, List.getElem?_cons_succ]
          exact ih xs

private theorem hasTwoHexAfter_eq_drop (cs : List Char) (idx : Nat) :
    hasTwoHexAfter cs idx =
      match cs.drop idx with
      | h1 :: h2 :: _ => isASCIIHexDigit h1 && isASCIIHexDigit h2
      | _ => false := by
  induction idx generalizing cs with
  | zero => rcases cs with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> simp [hasTwoHexAfter]
  | succ n ih =>
      cases cs with
      | nil => simp [hasTwoHexAfter]
      | cons c xs =>
          have hstep : hasTwoHexAfter (c :: xs) (n + 1) = hasTwoHexAfter xs n := by
            unfold hasTwoHexAfter
            have h1 : (c :: xs)[n + 1]? = xs[n]? := rfl
            have h2 : (c :: xs)[n + 1 + 1]? = xs[n + 1]? := rfl
            rw [h1, h2]
          rw [hstep, List.drop_succ_cons, ih xs]

private theorem stepM_validateURLUnit_drop (ch : Char) (cs : List Char) (ptr : Nat)
    (st : URLMachineState) :
    ((validateURLUnit ch (cs.drop (ptr + 1))).run).run st =
      (.ok (), { st with errors := st.errors ++ validateURLUnitAt cs ptr ch }) := by
  unfold validateURLUnit validateURLUnitAt
  rw [hasTwoHexAfter_eq_drop]
  by_cases h1 : (!isURLCodePoint ch && ch != '%') = true
  · simp [h1, stepM_validationError]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (ch == '%') = true
    · simp only [h2, ↓reduceIte, Bool.true_and]
      cases cs.drop (ptr + 1) with
      | nil => simp [stepM_validationError]
      | cons a rest =>
          cases rest with
          | nil => simp [stepM_validationError]
          | cons b _ =>
              by_cases hex : (isASCIIHexDigit a && isASCIIHexDigit b) = true
              · simp only [hex, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_nil]
                exact stepM_pure () st
              · simp [hex, stepM_validationError]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.append_nil]
      exact stepM_pure () st

private def stepForState (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (ptr : Nat) (base : Option URLRecord) (stateOverride : Option ParserState) :
    ParserState → StepM Unit
  | .schemeStart => schemeStartState cs[ptr]? stateOverride
  | .scheme => schemeState cs[ptr]? (cs.drop (ptr + 1)) base stateOverride
  | .noScheme => noSchemeState cs[ptr]? base
  | .specialRelativeOrAuthority => specialRelativeOrAuthorityState cs[ptr]? (cs.drop (ptr + 1))
  | .pathOrAuthority => pathOrAuthorityState cs[ptr]?
  | .relative => relativeState cs[ptr]? base
  | .relativeSlash => relativeSlashState cs[ptr]? base
  | .specialAuthoritySlashes => specialAuthoritySlashesState cs[ptr]? (cs.drop (ptr + 1))
  | .specialAuthorityIgnoreSlashes => specialAuthorityIgnoreSlashesState cs[ptr]?
  | .authority => authorityState cs[ptr]?
  | .host | .hostname => hostState oracle cs[ptr]? stateOverride
  | .port => portState cs[ptr]? stateOverride
  | .file => fileState cs[ptr]? (cs.drop ptr) base
  | .fileSlash => fileSlashState cs[ptr]? (cs.drop ptr) base
  | .fileHost => fileHostState oracle cs[ptr]? stateOverride
  | .pathStart => pathStartState cs[ptr]? stateOverride
  | .path => pathState cs[ptr]? (cs.drop (ptr + 1)) stateOverride
  | .opaquePath => opaquePathState cs[ptr]? (cs.drop (ptr + 1))
  | .query => queryState codec cs[ptr]? (cs.drop (ptr + 1)) stateOverride
  | .fragment => fragmentState cs[ptr]? (cs.drop (ptr + 1))

private theorem dispatchState_run (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (ptr : Nat) (base : Option URLRecord) (stateOverride : Option ParserState)
    (st : URLMachineState) :
    ((dispatchState oracle codec cs ptr base stateOverride).run).run st =
      ((stepForState oracle codec cs ptr base stateOverride st.state).run).run st := by
  unfold dispatchState
  rw [stepM_bind]
  have hget : ((get : StepM URLMachineState).run).run st = (.ok st, st) := by cases st; rfl
  rw [hget]
  cases hst : st.state <;> simp [stepForState, hst] <;> rfl

/-! ### Per-State `stepMachine` <-> `urlStep` Lemmas (`stateOverride = none`) -/

private theorem stepMachine_schemeStart (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .schemeStart) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepSchemeStart cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold schemeStartState stepSchemeStart
  cases h0 : cs[s.ptr]? with
  | none => rfl
  | some ch =>
      have hlt := getElem?_some_lt h0
      simp only [Option.isNone_none, ↓reduceIte]
      by_cases ha : isASCIIAlpha ch = true
      · simp [ha, stepM_bind, stepM_appendBuffer, stepM_transitionTo, outcomeOfStepMachine]
        exact Nat.min_eq_left hlt
      · simp [ha, stepM_reconsumeIn, outcomeOfStepMachine]

private theorem stepMachine_scheme (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .scheme) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepScheme cs base s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold schemeState stepScheme
  cases h0 : cs[s.ptr]? with
  | none =>
      simp [stepM_bind, stepM_clearBuffer, stepM_startOverIn, outcomeOfStepMachine]
  | some ch =>
      have hlt := getElem?_some_lt h0
      by_cases hcont : isSchemeContChar ch = true
      · simp [hcont, hlt, stepM_bind, stepM_appendBuffer, stepM_stay, outcomeOfStepMachine, hst]
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        by_cases hcol : (ch == ':') = true
        · simp only [hcol, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
            stepM_bind, stepM_getBufferString, stepM_setScheme, stepM_clearBuffer, stepM_getURL]
          let u1 := { s.url with scheme := String.ofList s.buffer }
          by_cases hf : (u1.scheme == "file") = true
          · simp only [u1] at hf
            simp only [hf, ↓reduceIte, remainingStartsWithDoubleSlash_drop]
            by_cases hsl : (cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/') = true
            · simp [hsl, stepM_transitionTo, outcomeOfStepMachine]
            · simp [hsl, stepM_bind, stepM_validationError, stepM_transitionTo, outcomeOfStepMachine]
          · simp only [u1] at hf
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            by_cases hsp : u1.isSpecial = true
            · simp only [u1] at hsp
              simp only [hsp, ↓reduceIte]
              cases base with
              | none => simp [stepM_transitionTo, outcomeOfStepMachine]
              | some b =>
                  by_cases hb : (b.scheme == String.ofList s.buffer) = true
                  · simp [hb, stepM_transitionTo, outcomeOfStepMachine]
                  · simp [hb, stepM_transitionTo, outcomeOfStepMachine]
            · simp only [u1] at hsp
              simp only [hsp, Bool.false_eq_true, ↓reduceIte, remainingStartsWith_drop]
              by_cases hsl : (cs[s.ptr + 1]? == some '/') = true
              · simp [hsl, stepM_skipOneTo, outcomeOfStepMachine]
              · simp [hsl, stepM_bind, stepM_setOpaquePath, stepM_transitionTo, outcomeOfStepMachine]
        · simp [hcol, stepM_bind, stepM_clearBuffer, stepM_startOverIn, outcomeOfStepMachine]

private theorem stepMachine_noScheme (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .noScheme) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepNoScheme cs base s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold noSchemeState stepNoScheme
  cases base with
  | none => simp [stepM_bind, stepM_validationError, stepM_fail, outcomeOfStepMachine]
  | some b =>
      by_cases hop : b.opaquePath = true
      · simp only [hop, ↓reduceIte]
        by_cases hsh : (cs[s.ptr]? == some '#') = true
        · simp [hsh, stepM_bind, stepM_setURL, stepM_transitionTo, outcomeOfStepMachine]
        · simp [hsh, stepM_bind, stepM_validationError, stepM_fail, outcomeOfStepMachine]
      · simp only [hop, Bool.false_eq_true, ↓reduceIte]
        by_cases hf : (b.scheme != "file") = true
        · simp [hf, stepM_reconsumeIn, outcomeOfStepMachine]
        · simp [hf, stepM_reconsumeIn, outcomeOfStepMachine]

private theorem stepMachine_specialRelativeOrAuthority (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState)
    (hst : s.state = .specialRelativeOrAuthority) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepSpecialRelativeOrAuthority cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold specialRelativeOrAuthorityState stepSpecialRelativeOrAuthority
  simp only [remainingStartsWith_drop]
  by_cases h1 : (cs[s.ptr]? == some '/' && cs[s.ptr + 1]? == some '/') = true
  · simp [h1, stepM_skipOneTo, outcomeOfStepMachine]
  · simp [h1, stepM_bind, stepM_validationError, stepM_reconsumeIn, outcomeOfStepMachine]

private theorem stepMachine_pathOrAuthority (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState)
    (hst : s.state = .pathOrAuthority) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepPathOrAuthority cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold pathOrAuthorityState stepPathOrAuthority
  by_cases h1 : (cs[s.ptr]? == some '/') = true
  · simp [h1, stepM_transitionTo, outcomeOfStepMachine]
  · simp [h1, stepM_reconsumeIn, outcomeOfStepMachine]

private theorem stepMachine_relative (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .relative) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepRelative cs base s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold relativeState stepRelative
  cases base with
  | none => simp [stepM_fail, outcomeOfStepMachine]
  | some b =>
      simp only [stepM_bind, stepM_setScheme, stepM_getURL]
      cases h0 : cs[s.ptr]? with
      | none =>
          simp [stepM_bind, stepM_copyAuthorityPathQueryFrom, stepM_finish, outcomeOfStepMachine]
      | some ch =>
          have hlt := getElem?_some_lt h0
          by_cases hsl : ch = '/'
          · subst hsl
            simp [stepM_transitionTo, outcomeOfStepMachine, Nat.min_eq_left hlt]
          · by_cases hbsl : ch = '\\'
            · subst hbsl
              by_cases hsp : URLRecord.isSpecial { s.url with scheme := b.scheme } = true
              · simp [hsp, stepM_bind, stepM_validationError, stepM_transitionTo,
                  outcomeOfStepMachine, Nat.min_eq_left hlt]
              · simp [hsp, stepM_bind, stepM_copyAuthorityPathQueryFrom, stepM_setQuery,
                  stepM_shortenURLPath, stepM_reconsumeIn, outcomeOfStepMachine]
            · by_cases hq : ch = '?'
              · subst hq
                simp [stepM_bind, stepM_copyAuthorityPathQueryFrom, stepM_setQuery,
                  stepM_transitionTo, outcomeOfStepMachine, Nat.min_eq_left hlt]
              · by_cases hsh : ch = '#'
                · subst hsh
                  simp [stepM_bind, stepM_copyAuthorityPathQueryFrom, stepM_setFragment,
                    stepM_transitionTo, outcomeOfStepMachine, Nat.min_eq_left hlt]
                · have hne_sl : (some ch == some '/') = false := by simp [hsl]
                  have hne_bsl : (some ch == some '\\') = false := by simp [hbsl]
                  have hne_q : (some ch == some '?') = false := by simp [hq]
                  have hne_sh : (some ch == some '#') = false := by simp [hsh]
                  have hrhs : ∀ (a b c d : StepOutcome) (f : Char → StepOutcome) (e : StepOutcome),
                      (match some ch with | some '/' => a | some '\\' => b | some '?' => c | some '#' => d | some c' => f c' | none => e) = f ch := by
                    intro a b c d f e
                    split
                    · next he => exact False.elim (hsl (Option.some.inj he))
                    · next he => exact False.elim (hbsl (Option.some.inj he))
                    · next he => exact False.elim (hq (Option.some.inj he))
                    · next he => exact False.elim (hsh (Option.some.inj he))
                    · next c' _ he => cases he; rfl
                    · next he => cases he
                  rw [hrhs]
                  simp only [hne_sl, hne_bsl, hne_q, hne_sh, Bool.and_false, Bool.false_eq_true,
                    ↓reduceIte, Option.isSome_some, stepM_bind, stepM_copyAuthorityPathQueryFrom,
                    stepM_setQuery, stepM_shortenURLPath, stepM_reconsumeIn, outcomeOfStepMachine]

private theorem stepMachine_relativeSlash (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState)
    (hst : s.state = .relativeSlash) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepRelativeSlash cs base s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold relativeSlashState stepRelativeSlash
  simp only [stepM_bind, stepM_getURL]
  cases h0 : cs[s.ptr]? with
  | none =>
      cases base with
      | none => simp [stepM_fail, outcomeOfStepMachine]
      | some b => simp [stepM_bind, stepM_copyAuthorityFrom, stepM_reconsumeIn, outcomeOfStepMachine]
  | some ch =>
      have hlt := getElem?_some_lt h0
      by_cases hsl : ch = '/'
      · subst hsl
        by_cases hsp : s.url.isSpecial = true
        · simp [hsp, stepM_transitionTo, outcomeOfStepMachine, Nat.min_eq_left hlt]
        · simp [hsp, stepM_transitionTo, outcomeOfStepMachine, Nat.min_eq_left hlt]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          by_cases hsp : s.url.isSpecial = true
          · simp [hsp, stepM_bind, stepM_validationError, stepM_transitionTo,
              outcomeOfStepMachine, Nat.min_eq_left hlt]
          · simp only [hsp, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
            cases base with
            | none => simp [stepM_fail, outcomeOfStepMachine]
            | some b => simp [stepM_bind, stepM_copyAuthorityFrom, stepM_reconsumeIn, outcomeOfStepMachine]
        · have hne_sl : (some ch == some '/') = false := by simp [hsl]
          have hne_bsl : (some ch == some '\\') = false := by simp [hbsl]
          have hrhs : ∀ (a b r : StepOutcome),
              (match some ch with | some '/' => a | some '\\' => b | _ => r) = r := by
            intro a b r; split <;> first
              | exact False.elim (hsl (Option.some.inj ‹_›))
              | exact False.elim (hbsl (Option.some.inj ‹_›))
              | rfl
          rw [hrhs]
          simp only [hne_sl, hne_bsl, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          cases base with
          | none => simp [stepM_fail, outcomeOfStepMachine]
          | some b => simp [stepM_bind, stepM_copyAuthorityFrom, stepM_reconsumeIn, outcomeOfStepMachine]

private theorem stepMachine_specialAuthoritySlashes (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState)
    (hst : s.state = .specialAuthoritySlashes) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepSpecialAuthoritySlashes cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold specialAuthoritySlashesState stepSpecialAuthoritySlashes
  simp only [remainingStartsWith_drop]
  by_cases h1 : (cs[s.ptr]? == some '/' && cs[s.ptr + 1]? == some '/') = true
  · simp [h1, stepM_skipOneTo, outcomeOfStepMachine]
  · simp [h1, stepM_bind, stepM_validationError, stepM_reconsumeIn, outcomeOfStepMachine]

private theorem stepMachine_specialAuthorityIgnoreSlashes (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState)
    (hst : s.state = .specialAuthorityIgnoreSlashes) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepSpecialAuthorityIgnoreSlashes cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold specialAuthorityIgnoreSlashesState stepSpecialAuthorityIgnoreSlashes
  cases h0 : cs[s.ptr]? with
  | none =>
      simp [stepM_reconsumeIn, outcomeOfStepMachine]
  | some ch =>
      have hlt := getElem?_some_lt h0
      by_cases hsl : ch = '/'
      · subst hsl; simp [hlt, stepM_bind, stepM_validationError, stepM_stay, outcomeOfStepMachine, hst]
      · by_cases hbsl : ch = '\\'
        · subst hbsl; simp [hlt, stepM_bind, stepM_validationError, stepM_stay, outcomeOfStepMachine, hst]
        · have hne1 : (some ch != some '/') = true := by simp [hsl]
          have hne2 : (some ch != some '\\') = true := by simp [hbsl]
          have hrhs : ∀ (a b r : StepOutcome),
              (match some ch with | some '/' => a | some '\\' => b | _ => r) = r := by
            intro a b r; split <;> first
              | exact False.elim (hsl (Option.some.inj ‹_›))
              | exact False.elim (hbsl (Option.some.inj ‹_›))
              | rfl
          rw [hrhs]
          simp [hne1, hne2, stepM_reconsumeIn, outcomeOfStepMachine]

private theorem stepMachine_authority (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .authority) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepAuthority cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold authorityState stepAuthority
  simp only [stepM_bind, stepM_getURL, stepM_getBuffer]
  cases h0 : cs[s.ptr]? with
  | none =>
      have hneAt : ((none : Option Char) == some '@') = false := rfl
      have hnone : ((none : Option Char) == none || (none : Option Char) == some '/' ||
          (none : Option Char) == some '?' || (none : Option Char) == some '#' ||
          s.url.isSpecial && (none : Option Char) == some '\\') = true := by simp
      simp only [hneAt, Bool.false_eq_true, ↓reduceIte, hnone, stepM_bind, stepM_getAtSignSeen]
      by_cases hat : s.atSignSeen = true ∧ s.buffer = []
      · simp only [hat, List.isEmpty_nil, Bool.true_and, ↓reduceIte, stepM_bind,
          stepM_validationError, stepM_fail, outcomeOfStepMachine]
      · have hatB : (s.atSignSeen && s.buffer.isEmpty) = false := by
          cases h1 : s.atSignSeen <;> cases h2 : s.buffer <;> simp_all
        simp only [↓reduceIte, hatB, Bool.false_eq_true, stepM_rewindBufferTo, outcomeOfStepMachine]
  | some ch =>
      have hlt := getElem?_some_lt h0
      by_cases hatc : ch = '@'
      · subst hatc
        simp [hlt, stepM_bind, stepM_validationError, stepM_getAtSignSeen, stepM_getPasswordTokenSeen,
          stepM_setAtSignSeen, stepM_setPasswordTokenSeen, stepM_modifyURL, stepM_clearBuffer,
          stepM_stay, outcomeOfStepMachine, hst]
      · have hrhs : ∀ (a : StepOutcome) (f : Char → StepOutcome) (d : StepOutcome),
            (match some ch with | some '@' => a | some c => f c | none => d) = f ch := by
          intro a f d; split
          · next he => exact False.elim (hatc (Option.some.inj he))
          · next c' _ he => cases he; rfl
          · next he => cases he
        rw [hrhs]
        by_cases hd : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
        · have hne : (some ch == some '@') = false := by simp [hatc]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hd' : ((some ch == none || some ch == some '/' || some ch == some '?' || some ch == some '#') ||
              (s.url.isSpecial && some ch == some '\\')) = true := by
            simpa [beq_iff_eq] using hd
          simp only [hd, hd', ↓reduceIte, stepM_bind, stepM_getAtSignSeen]
          by_cases hat : s.atSignSeen = true ∧ s.buffer = []
          · simp only [hat, List.isEmpty_nil, Bool.true_and, ↓reduceIte, stepM_bind,
              stepM_validationError, stepM_fail, outcomeOfStepMachine]
          · have hatB : (s.atSignSeen && s.buffer.isEmpty) = false := by
              cases h1 : s.atSignSeen <;> cases h2 : s.buffer <;> simp_all
            simp only [↓reduceIte, hatB, Bool.false_eq_true,
              stepM_rewindBufferTo, outcomeOfStepMachine]
        · have hne : (some ch == some '@') = false := by simp [hatc]
          simp [hne, hd, hlt, stepM_bind, stepM_appendBuffer, stepM_stay, outcomeOfStepMachine, hst]

private theorem stepMachine_host (uts : UTS46) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState)
    (hst : s.state = .host ∨ s.state = .hostname) :
    outcomeOfStepMachine (stepMachine uts.toOracle codec cs base none (toSpecState s) s.ptr) =
      stepHost (fun u s b => hostParser u.toOracle s b) uts cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  rcases hst with hs | hs <;> simp only [toSpecState, hs, stepForState]
  all_goals
    unfold hostState stepHost
    simp only [stepM_bind, stepM_getURL, stepM_getBuffer, stepM_getInsideBrackets,
      Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases h0 : cs[s.ptr]? with
    | none =>
        have hneCol : ((none : Option Char) == some ':') = false := rfl
        have hnone : (((none : Option Char) == none || (none : Option Char) == some '/' ||
            (none : Option Char) == some '?' || (none : Option Char) == some '#') ||
            (s.url.isSpecial && (none : Option Char) == some '\\')) = true := by simp
        simp only [hneCol, Bool.false_and, ↓reduceIte, hnone]
        by_cases hsp : s.url.isSpecial = true ∧ s.buffer = []
        · simp only [hsp, List.isEmpty_nil, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            stepM_bind, stepM_validationError, stepM_fail, outcomeOfStepMachine]
        · have hspB : (s.url.isSpecial && s.buffer.isEmpty) = false := by
            cases h1 : s.url.isSpecial <;> cases h2 : s.buffer <;> simp_all
          simp only [↓reduceIte, hspB, Bool.false_eq_true]
          rw [stepM_bind, stepM_parseHostOrFail]
          dsimp only
          cases hres : (hostParser uts.toOracle (String.ofList s.buffer) (!s.url.isSpecial)).value with
          | none => simp [outcomeOfStepMachine]
          | some hh =>
              simp [stepM_bind, stepM_setHost, stepM_clearBuffer, stepM_reconsumeIn,
                outcomeOfStepMachine]
    | some ch =>
        have hlt := getElem?_some_lt h0
        by_cases hcol : ch = ':'
        · subst hcol
          by_cases hin : s.insideBrackets = true
          · simp [hin, hlt, stepM_bind, stepM_appendBuffer, stepM_stay, outcomeOfStepMachine, hs]
          · have hcolB : (some ':' == some ':') = true := rfl
            have hneHost : (none == some ParserState.hostname) = false := rfl
            simp only [hcolB, Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff.mpr hin,
              ↓reduceIte, hneHost]
            by_cases hemp : s.buffer.isEmpty = true
            · simp [hemp, stepM_bind, stepM_validationError, stepM_fail, outcomeOfStepMachine]
            · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
              rw [stepM_bind, stepM_parseHostOrFail]
              dsimp only
              cases hres : (hostParser uts.toOracle (String.ofList s.buffer) (!s.url.isSpecial)).value with
              | none => simp [outcomeOfStepMachine]
              | some hh =>
                  simp [stepM_bind, stepM_setHost, stepM_clearBuffer, stepM_transitionTo,
                    outcomeOfStepMachine, Nat.min_eq_left hlt]
        · have hne_col : (some ch == some ':') = false := by simp [hcol]
          have hrhs : ∀ (a : StepOutcome) (f : Char → StepOutcome) (d : StepOutcome),
              (match some ch with | some ':' => a | some c => f c | none => d) = f ch := by
            intro a f d; split
            · next he => exact False.elim (hcol (Option.some.inj he))
            · next c' _ he => cases he; rfl
            · next he => cases he
          rw [hrhs]
          simp only [hne_col, Bool.false_and]
          by_cases hdel : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
          · have hdel' : ((some ch == none || some ch == some '/' || some ch == some '?' || some ch == some '#') ||
                (s.url.isSpecial && some ch == some '\\')) = true := by
              simpa [beq_iff_eq] using hdel
            simp only [hdel, hdel', ↓reduceIte]
            by_cases hsp : s.url.isSpecial = true ∧ s.buffer = []
            · simp only [hsp, List.isEmpty_nil, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                stepM_bind, stepM_validationError, stepM_fail, outcomeOfStepMachine]
            · have hspB : (s.url.isSpecial && s.buffer.isEmpty) = false := by
                cases h1 : s.url.isSpecial <;> cases h2 : s.buffer <;> simp_all
              simp only [hspB, Bool.false_eq_true, ↓reduceIte]
              rw [stepM_bind, stepM_parseHostOrFail]
              dsimp only
              cases hres : (hostParser uts.toOracle (String.ofList s.buffer) (!s.url.isSpecial)).value with
              | none => simp [outcomeOfStepMachine]
              | some hh =>
                  simp [stepM_bind, stepM_setHost, stepM_clearBuffer, stepM_reconsumeIn,
                    outcomeOfStepMachine]
          · have hdelF : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false :=
              Bool.eq_false_iff.mpr hdel
            have hdel' : ((some ch == none || some ch == some '/' || some ch == some '?' || some ch == some '#') ||
                (s.url.isSpecial && some ch == some '\\')) = false := by
              simp only [Bool.or_eq_false_iff] at hdelF ⊢
              refine ⟨⟨⟨⟨by simp, by simpa using hdelF.1.1.1⟩, by simpa using hdelF.1.1.2⟩,
                by simpa using hdelF.1.2⟩, by simpa using hdelF.2⟩
            simp only [hdel, hdel', Bool.false_eq_true, ↓reduceIte]
            by_cases hbr1 : ch = '['
            · subst hbr1
              simp [stepM_bind, stepM_setInsideBrackets, stepM_appendBuffer, stepM_stay,
                outcomeOfStepMachine, hs, hlt]
            · by_cases hbr2 : ch = ']'
              · subst hbr2
                simp [stepM_bind, stepM_setInsideBrackets, stepM_appendBuffer, stepM_stay,
                  outcomeOfStepMachine, hs, hlt]
              · simp [hbr1, hbr2, hlt, stepM_bind, stepM_appendBuffer, stepM_stay,
                  outcomeOfStepMachine, hs]

private theorem stepMachine_port (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .port) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepPort cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold portState stepPort parsePortBuffer
  simp only [stepM_bind, stepM_getURL, stepM_getBuffer,
    Option.isSome_none, Bool.false_eq_true, Bool.or_false]
  cases h0 : cs[s.ptr]? with
  | none =>
      by_cases hemp : s.buffer.isEmpty = true
      · simp [hemp, stepM_reconsumeIn, outcomeOfStepMachine]
      · simp only [hemp, Bool.not_false, ↓reduceIte]
        by_cases hge : parseDecNatList s.buffer ≥ 65536
        · simp [hge, stepM_bind, stepM_validationError, stepM_fail, outcomeOfStepMachine]
        · simp [hge, stepM_bind, stepM_setPort, stepM_clearBuffer, stepM_reconsumeIn,
            outcomeOfStepMachine]
  | some ch =>
      have hlt := getElem?_some_lt h0
      by_cases hdig : isASCIIDigit ch = true
      · simp [hdig, hlt, stepM_bind, stepM_appendBuffer, stepM_stay, outcomeOfStepMachine, hst]
      · simp only [hdig, Bool.false_eq_true, ↓reduceIte]
        by_cases hdel : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
        · simp only [hdel, ↓reduceIte]
          by_cases hemp : s.buffer.isEmpty = true
          · simp [hemp, stepM_reconsumeIn, outcomeOfStepMachine]
          · simp only [hemp, Bool.not_false, ↓reduceIte]
            by_cases hge : parseDecNatList s.buffer ≥ 65536
            · simp [hge, stepM_bind, stepM_validationError, stepM_fail, outcomeOfStepMachine]
            · simp [hge, stepM_bind, stepM_setPort, stepM_clearBuffer, stepM_reconsumeIn,
                outcomeOfStepMachine]
        · simp [hdel, stepM_bind, stepM_validationError, stepM_fail, outcomeOfStepMachine]

private theorem stepMachine_file (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .file) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepFile cs base s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold fileState stepFile
  simp only [stepM_bind, stepM_setScheme, stepM_setHost]
  cases h0 : cs[s.ptr]? with
  | none =>
      cases base with
      | none => simp [stepM_reconsumeIn, outcomeOfStepMachine]
      | some b =>
          by_cases hb : (b.scheme == "file") = true
          · simp [hb, stepM_bind, stepM_modifyURL, stepM_finish, outcomeOfStepMachine]
          · simp [hb, stepM_reconsumeIn, outcomeOfStepMachine]
  | some ch =>
      have hlt := getElem?_some_lt h0
      by_cases hsl : ch = '/'
      · subst hsl
        simp [stepM_transitionTo, outcomeOfStepMachine, Nat.min_eq_left hlt]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          simp [stepM_bind, stepM_validationError, stepM_transitionTo, outcomeOfStepMachine,
            Nat.min_eq_left hlt]
        · have hne1 : (some ch == some '/') = false := by simp [hsl]
          have hne2 : (some ch == some '\\') = false := by simp [hbsl]
          have hrhs1 : ∀ (a b : StepOutcome) (f : Option Char → StepOutcome),
              (match some ch with | some '/' => a | some '\\' => b | c => f c) = f (some ch) := by
            intro a b f; split
            · next he => exact False.elim (hsl (Option.some.inj he))
            · next he => exact False.elim (hbsl (Option.some.inj he))
            · rfl
          rw [hrhs1]
          simp only [hne1, hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          cases base with
          | none => simp [stepM_reconsumeIn, outcomeOfStepMachine]
          | some b =>
              by_cases hb : (b.scheme == "file") = true
              · simp only [hb, ↓reduceIte]
                by_cases hq : ch = '?'
                · subst hq
                  simp [stepM_bind, stepM_modifyURL, stepM_setQuery, stepM_transitionTo,
                    outcomeOfStepMachine, Nat.min_eq_left hlt]
                · by_cases hsh : ch = '#'
                  · subst hsh
                    simp [stepM_bind, stepM_modifyURL, stepM_setFragment, stepM_transitionTo,
                      outcomeOfStepMachine, Nat.min_eq_left hlt]
                  · have hneq : (some ch == some '?') = false := by simp [hq]
                    have hnesh : (some ch == some '#') = false := by simp [hsh]
                    have hrhs2 : ∀ (a b : StepOutcome) (f : Char → StepOutcome) (d : StepOutcome),
                        (match some ch with | some '?' => a | some '#' => b | some c => f c | none => d) = f ch := by
                      intro a b f d; split
                      · next he => exact False.elim (hq (Option.some.inj he))
                      · next he => exact False.elim (hsh (Option.some.inj he))
                      · next c' _ he => cases he; rfl
                      · next he => cases he
                    rw [hrhs2]
                    simp only [hneq, hnesh, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
                      stepM_bind, stepM_modifyURL, stepM_setQuery]
                    by_cases hwd : startsWithWindowsDriveLetterList (cs.drop s.ptr) = true
                    · simp [hwd, stepM_bind, stepM_validationError, stepM_setPath,
                        stepM_reconsumeIn, outcomeOfStepMachine]
                    · simp [hwd, stepM_bind, stepM_shortenURLPath, stepM_reconsumeIn,
                        outcomeOfStepMachine]
              · simp [hb, stepM_reconsumeIn, outcomeOfStepMachine]

private theorem stepMachine_fileSlash (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .fileSlash) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepFileSlash cs base s := by
  have hbaseStep :
      outcomeOfStepMachine (
        let (res, st') := ((do
          if let some b := base then
            if b.scheme == "file" then
              setHost b.host
              if !startsWithWindowsDriveLetterList (cs.drop s.ptr) then
                if let .list (p0 :: _) := b.path then
                  if isNormalizedWindowsDriveLetter p0 then
                    appendPathSegment p0
          reconsumeIn .path).run).run
            { url := s.url, state := .fileSlash, buffer := s.buffer, atSignSeen := s.atSignSeen,
              insideBrackets := s.insideBrackets, passwordTokenSeen := s.passwordTokenSeen,
              errors := s.errors }
        match res with
        | .ok () => if s.ptr < cs.length then .inr (st', s.ptr + 1) else .inl (st'.url, st'.errors, false)
        | .error .stay => if s.ptr < cs.length then .inr (st', s.ptr + 1) else .inl (st'.url, st'.errors, false)
        | .error (.advanceTo nextState) => .inr ({ st' with state := nextState }, min (s.ptr + 1) cs.length)
        | .error (.reconsumeIn nextState) => .inr ({ st' with state := nextState }, s.ptr)
        | .error (.skipOneTo nextState) => .inr ({ st' with state := nextState }, min (s.ptr + 2) cs.length)
        | .error (.rewindBufferTo nextState) => .inr ({ st' with buffer := [], state := nextState }, s.ptr - s.buffer.length)
        | .error (.startOverIn nextState) => .inr ({ st' with buffer := [], state := nextState }, 0)
        | .error .finish => .inl (st'.url, st'.errors, false)
        | .error .fail => .inl (st'.url, st'.errors, true)) =
      (let u' :=
        match base with
        | some b =>
            if b.scheme == "file" then
              let u1 := { s.url with host := b.host }
              if !startsWithWindowsDriveLetterList (cs.drop s.ptr) then
                match b.path with
                | .list (p0 :: _) =>
                    if isNormalizedWindowsDriveLetter p0 then
                      { u1 with path := appendPathSegmentRef u1.path p0 }
                    else u1
                | _ => u1
              else u1
            else s.url
        | none => s.url
       .next { s with url := u', state := .path }) := by
    dsimp only
    cases base with
    | none => simp [stepM_reconsumeIn, outcomeOfStepMachine]
    | some b =>
        by_cases hb : (b.scheme == "file") = true
        · simp only [hb, ↓reduceIte, stepM_bind, stepM_setHost]
          by_cases hwd : startsWithWindowsDriveLetterList (cs.drop s.ptr) = true
          · simp [hwd, stepM_reconsumeIn, outcomeOfStepMachine]
          · simp only [hwd, Bool.not_false, ↓reduceIte]
            cases b.path with
            | «opaque» _ => simp [stepM_reconsumeIn, outcomeOfStepMachine]
            | list segs =>
                cases segs with
                | nil => simp [stepM_reconsumeIn, outcomeOfStepMachine]
                | cons p0 _ =>
                    by_cases hnd : isNormalizedWindowsDriveLetter p0 = true
                    · simp [hnd, stepM_bind, stepM_appendPathSegment, stepM_reconsumeIn, outcomeOfStepMachine]
                    · simp [hnd, stepM_reconsumeIn, outcomeOfStepMachine]
        · simp [hb, stepM_reconsumeIn, outcomeOfStepMachine]
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold fileSlashState stepFileSlash
  cases h0 : cs[s.ptr]? with
  | none => exact hbaseStep
  | some ch =>
      have hlt := getElem?_some_lt h0
      by_cases hsl : ch = '/'
      · subst hsl; simp [stepM_transitionTo, outcomeOfStepMachine, Nat.min_eq_left hlt]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          simp [stepM_bind, stepM_validationError, stepM_transitionTo, outcomeOfStepMachine,
            Nat.min_eq_left hlt]
        · have hrhs : ∀ (a b r : StepOutcome),
              (match some ch with | some '/' => a | some '\\' => b | _ => r) = r := by
            intro a b r; split <;> first
              | exact False.elim (hsl (Option.some.inj ‹_›))
              | exact False.elim (hbsl (Option.some.inj ‹_›))
              | rfl
          have hne1 : (some ch == some '/') = false := by simp [hsl]
          have hne2 : (some ch == some '\\') = false := by simp [hbsl]
          simp only [hne1, hne2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [hrhs]
          exact hbaseStep

private theorem stepMachine_fileHost (uts : UTS46) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .fileHost) :
    outcomeOfStepMachine (stepMachine uts.toOracle codec cs base none (toSpecState s) s.ptr) =
      stepFileHost (fun u s b => hostParser u.toOracle s b) uts cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold fileHostState stepFileHost
  simp only [stepM_bind, stepM_getBuffer, Option.isNone_none, Option.isSome_none,
    Bool.true_and, Bool.false_eq_true]
  have hfin :
      outcomeOfStepMachine (
        let (res, st') := ((do
          let bufStr := String.ofList s.buffer
          if isWindowsDriveLetter bufStr then
            validationError .fileInvalidWindowsDriveLetterHost
            reconsumeIn .path
          else if s.buffer.isEmpty then
            setHost (some Host.empty)
            reconsumeIn .pathStart
          else
            let host ← parseHostOrFail uts.toOracle bufStr false
            let host := match host with | .domain "localhost" => Host.empty | _ => host
            setHost (some host)
            clearBuffer
            reconsumeIn .pathStart).run).run (toSpecState s)
        match res with
        | .ok () => if s.ptr < cs.length then .inr (st', s.ptr + 1) else .inl (st'.url, st'.errors, false)
        | .error .stay => if s.ptr < cs.length then .inr (st', s.ptr + 1) else .inl (st'.url, st'.errors, false)
        | .error (.advanceTo nextState) => .inr ({ st' with state := nextState }, min (s.ptr + 1) cs.length)
        | .error (.reconsumeIn nextState) => .inr ({ st' with state := nextState }, s.ptr)
        | .error (.skipOneTo nextState) => .inr ({ st' with state := nextState }, min (s.ptr + 2) cs.length)
        | .error (.rewindBufferTo nextState) => .inr ({ st' with buffer := [], state := nextState }, s.ptr - (toSpecState s).buffer.length)
        | .error (.startOverIn nextState) => .inr ({ st' with buffer := [], state := nextState }, 0)
        | .error .finish => .inl (st'.url, st'.errors, false)
        | .error .fail => .inl (st'.url, st'.errors, true)) =
      (let bufStr := String.ofList s.buffer
       if isWindowsDriveLetter bufStr then
         .next { s with state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
       else if s.buffer.isEmpty then
         .next { s with url := { s.url with host := some Host.empty }, state := .pathStart }
       else
         let res := hostParser uts.toOracle bufStr false
         match res.value with
         | none => .fail (s.errors ++ res.errors)
         | some h =>
             .next
               { s with
                 url := { s.url with host := some (fileLocalhost h) }, buffer := [],
                 state := .pathStart, errors := s.errors ++ res.errors }) := by
    dsimp only
    by_cases hwd : isWindowsDriveLetter (String.ofList s.buffer) = true
    · simp [hwd, stepM_bind, stepM_validationError, stepM_reconsumeIn, outcomeOfStepMachine,
        toSpecState]
    · simp only [hwd, Bool.false_eq_true, ↓reduceIte]
      by_cases hemp : s.buffer.isEmpty = true
      · simp [hemp, stepM_bind, stepM_setHost, stepM_reconsumeIn, outcomeOfStepMachine,
          toSpecState]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, stepM_bind, stepM_parseHostOrFail,
          toSpecState]
        cases hres : (hostParser uts.toOracle (String.ofList s.buffer) false).value with
        | none => simp [outcomeOfStepMachine]
        | some hh =>
            simp only [stepM_setHost, stepM_clearBuffer, stepM_reconsumeIn,
              outcomeOfStepMachine]
            cases hh with
            | domain d => by_cases hd : d = "localhost" <;> simp [hd, fileLocalhost]
            | ipv4 _ => rfl
            | ipv6 _ => rfl
            | «opaque» _ => rfl
            | empty => rfl
  dsimp only [toSpecState] at hfin
  rw [hst] at hfin
  cases h0 : cs[s.ptr]? with
  | none =>
      have hnone : ((none : Option Char) == none || (none : Option Char) == some '/' ||
          (none : Option Char) == some '\\' || (none : Option Char) == some '?' ||
          (none : Option Char) == some '#') = true := by simp
      simp only [hnone, ↓reduceIte]
      exact hfin
  | some ch =>
      have hlt := getElem?_some_lt h0
      by_cases hd : (ch == '/' || ch == '\\' || ch == '?' || ch == '#') = true
      · have hd' : (some ch == none || some ch == some '/' || some ch == some '\\' ||
            some ch == some '?' || some ch == some '#') = true := by
          simpa [beq_iff_eq] using hd
        simp only [hd, hd', ↓reduceIte]
        exact hfin
      · simp [hd, hlt, stepM_bind, stepM_appendBuffer, stepM_stay, outcomeOfStepMachine, hst]

private theorem stepMachine_pathStart (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .pathStart) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepPathStart cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold pathStartState stepPathStart
  simp only [stepM_bind, stepM_getURL, Option.isNone_none, Option.isSome_none,
    Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hsp : s.url.isSpecial = true
  · simp only [hsp, ↓reduceIte]
    cases h0 : cs[s.ptr]? with
    | none => simp [stepM_reconsumeIn, outcomeOfStepMachine]
    | some ch =>
        have hlt := getElem?_some_lt h0
        by_cases hsl : ch = '/'
        · subst hsl; simp [stepM_transitionTo, outcomeOfStepMachine, Nat.min_eq_left hlt]
        · by_cases hbsl : ch = '\\'
          · subst hbsl
            simp [stepM_bind, stepM_validationError, stepM_transitionTo, outcomeOfStepMachine,
              Nat.min_eq_left hlt]
          · have hne1 : (some ch == some '/') = false := by simp [hsl]
            have hne2 : (some ch == some '\\') = false := by simp [hbsl]
            have hrhs : ∀ (a b r : StepOutcome),
                (match some ch with | some '/' => a | some '\\' => b | _ => r) = r := by
              intro a b r; split <;> first
                | exact False.elim (hsl (Option.some.inj ‹_›))
                | exact False.elim (hbsl (Option.some.inj ‹_›))
                | rfl
            rw [hrhs]
            simp [hne1, hne2, stepM_reconsumeIn, outcomeOfStepMachine]
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
    cases h0 : cs[s.ptr]? with
    | none => simp [stepM_finish, outcomeOfStepMachine]
    | some ch =>
        have hlt := getElem?_some_lt h0
        by_cases hq : ch = '?'
        · subst hq
          simp [stepM_bind, stepM_setQuery, stepM_transitionTo, outcomeOfStepMachine,
            Nat.min_eq_left hlt]
        · by_cases hsh : ch = '#'
          · subst hsh
            simp [stepM_bind, stepM_setFragment, stepM_transitionTo, outcomeOfStepMachine,
              Nat.min_eq_left hlt]
          · by_cases hsl : ch = '/'
            · subst hsl
              simp [stepM_transitionTo, outcomeOfStepMachine, Nat.min_eq_left hlt]
            · have hneq : (some ch == some '?') = false := by simp [hq]
              have hnesh : (some ch == some '#') = false := by simp [hsh]
              have hnesl : (some ch == some '/') = false := by simp [hsl]
              have hrhs : ∀ (a b c : StepOutcome) (f : Char → StepOutcome) (d : StepOutcome),
                  (match some ch with | some '?' => a | some '#' => b | some '/' => c | some c' => f c' | none => d) = f ch := by
                intro a b c f d; split
                · next he => exact False.elim (hq (Option.some.inj he))
                · next he => exact False.elim (hsh (Option.some.inj he))
                · next he => exact False.elim (hsl (Option.some.inj he))
                · next c' _ he => cases he; rfl
                · next he => cases he
              rw [hrhs]
              simp [hneq, hnesh, hnesl, stepM_reconsumeIn, outcomeOfStepMachine]

private theorem pathSegmentBlock_run (st : URLMachineState) (c : Option Char) :
    ((do
      let isBackslash := st.url.isSpecial && c == some '\\'
      if isBackslash then
        validationError .invalidReverseSolidus
      let isSlashOrBackslash := c == some '/' || isBackslash
      let seg := String.ofList st.buffer
      if isDoubleDotSegment seg then
        shortenURLPath
        if !isSlashOrBackslash then
          appendPathSegment ""
      else if isSingleDotSegment seg && !isSlashOrBackslash then
        appendPathSegment ""
      else if !isSingleDotSegment seg then
        let seg :=
          if st.url.scheme == "file" && st.url.path == URLPath.list [] && isWindowsDriveLetter seg then
            normalizeWindowsDriveLetter seg
          else
            seg
        appendPathSegment seg).run).run st =
      let (u', errs1) := applyPathSegment st.url st.buffer c
      (.ok (), { st with url := u', errors := st.errors ++ errs1 }) := by
  unfold applyPathSegment
  dsimp only
  by_cases hb : (st.url.isSpecial && c == some '\\') = true
  · simp only [hb, ↓reduceIte, Bool.or_true, Bool.not_true, Bool.false_eq_true,
      stepM_bind, stepM_validationError]
    by_cases hdd : isDoubleDotSegment (String.ofList st.buffer) = true
    · simp only [hdd, ↓reduceIte, stepM_bind, stepM_shortenURLPath, stepM_pure]
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
      by_cases hsd : isSingleDotSegment (String.ofList st.buffer) = true
      · simp only [hsd, Bool.not_true, stepM_pure, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
      · simp [hsd, stepM_appendPathSegment]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
    by_cases hdd : isDoubleDotSegment (String.ofList st.buffer) = true
    · simp only [hdd, ↓reduceIte, stepM_bind, stepM_shortenURLPath]
      by_cases hc : (c == some '/') = true
      · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, stepM_pure, List.append_nil]
      · simp only [hc, Bool.not_false, ↓reduceIte, stepM_appendPathSegment, List.append_nil]
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
      by_cases hsd : isSingleDotSegment (String.ofList st.buffer) = true
      · simp only [hsd, Bool.true_and, Bool.not_true]
        by_cases hc : (c == some '/') = true
        · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, stepM_pure, List.append_nil]
        · simp only [hc, Bool.not_false, ↓reduceIte, stepM_appendPathSegment, List.append_nil]
      · simp [hsd, stepM_appendPathSegment]

private theorem stepMachine_path (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .path) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepPath cs s := by
  have hseg : ∀ (c : Option Char), cs[s.ptr]? = c →
      (c == none || c == some '/' || (s.url.isSpecial && c == some '\\') ||
          ((none : Option ParserState).isNone && (c == some '?' || c == some '#'))) = true →
      outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      (let (u', errs1) := applyPathSegment s.url s.buffer c
       let k : StepM Unit :=
         if c == some '?' then (setQuery (some "") >>= fun _ => transitionTo .query)
         else if c == some '#' then (setFragment (some "") >>= fun _ => transitionTo .fragment)
         else if c.isNone then finish
         else stay
       outcomeOfStepMachine
        (let (res, st') := (k.run).run
          { url := u', state := .path, buffer := [], atSignSeen := s.atSignSeen,
            insideBrackets := s.insideBrackets, passwordTokenSeen := s.passwordTokenSeen,
            errors := s.errors ++ errs1 }
        match res with
        | .ok () => if s.ptr < cs.length then .inr (st', s.ptr + 1) else .inl (st'.url, st'.errors, false)
        | .error .stay => if s.ptr < cs.length then .inr (st', s.ptr + 1) else .inl (st'.url, st'.errors, false)
        | .error (.advanceTo nextState) => .inr ({ st' with state := nextState }, min (s.ptr + 1) cs.length)
        | .error (.reconsumeIn nextState) => .inr ({ st' with state := nextState }, s.ptr)
        | .error (.skipOneTo nextState) => .inr ({ st' with state := nextState }, min (s.ptr + 2) cs.length)
        | .error (.rewindBufferTo nextState) => .inr ({ st' with buffer := [], state := nextState }, s.ptr - s.buffer.length)
        | .error (.startOverIn nextState) => .inr ({ st' with buffer := [], state := nextState }, 0)
        | .error .finish => .inl (st'.url, st'.errors, false)
        | .error .fail => .inl (st'.url, st'.errors, true))) := by
    intro c hc hcond
    unfold stepMachine
    rw [dispatchState_run]
    simp only [toSpecState, hst, stepForState, hc]
    unfold pathState applyPathSegment
    simp only [stepM_bind, stepM_getURL, stepM_getBuffer, hcond, ↓reduceIte]
    by_cases hb : (s.url.isSpecial && c == some '\\') = true
    · simp only [hb, ↓reduceIte, Bool.or_true, Bool.not_true, Bool.false_eq_true,
        stepM_bind, stepM_validationError]
      by_cases hdd : isDoubleDotSegment (String.ofList s.buffer) = true
      · simp only [hdd, ↓reduceIte, stepM_bind, stepM_shortenURLPath, stepM_clearBuffer]; rfl
      · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
        by_cases hsd : isSingleDotSegment (String.ofList s.buffer) = true
        · simp only [hsd, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            stepM_bind, stepM_clearBuffer]; rfl
        · simp only [hsd, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            stepM_bind, stepM_appendPathSegment, stepM_clearBuffer]; rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
      by_cases hdd : isDoubleDotSegment (String.ofList s.buffer) = true
      · simp only [hdd, ↓reduceIte, stepM_bind, stepM_shortenURLPath]
        by_cases hc' : (c == some '/') = true
        · simp only [hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte, stepM_bind, stepM_clearBuffer, List.append_nil]; rfl
        · simp only [hc', Bool.not_false, ↓reduceIte, stepM_bind, stepM_appendPathSegment, stepM_clearBuffer, List.append_nil]; rfl
      · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
        by_cases hsd : isSingleDotSegment (String.ofList s.buffer) = true
        · simp only [hsd, Bool.true_and, Bool.not_true]
          by_cases hc' : (c == some '/') = true
          · simp only [hc', Bool.not_true, Bool.false_eq_true, ↓reduceIte, stepM_bind, stepM_clearBuffer, List.append_nil]; rfl
          · simp only [hc', Bool.not_false, ↓reduceIte, stepM_bind, stepM_appendPathSegment, stepM_clearBuffer, List.append_nil]; rfl
        · simp only [hsd, Bool.false_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            stepM_bind, stepM_appendPathSegment, stepM_clearBuffer, List.append_nil]; rfl
  cases h0 : cs[s.ptr]? with
  | none =>
      have hnone : ((none : Option Char) == none || (none : Option Char) == some '/' ||
          (s.url.isSpecial && (none : Option Char) == some '\\') ||
          ((none : Option ParserState).isNone &&
            ((none : Option Char) == some '?' || (none : Option Char) == some '#'))) = true := by simp
      rw [hseg none h0 hnone]
      unfold stepPath
      rw [h0]
      simp [stepM_finish, outcomeOfStepMachine]
  | some ch =>
      have hlt := getElem?_some_lt h0
      by_cases hdel : (ch == '/' || (s.url.isSpecial && ch == '\\') || (ch == '?' || ch == '#')) = true
      · have hdel' : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true := by
          rcases Bool.or_eq_true _ _ |>.mp hdel with h1 | h2
          · rcases Bool.or_eq_true _ _ |>.mp h1 with ha | hb
            · simp [ha]
            · simp [hb]
          · rcases Bool.or_eq_true _ _ |>.mp h2 with ha | hb
            · simp [ha]
            · simp [hb]
        have hdel0 : (some ch == none || some ch == some '/' ||
            (s.url.isSpecial && some ch == some '\\') ||
            ((none : Option ParserState).isNone && (some ch == some '?' || some ch == some '#'))) = true := by
          simpa [beq_iff_eq] using hdel
        rw [hseg (some ch) h0 hdel0]
        unfold stepPath
        rw [h0]
        simp only [hdel', ↓reduceIte]
        by_cases hq : ch = '?'
        · subst hq
          simp [stepM_bind, stepM_setQuery, stepM_transitionTo, outcomeOfStepMachine,
            Nat.min_eq_left hlt]
        · by_cases hsh : ch = '#'
          · subst hsh
            simp [stepM_bind, stepM_setFragment, stepM_transitionTo, outcomeOfStepMachine,
              Nat.min_eq_left hlt]
          · simp [hq, hsh, hlt, stepM_stay, outcomeOfStepMachine, hst]
      · have hdel_b : (ch == '/' || (s.url.isSpecial && ch == '\\') || (ch == '?' || ch == '#')) = false :=
          Bool.eq_false_iff.mpr hdel
        have hdel' : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false := by
          simp only [Bool.or_eq_false_iff] at hdel_b ⊢
          exact ⟨⟨⟨hdel_b.1.1, hdel_b.2.1⟩, hdel_b.2.2⟩, hdel_b.1.2⟩
        have hqb : (some ch == some '?') = false :=
          Bool.eq_false_iff.mpr fun h => by
            have hc : ch = '?' := Option.some.inj (beq_iff_eq.mp h)
            have hq2 := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hdel_b).2).1
            rw [hc] at hq2
            exact Bool.false_ne_true (by simp at hq2)
        have hshb : (some ch == some '#') = false :=
          Bool.eq_false_iff.mpr fun h => by
            have hc : ch = '#' := Option.some.inj (beq_iff_eq.mp h)
            have hsh2 := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hdel_b).2).2
            rw [hc] at hsh2
            exact Bool.false_ne_true (by simp at hsh2)
        have hdel0 : (some ch == none || some ch == some '/' ||
            (s.url.isSpecial && some ch == some '\\') ||
            (some ch == some '?' || some ch == some '#')) = false := by
          simp only [Bool.or_eq_false_iff] at hdel_b ⊢
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · simp
          · simpa using hdel_b.1.1
          · simpa using hdel_b.1.2
          · exact ⟨hqb, hshb⟩
        unfold stepMachine
        rw [dispatchState_run]
        simp only [toSpecState, hst, stepForState]
        unfold pathState stepPath
        rw [h0]
        simp only [Option.isNone_none, Bool.true_and, stepM_bind, stepM_getURL, stepM_getBuffer,
          hdel0, hdel', Bool.false_eq_true, ↓reduceIte,
          stepM_validateURLUnit_drop, stepM_appendBufferStr, stepM_stay,
          outcomeOfStepMachine, hlt, hst]

private theorem stepMachine_opaquePath (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .opaquePath) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepOpaquePath cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  cases h0 : cs[s.ptr]? with
  | none =>
      unfold opaquePathState stepOpaquePath
      rw [h0]
      simp [stepM_finish, outcomeOfStepMachine]
  | some ch =>
      have hlt := getElem?_some_lt h0
      by_cases hq : ch = '?'
      · subst hq
        unfold opaquePathState stepOpaquePath
        rw [h0]
        simp [stepM_bind, stepM_setQuery, stepM_transitionTo, outcomeOfStepMachine,
          Nat.min_eq_left hlt]
      · by_cases hsh : ch = '#'
        · subst hsh
          unfold opaquePathState stepOpaquePath
          rw [h0]
          simp [stepM_bind, stepM_setFragment, stepM_transitionTo, outcomeOfStepMachine,
            Nat.min_eq_left hlt]
        · by_cases hsp : ch = ' '
          · subst hsp
            unfold opaquePathState stepOpaquePath
            rw [h0]
            simp only [hlt, stepM_bind, stepM_validationError, remainingStartsWith_drop]
            by_cases hnext : (cs[s.ptr + 1]? == some '?' || cs[s.ptr + 1]? == some '#') = true
            · simp [hnext, stepM_bind, stepM_appendOpaquePath, stepM_stay, outcomeOfStepMachine, hst]
            · simp [hnext, stepM_bind, stepM_appendOpaquePath, stepM_stay, outcomeOfStepMachine, hst]
          · have hL : opaquePathState (some ch) (List.drop (s.ptr + 1) cs) =
                (do validateURLUnit ch (List.drop (s.ptr + 1) cs)
                    appendOpaquePath (utf8PercentEncodeChar ch inC0ControlEncodeSet)
                    stay) := by
              unfold opaquePathState
              split
              · next he => exact False.elim (hq (Option.some.inj he))
              · next he => exact False.elim (hsh (Option.some.inj he))
              · next he => exact False.elim (hsp (Option.some.inj he))
              · next c' _ he => cases he; rfl
              · next he => cases he
            have hR : stepOpaquePath cs s =
                let errs1 := validateURLUnitAt cs s.ptr ch
                let encStr := utf8PercentEncodeChar ch inC0ControlEncodeSet
                .next
                  { s with
                    url := { s.url with path := appendOpaquePathRef s.url.path encStr },
                    ptr := s.ptr + 1, errors := s.errors ++ errs1 } := by
              unfold stepOpaquePath
              rw [h0]
              split
              · next he => exact False.elim (hq (Option.some.inj he))
              · next he => exact False.elim (hsh (Option.some.inj he))
              · next he => exact False.elim (hsp (Option.some.inj he))
              · next c' _ he => cases he; rfl
              · next he => cases he
            rw [hL, hR]
            simp [hlt, stepM_bind, stepM_validateURLUnit_drop, stepM_appendOpaquePath,
              stepM_stay, outcomeOfStepMachine, hst]

private theorem stepMachine_query (oracle : DomainOracle) (enc : QueryEncoder)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .query) :
    outcomeOfStepMachine (stepMachine oracle enc.toCodec cs base none (toSpecState s) s.ptr) =
      stepQuery enc cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold queryState stepQuery
  simp only [stepM_bind, stepM_getURL, stepM_getBuffer, Option.isNone_none, Bool.true_and]
  cases h0 : cs[s.ptr]? with
  | none =>
      simp [stepM_bind, stepM_appendQuery, stepM_clearBuffer, stepM_finish, outcomeOfStepMachine]
  | some ch =>
      have hlt := getElem?_some_lt h0
      by_cases hsh : ch = '#'
      · subst hsh
        simp [stepM_bind, stepM_appendQuery, stepM_clearBuffer, stepM_setFragment,
          stepM_transitionTo, outcomeOfStepMachine, Nat.min_eq_left hlt]
      · have hnesh : (some ch == some '#') = false := by simp [hsh]
        simp only [hnesh, Option.isNone_some, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        simp [hlt, stepM_bind, stepM_validateURLUnit_drop, stepM_appendBuffer, stepM_stay,
          outcomeOfStepMachine, hst]

private theorem stepMachine_fragment (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (s : RefMachineState) (hst : s.state = .fragment) :
    outcomeOfStepMachine (stepMachine oracle codec cs base none (toSpecState s) s.ptr) =
      stepFragment cs s := by
  unfold stepMachine
  rw [dispatchState_run]
  simp only [toSpecState, hst, stepForState]
  unfold fragmentState stepFragment
  cases h0 : cs[s.ptr]? with
  | none => simp [stepM_finish, outcomeOfStepMachine]
  | some ch =>
      have hlt := getElem?_some_lt h0
      simp [hlt, stepM_bind, stepM_validateURLUnit_drop, stepM_appendFragment, stepM_stay,
        outcomeOfStepMachine, hst]

theorem stepMachine_eq_urlStep (uts : UTS46) (enc : QueryEncoder) (cs : List Char)
    (base : Option URLRecord) (s : RefMachineState) :
    outcomeOfStepMachine (stepMachine uts.toOracle enc.toCodec cs base none (toSpecState s) s.ptr) =
      urlStep (fun u s b => hostParser u.toOracle s b) uts enc cs base s := by
  unfold urlStep
  cases hst : s.state with
  | schemeStart => exact stepMachine_schemeStart _ _ _ _ _ hst
  | scheme => exact stepMachine_scheme _ _ _ _ _ hst
  | noScheme => exact stepMachine_noScheme _ _ _ _ _ hst
  | specialRelativeOrAuthority => exact stepMachine_specialRelativeOrAuthority _ _ _ _ _ hst
  | pathOrAuthority => exact stepMachine_pathOrAuthority _ _ _ _ _ hst
  | relative => exact stepMachine_relative _ _ _ _ _ hst
  | relativeSlash => exact stepMachine_relativeSlash _ _ _ _ _ hst
  | specialAuthoritySlashes => exact stepMachine_specialAuthoritySlashes _ _ _ _ _ hst
  | specialAuthorityIgnoreSlashes => exact stepMachine_specialAuthorityIgnoreSlashes _ _ _ _ _ hst
  | authority => exact stepMachine_authority _ _ _ _ _ hst
  | host => exact stepMachine_host _ _ _ _ _ (.inl hst)
  | hostname => exact stepMachine_host _ _ _ _ _ (.inr hst)
  | port => exact stepMachine_port _ _ _ _ _ hst
  | file => exact stepMachine_file _ _ _ _ _ hst
  | fileSlash => exact stepMachine_fileSlash _ _ _ _ _ hst
  | fileHost => exact stepMachine_fileHost _ _ _ _ _ hst
  | pathStart => exact stepMachine_pathStart _ _ _ _ _ hst
  | path => exact stepMachine_path _ _ _ _ _ hst
  | opaquePath => exact stepMachine_opaquePath _ _ _ _ _ hst
  | query => exact stepMachine_query _ _ _ _ _ hst
  | fragment => exact stepMachine_fragment _ _ _ _ _ hst

/-! ### `StepMachine` Strict Ranking & Termination for All `stateOverride` -/

def machineMeasure (cs : List Char) (st : URLMachineState) (ptr : Nat) : Nat :=
  st.state.rank * (cs.length + 1) + (cs.length - ptr)

private def ActionValid (s : ParserState) : Except StepAction Unit → Prop
  | .ok () => True
  | .error .stay => True
  | .error (.advanceTo ns) => ns.rank < s.rank
  | .error (.reconsumeIn ns) => ns.rank < s.rank
  | .error (.skipOneTo ns) => ns.rank < s.rank
  | .error (.rewindBufferTo ns) => ns.rank < s.rank
  | .error (.startOverIn ns) => ns.rank < s.rank
  | .error .finish => True
  | .error .fail => True

private structure StepDecreases (s : ParserState) {α : Type} (m : StepM α) : Prop where
  ok : ∀ st, st.state = s →
    let (res, st') := (m.run).run st
    st'.state = s ∧
      match res with
      | .ok _ => True
      | .error act => ActionValid s (.error act)

private theorem stepDecreases_bind {s : ParserState} {α β : Type} {m : StepM α} {f : α → StepM β}
    (hm : StepDecreases s m) (hf : ∀ a, StepDecreases s (f a)) :
    StepDecreases s (m >>= f) := by
  refine ⟨fun st hst => ?_⟩
  rw [stepM_bind]
  have h1 := hm.ok st hst
  cases hrun : (m.run).run st with
  | mk res st1 =>
      rw [hrun] at h1
      dsimp only at h1 ⊢
      cases res with
      | ok a => exact (hf a).ok st1 h1.1
      | error act => exact h1

private theorem stepDecreases_pure (s : ParserState) {α : Type} (a : α) :
    StepDecreases s (pure a : StepM α) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_ite (s : ParserState) {α : Type} (p : Prop) [Decidable p]
    {t e : StepM α} (ht : p → StepDecreases s t) (he : ¬ p → StepDecreases s e) :
    StepDecreases s (if p then t else e) := by
  refine ⟨fun st hst => ?_⟩
  by_cases hp : p
  · simpa [hp] using (ht hp).ok st hst
  · simpa [hp] using (he hp).ok st hst

private theorem stepDecreases_stay (s : ParserState) {α : Type} : StepDecreases s (stay : StepM α) :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_finish (s : ParserState) {α : Type} : StepDecreases s (finish : StepM α) :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_fail (s : ParserState) {α : Type} : StepDecreases s (fail : StepM α) :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_transitionTo {s ns : ParserState} (hr : ns.rank < s.rank) {α : Type} :
    StepDecreases s (transitionTo ns : StepM α) := ⟨fun _ hst => ⟨hst, hr⟩⟩

private theorem stepDecreases_reconsumeIn {s ns : ParserState} (hr : ns.rank < s.rank) {α : Type} :
    StepDecreases s (reconsumeIn ns : StepM α) := ⟨fun _ hst => ⟨hst, hr⟩⟩

private theorem stepDecreases_skipOneTo {s ns : ParserState} (hr : ns.rank < s.rank) {α : Type} :
    StepDecreases s (skipOneTo ns : StepM α) := ⟨fun _ hst => ⟨hst, hr⟩⟩

private theorem stepDecreases_rewindBufferTo {s ns : ParserState} (hr : ns.rank < s.rank) {α : Type} :
    StepDecreases s (rewindBufferTo ns : StepM α) := ⟨fun _ hst => ⟨hst, hr⟩⟩

private theorem stepDecreases_startOverIn {s ns : ParserState} (hr : ns.rank < s.rank) {α : Type} :
    StepDecreases s (startOverIn ns : StepM α) := ⟨fun _ hst => ⟨hst, hr⟩⟩

private theorem stepDecreases_validationError (s : ParserState) (e : ValidationError) :
    StepDecreases s (validationError e) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_getURL (s : ParserState) : StepDecreases s getURL :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_setURL (s : ParserState) (u : URLRecord) : StepDecreases s (setURL u) :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_modifyURL (s : ParserState) (f : URLRecord → URLRecord) :
    StepDecreases s (modifyURL f) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_getBuffer (s : ParserState) : StepDecreases s getBuffer :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_getBufferString (s : ParserState) : StepDecreases s getBufferString :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_clearBuffer (s : ParserState) : StepDecreases s clearBuffer :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_appendBuffer (s : ParserState) (c : Char) :
    StepDecreases s (appendBuffer c) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_appendBufferStr (s : ParserState) (str : String) :
    StepDecreases s (appendBufferStr str) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_getAtSignSeen (s : ParserState) : StepDecreases s getAtSignSeen :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_setAtSignSeen (s : ParserState) (b : Bool) :
    StepDecreases s (setAtSignSeen b) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_getInsideBrackets (s : ParserState) : StepDecreases s getInsideBrackets :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_setInsideBrackets (s : ParserState) (b : Bool) :
    StepDecreases s (setInsideBrackets b) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_getPasswordTokenSeen (s : ParserState) :
    StepDecreases s getPasswordTokenSeen := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_setPasswordTokenSeen (s : ParserState) (b : Bool) :
    StepDecreases s (setPasswordTokenSeen b) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_setScheme (s : ParserState) (v : String) : StepDecreases s (setScheme v) :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_setHost (s : ParserState) (v : Option Host) : StepDecreases s (setHost v) :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_setPort (s : ParserState) (v : Option UInt16) : StepDecreases s (setPort v) :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_setQuery (s : ParserState) (v : Option String) : StepDecreases s (setQuery v) :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_setFragment (s : ParserState) (v : Option String) :
    StepDecreases s (setFragment v) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_setPath (s : ParserState) (v : URLPath) : StepDecreases s (setPath v) :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_setOpaquePath (s : ParserState) (v : String) :
    StepDecreases s (setOpaquePath v) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_shortenURLPath (s : ParserState) : StepDecreases s shortenURLPath :=
  ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_appendPathSegment (s : ParserState) (seg : String) :
    StepDecreases s (appendPathSegment seg) :=
  ⟨fun st hst => by rw [stepM_appendPathSegment]; exact ⟨hst, trivial⟩⟩

private theorem stepDecreases_appendOpaquePath (s : ParserState) (ch : String) :
    StepDecreases s (appendOpaquePath ch) :=
  ⟨fun st hst => by rw [stepM_appendOpaquePath]; exact ⟨hst, trivial⟩⟩

private theorem stepDecreases_appendQuery (s : ParserState) (ch : String) :
    StepDecreases s (appendQuery ch) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_appendFragment (s : ParserState) (ch : String) :
    StepDecreases s (appendFragment ch) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_copyAuthorityFrom (s : ParserState) (b : URLRecord) :
    StepDecreases s (copyAuthorityFrom b) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_copyAuthorityPathQueryFrom (s : ParserState) (b : URLRecord) :
    StepDecreases s (copyAuthorityPathQueryFrom b) := ⟨fun _ hst => ⟨hst, trivial⟩⟩

private theorem stepDecreases_parseHostOrFail (s : ParserState) (oracle : DomainOracle)
    (input : String) (isOpaque : Bool) :
    StepDecreases s (parseHostOrFail oracle input isOpaque) := by
  refine ⟨fun st hst => ?_⟩
  rw [stepM_parseHostOrFail]
  dsimp only
  cases (hostParser oracle input isOpaque).value <;> exact ⟨hst, trivial⟩

private theorem stepDecreases_validateURLUnit (s : ParserState) (ch : Char) (rem : List Char) :
    StepDecreases s (validateURLUnit ch rem) := by
  unfold validateURLUnit
  apply stepDecreases_ite; · intro _; exact stepDecreases_validationError _ _
  intro _
  apply stepDecreases_ite
  · intro _
    cases rem with
    | nil => exact stepDecreases_validationError _ _
    | cons h1 t1 =>
        cases t1 with
        | nil => exact stepDecreases_validationError _ _
        | cons h2 _ =>
            apply stepDecreases_ite
            · intro _; exact stepDecreases_validationError _ _
            · intro _; exact stepDecreases_pure _ _
  · intro _; exact stepDecreases_pure _ _

private theorem stepDecreases_ite' (s : ParserState) {α : Type} (p : Prop) [Decidable p]
    {t e : StepM α} (ht : StepDecreases s t) (he : StepDecreases s e) :
    StepDecreases s (if p then t else e) :=
  stepDecreases_ite s p (fun _ => ht) (fun _ => he)

local macro "solve_step_dec" : tactic => `(tactic|
  repeat' (first
    | with_reducible (first
        | apply stepDecreases_bind
        | apply stepDecreases_ite'
        | exact stepDecreases_pure _ _
        | exact stepDecreases_stay _
        | exact stepDecreases_finish _
        | exact stepDecreases_fail _
        | exact stepDecreases_validationError _ _
        | exact stepDecreases_getURL _
        | exact stepDecreases_setURL _ _
        | exact stepDecreases_modifyURL _ _
        | exact stepDecreases_getBuffer _
        | exact stepDecreases_getBufferString _
        | exact stepDecreases_clearBuffer _
        | exact stepDecreases_appendBuffer _ _
        | exact stepDecreases_appendBufferStr _ _
        | exact stepDecreases_getAtSignSeen _
        | exact stepDecreases_setAtSignSeen _ _
        | exact stepDecreases_getInsideBrackets _
        | exact stepDecreases_setInsideBrackets _ _
        | exact stepDecreases_getPasswordTokenSeen _
        | exact stepDecreases_setPasswordTokenSeen _ _
        | exact stepDecreases_setScheme _ _
        | exact stepDecreases_setHost _ _
        | exact stepDecreases_setPort _ _
        | exact stepDecreases_setQuery _ _
        | exact stepDecreases_setFragment _ _
        | exact stepDecreases_setPath _ _
        | exact stepDecreases_setOpaquePath _ _
        | exact stepDecreases_shortenURLPath _
        | exact stepDecreases_appendPathSegment _ _
        | exact stepDecreases_appendOpaquePath _ _
        | exact stepDecreases_appendQuery _ _
        | exact stepDecreases_appendFragment _ _
        | exact stepDecreases_copyAuthorityFrom _ _
        | exact stepDecreases_copyAuthorityPathQueryFrom _ _
        | exact stepDecreases_parseHostOrFail _ _ _ _
        | exact stepDecreases_validateURLUnit _ _ _)
    | intro _
    | (with_reducible apply stepDecreases_transitionTo; decide)
    | (with_reducible apply stepDecreases_reconsumeIn; decide)
    | (with_reducible apply stepDecreases_skipOneTo; decide)
    | (with_reducible apply stepDecreases_rewindBufferTo; decide)
    | (with_reducible apply stepDecreases_startOverIn; decide)
    | split))

private theorem stepDecreases_stepForState_lo (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (ptr : Nat) (base : Option URLRecord) (stateOverride : Option ParserState)
    (s : ParserState) (hs : s.rank ≥ 10) :
    StepDecreases s (stepForState oracle codec cs ptr base stateOverride s) := by
  cases s with
  | schemeStart => dsimp only [stepForState]; unfold schemeStartState; solve_step_dec
  | scheme => dsimp only [stepForState]; unfold schemeState; solve_step_dec
  | noScheme => dsimp only [stepForState]; unfold noSchemeState; solve_step_dec
  | specialRelativeOrAuthority => dsimp only [stepForState]; unfold specialRelativeOrAuthorityState; solve_step_dec
  | pathOrAuthority => dsimp only [stepForState]; unfold pathOrAuthorityState; solve_step_dec
  | relative => dsimp only [stepForState]; unfold relativeState; solve_step_dec
  | relativeSlash => dsimp only [stepForState]; unfold relativeSlashState; solve_step_dec
  | specialAuthoritySlashes => dsimp only [stepForState]; unfold specialAuthoritySlashesState; solve_step_dec
  | specialAuthorityIgnoreSlashes => dsimp only [stepForState]; unfold specialAuthorityIgnoreSlashesState; solve_step_dec
  | authority => dsimp only [stepForState]; unfold authorityState; solve_step_dec
  | host => dsimp only [stepForState]; unfold hostState; solve_step_dec
  | hostname => exact False.elim (by simp [ParserState.rank] at hs)
  | port => exact False.elim (by simp [ParserState.rank] at hs)
  | file => exact False.elim (by simp [ParserState.rank] at hs)
  | fileSlash => exact False.elim (by simp [ParserState.rank] at hs)
  | fileHost => exact False.elim (by simp [ParserState.rank] at hs)
  | pathStart => exact False.elim (by simp [ParserState.rank] at hs)
  | path => exact False.elim (by simp [ParserState.rank] at hs)
  | opaquePath => exact False.elim (by simp [ParserState.rank] at hs)
  | query => exact False.elim (by simp [ParserState.rank] at hs)
  | fragment => exact False.elim (by simp [ParserState.rank] at hs)

private theorem stepDecreases_stepForState_hi (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (ptr : Nat) (base : Option URLRecord) (stateOverride : Option ParserState)
    (s : ParserState) (hs : s.rank < 10) :
    StepDecreases s (stepForState oracle codec cs ptr base stateOverride s) := by
  cases s with
  | schemeStart => exact False.elim (by simp [ParserState.rank] at hs)
  | scheme => exact False.elim (by simp [ParserState.rank] at hs)
  | noScheme => exact False.elim (by simp [ParserState.rank] at hs)
  | specialRelativeOrAuthority => exact False.elim (by simp [ParserState.rank] at hs)
  | pathOrAuthority => exact False.elim (by simp [ParserState.rank] at hs)
  | relative => exact False.elim (by simp [ParserState.rank] at hs)
  | relativeSlash => exact False.elim (by simp [ParserState.rank] at hs)
  | specialAuthoritySlashes => exact False.elim (by simp [ParserState.rank] at hs)
  | specialAuthorityIgnoreSlashes => exact False.elim (by simp [ParserState.rank] at hs)
  | authority => exact False.elim (by simp [ParserState.rank] at hs)
  | host => exact False.elim (by simp [ParserState.rank] at hs)
  | hostname => dsimp only [stepForState]; unfold hostState; solve_step_dec
  | port => dsimp only [stepForState]; unfold portState; solve_step_dec
  | file => dsimp only [stepForState]; unfold fileState; solve_step_dec
  | fileSlash => dsimp only [stepForState]; unfold fileSlashState; solve_step_dec
  | fileHost => dsimp only [stepForState]; unfold fileHostState; solve_step_dec
  | pathStart => dsimp only [stepForState]; unfold pathStartState; solve_step_dec
  | path => dsimp only [stepForState]; unfold pathState; solve_step_dec
  | opaquePath => dsimp only [stepForState]; unfold opaquePathState; solve_step_dec
  | query => dsimp only [stepForState]; unfold queryState; solve_step_dec
  | fragment => dsimp only [stepForState]; unfold fragmentState; solve_step_dec

private theorem stepDecreases_stepForState (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (ptr : Nat) (base : Option URLRecord) (stateOverride : Option ParserState)
    (s : ParserState) :
    StepDecreases s (stepForState oracle codec cs ptr base stateOverride s) := by
  by_cases hs : s.rank ≥ 10
  · exact stepDecreases_stepForState_lo oracle codec cs ptr base stateOverride s hs
  · exact stepDecreases_stepForState_hi oracle codec cs ptr base stateOverride s (Nat.lt_of_not_le hs)

private theorem stepDecreases_dispatchState (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (ptr : Nat) (base : Option URLRecord) (stateOverride : Option ParserState)
    (st : URLMachineState) :
    let (res, st') := ((dispatchState oracle codec cs ptr base stateOverride).run).run st
    st'.state = st.state ∧ ActionValid st.state res := by
  rw [dispatchState_run]
  have h1 := (stepDecreases_stepForState oracle codec cs ptr base stateOverride st.state).ok st rfl
  cases hres : ((stepForState oracle codec cs ptr base stateOverride st.state).run).run st with
  | mk res st' =>
      rw [hres] at h1
      dsimp only at h1 ⊢
      refine ⟨h1.1, ?_⟩
      cases res with
      | ok _ => trivial
      | error act => exact h1.2

private theorem measure_lt_of_rank_lt {cs : List Char} {s1 s2 : ParserState} {p1 p2 : Nat}
    (hp2 : p2 ≤ cs.length) (hr : s2.rank < s1.rank) :
    s2.rank * (cs.length + 1) + (cs.length - p2) <
      s1.rank * (cs.length + 1) + (cs.length - p1) := by
  have hmul : s2.rank * (cs.length + 1) + (cs.length + 1) ≤ s1.rank * (cs.length + 1) := by
    calc s2.rank * (cs.length + 1) + (cs.length + 1)
        = (s2.rank + 1) * (cs.length + 1) := by rw [Nat.succ_mul]
      _ ≤ s1.rank * (cs.length + 1) := Nat.mul_le_mul_right _ hr
  omega

theorem stepMachine_rank_decreases (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (stateOverride : Option ParserState)
    (st st' : URLMachineState) (ptr ptr' : Nat)
    (hptr : ptr ≤ cs.length)
    (h : stepMachine oracle codec cs base stateOverride st ptr = .inr (st', ptr')) :
    ptr' ≤ cs.length ∧ machineMeasure cs st' ptr' < machineMeasure cs st ptr := by
  have hdec := stepDecreases_dispatchState oracle codec cs ptr base stateOverride st
  unfold stepMachine at h
  cases hrun : ((dispatchState oracle codec cs ptr base stateOverride).run).run st with
  | mk res st1 =>
      rw [hrun] at hdec h
      dsimp only at hdec h
      rcases hdec with ⟨hstEq, hact⟩
      cases res with
      | ok u =>
          dsimp only at h
          by_cases hlt : ptr < cs.length
          · simp only [hlt, ↓reduceIte] at h
            cases h
            exact ⟨hlt, by simp only [machineMeasure, hstEq]; omega⟩
          · simp [hlt] at h
      | error act =>
          cases act with
          | stay =>
              dsimp only at h
              by_cases hlt : ptr < cs.length
              · simp only [hlt, ↓reduceIte] at h
                cases h
                exact ⟨hlt, by simp only [machineMeasure, hstEq]; omega⟩
              · simp [hlt] at h
          | advanceTo ns =>
              cases h
              exact ⟨Nat.min_le_right _ _, measure_lt_of_rank_lt (Nat.min_le_right _ _) hact⟩
          | reconsumeIn ns =>
              cases h
              exact ⟨hptr, measure_lt_of_rank_lt hptr hact⟩
          | skipOneTo ns =>
              cases h
              exact ⟨Nat.min_le_right _ _, measure_lt_of_rank_lt (Nat.min_le_right _ _) hact⟩
          | rewindBufferTo ns =>
              cases h
              exact ⟨by omega, measure_lt_of_rank_lt (by omega) hact⟩
          | startOverIn ns =>
              cases h
              exact ⟨Nat.zero_le _, measure_lt_of_rank_lt (Nat.zero_le _) hact⟩
          | finish => cases h
          | fail => cases h

theorem runMachineFuel_fuel_irrel (oracle : DomainOracle) (codec : QueryCodec)
    (cs : List Char) (base : Option URLRecord) (stateOverride : Option ParserState)
    (fuel1 fuel2 : Nat) (st : URLMachineState) (ptr : Nat)
    (hptr : ptr ≤ cs.length)
    (hf1 : machineMeasure cs st ptr < fuel1) (hf2 : machineMeasure cs st ptr < fuel2) :
    runMachineFuel oracle codec cs base stateOverride fuel1 st ptr =
      runMachineFuel oracle codec cs base stateOverride fuel2 st ptr := by
  induction fuel1 generalizing fuel2 st ptr with
  | zero => exact absurd hf1 (Nat.not_lt_zero _)
  | succ k1 ih =>
      cases fuel2 with
      | zero => exact absurd hf2 (Nat.not_lt_zero _)
      | succ k2 =>
          unfold runMachineFuel
          cases hstep : stepMachine oracle codec cs base stateOverride st ptr with
          | inl done => rfl
          | inr nxt =>
              rcases nxt with ⟨st', ptr'⟩
              have hdec := stepMachine_rank_decreases oracle codec cs base stateOverride st st' ptr ptr' hptr hstep
              exact ih k2 st' ptr' hdec.1 (Nat.lt_of_lt_of_le hdec.2 (Nat.le_of_lt_succ hf1))
                (Nat.lt_of_lt_of_le hdec.2 (Nat.le_of_lt_succ hf2))

private theorem loop_step_done {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : RefMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStep hostFn uts enc cs base s = .done u errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := some u, errors := errs } := by
  rw [basicURLParserLoop.eq_def]
  split
  · next u' errs' h => rw [hstep] at h; cases h; rfl
  · next errs' h => rw [hstep] at h; cases h
  · next s' h => rw [hstep] at h; cases h

private theorem loop_step_fail {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : RefMachineState} {hptr : s.ptr ≤ cs.length} {errs : List ValidationError}
    (hstep : urlStep hostFn uts enc cs base s = .fail errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := none, errors := errs } := by
  rw [basicURLParserLoop.eq_def]
  split
  · next u' errs' h => rw [hstep] at h; cases h
  · next errs' h => rw [hstep] at h; cases h; rfl
  · next s' h => rw [hstep] at h; cases h

private theorem basicURLParserLoop_proof_irrel (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : RefMachineState) (h1 h2 : s.ptr ≤ cs.length) :
    basicURLParserLoop hostFn uts enc cs base s h1 =
      basicURLParserLoop hostFn uts enc cs base s h2 := rfl

theorem runMachineFuel_eq_basicURLParserLoop (uts : UTS46) (enc : QueryEncoder)
    (cs : List Char) (base : Option URLRecord) (fuel : Nat) (s : RefMachineState)
    (hptr : s.ptr ≤ cs.length) (hfuel : machineMeasure cs (toSpecState s) s.ptr < fuel) :
    let res := runMachineFuel uts.toOracle enc.toCodec cs base none fuel (toSpecState s) s.ptr
    (⟨if res.2.2 then none else some res.1, res.2.1⟩ : ParseOutcome URLRecord) =
      basicURLParserLoop (fun u s b => hostParser u.toOracle s b) uts enc cs base s hptr := by
  induction fuel generalizing s with
  | zero => exact absurd hfuel (Nat.not_lt_zero _)
  | succ k ih =>
      dsimp only
      unfold runMachineFuel
      have heq := stepMachine_eq_urlStep uts enc cs base s
      cases hstep : stepMachine uts.toOracle enc.toCodec cs base none (toSpecState s) s.ptr with
      | inl done =>
          rcases done with ⟨u, errs, failed⟩
          rw [hstep] at heq
          cases failed <;> simp only [outcomeOfStepMachine] at heq <;> dsimp only
          · exact (loop_step_done heq.symm).symm
          · exact (loop_step_fail heq.symm).symm
      | inr nxt =>
          rcases nxt with ⟨st', ptr'⟩
          rw [hstep] at heq
          dsimp only [outcomeOfStepMachine] at heq
          have hdec := stepMachine_rank_decreases uts.toOracle enc.toCodec cs base none (toSpecState s) st' s.ptr ptr' hptr hstep
          have hSplit : ∀ sNext, outcomeOfStepMachine (Sum.inr (st', ptr')) = StepOutcome.next sNext →
              urlStep (fun u s b => hostParser u.toOracle s b) uts enc cs base s = .next sNext →
              (let res := runMachineFuel uts.toOracle enc.toCodec cs base none k st' ptr'
               (⟨if res.2.2 then none else some res.1, res.2.1⟩ : ParseOutcome URLRecord) =
               basicURLParserLoop (fun u s b => hostParser u.toOracle s b) uts enc cs base s hptr) := by
            intro sNext hs' hurl
            cases hs'
            rw [basicURLParserLoop.eq_def]
            let sNextRef : RefMachineState :=
              { url := st'.url, state := st'.state, buffer := st'.buffer,
                atSignSeen := st'.atSignSeen, insideBrackets := st'.insideBrackets,
                passwordTokenSeen := st'.passwordTokenSeen, ptr := ptr', errors := st'.errors }
            have hnext := ih sNextRef
              hdec.1 (Nat.lt_of_lt_of_le hdec.2 (Nat.le_of_lt_succ hfuel))
            have hstEq : toSpecState sNextRef = st' := rfl
            have hptrEq : sNextRef.ptr = ptr' := rfl
            rw [hstEq, hptrEq] at hnext
            dsimp only [sNextRef] at hnext
            dsimp only
            rw [hnext]
            split
            · next u' errs' h => rw [hurl] at h; cases h
            · next errs' h => rw [hurl] at h; cases h
            · next s1 h =>
                rw [hurl] at h; cases h; rfl
          exact hSplit _ rfl heq.symm

theorem basicURLParser_eq_basicURLParserWith (uts : UTS46) (enc : QueryEncoder)
    (input : String) (base : Option URLRecord := none) :
    URL.Spec.basicURLParser uts.toOracle enc.toCodec input base =
      basicURLParserWith (fun u s b => hostParser u.toOracle s b) uts enc input base := by
  unfold URL.Spec.basicURLParser URL.Spec.basicURLParserFull basicURLParserWith
  simp only [Option.isNone_none, Option.getD_none]
  rw [preprocessInputWith_true_eq]
  let p := preprocessInputList input.toList
  have hmeas : machineMeasure p.1
      { url := {}, state := .schemeStart, errors := p.2 } 0 < 22 * (p.1.length + 1) := by
    simp only [machineMeasure, ParserState.rank]
    omega
  exact runMachineFuel_eq_basicURLParserLoop uts enc p.1 base (22 * (p.1.length + 1))
    { url := {}, state := .schemeStart, buffer := [], atSignSeen := false,
      insideBrackets := false, passwordTokenSeen := false, ptr := 0, errors := p.2 }
    (Nat.zero_le _) hmeas

theorem basicURLParserFull_no_override (uts : UTS46) (enc : QueryEncoder)
    (input : String) (base : Option URLRecord := none) :
    let full := URL.Spec.basicURLParserFull uts.toOracle enc.toCodec input base none none
    let parsed := URL.Spec.basicURLParser uts.toOracle enc.toCodec input base
    parsed.value = (if full.2.2 then none else some full.1) ∧ parsed.errors = full.2.1 := by
  unfold URL.Spec.basicURLParser
  dsimp only
  exact ⟨rfl, rfl⟩

end URL.Proofs
