import URL.Spec.Parser

/-!
# Flat Dispatch Equivalence for `URL.Spec.Parser.urlStep` and `urlStepFull`

Bridges the declarative AST interpreter `URL.Spec.Parser.urlStep` / `urlStepFull`
(`StateDef` / `execStmts`) to the clean per-state transition functions
`stepSchemeStart` ... `stepFragment` (and `*Full` variants) used in `PhaseParser.lean`
and `Invariants.lean`.

To avoid exponential term blowup over nested `condChain` blocks, all proofs use
single-step continuation lemmas (`execStmts_cons_cont`, `execStmts_cons_term`,
`execStmts_condChain_*`) that evaluate one statement at a time after splitting on
guard conditions.
-/

namespace URL.Proofs.ParserSteps

open URL

/-! ## Flat Per-State Transition Functions (`urlStep` and `urlStepFull`) -/

def stepSchemeStart (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some c =>
      if isASCIIAlpha c then
        .next { s with buffer := s.buffer ++ [asciiLowerChar c], state := .scheme, ptr := s.ptr + 1 }
      else
        .next { s with state := .noScheme }
  | none =>
      .next { s with state := .noScheme }

def stepScheme (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some c =>
      if isASCIIAlnum c || c == '+' || c == '-' || c == '.' then
        .next { s with buffer := s.buffer ++ [asciiLowerChar c], ptr := s.ptr + 1 }
      else if c == ':' then
        let schemeStr := String.ofList s.buffer
        let u1 : URLRecord := { s.url with scheme := schemeStr }
        if schemeStr == "file" then
          let errs1 :=
            if cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/' then s.errors
            else s.errors ++ [.specialSchemeMissingFollowingSolidus]
          .next { s with url := u1, buffer := [], state := .file, ptr := s.ptr + 1, errors := errs1 }
        else if u1.isSpecial then
          let nextState :=
            match base with
            | some b =>
                if b.scheme == schemeStr then .specialRelativeOrAuthority
                else .specialAuthoritySlashes
            | none => .specialAuthoritySlashes
          .next { s with url := u1, buffer := [], state := nextState, ptr := s.ptr + 1 }
        else if cs[s.ptr + 1]? == some '/' then
          .next { s with url := u1, buffer := [], state := .pathOrAuthority, ptr := s.ptr + 2 }
        else
          let u2 : URLRecord := { u1 with path := .opaque "" }
          .next { s with url := u2, buffer := [], state := .opaquePath, ptr := s.ptr + 1 }
      else
        .next { s with buffer := [], state := .noScheme, ptr := 0 }
  | none =>
      .next { s with buffer := [], state := .noScheme, ptr := 0 }

def stepNoScheme (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match base with
  | none => .fail (s.errors ++ [.missingSchemeNonRelativeURL])
  | some b =>
      if b.opaquePath then
        match cs[s.ptr]? with
        | some '#' =>
            let u1 := { s.url with scheme := b.scheme, path := b.path, query := b.query, fragment := some "" }
            .next { s with url := u1, state := .fragment, ptr := s.ptr + 1 }
        | _ => .fail (s.errors ++ [.missingSchemeNonRelativeURL])
      else if b.scheme != "file" then
        .next { s with state := .relative }
      else
        .next { s with state := .file }

def stepSpecialRelativeOrAuthority (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]?, cs[s.ptr + 1]? with
  | some '/', some '/' =>
      .next { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 2 }
  | _, _ =>
      .next { s with state := .relative, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }

def stepPathOrAuthority (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '/' => .next { s with state := .authority, ptr := s.ptr + 1 }
  | _ => .next { s with state := .path }

def stepRelative (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match base with
  | none => .fail s.errors
  | some b =>
      let u1 := { s.url with scheme := b.scheme }
      match cs[s.ptr]? with
      | some '/' =>
          .next { s with url := u1, state := .relativeSlash, ptr := s.ptr + 1 }
      | some '\\' =>
          if u1.isSpecial then
            .next { s with
              url := u1, state := .relativeSlash, ptr := s.ptr + 1,
              errors := s.errors ++ [.invalidReverseSolidus] }
          else
            let u2 := { u1 with
              username := b.username, password := b.password, host := b.host,
              port := b.port, path := b.path, query := none }
            .next { s with url := u2.shortenPath, state := .path }
      | some '?' =>
          let u2 := { u1 with
            username := b.username, password := b.password, host := b.host,
            port := b.port, path := b.path, query := some "" }
          .next { s with url := u2, state := .query, ptr := s.ptr + 1 }
      | some '#' =>
          let u2 := { u1 with
            username := b.username, password := b.password, host := b.host,
            port := b.port, path := b.path, query := b.query, fragment := some "" }
          .next { s with url := u2, state := .fragment, ptr := s.ptr + 1 }
      | some _ =>
          let u2 := { u1 with
            username := b.username, password := b.password, host := b.host,
            port := b.port, path := b.path, query := none }
          .next { s with url := u2.shortenPath, state := .path }
      | none =>
          let u2 := { u1 with
            username := b.username, password := b.password, host := b.host,
            port := b.port, path := b.path, query := b.query }
          .done u2 s.errors

def stepRelativeSlash (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '/' =>
      if s.url.isSpecial then
        .next { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 1 }
      else
        .next { s with state := .authority, ptr := s.ptr + 1 }
  | some '\\' =>
      if s.url.isSpecial then
        .next { s with
          state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 1,
          errors := s.errors ++ [.invalidReverseSolidus] }
      else
        match base with
        | none => .fail s.errors
        | some b =>
            let u1 := { s.url with
              username := b.username, password := b.password, host := b.host, port := b.port }
            .next { s with url := u1, state := .path }
  | _ =>
      match base with
      | none => .fail s.errors
      | some b =>
          let u1 := { s.url with
            username := b.username, password := b.password, host := b.host, port := b.port }
          .next { s with url := u1, state := .path }

def stepSpecialAuthoritySlashes (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]?, cs[s.ptr + 1]? with
  | some '/', some '/' =>
      .next { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 2 }
  | _, _ =>
      .next { s with
        state := .specialAuthorityIgnoreSlashes,
        errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }

def stepSpecialAuthorityIgnoreSlashes (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '/' =>
      .next { s with ptr := s.ptr + 1, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }
  | some '\\' =>
      .next { s with ptr := s.ptr + 1, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }
  | _ =>
      .next { s with state := .authority }

def stepAuthority (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '@' =>
      let (pwdSeen', u', p') :=
        foldUserinfoBuffer s.atSignSeen s.passwordTokenSeen s.url.username s.url.password s.buffer
      .next { s with
        url := { s.url with username := u', password := p' },
        buffer := [],
        atSignSeen := true,
        passwordTokenSeen := pwdSeen',
        ptr := s.ptr + 1,
        errors := s.errors ++ [.invalidCredentials] }
  | some c =>
      if c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\') then
        if s.atSignSeen && s.buffer.isEmpty then
          .fail (s.errors ++ [.hostMissing])
        else
          .next { s with buffer := [], state := .host, ptr := s.ptr - s.buffer.length }
      else
        .next { s with buffer := s.buffer ++ [c], ptr := s.ptr + 1 }
  | none =>
      if s.atSignSeen && s.buffer.isEmpty then
        .fail (s.errors ++ [.hostMissing])
      else
        .next { s with buffer := [], state := .host, ptr := s.ptr - s.buffer.length }

def stepHost (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ':' =>
      if s.insideBrackets then
        .next { s with buffer := s.buffer ++ [':'], ptr := s.ptr + 1 }
      else if s.buffer.isEmpty then
        .fail (s.errors ++ [.hostMissing])
      else
        let res := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
        let errs1 := s.errors ++ res.errors
        match res.value with
        | none => .fail errs1
        | some h =>
            .next { s with
              url := { s.url with host := some h },
              buffer := [],
              state := .port,
              ptr := s.ptr + 1,
              errors := errs1 }
  | some c =>
      if c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\') then
        if s.url.isSpecial && s.buffer.isEmpty then
          .fail (s.errors ++ [.hostMissing])
        else
          let res := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
          let errs1 := s.errors ++ res.errors
          match res.value with
          | none => .fail errs1
          | some h =>
              .next { s with
                url := { s.url with host := some h },
                buffer := [],
                state := .pathStart,
                errors := errs1 }
      else
        let inside' :=
          if c == '[' then true
          else if c == ']' then false
          else s.insideBrackets
        .next { s with buffer := s.buffer ++ [c], insideBrackets := inside', ptr := s.ptr + 1 }
  | none =>
      if s.url.isSpecial && s.buffer.isEmpty then
        .fail (s.errors ++ [.hostMissing])
      else
        let res := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
        let errs1 := s.errors ++ res.errors
        match res.value with
        | none => .fail errs1
        | some h =>
            .next { s with
              url := { s.url with host := some h },
              buffer := [],
              state := .pathStart,
              errors := errs1 }

def stepPort (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some c =>
      if isASCIIDigit c then
        .next { s with buffer := s.buffer ++ [c], ptr := s.ptr + 1 }
      else if c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\') then
        if !s.buffer.isEmpty then
          match parsePortBuffer s.url.scheme s.buffer with
          | .error e => .fail (s.errors ++ [e])
          | .ok pv => .next { s with url := { s.url with port := pv }, buffer := [], state := .pathStart }
        else
          .next { s with state := .pathStart }
      else
        .fail (s.errors ++ [.portInvalid])
  | none =>
      if !s.buffer.isEmpty then
        match parsePortBuffer s.url.scheme s.buffer with
        | .error e => .fail (s.errors ++ [e])
        | .ok pv => .next { s with url := { s.url with port := pv }, buffer := [], state := .pathStart }
      else
        .next { s with state := .pathStart }

def stepFile (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  let u1 := { s.url with scheme := "file", host := some .empty }
  match cs[s.ptr]? with
  | some '/' => .next { s with url := u1, state := .fileSlash, ptr := s.ptr + 1 }
  | some '\\' =>
      .next { s with
        url := u1, state := .fileSlash, ptr := s.ptr + 1,
        errors := s.errors ++ [.invalidReverseSolidus] }
  | cOpt =>
      match base with
      | some b =>
          if b.scheme == "file" then
            let u2 := { u1 with host := b.host, path := b.path, query := b.query }
            match cOpt with
            | none => .done u2 s.errors
            | some '?' =>
                .next { s with url := { u2 with query := some "" }, state := .query, ptr := s.ptr + 1 }
            | some '#' =>
                .next { s with url := { u2 with fragment := some "" }, state := .fragment, ptr := s.ptr + 1 }
            | some _ =>
                let u3 := { u2 with query := none }
                if !(startsWithWindowsDriveLetterList (cs.drop s.ptr)) then
                  .next { s with url := u3.shortenPath, state := .path }
                else
                  .next { s with
                    url := { u3 with path := .list [] },
                    state := .path,
                    errors := s.errors ++ [.fileInvalidWindowsDriveLetter] }
          else
            .next { s with url := u1, state := .path }
      | none =>
          .next { s with url := u1, state := .path }

def stepFileSlash (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '/' => .next { s with state := .fileHost, ptr := s.ptr + 1 }
  | some '\\' =>
      .next { s with
        state := .fileHost, ptr := s.ptr + 1,
        errors := s.errors ++ [.invalidReverseSolidus] }
  | _ =>
      let u1 :=
        match base with
        | some b =>
            if b.scheme == "file" then
              let uBase := { s.url with host := b.host }
              if !(startsWithWindowsDriveLetterList (cs.drop s.ptr)) then
                match b.path with
                | .list (p0 :: _) =>
                    if isNormalizedWindowsDriveLetter p0 then
                      { uBase with path := appendPathSegment uBase.path p0 }
                    else
                      uBase
                | _ => uBase
              else
                uBase
            else
              s.url
        | none => s.url
      .next { s with url := u1, state := .path }

def stepFileHost (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some c =>
      if c == '/' || c == '\\' || c == '?' || c == '#' then
        if isWindowsDriveLetter (String.ofList s.buffer) then
          .next { s with
            state := .path,
            errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
        else if s.buffer.isEmpty then
          .next { s with url := { s.url with host := some .empty }, state := .pathStart }
        else
          let res := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
          let errs1 := s.errors ++ res.errors
          match res.value with
          | none => .fail errs1
          | some h =>
              let h' := match h with | .domain "localhost" => .empty | _ => h
              .next { s with
                url := { s.url with host := some h' },
                buffer := [],
                state := .pathStart,
                errors := errs1 }
      else
        .next { s with buffer := s.buffer ++ [c], ptr := s.ptr + 1 }
  | none =>
      if isWindowsDriveLetter (String.ofList s.buffer) then
        .next { s with
          state := .path,
          errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
      else if s.buffer.isEmpty then
        .next { s with url := { s.url with host := some .empty }, state := .pathStart }
      else
        let res := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
        let errs1 := s.errors ++ res.errors
        match res.value with
        | none => .fail errs1
        | some h =>
            let h' := match h with | .domain "localhost" => .empty | _ => h
            .next { s with
              url := { s.url with host := some h' },
              buffer := [],
              state := .pathStart,
              errors := errs1 }

def stepPathStart (cs : List Char) (s : URLMachineState) : StepOutcome :=
  if s.url.isSpecial then
    match cs[s.ptr]? with
    | some '/' => .next { s with state := .path, ptr := s.ptr + 1 }
    | some '\\' =>
        .next { s with
          state := .path, ptr := s.ptr + 1,
          errors := s.errors ++ [.invalidReverseSolidus] }
    | _ => .next { s with state := .path }
  else
    match cs[s.ptr]? with
    | some '?' => .next { s with url := { s.url with query := some "" }, state := .query, ptr := s.ptr + 1 }
    | some '#' => .next { s with url := { s.url with fragment := some "" }, state := .fragment, ptr := s.ptr + 1 }
    | some '/' => .next { s with state := .path, ptr := s.ptr + 1 }
    | some _ => .next { s with state := .path }
    | none => .done s.url s.errors

def stepPath (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some c =>
      if c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\') then
        let (u1, segErrs) := applyPathSegment s.url s.buffer (some c)
        let errs2 := s.errors ++ segErrs
        if c == '?' then
          .next { s with url := { u1 with query := some "" }, buffer := [], state := .query, ptr := s.ptr + 1, errors := errs2 }
        else if c == '#' then
          .next { s with url := { u1 with fragment := some "" }, buffer := [], state := .fragment, ptr := s.ptr + 1, errors := errs2 }
        else
          .next { s with url := u1, buffer := [], ptr := s.ptr + 1, errors := errs2 }
      else
        let piece := utf8PercentEncodeCharList inPathEncodeSet c
        let unitErr := validateURLUnitAt cs s.ptr c
        .next { s with
          buffer := s.buffer ++ piece,
          ptr := s.ptr + 1,
          errors := s.errors ++ unitErr }
  | none =>
      let (u1, segErrs) := applyPathSegment s.url s.buffer none
      .done u1 (s.errors ++ segErrs)

def stepOpaquePath (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '?' =>
      .next { s with url := { s.url with query := some "" }, state := .query, ptr := s.ptr + 1 }
  | some '#' =>
      .next { s with url := { s.url with fragment := some "" }, state := .fragment, ptr := s.ptr + 1 }
  | some ' ' =>
      let nextDelim :=
        match cs[s.ptr + 1]? with
        | some '?' => true
        | some '#' => true
        | _ => false
      let piece := if nextDelim then "%20" else " "
      .next { s with
        url := { s.url with path := appendOpaquePath s.url.path piece },
        ptr := s.ptr + 1,
        errors := s.errors ++ [.invalidURLUnit] }
  | some c =>
      let unitErr := validateURLUnitAt cs s.ptr c
      let piece := String.ofList (utf8PercentEncodeCharList inC0EncodeSet c)
      .next { s with
        url := { s.url with path := appendOpaquePath s.url.path piece },
        ptr := s.ptr + 1,
        errors := s.errors ++ unitErr }
  | none =>
      .done s.url s.errors

def stepQuery (enc : QueryEncoder) (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | none =>
      let encoded := encodeQueryForScheme enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded) }
      .done u1 s.errors
  | some '#' =>
      let encoded := encodeQueryForScheme enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded), fragment := some "" }
      .next { s with url := u1, buffer := [], state := .fragment, ptr := s.ptr + 1 }
  | some c =>
      let unitErr := validateURLUnitAt cs s.ptr c
      .next { s with
        buffer := s.buffer ++ [c],
        ptr := s.ptr + 1,
        errors := s.errors ++ unitErr }

def stepFragment (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | none =>
      .done s.url s.errors
  | some c =>
      let unitErr := validateURLUnitAt cs s.ptr c
      let piece := String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet c)
      let u1 := { s.url with fragment := some (s.url.fragment.getD "" ++ piece) }
      .next { s with
        url := u1,
        ptr := s.ptr + 1,
        errors := s.errors ++ unitErr }

/-! ## `FullStepOutcome` Per-State Transition Functions (`urlStepFull`) -/

def _root_.URL.StepOutcome.toFull (u : URLRecord) : StepOutcome → FullStepOutcome
  | .next ms => .next ms
  | .done url errs => .done url errs
  | .fail errs => .fail u errs

def stepSchemeStartFull (stateOverride : Option ParserState) (cs : List Char)
    (s : URLMachineState) : FullStepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if isASCIIAlpha ch then
        .next { s with
          buffer := s.buffer ++ [asciiLowerChar ch],
          state := .scheme,
          ptr := s.ptr + 1 }
      else if stateOverride.isNone then
        .next { s with state := .noScheme }
      else
        .fail s.url s.errors
  | none =>
      if stateOverride.isNone then
        .next { s with state := .noScheme }
      else
        .fail s.url s.errors

def stepSchemeFull (stateOverride : Option ParserState) (cs : List Char)
    (base : Option URLRecord) (s : URLMachineState) : FullStepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.' then
        .next { s with buffer := s.buffer ++ [asciiLowerChar ch], ptr := s.ptr + 1 }
      else if ch == ':' then
        let schemeStr := String.ofList s.buffer
        if stateOverride.isSome then
          if (s.url.isSpecial && !isSpecialScheme schemeStr) ||
             (!s.url.isSpecial && isSpecialScheme schemeStr) ||
             ((s.url.includesCredentials || s.url.port.isSome) && schemeStr == "file") ||
             (s.url.scheme == "file" && s.url.host == some .empty) then
            .done s.url s.errors
          else
            let u1 := { s.url with scheme := schemeStr }
            let port1 := if defaultPort u1.scheme == u1.port then none else u1.port
            .done { u1 with port := port1 } s.errors
        else
          let u1 := { s.url with scheme := schemeStr }
          if schemeStr == "file" then
            let hasSlashes := cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/'
            let errs1 :=
              if hasSlashes then s.errors
              else s.errors ++ [.specialSchemeMissingFollowingSolidus]
            .next { s with
              url := u1, buffer := [], state := .file, ptr := s.ptr + 1, errors := errs1 }
          else if u1.isSpecial then
            let nextState :=
              match base with
              | some b => if b.scheme == schemeStr then .specialRelativeOrAuthority else .specialAuthoritySlashes
              | none => .specialAuthoritySlashes
            .next { s with url := u1, buffer := [], state := nextState, ptr := s.ptr + 1 }
          else if cs[s.ptr + 1]? == some '/' then
            .next { s with url := u1, buffer := [], state := .pathOrAuthority, ptr := s.ptr + 2 }
          else
            .next { s with
              url := { u1 with path := .opaque "" },
              buffer := [], state := .opaquePath, ptr := s.ptr + 1 }
      else if stateOverride.isNone then
        .next { s with buffer := [], state := .noScheme, ptr := 0 }
      else
        .fail s.url s.errors
  | none =>
      if stateOverride.isNone then
        .next { s with buffer := [], state := .noScheme, ptr := 0 }
      else
        .fail s.url s.errors

def finishHostFull (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (s : URLMachineState) : FullStepOutcome :=
  if s.url.isSpecial && s.buffer.isEmpty then
    .fail s.url (s.errors ++ [.hostMissing])
  else if stateOverride.isSome && s.buffer.isEmpty &&
      (s.url.includesCredentials || s.url.port.isSome) then
    .fail s.url s.errors
  else
    let hRes := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
    let errs1 := s.errors ++ hRes.errors
    match hRes.value with
    | none => .fail s.url errs1
    | some h =>
        let u1 := { s.url with host := some h }
        if stateOverride.isSome then
          .done u1 errs1
        else
          .next { s with
            url := u1,
            buffer := [],
            state := .pathStart,
            errors := errs1 }

def stepHostFull (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s : URLMachineState) : FullStepOutcome :=
  if stateOverride.isSome && s.url.scheme == "file" then
    .next { s with state := .fileHost }
  else
    match cs[s.ptr]? with
    | some ch =>
        if ch == ':' && !s.insideBrackets then
          if s.buffer.isEmpty then
            .fail s.url (s.errors ++ [.hostMissing])
          else if stateOverride == some .hostname then
            .fail s.url s.errors
          else
            let hRes := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
            let errs1 := s.errors ++ hRes.errors
            match hRes.value with
            | none => .fail s.url errs1
            | some h =>
                .next { s with
                  url := { s.url with host := some h },
                  buffer := [],
                  state := .port,
                  ptr := s.ptr + 1,
                  errors := errs1 }
        else if ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') then
          finishHostFull stateOverride hostFn uts s
        else
          let inside' :=
            if ch == '[' then true
            else if ch == ']' then false
            else s.insideBrackets
          .next { s with buffer := s.buffer ++ [ch], insideBrackets := inside', ptr := s.ptr + 1 }
    | none => finishHostFull stateOverride hostFn uts s

def finishPortFull (stateOverride : Option ParserState) (s : URLMachineState) : FullStepOutcome :=
  if !s.buffer.isEmpty then
    match parsePortBuffer s.url.scheme s.buffer with
    | .error e => .fail s.url (s.errors ++ [e])
    | .ok portVal =>
        let u1 := { s.url with port := portVal }
        if stateOverride.isSome then
          .done u1 s.errors
        else
          .next { s with url := u1, buffer := [], state := .pathStart }
  else if stateOverride.isSome then
    .fail s.url s.errors
  else
    .next { s with state := .pathStart }

def stepPortFull (stateOverride : Option ParserState) (cs : List Char)
    (s : URLMachineState) : FullStepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if isASCIIDigit ch then
        .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
      else if ch == '/' || ch == '?' || ch == '#' ||
          (s.url.isSpecial && ch == '\\') || stateOverride.isSome then
        finishPortFull stateOverride s
      else
        .fail s.url (s.errors ++ [.portInvalid])
  | none => finishPortFull stateOverride s

def finishFileHostFull (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (s : URLMachineState) : FullStepOutcome :=
  if stateOverride.isNone && isWindowsDriveLetter (String.ofList s.buffer) then
    .next { s with
      state := .path,
      errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
  else if s.buffer.isEmpty then
    let u1 := { s.url with host := some .empty }
    if stateOverride.isSome then
      .done u1 s.errors
    else
      .next { s with url := u1, state := .pathStart }
  else
    let hRes := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
    let errs1 := s.errors ++ hRes.errors
    match hRes.value with
    | none => .fail s.url errs1
    | some h =>
        let h' := match h with | .domain "localhost" => .empty | _ => h
        let u1 := { s.url with host := some h' }
        if stateOverride.isSome then
          .done u1 errs1
        else
          .next { s with
            url := u1,
            buffer := [],
            state := .pathStart,
            errors := errs1 }

def stepFileHostFull (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s : URLMachineState) : FullStepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if ch == '/' || ch == '\\' || ch == '?' || ch == '#' then
        finishFileHostFull stateOverride hostFn uts s
      else
        .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
  | none => finishFileHostFull stateOverride hostFn uts s

def stepPathStartFull (stateOverride : Option ParserState) (cs : List Char)
    (s : URLMachineState) : FullStepOutcome :=
  if s.url.isSpecial then
    match cs[s.ptr]? with
    | some '/' => .next { s with state := .path, ptr := s.ptr + 1 }
    | some '\\' =>
        .next { s with
          state := .path, ptr := s.ptr + 1,
          errors := s.errors ++ [.invalidReverseSolidus] }
    | _ => .next { s with state := .path }
  else
    match cs[s.ptr]? with
    | some ch =>
        if stateOverride.isNone && ch == '?' then
          .next { s with url := { s.url with query := some "" }, state := .query, ptr := s.ptr + 1 }
        else if stateOverride.isNone && ch == '#' then
          .next { s with url := { s.url with fragment := some "" }, state := .fragment, ptr := s.ptr + 1 }
        else if ch == '/' then
          .next { s with state := .path, ptr := s.ptr + 1 }
        else
          .next { s with state := .path }
    | none =>
        let u1 :=
          if stateOverride.isSome && s.url.host.isNone then
            { s.url with path := appendPathSegment s.url.path "" }
          else
            s.url
        .done u1 s.errors

def stepPathFull (stateOverride : Option ParserState) (cs : List Char)
    (s : URLMachineState) : FullStepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if ch == '/' || (s.url.isSpecial && ch == '\\') ||
          (stateOverride.isNone && (ch == '?' || ch == '#')) then
        let (u1, segErrs) := applyPathSegment s.url s.buffer (some ch)
        let errs1 := s.errors ++ segErrs
        if ch == '?' then
          .next { s with
            url := { u1 with query := some "" },
            buffer := [], state := .query, ptr := s.ptr + 1, errors := errs1 }
        else if ch == '#' then
          .next { s with
            url := { u1 with fragment := some "" },
            buffer := [], state := .fragment, ptr := s.ptr + 1, errors := errs1 }
        else
          .next { s with url := u1, buffer := [], ptr := s.ptr + 1, errors := errs1 }
      else
        let uErrs := validateURLUnitAt cs s.ptr ch
        let encCh := utf8PercentEncodeCharList inPathEncodeSet ch
        .next { s with
          buffer := s.buffer ++ encCh,
          ptr := s.ptr + 1,
          errors := s.errors ++ uErrs }
  | none =>
      let (u1, segErrs) := applyPathSegment s.url s.buffer none
      .done u1 (s.errors ++ segErrs)

def stepQueryFull (stateOverride : Option ParserState) (enc : QueryEncoder) (cs : List Char)
    (s : URLMachineState) : FullStepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if stateOverride.isNone && ch == '#' then
        let encoded := encodeQueryForScheme enc s.url.scheme (String.ofList s.buffer)
        let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded), fragment := some "" }
        .next { s with url := u1, buffer := [], state := .fragment, ptr := s.ptr + 1 }
      else
        let uErrs := validateURLUnitAt cs s.ptr ch
        .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1, errors := s.errors ++ uErrs }
  | none =>
      let encoded := encodeQueryForScheme enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded) }
      .done u1 s.errors

/-! ## Non-Recursive Continuation Rewrite Lemmas -/

private theorem beq_false_of_ne' {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false :=
  Bool.eq_false_iff.mpr (fun heq => h (eq_of_beq heq))

private theorem getElem?_some_lt' {cs : List Char} {i : Nat} {c : Char} (h : cs[i]? = some c) :
    i < cs.length :=
  (List.getElem?_eq_some_iff.mp h).1

private theorem getElem?_none_ge' {cs : List Char} {i : Nat} (h : cs[i]? = none) :
    ¬ i < cs.length :=
  Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp h)

private theorem take1_eq_slash_iff (cs : List Char) (k : Nat) :
    ((cs.drop k).take 1 == ['/']) = (cs[k]? == some '/') := by
  cases h : cs[k]? with
  | none =>
      have hd : cs.drop k = [] := List.drop_of_length_le (List.getElem?_eq_none_iff.mp h)
      simp [hd]
  | some ch =>
      have ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp h
      have hd : cs.drop k = ch :: cs.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons hlt, hget]
      rw [hd]
      by_cases hc : ch = '/' <;> simp [hc]

private theorem take2_eq_slashes_iff' (cs : List Char) (k : Nat) :
    ((cs.drop k).take 2 == ['/', '/']) = (cs[k]? == some '/' && cs[k + 1]? == some '/') := by
  cases h0 : cs[k]? with
  | none =>
      have hd : cs.drop k = [] := List.drop_of_length_le (List.getElem?_eq_none_iff.mp h0)
      simp [hd]
  | some c0 =>
      have ⟨hlt0, hget0⟩ := List.getElem?_eq_some_iff.mp h0
      have hd0 : cs.drop k = c0 :: cs.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons hlt0, hget0]
      rw [hd0]
      cases h1 : cs[k + 1]? with
      | none =>
          have hd1 : cs.drop (k + 1) = [] := List.drop_of_length_le (List.getElem?_eq_none_iff.mp h1)
          simp [hd1]
      | some c1 =>
          have ⟨hlt1, hget1⟩ := List.getElem?_eq_some_iff.mp h1
          have hd1 : cs.drop (k + 1) = c1 :: cs.drop (k + 2) := by
            rw [List.drop_eq_getElem_cons hlt1, hget1]
          rw [hd1]
          by_cases hc0 : c0 = '/' <;> by_cases hc1 : c1 = '/' <;> simp [hc0, hc1]

private theorem execStmts_nil (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (ov : Option ParserState) (env : ExecEnv) :
    execStmts hostFn uts enc cs base ov env [] = env := by
  rw [execStmts.eq_def]

private theorem execStmts_cons_true (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (ov : Option ParserState) (env : ExecEnv) (stmt : ParserStmt) (rest : List ParserStmt)
    (ht : env.terminated = true) :
    execStmts hostFn uts enc cs base ov env (stmt :: rest) = env := by
  rw [execStmts.eq_def]; simp [ht]

private theorem execStmts_append (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (ov : Option ParserState) (env : ExecEnv) (xs ys : List ParserStmt) :
    execStmts hostFn uts enc cs base ov env (xs ++ ys) =
      let env' := execStmts hostFn uts enc cs base ov env xs
      if env'.terminated then env' else execStmts hostFn uts enc cs base ov env' ys := by
  induction xs generalizing env with
  | nil =>
      rw [List.nil_append, execStmts_nil]
      cases ht : env.terminated
      · simp [ht]
      · simp only [ht, ↓reduceIte]
        cases ys with
        | nil => exact execStmts_nil _ _ _ _ _ _ _
        | cons y yr => exact execStmts_cons_true _ _ _ _ _ _ _ _ _ ht
  | cons x xs ih =>
      rw [List.cons_append]
      by_cases ht : env.terminated = true
      · simp [execStmts_cons_true _ _ _ _ _ _ _ _ _ ht, ht]
      · have htf : env.terminated = false := Bool.eq_false_iff.mpr ht
        rw [execStmts.eq_def, execStmts.eq_def]
        simp only [htf, Bool.false_eq_true, ↓reduceIte]
        by_cases ht1 : (execStmt hostFn uts enc cs base ov env x).terminated = true
        · simp [ht1]
        · have ht1f : (execStmt hostFn uts enc cs base ov env x).terminated = false :=
            Bool.eq_false_iff.mpr ht1
          simp only [ht1f, Bool.false_eq_true, ↓reduceIte]
          exact ih _

private theorem execStmt_condChain_true (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (ov : Option ParserState) (env : ExecEnv) (cond : ParserCond) (body : List ParserStmt)
    (arms : List (ParserCond × List ParserStmt)) (fb : List ParserStmt)
    (hc : evalParserCond cs base ov env.st cond = true) :
    execStmt hostFn uts enc cs base ov env (.condChain ((cond, body) :: arms) fb) =
      execStmts hostFn uts enc cs base ov env body := by
  rw [execStmt.eq_def]; dsimp only
  rw [execCondArms.eq_def]; simp [hc]

private theorem execStmt_condChain_false (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (ov : Option ParserState) (env : ExecEnv) (cond : ParserCond) (body : List ParserStmt)
    (arms : List (ParserCond × List ParserStmt)) (fb : List ParserStmt)
    (hc : evalParserCond cs base ov env.st cond = false) :
    execStmt hostFn uts enc cs base ov env (.condChain ((cond, body) :: arms) fb) =
      execStmt hostFn uts enc cs base ov env (.condChain arms fb) := by
  rw [execStmt.eq_def]; dsimp only
  rw [execCondArms.eq_def]; dsimp only; simp only [hc, Bool.false_eq_true, ↓reduceIte]
  conv => rhs; rw [execStmt.eq_def]

private theorem execStmt_condChain_nil (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (ov : Option ParserState) (env : ExecEnv) (fb : List ParserStmt) :
    execStmt hostFn uts enc cs base ov env (.condChain [] fb) =
      execStmts hostFn uts enc cs base ov env fb := by
  rw [execStmt.eq_def]; dsimp only
  rw [execCondArms.eq_def]; rfl

private theorem execStmts_condChain_true {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {cond : ParserCond} {body : List ParserStmt}
    {arms : List (ParserCond × List ParserStmt)} {fb rest : List ParserStmt}
    (ht : env.terminated = false) (hc : evalParserCond cs base ov env.st cond = true) :
    execStmts hostFn uts enc cs base ov env (.condChain ((cond, body) :: arms) fb :: rest) =
      execStmts hostFn uts enc cs base ov env (body ++ rest) := by
  rw [execStmts_append, execStmts.eq_def]
  simp only [ht, Bool.false_eq_true, ↓reduceIte, execStmt_condChain_true _ _ _ _ _ _ _ _ _ _ _ hc]

private theorem execStmts_condChain_false {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {cond : ParserCond} {body : List ParserStmt}
    {arms : List (ParserCond × List ParserStmt)} {fb rest : List ParserStmt}
    (ht : env.terminated = false) (hc : evalParserCond cs base ov env.st cond = false) :
    execStmts hostFn uts enc cs base ov env (.condChain ((cond, body) :: arms) fb :: rest) =
      execStmts hostFn uts enc cs base ov env (.condChain arms fb :: rest) := by
  rw [execStmts.eq_def, execStmts.eq_def]
  simp only [ht, Bool.false_eq_true, ↓reduceIte, execStmt_condChain_false _ _ _ _ _ _ _ _ _ _ _ hc]

private theorem execStmts_condChain_nil {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {fb rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.condChain [] fb :: rest) =
      execStmts hostFn uts enc cs base ov env (fb ++ rest) := by
  rw [execStmts_append, execStmts.eq_def]
  simp only [ht, Bool.false_eq_true, ↓reduceIte, execStmt_condChain_nil]

private theorem execStmts_condChain_skip {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.condChain [] [] :: rest) =
      execStmts hostFn uts enc cs base ov env rest := by
  rw [execStmts_condChain_nil ht]; rfl

private theorem execStmts_inlineDecPtr {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {stmts rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.inlineDecPtrAndThen stmts :: rest) =
      execStmts hostFn uts enc cs base ov { env with ctrl := .reconsume } (stmts ++ rest) := by
  rw [execStmts_append, execStmts.eq_def]
  simp only [ht, Bool.false_eq_true, ↓reduceIte]
  have he : execStmt hostFn uts enc cs base ov env (.inlineDecPtrAndThen stmts) =
      execStmts hostFn uts enc cs base ov { env with ctrl := .reconsume } stmts := by
    rw [execStmt.eq_def]
  rw [he]
  have heq : ({ env with ctrl := .reconsume } : ExecEnv) = { st := env.st, ctrl := .reconsume } := by
    cases env; simp at ht; simp [ht]
  rw [heq]

private theorem execStmts_valError {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {err : ValidationError} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.valError err :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with errors := env.st.errors ++ [err] } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setState {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {st' : ParserState} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.setState st' :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with state := st' } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_incPointer1 {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.incPointer1 :: rest) =
      execStmts hostFn uts enc cs base ov { env with ctrl := .skipOne } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_decPointer1 {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.decPointer1 :: rest) =
      execStmts hostFn uts enc cs base ov { env with ctrl := .reconsume } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_rewindPointerBufPlus1 {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.rewindPointerBufPlus1 :: rest) =
      execStmts hostFn uts enc cs base ov { env with ctrl := .rewindBufPlus1 env.st.buffer.length } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_startOver {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.startOver :: rest) =
      execStmts hostFn uts enc cs base ov { env with ctrl := .resetToStart } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_ret {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.ret :: rest) =
      { env with ctrl := .stop, terminated := true } := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp

private theorem execStmts_retFail {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.retFail :: rest) =
      { env with ctrl := .fail, terminated := true } := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp

private theorem execStmts_assert {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {msg : String} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.assert msg :: rest) =
      execStmts hostFn uts enc cs base ov env rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_clearBuffer {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.clearBuffer :: rest) =
      execStmts hostFn uts enc cs base ov { env with st := { env.st with buffer := [] } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_appendCLowerToBuffer {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {ch : Char} {rest : List ParserStmt}
    (ht : env.terminated = false) (h : cs[env.st.ptr]? = some ch) :
    execStmts hostFn uts enc cs base ov env (.appendCLowerToBuffer :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with buffer := env.st.buffer ++ [asciiLowerChar ch] } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht, h]

private theorem execStmts_appendCToBuffer {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {ch : Char} {rest : List ParserStmt}
    (ht : env.terminated = false) (h : cs[env.st.ptr]? = some ch) :
    execStmts hostFn uts enc cs base ov env (.appendCToBuffer :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with buffer := env.st.buffer ++ [ch] } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht, h]

private theorem execStmts_prependBufferStr {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {str : String} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.prependBufferStr str :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with buffer := str.toList ++ env.st.buffer } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setFlagAtSignSeen {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {fl : Bool} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.setFlagAtSignSeen fl :: rest) =
      execStmts hostFn uts enc cs base ov { env with st := { env.st with atSignSeen := fl } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_updateInsideBracketsFromC {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {ch : Char} {rest : List ParserStmt}
    (ht : env.terminated = false) (h : cs[env.st.ptr]? = some ch) :
    execStmts hostFn uts enc cs base ov env (.updateInsideBracketsFromC :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with
            insideBrackets := if ch == '[' then true else if ch == ']' then false else env.st.insideBrackets } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht, h]

private theorem execStmts_setUrlSchemeFromBuffer {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.setUrlSchemeFromBuffer :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := { env.st.url with scheme := String.ofList env.st.buffer } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setUrlSchemeLit {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {sch : String} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.setUrlSchemeLit sch :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := { env.st.url with scheme := sch } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setUrlSchemeFromBase_some {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {b : URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs (some b) ov env (.setUrlSchemeFromBase :: rest) =
      execStmts hostFn uts enc cs (some b) ov
        { env with st := { env.st with url := { env.st.url with scheme := b.scheme } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setUrlSchemeFromBase_none {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs none ov env (.setUrlSchemeFromBase :: rest) =
      { env with ctrl := .fail, terminated := true } := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp

private theorem execStmts_setUrlHostEmpty {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.setUrlHostEmpty :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := { env.st.url with host := some .empty } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setUrlHostFromBase_some {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {b : URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs (some b) ov env (.setUrlHostFromBase :: rest) =
      execStmts hostFn uts enc cs (some b) ov
        { env with st := { env.st with url := { env.st.url with host := b.host } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setUrlPathEmpty {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.setUrlPathEmpty :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := { env.st.url with path := .list [] } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setUrlPathFromBase_some {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {b : URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs (some b) ov env (.setUrlPathFromBase :: rest) =
      execStmts hostFn uts enc cs (some b) ov
        { env with st := { env.st with url := { env.st.url with path := b.path } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setUrlPathOpaqueEmpty {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.setUrlPathOpaqueEmpty :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := { env.st.url with path := .opaque "" } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_appendEmptyToUrlPath {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.appendEmptyToUrlPath :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := { env.st.url with path := appendPathSegment env.st.url.path "" } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_appendBasePath0ToUrlPath_some {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {b : URLRecord} {p0 : String} {ps : List String}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) (hp : b.path = .list (p0 :: ps)) :
    execStmts hostFn uts enc cs (some b) ov env (.appendBasePath0ToUrlPath :: rest) =
      execStmts hostFn uts enc cs (some b) ov
        { env with st := { env.st with url := { env.st.url with path := appendPathSegment env.st.url.path p0 } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht, hp]

private theorem execStmts_shortenUrlPath {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.shortenUrlPath :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := env.st.url.shortenPath } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setUrlQueryNull {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.setUrlQueryNull :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := { env.st.url with query := none } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setUrlQueryEmpty {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.setUrlQueryEmpty :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := { env.st.url with query := some "" } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setUrlQueryFromBase_some {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {b : URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs (some b) ov env (.setUrlQueryFromBase :: rest) =
      execStmts hostFn uts enc cs (some b) ov
        { env with st := { env.st with url := { env.st.url with query := b.query } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_setUrlFragmentEmpty {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.setUrlFragmentEmpty :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := { env.st.url with fragment := some "" } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_cloneBaseIntoUrl_some_true {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {b : URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs (some b) ov env (.cloneBaseIntoUrl true :: rest) =
      execStmts hostFn uts enc cs (some b) ov
        { env with st := { env.st with url :=
            { env.st.url with
              username := b.username, password := b.password,
              host := b.host, port := b.port, path := b.path, query := b.query } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_cloneBaseIntoUrl_some_false {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {b : URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs (some b) ov env (.cloneBaseIntoUrl false :: rest) =
      execStmts hostFn uts enc cs (some b) ov
        { env with st := { env.st with url :=
            { env.st.url with
              username := b.username, password := b.password,
              host := b.host, port := b.port } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_cloneBaseIntoUrl_none {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {ipq : Bool}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs none ov env (.cloneBaseIntoUrl ipq :: rest) =
      { env with ctrl := .fail, terminated := true } := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp

private theorem execStmts_elideDefaultPortIfMatches {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.elideDefaultPortIfMatches :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url :=
            { env.st.url with port := if defaultPort env.st.url.scheme == env.st.url.port then none else env.st.url.port } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_foldAtSignUserinfo {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.foldAtSignUserinfo :: rest) =
      let r := foldUserinfoBuffer false env.st.passwordTokenSeen env.st.url.username env.st.url.password env.st.buffer
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with
            url := { env.st.url with username := r.2.1, password := r.2.2 }
            atSignSeen := true
            passwordTokenSeen := r.1 } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_parseHost_none {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {isOp : ParserCond} {ns : Option ParserState} {lh : Bool}
    {rest : List ParserStmt}
    (ht : env.terminated = false)
    (hres : (hostFn uts (String.ofList env.st.buffer) (evalParserCond cs base ov env.st isOp)).value = none) :
    execStmts hostFn uts enc cs base ov env (.parseHost isOp ns lh :: rest) =
      { env with
        st := { env.st with
            errors := env.st.errors ++ (hostFn uts (String.ofList env.st.buffer) (evalParserCond cs base ov env.st isOp)).errors }
        ctrl := .fail, terminated := true } := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [hres]

private def normalizeLocalhost (h : Host) : Host :=
  match h with
  | .domain "localhost" => .empty
  | _ => h

private theorem execStmts_parseHost_some {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {isOp : ParserCond} {ns : Option ParserState} {lh : Bool}
    {hval : Host} {rest : List ParserStmt}
    (ht : env.terminated = false)
    (hres : (hostFn uts (String.ofList env.st.buffer) (evalParserCond cs base ov env.st isOp)).value = some hval) :
    execStmts hostFn uts enc cs base ov env (.parseHost isOp ns lh :: rest) =
      let h' := if lh then normalizeLocalhost hval else hval
      let st1 := { env.st with
        url := { env.st.url with host := some h' }
        errors := env.st.errors ++ (hostFn uts (String.ofList env.st.buffer) (evalParserCond cs base ov env.st isOp)).errors }
      let st2 := match ns with | some ns' => { st1 with state := ns' } | none => st1
      execStmts hostFn uts enc cs base ov { env with st := st2 } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp only [hres]
  cases lh <;> cases ns <;> cases hval with
  | domain d => by_cases hd : d = "localhost" <;> simp [normalizeLocalhost, hd, ht]
  | ipv4 _ | ipv6 _ | «opaque» _ | empty => simp [normalizeLocalhost, ht]

private theorem execStmts_parsePortAndFinalize_error {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {retOv : Bool} {e : ValidationError} {rest : List ParserStmt}
    (ht : env.terminated = false)
    (hp : parsePortBuffer env.st.url.scheme env.st.buffer = .error e) :
    execStmts hostFn uts enc cs base ov env (.parsePortAndFinalize retOv :: rest) =
      { env with st := { env.st with errors := env.st.errors ++ [e] }, ctrl := .fail, terminated := true } := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [hp]

private theorem execStmts_parsePortAndFinalize_ok_stop {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {pov : ParserState} {env : ExecEnv} {pv : Option UInt16} {rest : List ParserStmt}
    (ht : env.terminated = false)
    (hp : parsePortBuffer env.st.url.scheme env.st.buffer = .ok pv) :
    execStmts hostFn uts enc cs base (some pov) env (.parsePortAndFinalize true :: rest) =
      { env with st := { env.st with url := { env.st.url with port := pv }, buffer := [] }, ctrl := .stop, terminated := true } := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [hp]

private theorem execStmts_parsePortAndFinalize_ok_cont {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {env : ExecEnv} {pv : Option UInt16} {rest : List ParserStmt}
    (ht : env.terminated = false)
    (hp : parsePortBuffer env.st.url.scheme env.st.buffer = .ok pv) :
    execStmts hostFn uts enc cs base none env (.parsePortAndFinalize true :: rest) =
      execStmts hostFn uts enc cs base none
        { env with st := { env.st with url := { env.st.url with port := pv }, buffer := [] } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht, hp]

private theorem execStmts_applyPathDelimAndAdvance {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.applyPathDelimAndAdvance :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := (applyPathSegment env.st.url env.st.buffer cs[env.st.ptr]?).1 } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_encodeAndAppendPathUnit {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {ch : Char} {rest : List ParserStmt}
    (ht : env.terminated = false) (h : cs[env.st.ptr]? = some ch) :
    execStmts hostFn uts enc cs base ov env (.encodeAndAppendPathUnit :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with
            buffer := env.st.buffer ++ utf8PercentEncodeCharList inPathEncodeSet ch
            errors := env.st.errors ++ validateURLUnitAt cs env.st.ptr ch } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht, h]

private theorem execStmts_encodeAndAppendOpaquePathSpace {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.encodeAndAppendOpaquePathSpace :: rest) =
      let piece := if cs[env.st.ptr + 1]? == some '?' || cs[env.st.ptr + 1]? == some '#' then "%20" else " "
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := { env.st.url with path := appendOpaquePath env.st.url.path piece } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_encodeAndAppendOpaquePathChar {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {ch : Char} {rest : List ParserStmt}
    (ht : env.terminated = false) (h : cs[env.st.ptr]? = some ch) :
    execStmts hostFn uts enc cs base ov env (.encodeAndAppendOpaquePathChar :: rest) =
      let piece := String.ofList (utf8PercentEncodeCharList inC0EncodeSet ch)
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with
            url := { env.st.url with path := appendOpaquePath env.st.url.path piece }
            errors := env.st.errors ++ validateURLUnitAt cs env.st.ptr ch } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht, h]

private theorem execStmts_forceEncodingUTF8 {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.forceEncodingUTF8 :: rest) =
      execStmts hostFn uts enc cs base ov env rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_encodeAndAppendQueryFromBuffer {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {rest : List ParserStmt}
    (ht : env.terminated = false) :
    execStmts hostFn uts enc cs base ov env (.encodeAndAppendQueryFromBuffer :: rest) =
      let encoded := encodeQueryForScheme enc env.st.url.scheme (String.ofList env.st.buffer)
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with url := { env.st.url with query := some (env.st.url.query.getD "" ++ encoded) } } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht]

private theorem execStmts_appendCToBufferValidated {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {ch : Char} {rest : List ParserStmt}
    (ht : env.terminated = false) (h : cs[env.st.ptr]? = some ch) :
    execStmts hostFn uts enc cs base ov env (.appendCToBufferValidated :: rest) =
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with
            buffer := env.st.buffer ++ [ch]
            errors := env.st.errors ++ validateURLUnitAt cs env.st.ptr ch } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht, h]

private theorem execStmts_encodeAndAppendFragmentChar {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {ov : Option ParserState} {env : ExecEnv} {ch : Char} {rest : List ParserStmt}
    (ht : env.terminated = false) (h : cs[env.st.ptr]? = some ch) :
    execStmts hostFn uts enc cs base ov env (.encodeAndAppendFragmentChar :: rest) =
      let piece := String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet ch)
      execStmts hostFn uts enc cs base ov
        { env with st := { env.st with
            url := { env.st.url with fragment := some (env.st.url.fragment.getD "" ++ piece) }
            errors := env.st.errors ++ validateURLUnitAt cs env.st.ptr ch } } rest := by
  rw [execStmts.eq_def]; simp only [ht, Bool.false_eq_true, ↓reduceIte]; rw [execStmt.eq_def]; simp [ht, h]

private theorem str_toList_slash : "/".toList = ['/'] := by decide
private theorem str_toList_slashes : "//".toList = ['/', '/'] := by decide
private theorem str_len_slash : "/".length = 1 := by decide
private theorem str_len_slashes : "//".length = 2 := by decide

private theorem take1_eq_slash_prop (cs : List Char) (k : Nat) :
    ((cs.drop k).take "/".length = ['/']) ↔ (cs[k]? = some '/') := by
  rw [str_len_slash, ← beq_iff_eq, take1_eq_slash_iff, beq_iff_eq]

private theorem take2_eq_slashes_prop (cs : List Char) (k : Nat) :
    ((cs.drop k).take "//".length = ['/', '/']) ↔ (cs[k]? = some '/' ∧ cs[k + 1]? = some '/') := by
  rw [str_len_slashes, ← beq_iff_eq, take2_eq_slashes_iff',
    Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

private theorem foldUserinfoBuffer_prepend_atSign (pwdSeen : Bool) (u p : String) (buf : List Char) :
    foldUserinfoBuffer false pwdSeen u p ("%40".toList ++ buf) =
      foldUserinfoBuffer true pwdSeen u p buf :=
  rfl

private theorem urlStepFull_unfold (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) :
    urlStepFull ov hostFn uts enc cs base s =
      finishUrlStep cs s
        (execStmts hostFn uts enc cs base ov { st := s } (stateDef s.state).steps) :=
  rfl

private theorem urlStep_eq_toStepOutcome (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) :
    urlStep hostFn uts enc cs base s = (urlStepFull none hostFn uts enc cs base s).toStepOutcome :=
  rfl

private theorem eval_authDelim (cs : List Char) (base : Option URLRecord) (ov : Option ParserState)
    (s : URLMachineState) (ch : Char) (h : cs[s.ptr]? = some ch) :
    evalParserCond cs base ov s
        (.briefOr [.or (.or .cIsEOF (.cIs '/')) (.or (.cIs '?') (.cIs '#')), .and .urlIsSpecial (.cIs '\\')]) =
      (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) := by
  simp only [evalParserCond, h, Option.isNone_some, Bool.false_or, List.any_cons, List.any_nil, Bool.or_false]
  cases s.url.isSpecial <;> simp [Bool.or_assoc]

private theorem eval_portDelim (cs : List Char) (base : Option URLRecord) (ov : Option ParserState)
    (s : URLMachineState) (ch : Char) (h : cs[s.ptr]? = some ch) :
    evalParserCond cs base ov s
        (.briefOr [.or (.or .cIsEOF (.cIs '/')) (.or (.cIs '?') (.cIs '#')),
          .and .urlIsSpecial (.cIs '\\'), .stateOverrideGiven]) =
      (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') || ov.isSome) := by
  simp only [evalParserCond, h, Option.isNone_some, Bool.false_or, List.any_cons, List.any_nil, Bool.or_false]
  cases s.url.isSpecial <;> cases ov.isSome <;> simp [Bool.or_assoc]

private theorem eval_fileHostDelim (cs : List Char) (base : Option URLRecord) (ov : Option ParserState)
    (s : URLMachineState) (ch : Char) (h : cs[s.ptr]? = some ch) :
    evalParserCond cs base ov s
        (.or (.or (.or .cIsEOF (.cIs '/')) (.cIs '\\')) (.or (.cIs '?') (.cIs '#'))) =
      (ch == '/' || ch == '\\' || ch == '?' || ch == '#') := by
  simp only [evalParserCond, h, Option.isNone_some, Bool.false_or, Option.some_beq_some, Bool.or_assoc]

private theorem eval_pathDelim (cs : List Char) (base : Option URLRecord) (ov : Option ParserState)
    (s : URLMachineState) (ch : Char) (h : cs[s.ptr]? = some ch) :
    evalParserCond cs base ov s
        (.briefOr [.or .cIsEOF (.cIs '/'), .and .urlIsSpecial (.cIs '\\'),
          .and .stateOverrideNotGiven (.or (.cIs '?') (.cIs '#'))]) =
      (ch == '/' || (s.url.isSpecial && ch == '\\') || (ov.isNone && (ch == '?' || ch == '#'))) := by
  simp only [evalParserCond, h, Option.isNone_some, Bool.false_or, List.any_cons, List.any_nil, Bool.or_false]
  cases s.url.isSpecial <;> cases ov.isNone <;> simp [Bool.or_assoc]

/-! ## All 20 `urlStepFull_*` Equivalence Theorems -/

private theorem urlStepFull_schemeStart (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .schemeStart) :
    urlStepFull ov hostFn uts enc cs base s = stepSchemeStartFull ov cs s := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, schemeStartDef, stepSchemeStartFull]
  cases h : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h])]
      cases ov with
      | none =>
          rw [execStmts_condChain_true rfl (by simp [evalParserCond])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
          simp [finishUrlStep]
      | some _ =>
          rw [execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_nil rfl]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_retFail rfl]
          simp [finishUrlStep]
  | some c =>
      have hlt := getElem?_some_lt' h
      by_cases ha : isASCIIAlpha c
      · rw [execStmts_condChain_true rfl (by simp [evalParserCond, h, ha])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_appendCLowerToBuffer rfl h, execStmts_setState rfl, execStmts_nil]
        simp [ha, finishUrlStep, hlt]
      · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, ha])]
        cases ov with
        | none =>
            rw [execStmts_condChain_true rfl (by simp [evalParserCond])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
            simp [ha, finishUrlStep]
        | some _ =>
            rw [execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_nil rfl]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_retFail rfl]
            simp [ha, finishUrlStep]

private theorem urlStepFull_scheme (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .scheme) :
    urlStepFull ov hostFn uts enc cs base s = stepSchemeFull ov cs base s := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, schemeDef, stepSchemeFull]
  cases h : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h])]
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h])]
      cases ov with
      | none =>
          rw [execStmts_condChain_true rfl (by simp [evalParserCond])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_clearBuffer rfl, execStmts_setState rfl, execStmts_startOver rfl, execStmts_nil]
          simp [finishUrlStep]
      | some _ =>
          rw [execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_nil rfl]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_retFail rfl]
          simp [finishUrlStep]
  | some c =>
      have hlt := getElem?_some_lt' h
      by_cases ha : isASCIIAlnum c || c == '+' || c == '-' || c == '.'
      · rw [execStmts_condChain_true rfl (by simp [evalParserCond, h, ha])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_appendCLowerToBuffer rfl h, execStmts_nil]
        simp [ha, finishUrlStep, hlt]
      · have haf : (isASCIIAlnum c || c == '+' || c == '-' || c == '.') = false := Bool.eq_false_iff.mpr ha
        rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, haf])]
        by_cases hcol : c = ':'
        · subst hcol
          rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
          simp only [List.cons_append, List.nil_append, haf, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          cases ov with
          | some pov =>
              simp only [Option.isSome_some, ↓reduceIte]
              rw [execStmts_condChain_true rfl (by simp [evalParserCond])]
              simp only [List.cons_append, List.nil_append]
              by_cases hc1 : s.url.isSpecial && !isSpecialScheme (String.ofList s.buffer)
              · simp only [hc1, Bool.true_or, ↓reduceIte]
                rw [execStmts_condChain_true rfl (by simp [evalParserCond, hc1])]
                simp only [List.cons_append, List.nil_append]
                rw [execStmts_ret rfl]
                simp [finishUrlStep]
              · have hc1f : (s.url.isSpecial && !isSpecialScheme (String.ofList s.buffer)) = false :=
                  Bool.eq_false_iff.mpr hc1
                rw [execStmts_condChain_false rfl (by simp [evalParserCond, hc1f]), execStmts_condChain_skip rfl]
                by_cases hc2 : !s.url.isSpecial && isSpecialScheme (String.ofList s.buffer)
                · simp only [hc1f, hc2, Bool.false_or, Bool.true_or, ↓reduceIte]
                  rw [execStmts_condChain_true rfl (by simp [evalParserCond, hc2])]
                  simp only [List.cons_append, List.nil_append]
                  rw [execStmts_ret rfl]
                  simp [finishUrlStep]
                · have hc2f : (!s.url.isSpecial && isSpecialScheme (String.ofList s.buffer)) = false :=
                    Bool.eq_false_iff.mpr hc2
                  rw [execStmts_condChain_false rfl (by simp [evalParserCond, hc2f]), execStmts_condChain_skip rfl]
                  by_cases hc3 : (s.url.includesCredentials || s.url.port.isSome) && String.ofList s.buffer == "file"
                  · simp only [hc1f, hc2f, hc3, Bool.false_or, Bool.true_or, ↓reduceIte]
                    rw [execStmts_condChain_true rfl (by simp [evalParserCond]; simpa [Bool.and_eq_true] using hc3)]
                    simp only [List.cons_append, List.nil_append]
                    rw [execStmts_ret rfl]
                    simp [finishUrlStep]
                  · have hc3f : ((s.url.includesCredentials || s.url.port.isSome) && String.ofList s.buffer == "file") = false :=
                      Bool.eq_false_iff.mpr hc3
                    rw [execStmts_condChain_false rfl (by simp [evalParserCond]; simpa using hc3f),
                      execStmts_condChain_skip rfl]
                    by_cases hc4 : s.url.scheme == "file" && s.url.host == some .empty
                    · simp only [hc1f, hc2f, hc3f, hc4, Bool.false_or, ↓reduceIte]
                      rw [execStmts_condChain_true rfl (by simp [evalParserCond]; simpa [Bool.and_eq_true] using hc4)]
                      simp only [List.cons_append, List.nil_append]
                      rw [execStmts_ret rfl]
                      simp [finishUrlStep]
                    · have hc4f : (s.url.scheme == "file" && s.url.host == some .empty) = false :=
                        Bool.eq_false_iff.mpr hc4
                      simp only [hc1f, hc2f, hc3f, hc4f, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                      rw [execStmts_condChain_false rfl (by simp [evalParserCond]; simpa using hc4f),
                        execStmts_condChain_skip rfl, execStmts_setUrlSchemeFromBuffer rfl,
                        execStmts_condChain_true rfl (by simp [evalParserCond])]
                      simp only [List.cons_append, List.nil_append]
                      rw [execStmts_elideDefaultPortIfMatches rfl, execStmts_ret rfl]
                      simp [finishUrlStep]
          | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              rw [execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_skip rfl,
                execStmts_setUrlSchemeFromBuffer rfl,
                execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_skip rfl,
                execStmts_clearBuffer rfl]
              by_cases hfile : String.ofList s.buffer == "file"
              · rw [execStmts_condChain_true rfl (by simp [evalParserCond, hfile])]
                simp only [List.cons_append, List.nil_append, hfile, ↓reduceIte]
                by_cases hsl : cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/'
                · simp only [hsl, ↓reduceIte]
                  rw [execStmts_condChain_false rfl (by simp [evalParserCond, take2_eq_slashes_prop]; simpa [Bool.and_eq_true] using hsl),
                    execStmts_condChain_skip rfl, execStmts_setState rfl, execStmts_nil]
                  simp [finishUrlStep, hlt]
                · have hslf : (cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/') = false :=
                    Bool.eq_false_iff.mpr hsl
                  simp only [hslf, Bool.false_eq_true, ↓reduceIte]
                  rw [execStmts_condChain_true rfl (by simp [evalParserCond, take2_eq_slashes_prop]; intro h1 h2; simp [h1, h2] at hslf)]
                  simp only [List.cons_append, List.nil_append]
                  rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_nil]
                  simp [finishUrlStep, hlt]
              · have hfilef : (String.ofList s.buffer == "file") = false := Bool.eq_false_iff.mpr hfile
                simp only [hfilef, Bool.false_eq_true, ↓reduceIte]
                rw [execStmts_condChain_false rfl (by simp [evalParserCond, hfilef])]
                by_cases hsp : ({ s.url with scheme := String.ofList s.buffer } : URLRecord).isSpecial
                · simp only [hsp, ↓reduceIte]
                  have hsp' : isSpecialScheme (String.ofList s.buffer) = true := by simpa [URLRecord.isSpecial] using hsp
                  cases base with
                  | none =>
                      rw [execStmts_condChain_false rfl (by simp [evalParserCond]),
                        execStmts_condChain_true rfl (by simp [evalParserCond, URLRecord.isSpecial, hsp'])]
                      simp only [List.cons_append, List.nil_append]
                      rw [execStmts_setState rfl, execStmts_nil]
                      simp [finishUrlStep, hlt]
                  | some b =>
                      by_cases hbs : b.scheme == String.ofList s.buffer
                      · rw [execStmts_condChain_true rfl (by simp [evalParserCond, URLRecord.isSpecial, hsp', hbs])]
                        simp only [List.cons_append, List.nil_append]
                        rw [execStmts_assert rfl, execStmts_setState rfl, execStmts_nil]
                        simp [hbs, finishUrlStep, hlt]
                      · have hbsf : (b.scheme == String.ofList s.buffer) = false := Bool.eq_false_iff.mpr hbs
                        rw [execStmts_condChain_false rfl (by simp [evalParserCond, hbsf]),
                          execStmts_condChain_true rfl (by simp [evalParserCond, URLRecord.isSpecial, hsp'])]
                        simp only [List.cons_append, List.nil_append]
                        rw [execStmts_setState rfl, execStmts_nil]
                        simp [hbsf, finishUrlStep, hlt]
                · have hspf : ({ s.url with scheme := String.ofList s.buffer } : URLRecord).isSpecial = false :=
                    Bool.eq_false_iff.mpr hsp
                  simp only [hspf, Bool.false_eq_true, ↓reduceIte]
                  have hsp' : isSpecialScheme (String.ofList s.buffer) = false := by simpa [URLRecord.isSpecial] using hspf
                  rw [execStmts_condChain_false rfl (by simp [evalParserCond, URLRecord.isSpecial, hsp'])]
                  rw [execStmts_condChain_false rfl (by simp [evalParserCond, URLRecord.isSpecial, hsp'])]
                  by_cases hrem : cs[s.ptr + 1]? == some '/'
                  · have hlt1 : s.ptr + 1 < cs.length :=
                      getElem?_some_lt' (by simpa using hrem)
                    have hget1 : cs[s.ptr + 1] = '/' :=
                      (List.getElem?_eq_some_iff.mp (by simpa using hrem)).2
                    rw [execStmts_condChain_true rfl (by simp [evalParserCond, take1_eq_slash_prop]; simpa using hrem)]
                    simp only [List.cons_append, List.nil_append]
                    rw [execStmts_setState rfl, execStmts_incPointer1 rfl, execStmts_nil]
                    simp [hget1, finishUrlStep, hlt1]
                  · have hremf : (cs[s.ptr + 1]? == some '/') = false := Bool.eq_false_iff.mpr hrem
                    rw [execStmts_condChain_false rfl (by simp [evalParserCond, take1_eq_slash_prop]; simpa using hremf),
                      execStmts_condChain_nil rfl]
                    simp only [List.cons_append, List.nil_append]
                    rw [execStmts_setUrlPathOpaqueEmpty rfl, execStmts_setState rfl, execStmts_nil]
                    simp [hremf, finishUrlStep, hlt]
        · have hcolf : (c == ':') = false := beq_false_of_ne' hcol
          rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hcolf])]
          simp only [haf, hcolf, Bool.false_eq_true, ↓reduceIte]
          cases ov with
          | none =>
              rw [execStmts_condChain_true rfl (by simp [evalParserCond])]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_clearBuffer rfl, execStmts_setState rfl, execStmts_startOver rfl, execStmts_nil]
              simp [finishUrlStep]
          | some _ =>
              rw [execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_nil rfl]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_retFail rfl]
              simp [finishUrlStep]

private theorem urlStepFull_noScheme (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .noScheme) :
    urlStepFull ov hostFn uts enc cs base s = (stepNoScheme cs base s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, noSchemeDef, stepNoScheme]
  cases base with
  | none =>
      rw [execStmts_condChain_true rfl (by simp [evalParserCond])]
      simp only [List.cons_append, List.nil_append]
      rw [execStmts_valError rfl, execStmts_retFail rfl]
      simp [finishUrlStep, StepOutcome.toFull]
  | some b =>
      by_cases hop : b.opaquePath
      · cases h : cs[s.ptr]? with
        | some c =>
            by_cases hh : c = '#'
            · subst hh
              have hlt := getElem?_some_lt' h
              rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]),
                execStmts_condChain_true rfl (by simp [evalParserCond, hop, h])]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_setUrlSchemeFromBase_some rfl, execStmts_setUrlPathFromBase_some rfl,
                execStmts_setUrlQueryFromBase_some rfl, execStmts_setUrlFragmentEmpty rfl,
                execStmts_setState rfl, execStmts_nil]
              simp [hop, finishUrlStep, hlt, StepOutcome.toFull]
            · have hhf : (some c != some '#') = true := by simp [hh]
              rw [execStmts_condChain_true rfl (by simp [evalParserCond, hop, h, hhf])]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_valError rfl, execStmts_retFail rfl]
              simp [hop, hh, finishUrlStep, StepOutcome.toFull]
        | none =>
            rw [execStmts_condChain_true rfl (by simp [evalParserCond, hop, h])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_valError rfl, execStmts_retFail rfl]
            simp [hop, finishUrlStep, StepOutcome.toFull]
      · have hopf : b.opaquePath = false := Bool.eq_false_iff.mpr hop
        simp only [hopf, Bool.false_eq_true, ↓reduceIte]
        rw [execStmts_condChain_false rfl (by simp [evalParserCond, hopf]),
          execStmts_condChain_false rfl (by simp [evalParserCond, hopf])]
        by_cases hfile : b.scheme != "file"
        · rw [execStmts_condChain_true rfl (by simp [evalParserCond, hfile])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
          simp [hfile, finishUrlStep, StepOutcome.toFull]
        · have hfilef : (b.scheme != "file") = false := Bool.eq_false_iff.mpr hfile
          rw [execStmts_condChain_false rfl (by simp [evalParserCond, hfilef]), execStmts_condChain_nil rfl]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
          simp [hfilef, finishUrlStep, StepOutcome.toFull]

private theorem urlStepFull_specialRelativeOrAuthority (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .specialRelativeOrAuthority) :
    urlStepFull ov hostFn uts enc cs base s = (stepSpecialRelativeOrAuthority cs s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, specialRelativeOrAuthorityDef, stepSpecialRelativeOrAuthority]
  cases h0 : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h0]), execStmts_condChain_nil rfl]
      simp only [List.cons_append, List.nil_append]
      rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
      simp [finishUrlStep, StepOutcome.toFull]
  | some c0 =>
      by_cases hc0 : c0 = '/'
      · subst hc0
        cases h1 : cs[s.ptr + 1]? with
        | none =>
            rw [execStmts_condChain_false rfl (by simp [evalParserCond, take1_eq_slash_prop, h1]),
              execStmts_condChain_nil rfl]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
            simp [finishUrlStep, StepOutcome.toFull]
        | some c1 =>
            by_cases hc1 : c1 = '/'
            · subst hc1
              have hlt1 := getElem?_some_lt' h1
              rw [execStmts_condChain_true rfl
                (by simp [evalParserCond, take1_eq_slash_prop, h0, h1])]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_setState rfl, execStmts_incPointer1 rfl, execStmts_nil]
              simp [finishUrlStep, hlt1, StepOutcome.toFull]
            · rw [execStmts_condChain_false rfl
                (by simp [evalParserCond, take1_eq_slash_prop, h0, h1, hc1]),
                execStmts_condChain_nil rfl]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
              simp [hc1, finishUrlStep, StepOutcome.toFull]
      · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h0, hc0]), execStmts_condChain_nil rfl]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
        simp [hc0, finishUrlStep, StepOutcome.toFull]

private theorem urlStepFull_pathOrAuthority (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .pathOrAuthority) :
    urlStepFull ov hostFn uts enc cs base s = (stepPathOrAuthority cs s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, pathOrAuthorityDef, stepPathOrAuthority]
  cases h : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_nil rfl]
      simp only [List.cons_append, List.nil_append]
      rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
      simp [finishUrlStep, StepOutcome.toFull]
  | some c =>
      by_cases hc : c = '/'
      · subst hc
        have hlt := getElem?_some_lt' h
        rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_setState rfl, execStmts_nil]
        simp [finishUrlStep, hlt, StepOutcome.toFull]
      · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hc]), execStmts_condChain_nil rfl]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
        simp [hc, finishUrlStep, StepOutcome.toFull]

private theorem urlStepFull_relative (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .relative) :
    urlStepFull ov hostFn uts enc cs base s = (stepRelative cs base s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, relativeDef, stepRelative]
  rw [execStmts_assert rfl]
  cases base with
  | none =>
      rw [execStmts_setUrlSchemeFromBase_none rfl]
      simp [finishUrlStep, StepOutcome.toFull]
  | some b =>
      rw [execStmts_setUrlSchemeFromBase_some rfl]
      cases h : cs[s.ptr]? with
      | none =>
          have hge := getElem?_none_ge' h
          rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]),
            execStmts_condChain_false rfl (by simp [evalParserCond, h]),
            execStmts_condChain_nil rfl]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_cloneBaseIntoUrl_some_true rfl,
            execStmts_condChain_false rfl (by simp [evalParserCond, h]),
            execStmts_condChain_false rfl (by simp [evalParserCond, h]),
            execStmts_condChain_false rfl (by simp [evalParserCond, h]),
            execStmts_condChain_skip rfl, execStmts_nil]
          simp [finishUrlStep, hge, StepOutcome.toFull]
      | some c =>
          have hlt := getElem?_some_lt' h
          by_cases hs : c = '/'
          · subst hs
            rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_setState rfl, execStmts_nil]
            simp [finishUrlStep, hlt, StepOutcome.toFull]
          · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hs])]
            by_cases hbs : ({ s.url with scheme := b.scheme } : URLRecord).isSpecial && c == '\\'
            · simp only [Bool.and_eq_true, beq_iff_eq] at hbs
              rcases hbs with ⟨hsp, rfl⟩
              rw [execStmts_condChain_true rfl (by simp [evalParserCond, h, hsp])]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_nil]
              simp [hsp, finishUrlStep, hlt, StepOutcome.toFull]
            · have hbsf : (({ s.url with scheme := b.scheme } : URLRecord).isSpecial && c == '\\') = false :=
                Bool.eq_false_iff.mpr hbs
              rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hbsf]), execStmts_condChain_nil rfl]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_cloneBaseIntoUrl_some_true rfl]
              by_cases hq : c = '?'
              · subst hq
                rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
                simp only [List.cons_append, List.nil_append]
                rw [execStmts_setUrlQueryEmpty rfl, execStmts_setState rfl, execStmts_nil]
                simp [finishUrlStep, hlt, StepOutcome.toFull]
              · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hq])]
                by_cases hh : c = '#'
                · subst hh
                  rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
                  simp only [List.cons_append, List.nil_append]
                  rw [execStmts_setUrlFragmentEmpty rfl, execStmts_setState rfl, execStmts_nil]
                  simp [finishUrlStep, hlt, StepOutcome.toFull]
                · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hh]),
                    execStmts_condChain_true rfl (by simp [evalParserCond, h])]
                  simp only [List.cons_append, List.nil_append]
                  rw [execStmts_setUrlQueryNull rfl, execStmts_shortenUrlPath rfl,
                    execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
                  by_cases hcbs : c = '\\'
                  · subst hcbs
                    have hspf : ({ s.url with scheme := b.scheme } : URLRecord).isSpecial = false := by
                      simpa using hbsf
                    simp [hspf, finishUrlStep, StepOutcome.toFull, URLRecord.shortenPath]
                  · simp [finishUrlStep, StepOutcome.toFull, URLRecord.shortenPath]

private theorem urlStepFull_relativeSlash (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .relativeSlash) :
    urlStepFull ov hostFn uts enc cs base s = (stepRelativeSlash cs base s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, relativeSlashDef, stepRelativeSlash]
  have fallback_case :
      execStmts hostFn uts enc cs base ov { st := s }
        [ .cloneBaseIntoUrl false, .setState .path, .decPointer1 ] =
      match base with
      | none => { st := s, ctrl := .fail, terminated := true }
      | some b =>
          let u1 := { s.url with username := b.username, password := b.password, host := b.host, port := b.port }
          { st := { s with url := u1, state := .path }, ctrl := .reconsume } := by
    cases base with
    | none => rw [execStmts_cloneBaseIntoUrl_none rfl]
    | some b => rw [execStmts_cloneBaseIntoUrl_some_false rfl, execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
  cases h : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]),
        execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_nil rfl]
      simp only [List.append_nil]
      rw [fallback_case]
      cases base <;> simp [finishUrlStep, StepOutcome.toFull]
  | some c =>
      have hlt := getElem?_some_lt' h
      by_cases hc : c = '/'
      · subst hc
        by_cases hsp : s.url.isSpecial
        · rw [execStmts_condChain_true rfl (by simp [evalParserCond, h, hsp])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl,
            execStmts_setState rfl, execStmts_nil]
          simp [hsp, finishUrlStep, hlt, StepOutcome.toFull]
        · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
          rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hspf]),
            execStmts_condChain_true rfl (by simp [evalParserCond, h])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_setState rfl, execStmts_nil]
          simp [hspf, finishUrlStep, hlt, StepOutcome.toFull]
      · by_cases hbs : c = '\\'
        · subst hbs
          by_cases hsp : s.url.isSpecial
          · rw [execStmts_condChain_true rfl (by simp [evalParserCond, h, hsp])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_nil]
            simp [hsp, finishUrlStep, hlt, StepOutcome.toFull]
          · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
            rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hspf]),
              execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_nil rfl]
            simp only [List.append_nil]
            rw [fallback_case]
            cases base <;> simp [hspf, finishUrlStep, StepOutcome.toFull]
        · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hc, hbs]),
            execStmts_condChain_false rfl (by simp [evalParserCond, h, hc]), execStmts_condChain_nil rfl]
          simp only [List.append_nil]
          rw [fallback_case]
          cases base <;> simp [hc, hbs, finishUrlStep, StepOutcome.toFull]

private theorem urlStepFull_specialAuthoritySlashes (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .specialAuthoritySlashes) :
    urlStepFull ov hostFn uts enc cs base s = (stepSpecialAuthoritySlashes cs s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, specialAuthoritySlashesDef, stepSpecialAuthoritySlashes]
  cases h0 : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h0]), execStmts_condChain_nil rfl]
      simp only [List.cons_append, List.nil_append]
      rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
      simp [finishUrlStep, StepOutcome.toFull]
  | some c0 =>
      by_cases hc0 : c0 = '/'
      · subst hc0
        cases h1 : cs[s.ptr + 1]? with
        | none =>
            rw [execStmts_condChain_false rfl (by simp [evalParserCond, take1_eq_slash_prop, h1]),
              execStmts_condChain_nil rfl]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
            simp [finishUrlStep, StepOutcome.toFull]
        | some c1 =>
            by_cases hc1 : c1 = '/'
            · subst hc1
              have hlt1 := getElem?_some_lt' h1
              rw [execStmts_condChain_true rfl
                (by simp [evalParserCond, take1_eq_slash_prop, h0, h1])]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_setState rfl, execStmts_incPointer1 rfl, execStmts_nil]
              simp [finishUrlStep, hlt1, StepOutcome.toFull]
            · rw [execStmts_condChain_false rfl
                (by simp [evalParserCond, take1_eq_slash_prop, h0, h1, hc1]),
                execStmts_condChain_nil rfl]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
              simp [hc1, finishUrlStep, StepOutcome.toFull]
      · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h0, hc0]), execStmts_condChain_nil rfl]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
        simp [hc0, finishUrlStep, StepOutcome.toFull]

private theorem urlStepFull_specialAuthorityIgnoreSlashes (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .specialAuthorityIgnoreSlashes) :
    urlStepFull ov hostFn uts enc cs base s = (stepSpecialAuthorityIgnoreSlashes cs s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, specialAuthorityIgnoreSlashesDef, stepSpecialAuthorityIgnoreSlashes]
  cases h : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
      simp only [List.cons_append, List.nil_append]
      rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
      simp [finishUrlStep, StepOutcome.toFull]
  | some c =>
      have hlt := getElem?_some_lt' h
      by_cases hc : c = '/' ∨ c = '\\'
      · rcases hc with rfl | rfl
        · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_nil rfl]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_valError rfl, execStmts_nil]
          simp [finishUrlStep, hlt, StepOutcome.toFull]
        · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_nil rfl]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_valError rfl, execStmts_nil]
          simp [finishUrlStep, hlt, StepOutcome.toFull]
      · have h1 : c ≠ '/' := fun hq => hc (.inl hq)
        have h2 : c ≠ '\\' := fun hq => hc (.inr hq)
        rw [execStmts_condChain_true rfl (by simp [evalParserCond, h, h1, h2])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
        simp [h1, h2, finishUrlStep, StepOutcome.toFull]

private theorem urlStepFull_authority (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .authority) :
    urlStepFull ov hostFn uts enc cs base s = (stepAuthority cs s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, authorityDef, stepAuthority]
  have delim_branch :
      finishUrlStep cs s
        (execStmts hostFn uts enc cs base ov { st := s }
          [ .condChain [(.and .flagAtSignSeen .bufferIsEmpty, [.valError .hostMissing, .retFail])] []
          , .rewindPointerBufPlus1, .clearBuffer, .setState .host ]) =
        (if s.atSignSeen && s.buffer.isEmpty then StepOutcome.fail (s.errors ++ [.hostMissing])
         else .next { s with buffer := [], state := .host, ptr := s.ptr - s.buffer.length }).toFull s.url := by
    by_cases he : s.atSignSeen && s.buffer.isEmpty
    · simp only [he, ↓reduceIte]
      rw [execStmts_condChain_true rfl (by simp [evalParserCond]; simpa [Bool.and_eq_true] using he)]
      simp only [List.cons_append, List.nil_append]
      rw [execStmts_valError rfl, execStmts_retFail rfl]
      simp [finishUrlStep, StepOutcome.toFull]
    · have hef : (s.atSignSeen && s.buffer.isEmpty) = false := Bool.eq_false_iff.mpr he
      simp only [hef, Bool.false_eq_true, ↓reduceIte]
      rw [execStmts_condChain_false rfl (by simp [evalParserCond]; simpa using hef), execStmts_condChain_skip rfl,
        execStmts_rewindPointerBufPlus1 rfl, execStmts_clearBuffer rfl, execStmts_setState rfl, execStmts_nil]
      simp [finishUrlStep, StepOutcome.toFull]
  cases h : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h])]
      rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
      simp only [List.cons_append, List.nil_append]
      exact delim_branch
  | some c =>
      have hlt := getElem?_some_lt' h
      by_cases hat : c = '@'
      · subst hat
        rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_valError rfl]
        cases has : s.atSignSeen
        · rw [execStmts_condChain_false rfl (by simp [evalParserCond, has]), execStmts_condChain_skip rfl,
            execStmts_setFlagAtSignSeen rfl, execStmts_foldAtSignUserinfo rfl, execStmts_clearBuffer rfl, execStmts_nil]
          simp [finishUrlStep, hlt, StepOutcome.toFull]
        · rw [execStmts_condChain_true rfl (by simp [evalParserCond, has])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_prependBufferStr rfl, execStmts_setFlagAtSignSeen rfl, execStmts_foldAtSignUserinfo rfl,
            execStmts_clearBuffer rfl, execStmts_nil]
          simp only [finishUrlStep, hlt, StepOutcome.toFull]
          rw [foldUserinfoBuffer_prepend_atSign]
          simp
      · have hatf : (c == '@') = false := beq_false_of_ne' hat
        rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hatf])]
        by_cases hd : c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\')
        · simp only [hd, ↓reduceIte]
          rw [execStmts_condChain_true rfl (by rw [eval_authDelim _ _ _ _ _ h, hd])]
          simp only [List.cons_append, List.nil_append]
          exact delim_branch
        · have hdf : (c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\')) = false :=
            Bool.eq_false_iff.mpr hd
          simp only [hdf, Bool.false_eq_true, ↓reduceIte]
          rw [execStmts_condChain_false rfl (by rw [eval_authDelim _ _ _ _ _ h, hdf]),
            execStmts_condChain_nil rfl]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_appendCToBuffer rfl h, execStmts_nil]
          simp [finishUrlStep, hlt, StepOutcome.toFull]

private theorem urlStepFull_host (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .host ∨ s.state = .hostname) :
    urlStepFull ov hostFn uts enc cs base s = stepHostFull ov hostFn uts cs s := by
  have hdef : stateDef s.state = hostDef := by
    rcases hst with h | h <;> simp [h, stateDef]
  rw [urlStepFull_unfold, hdef]
  dsimp only [hostDef, stepHostFull]
  by_cases hfile : ov.isSome && s.url.scheme == "file"
  · simp only [hfile, ↓reduceIte]
    rw [execStmts_condChain_true rfl (by simp [evalParserCond]; simpa [Bool.and_eq_true] using hfile)]
    simp only [List.cons_append, List.nil_append]
    rw [execStmts_decPointer1 rfl, execStmts_setState rfl, execStmts_nil]
    simp [finishUrlStep]
  · have hfilef : (ov.isSome && s.url.scheme == "file") = false := Bool.eq_false_iff.mpr hfile
    simp only [hfilef, Bool.false_eq_true, ↓reduceIte]
    rw [execStmts_condChain_false rfl (by simp [evalParserCond]; simpa using hfilef)]
    have finish_host :
        finishUrlStep cs s
          (execStmts hostFn uts enc cs base ov { st := s }
            [ .inlineDecPtrAndThen
                [ .condChain
                    [ (.and .urlIsSpecial .bufferIsEmpty, [.valError .hostMissing, .retFail])
                    , (.and .stateOverrideGiven (.and .bufferIsEmpty (.or .urlIncludesCredentials .urlPortNonNull)), [.retFail])
                    ] []
                , .parseHost .urlIsNotSpecial (some .pathStart) false
                , .clearBuffer
                , .condChain [(.stateOverrideGiven, [.ret])] []
                ] ]) =
          finishHostFull ov hostFn uts s := by
      dsimp only [finishHostFull]
      rw [execStmts_inlineDecPtr rfl, List.append_nil]
      by_cases hsp : s.url.isSpecial && s.buffer.isEmpty
      · simp only [hsp, ↓reduceIte]
        rw [execStmts_condChain_true rfl (by simp [evalParserCond]; simpa [Bool.and_eq_true] using hsp)]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_valError rfl, execStmts_retFail rfl]
        simp [finishUrlStep]
      · have hspf : (s.url.isSpecial && s.buffer.isEmpty) = false := Bool.eq_false_iff.mpr hsp
        simp only [hspf, Bool.false_eq_true, ↓reduceIte]
        rw [execStmts_condChain_false rfl (by simp [evalParserCond]; simpa using hspf)]
        by_cases hovc : ov.isSome && s.buffer.isEmpty && (s.url.includesCredentials || s.url.port.isSome)
        · simp only [hovc, ↓reduceIte]
          rw [execStmts_condChain_true rfl (by simp [evalParserCond]; simpa [Bool.and_eq_true, Bool.and_assoc] using hovc)]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_retFail rfl]
          simp [finishUrlStep]
        · have hovcf : (ov.isSome && s.buffer.isEmpty && (s.url.includesCredentials || s.url.port.isSome)) = false :=
            Bool.eq_false_iff.mpr hovc
          simp only [hovcf, Bool.false_eq_true, ↓reduceIte]
          rw [execStmts_condChain_false rfl (by simp [evalParserCond]; simpa [Bool.and_assoc] using hovcf),
            execStmts_condChain_skip rfl]
          cases hres : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
          | none =>
              rw [execStmts_parseHost_none rfl (by simpa [evalParserCond] using hres)]
              simp [finishUrlStep, evalParserCond]
          | some hval =>
              rw [execStmts_parseHost_some rfl (by simpa [evalParserCond] using hres)]
              dsimp only
              rw [execStmts_clearBuffer rfl]
              cases hov : ov with
              | some pov =>
                  rw [execStmts_condChain_true rfl (by simp [evalParserCond])]
                  simp only [List.cons_append, List.nil_append]
                  rw [execStmts_ret rfl]
                  simp [finishUrlStep, evalParserCond]
              | none =>
                  rw [execStmts_condChain_false rfl (by simp [evalParserCond]),
                    execStmts_condChain_skip rfl, execStmts_nil]
                  simp [finishUrlStep, evalParserCond]
    cases h : cs[s.ptr]? with
    | none =>
        rw [execStmts_condChain_false rfl (by simp [evalParserCond, h])]
        rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
        simp only [List.cons_append, List.nil_append]
        exact finish_host
    | some c =>
        have hlt := getElem?_some_lt' h
        by_cases hcb : c == ':' && !s.insideBrackets
        · simp only [hcb, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcb
          rcases hcb with ⟨rfl, hib⟩
          rw [execStmts_condChain_true rfl (by simp [evalParserCond, h, hib])]
          simp only [List.cons_append, List.nil_append]
          by_cases hbuf : s.buffer.isEmpty
          · simp only [hbuf, ↓reduceIte]
            rw [execStmts_condChain_true rfl (by simp [evalParserCond, hbuf])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_valError rfl, execStmts_retFail rfl]
            simp [finishUrlStep]
          · have hbuff : s.buffer.isEmpty = false := Bool.eq_false_iff.mpr hbuf
            simp only [hbuff, Bool.false_eq_true, ↓reduceIte]
            rw [execStmts_condChain_false rfl (by simp [evalParserCond, hbuff]), execStmts_condChain_skip rfl]
            by_cases hovhn : ov == some .hostname
            · simp only [hovhn, ↓reduceIte]
              have hso : ov.isSome = true := by
                cases ov with | none => simp at hovhn | some _ => rfl
              rw [execStmts_condChain_true rfl (by simp [evalParserCond, hso, hovhn])]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_retFail rfl]
              simp [finishUrlStep]
            · have hovhnf : (ov == some .hostname) = false := Bool.eq_false_iff.mpr hovhn
              simp only [hovhnf, Bool.false_eq_true, ↓reduceIte]
              rw [execStmts_condChain_false rfl (by simp [evalParserCond, hovhnf]), execStmts_condChain_skip rfl]
              cases hres : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
              | none =>
                  rw [execStmts_parseHost_none rfl (by simpa [evalParserCond] using hres)]
                  simp [finishUrlStep, evalParserCond]
              | some hval =>
                  rw [execStmts_parseHost_some rfl (by simpa [evalParserCond] using hres)]
                  dsimp only
                  rw [execStmts_clearBuffer rfl, execStmts_nil]
                  simp [finishUrlStep, hlt, evalParserCond]
        · have hcbf : (c == ':' && !s.insideBrackets) = false := Bool.eq_false_iff.mpr hcb
          simp only [hcbf, Bool.false_eq_true, ↓reduceIte]
          rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]; simpa [Bool.and_eq_false_iff] using hcbf)]
          by_cases hd : c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\')
          · simp only [hd, ↓reduceIte]
            rw [execStmts_condChain_true rfl (by rw [eval_authDelim _ _ _ _ _ h, hd])]
            simp only [List.cons_append, List.nil_append]
            exact finish_host
          · have hdf : (c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\')) = false :=
              Bool.eq_false_iff.mpr hd
            simp only [hdf, Bool.false_eq_true, ↓reduceIte]
            rw [execStmts_condChain_false rfl (by rw [eval_authDelim _ _ _ _ _ h, hdf]),
              execStmts_condChain_nil rfl]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_updateInsideBracketsFromC rfl h, execStmts_appendCToBuffer rfl h, execStmts_nil]
            simp [finishUrlStep, hlt]

private theorem urlStepFull_port (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .port) :
    urlStepFull ov hostFn uts enc cs base s = stepPortFull ov cs s := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, portDef, stepPortFull]
  have finish_port :
      finishUrlStep cs s
        (execStmts hostFn uts enc cs base ov { st := s }
          [ .condChain [(.bufferIsNotEmpty, [.parsePortAndFinalize true])] []
          , .condChain [(.stateOverrideGiven, [.retFail])] []
          , .setState .pathStart, .decPointer1 ]) =
        finishPortFull ov s := by
    dsimp only [finishPortFull]
    by_cases hbuf : !s.buffer.isEmpty
    · simp only [hbuf, ↓reduceIte]
      rw [execStmts_condChain_true rfl (by simp [evalParserCond, hbuf])]
      simp only [List.cons_append, List.nil_append]
      cases hp : parsePortBuffer s.url.scheme s.buffer with
      | error e =>
          rw [execStmts_parsePortAndFinalize_error rfl hp]
          simp [finishUrlStep]
      | ok pv =>
          cases hov : ov with
          | some pov =>
              rw [execStmts_parsePortAndFinalize_ok_stop rfl hp]
              simp [finishUrlStep]
          | none =>
              rw [execStmts_parsePortAndFinalize_ok_cont rfl hp,
                execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_skip rfl,
                execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
              simp [finishUrlStep]
    · have hbuff : (!s.buffer.isEmpty) = false := Bool.eq_false_iff.mpr hbuf
      simp only [hbuff, Bool.false_eq_true, ↓reduceIte]
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, hbuff]), execStmts_condChain_skip rfl]
      cases hov : ov with
      | some pov =>
          rw [execStmts_condChain_true rfl (by simp [evalParserCond])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_retFail rfl]
          simp [finishUrlStep]
      | none =>
          rw [execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_skip rfl,
            execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
          simp [finishUrlStep]
  cases h : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]),
        execStmts_condChain_true rfl (by simp [evalParserCond, h])]
      simp only [List.cons_append, List.nil_append]
      exact finish_port
  | some c =>
      have hlt := getElem?_some_lt' h
      by_cases hd : isASCIIDigit c
      · simp only [hd, ↓reduceIte]
        rw [execStmts_condChain_true rfl (by simp [evalParserCond, h, hd])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_appendCToBuffer rfl h, execStmts_nil]
        simp [finishUrlStep, hlt]
      · have hdf : isASCIIDigit c = false := Bool.eq_false_iff.mpr hd
        simp only [hdf, Bool.false_eq_true, ↓reduceIte]
        rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hdf])]
        by_cases hterm : c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\') || ov.isSome
        · simp only [hterm, ↓reduceIte]
          rw [execStmts_condChain_true rfl (by rw [eval_portDelim _ _ _ _ _ h, hterm])]
          simp only [List.cons_append, List.nil_append]
          exact finish_port
        · have htermf : (c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\') || ov.isSome) = false :=
            Bool.eq_false_iff.mpr hterm
          simp only [htermf, Bool.false_eq_true, ↓reduceIte]
          rw [execStmts_condChain_false rfl (by rw [eval_portDelim _ _ _ _ _ h, htermf]),
            execStmts_condChain_nil rfl]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_valError rfl, execStmts_retFail rfl]
          simp [finishUrlStep]

private theorem urlStepFull_file (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .file) :
    urlStepFull ov hostFn uts enc cs base s = (stepFile cs base s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, fileDef, stepFile]
  rw [execStmts_setUrlSchemeLit rfl, execStmts_setUrlHostEmpty rfl]
  cases h : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h])]
      cases base with
      | none =>
          rw [execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_nil rfl]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
          simp [finishUrlStep, StepOutcome.toFull]
      | some b =>
          by_cases hbs : b.scheme == "file"
          · rw [execStmts_condChain_true rfl (by simp [evalParserCond, hbs])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_setUrlHostFromBase_some rfl, execStmts_setUrlPathFromBase_some rfl,
              execStmts_setUrlQueryFromBase_some rfl,
              execStmts_condChain_false rfl (by simp [evalParserCond, h]),
              execStmts_condChain_false rfl (by simp [evalParserCond, h]),
              execStmts_condChain_false rfl (by simp [evalParserCond, h]),
              execStmts_condChain_skip rfl, execStmts_nil]
            have hge := getElem?_none_ge' h
            simp [hbs, finishUrlStep, hge, StepOutcome.toFull]
          · have hbsf : (b.scheme == "file") = false := Bool.eq_false_iff.mpr hbs
            rw [execStmts_condChain_false rfl (by simp [evalParserCond, hbsf]), execStmts_condChain_nil rfl]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
            simp [hbsf, finishUrlStep, StepOutcome.toFull]
  | some c =>
      have hlt := getElem?_some_lt' h
      by_cases hs : c = '/'
      · subst hs
        rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl,
          execStmts_setState rfl, execStmts_nil]
        simp [finishUrlStep, hlt, StepOutcome.toFull]
      · by_cases hbs : c = '\\'
        · subst hbs
          rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_nil]
          simp [finishUrlStep, hlt, StepOutcome.toFull]
        · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hs, hbs])]
          cases base with
          | none =>
              rw [execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_nil rfl]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
              simp [hs, hbs, finishUrlStep, StepOutcome.toFull]
          | some b =>
              by_cases hbf : b.scheme == "file"
              · simp only [hbf, ↓reduceIte]
                rw [execStmts_condChain_true rfl (by simp [evalParserCond, hbf])]
                simp only [List.cons_append, List.nil_append]
                rw [execStmts_setUrlHostFromBase_some rfl, execStmts_setUrlPathFromBase_some rfl,
                  execStmts_setUrlQueryFromBase_some rfl]
                by_cases hq : c = '?'
                · subst hq
                  rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
                  simp only [List.cons_append, List.nil_append]
                  rw [execStmts_setUrlQueryEmpty rfl, execStmts_setState rfl, execStmts_nil]
                  simp [finishUrlStep, hlt, StepOutcome.toFull]
                · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hq])]
                  by_cases hh : c = '#'
                  · subst hh
                    rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
                    simp only [List.cons_append, List.nil_append]
                    rw [execStmts_setUrlFragmentEmpty rfl, execStmts_setState rfl, execStmts_nil]
                    simp [finishUrlStep, hlt, StepOutcome.toFull]
                  · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hh]),
                      execStmts_condChain_true rfl (by simp [evalParserCond, h])]
                    simp only [List.cons_append, List.nil_append]
                    rw [execStmts_setUrlQueryNull rfl]
                    by_cases hdl : !startsWithWindowsDriveLetterList (cs.drop s.ptr)
                    · simp only [hdl, ↓reduceIte]
                      rw [execStmts_condChain_true rfl (by simp [evalParserCond, hdl])]
                      simp only [List.cons_append, List.nil_append]
                      rw [execStmts_shortenUrlPath rfl, execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
                      simp [hs, hbs, finishUrlStep, StepOutcome.toFull, URLRecord.shortenPath]
                    · have hdlf : (!startsWithWindowsDriveLetterList (cs.drop s.ptr)) = false :=
                        Bool.eq_false_iff.mpr hdl
                      simp only [hdlf, Bool.false_eq_true, ↓reduceIte]
                      rw [execStmts_condChain_false rfl (by simp [evalParserCond, hdlf]),
                        execStmts_condChain_nil rfl]
                      simp only [List.cons_append, List.nil_append]
                      rw [execStmts_valError rfl, execStmts_setUrlPathEmpty rfl,
                        execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
                      simp [hs, hbs, finishUrlStep, StepOutcome.toFull]
              · have hbff : (b.scheme == "file") = false := Bool.eq_false_iff.mpr hbf
                rw [execStmts_condChain_false rfl (by simp [evalParserCond, hbff]), execStmts_condChain_nil rfl]
                simp only [List.cons_append, List.nil_append]
                rw [execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
                simp [hs, hbs, hbff, finishUrlStep, StepOutcome.toFull]

private theorem urlStepFull_fileSlash (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .fileSlash) :
    urlStepFull ov hostFn uts enc cs base s = (stepFileSlash cs base s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, fileSlashDef, stepFileSlash]
  have fallback_case :
      finishUrlStep cs s
        (execStmts hostFn uts enc cs base ov { st := s }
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
          , .decPointer1 ]) =
        (let u1 :=
          match base with
          | some b =>
              if b.scheme == "file" then
                let uBase := { s.url with host := b.host }
                if !(startsWithWindowsDriveLetterList (cs.drop s.ptr)) then
                  match b.path with
                  | .list (p0 :: _) =>
                      if isNormalizedWindowsDriveLetter p0 then
                        { uBase with path := appendPathSegment uBase.path p0 }
                      else uBase
                  | _ => uBase
                else uBase
              else s.url
          | none => s.url
        StepOutcome.next { s with url := u1, state := .path }).toFull s.url := by
    cases base with
    | none =>
        rw [execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_skip rfl,
          execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
        simp [finishUrlStep, StepOutcome.toFull]
    | some b =>
        by_cases hbf : b.scheme == "file"
        · simp only [hbf, ↓reduceIte]
          rw [execStmts_condChain_true rfl (by simp [evalParserCond, hbf])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_setUrlHostFromBase_some rfl]
          cases hdl : !startsWithWindowsDriveLetterList (cs.drop s.ptr)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [execStmts_condChain_false rfl (by simp [evalParserCond, hdl]), execStmts_condChain_skip rfl,
              execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
            simp [finishUrlStep, StepOutcome.toFull]
          · simp only [↓reduceIte]
            cases hp : b.path with
            | «opaque» _ =>
                rw [execStmts_condChain_false rfl (by simp [evalParserCond, hdl, hp]), execStmts_condChain_skip rfl,
                  execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
                simp [finishUrlStep, StepOutcome.toFull]
            | list segs =>
                cases segs with
                | nil =>
                    rw [execStmts_condChain_false rfl (by simp [evalParserCond, hdl, hp]), execStmts_condChain_skip rfl,
                      execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
                    simp [finishUrlStep, StepOutcome.toFull]
                | cons p0 rest =>
                    by_cases hnd : isNormalizedWindowsDriveLetter p0
                    · rw [execStmts_condChain_true rfl (by simp [evalParserCond, hdl, hp, hnd])]
                      simp only [List.cons_append, List.nil_append]
                      rw [execStmts_appendBasePath0ToUrlPath_some rfl hp, execStmts_setState rfl,
                        execStmts_decPointer1 rfl, execStmts_nil]
                      simp [hnd, finishUrlStep, StepOutcome.toFull]
                    · have hndf : isNormalizedWindowsDriveLetter p0 = false := Bool.eq_false_iff.mpr hnd
                      rw [execStmts_condChain_false rfl (by simp [evalParserCond, hdl, hp, hndf]),
                        execStmts_condChain_skip rfl, execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
                      simp [hndf, finishUrlStep, StepOutcome.toFull]
        · have hbff : (b.scheme == "file") = false := Bool.eq_false_iff.mpr hbf
          simp only [hbff, Bool.false_eq_true, ↓reduceIte]
          rw [execStmts_condChain_false rfl (by simp [evalParserCond, hbff]), execStmts_condChain_skip rfl,
            execStmts_setState rfl, execStmts_decPointer1 rfl, execStmts_nil]
          simp [finishUrlStep, StepOutcome.toFull]
  cases h : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_nil rfl]
      simp only [List.append_nil]
      exact fallback_case
  | some c =>
      have hlt := getElem?_some_lt' h
      by_cases hs : c = '/'
      · subst hs
        rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl,
          execStmts_setState rfl, execStmts_nil]
        simp [finishUrlStep, hlt, StepOutcome.toFull]
      · by_cases hbs : c = '\\'
        · subst hbs
          rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_nil]
          simp [finishUrlStep, hlt, StepOutcome.toFull]
        · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hs, hbs]), execStmts_condChain_nil rfl]
          simp only [List.append_nil]
          simpa [hs, hbs] using fallback_case

private theorem urlStepFull_fileHost (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .fileHost) :
    urlStepFull ov hostFn uts enc cs base s = stepFileHostFull ov hostFn uts cs s := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, fileHostDef, stepFileHostFull]
  have finish_fh :
      finishUrlStep cs s
        (execStmts hostFn uts enc cs base ov { st := s }
          [ .inlineDecPtrAndThen
              [ .condChain
                  [ (.and .stateOverrideNotGiven .bufferIsWindowsDriveLetter,
                      [.valError .fileInvalidWindowsDriveLetterHost, .setState .path])
                  , (.bufferIsEmpty,
                      [.setUrlHostEmpty, .condChain [(.stateOverrideGiven, [.ret])] [], .setState .pathStart])
                  ]
                  [ .parseHost .urlIsNotSpecial none true
                  , .condChain [(.stateOverrideGiven, [.ret])] []
                  , .clearBuffer, .setState .pathStart
                  ] ] ]) =
        finishFileHostFull ov hostFn uts s := by
    dsimp only [finishFileHostFull]
    rw [execStmts_inlineDecPtr rfl, List.append_nil]
    by_cases hwd : ov.isNone && isWindowsDriveLetter (String.ofList s.buffer)
    · simp only [hwd, ↓reduceIte]
      rw [execStmts_condChain_true rfl (by simp [evalParserCond]; simpa [Bool.and_eq_true] using hwd)]
      simp only [List.cons_append, List.nil_append]
      rw [execStmts_valError rfl, execStmts_setState rfl, execStmts_nil]
      simp [finishUrlStep]
    · have hwdf : (ov.isNone && isWindowsDriveLetter (String.ofList s.buffer)) = false := Bool.eq_false_iff.mpr hwd
      simp only [hwdf, Bool.false_eq_true, ↓reduceIte]
      rw [execStmts_condChain_false rfl (by simp [evalParserCond]; simpa using hwdf)]
      by_cases hbuf : s.buffer.isEmpty
      · simp only [hbuf, ↓reduceIte]
        rw [execStmts_condChain_true rfl (by simp [evalParserCond, hbuf])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_setUrlHostEmpty rfl]
        cases hov : ov with
        | some pov =>
            rw [execStmts_condChain_true rfl (by simp [evalParserCond])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_ret rfl]
            simp [finishUrlStep]
        | none =>
            rw [execStmts_condChain_false rfl (by simp [evalParserCond]), execStmts_condChain_skip rfl,
              execStmts_setState rfl, execStmts_nil]
            simp [finishUrlStep]
      · have hbuff : s.buffer.isEmpty = false := Bool.eq_false_iff.mpr hbuf
        simp only [hbuff, Bool.false_eq_true, ↓reduceIte]
        rw [execStmts_condChain_false rfl (by simp [evalParserCond, hbuff]), execStmts_condChain_nil rfl]
        simp only [List.append_nil]
        cases hres : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
        | none =>
            rw [execStmts_parseHost_none rfl (by simpa [evalParserCond] using hres)]
            simp [finishUrlStep, evalParserCond]
        | some hval =>
            rw [execStmts_parseHost_some rfl (by simpa [evalParserCond] using hres)]
            dsimp only
            cases hov : ov with
            | some pov =>
                rw [execStmts_condChain_true rfl (by simp only [evalParserCond]; rfl)]
                simp only [List.cons_append, List.nil_append]
                rw [execStmts_ret rfl]
                simp only [finishUrlStep, evalParserCond, ↓reduceIte]
                cases hval with
                | domain d => by_cases hd : d = "localhost" <;> simp [normalizeLocalhost, hd]
                | ipv4 _ | ipv6 _ | «opaque» _ | empty => simp [normalizeLocalhost]
            | none =>
                rw [execStmts_condChain_false rfl (by simp only [evalParserCond]; rfl), execStmts_condChain_skip rfl,
                  execStmts_clearBuffer rfl, execStmts_setState rfl, execStmts_nil]
                simp only [finishUrlStep, evalParserCond, ↓reduceIte]
                cases hval with
                | domain d => by_cases hd : d = "localhost" <;> simp [normalizeLocalhost, hd]
                | ipv4 _ | ipv6 _ | «opaque» _ | empty => simp [normalizeLocalhost]
  cases h : cs[s.ptr]? with
  | none =>
      rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
      simp only [List.cons_append, List.nil_append]
      exact finish_fh
  | some c =>
      have hlt := getElem?_some_lt' h
      by_cases hd : c == '/' || c == '\\' || c == '?' || c == '#'
      · simp only [hd, ↓reduceIte]
        rw [execStmts_condChain_true rfl (by rw [eval_fileHostDelim _ _ _ _ _ h, hd])]
        simp only [List.cons_append, List.nil_append]
        exact finish_fh
      · have hdf : (c == '/' || c == '\\' || c == '?' || c == '#') = false := Bool.eq_false_iff.mpr hd
        simp only [hdf, Bool.false_eq_true, ↓reduceIte]
        rw [execStmts_condChain_false rfl (by rw [eval_fileHostDelim _ _ _ _ _ h, hdf]),
          execStmts_condChain_nil rfl]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_appendCToBuffer rfl h, execStmts_nil]
        simp [finishUrlStep, hlt]

private theorem urlStepFull_pathStart (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .pathStart) :
    urlStepFull ov hostFn uts enc cs base s = stepPathStartFull ov cs s := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, pathStartDef, stepPathStartFull]
  by_cases hsp : s.url.isSpecial
  · simp only [hsp, ↓reduceIte]
    rw [execStmts_condChain_true rfl (by simp [evalParserCond, hsp])]
    simp only [List.cons_append, List.nil_append]
    cases h : cs[s.ptr]? with
    | none =>
        rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl,
          execStmts_setState rfl,
          execStmts_condChain_true rfl (by simp [evalParserCond, h])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_decPointer1 rfl, execStmts_nil]
        simp [finishUrlStep]
    | some c =>
        have hlt := getElem?_some_lt' h
        by_cases hc : c = '/'
        · subst hc
          rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl,
            execStmts_setState rfl,
            execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl, execStmts_nil]
          simp [finishUrlStep, hlt]
        · by_cases hbs : c = '\\'
          · subst hbs
            rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_valError rfl, execStmts_setState rfl,
              execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl, execStmts_nil]
            simp [finishUrlStep, hlt]
          · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hbs]), execStmts_condChain_skip rfl,
              execStmts_setState rfl,
              execStmts_condChain_true rfl (by simp [evalParserCond, h, hc, hbs])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_decPointer1 rfl, execStmts_nil]
            simp [hc, hbs, finishUrlStep]
  · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
    simp only [hspf, Bool.false_eq_true, ↓reduceIte]
    rw [execStmts_condChain_false rfl (by simp [evalParserCond, hspf])]
    cases h : cs[s.ptr]? with
    | none =>
        have hge := getElem?_none_ge' h
        rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]),
          execStmts_condChain_false rfl (by simp [evalParserCond, h]),
          execStmts_condChain_false rfl (by simp [evalParserCond, h])]
        by_cases hnh : ov.isSome && s.url.host.isNone
        · simp only [hnh, ↓reduceIte]
          rw [execStmts_condChain_true rfl (by simp [evalParserCond]; simpa [Bool.and_eq_true] using hnh)]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_appendEmptyToUrlPath rfl, execStmts_nil]
          simp [finishUrlStep, hge]
        · have hnhf : (ov.isSome && s.url.host.isNone) = false := Bool.eq_false_iff.mpr hnh
          simp only [hnhf, Bool.false_eq_true, ↓reduceIte]
          rw [execStmts_condChain_false rfl (by simp [evalParserCond]; simpa using hnhf),
            execStmts_condChain_skip rfl, execStmts_nil]
          simp [finishUrlStep, hge]
    | some c =>
        have hlt := getElem?_some_lt' h
        by_cases hq : ov.isNone && c == '?'
        · simp only [hq, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at hq
          rcases hq with ⟨hov, rfl⟩
          rw [execStmts_condChain_true rfl (by simp [evalParserCond, hov, h])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_setUrlQueryEmpty rfl, execStmts_setState rfl, execStmts_nil]
          simp [finishUrlStep, hlt]
        · have hqf : (ov.isNone && c == '?') = false := Bool.eq_false_iff.mpr hq
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
          rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]; cases ov <;> simp_all)]
          by_cases hh : ov.isNone && c == '#'
          · simp only [hh, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hh
            rcases hh with ⟨hov, rfl⟩
            rw [execStmts_condChain_true rfl (by simp [evalParserCond, hov, h])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_setUrlFragmentEmpty rfl, execStmts_setState rfl, execStmts_nil]
            simp [finishUrlStep, hlt]
          · have hhf : (ov.isNone && c == '#') = false := Bool.eq_false_iff.mpr hh
            simp only [hhf, Bool.false_eq_true, ↓reduceIte]
            rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]; cases ov <;> simp_all),
              execStmts_condChain_true rfl (by simp [evalParserCond, h])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_setState rfl]
            by_cases hslash : c = '/'
            · subst hslash
              rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl,
                execStmts_nil]
              simp [finishUrlStep, hlt]
            · rw [execStmts_condChain_true rfl (by simp [evalParserCond, h, hslash])]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_decPointer1 rfl, execStmts_nil]
              simp [hslash, finishUrlStep]

private theorem urlStepFull_path (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .path) :
    urlStepFull ov hostFn uts enc cs base s = stepPathFull ov cs s := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, pathDef, stepPathFull]
  cases h : cs[s.ptr]? with
  | none =>
      have hge := getElem?_none_ge' h
      rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
      simp only [List.cons_append, List.nil_append]
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl,
        execStmts_applyPathDelimAndAdvance rfl, execStmts_clearBuffer rfl,
        execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl,
        execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl, execStmts_nil]
      have herr : (applyPathSegment s.url s.buffer none).2 = [] := by simp [applyPathSegment]
      simp [herr, finishUrlStep, hge]
  | some c =>
      have hlt := getElem?_some_lt' h
      have hget : cs[s.ptr] = c := (List.getElem?_eq_some_iff.mp h).2
      by_cases hd : c == '/' || (s.url.isSpecial && c == '\\') || (ov.isNone && (c == '?' || c == '#'))
      · simp only [hd, ↓reduceIte]
        rw [execStmts_condChain_true rfl (by rw [eval_pathDelim _ _ _ _ _ h, hd])]
        simp only [List.cons_append, List.nil_append]
        by_cases hbs : s.url.isSpecial && c == '\\'
        · simp only [Bool.and_eq_true, beq_iff_eq] at hbs
          rcases hbs with ⟨hsp, rfl⟩
          rw [execStmts_condChain_true rfl (by simp [evalParserCond, h, hsp])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_valError rfl, execStmts_applyPathDelimAndAdvance rfl, execStmts_clearBuffer rfl,
            execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl,
            execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl, execStmts_nil]
          have herr : (applyPathSegment s.url s.buffer (some '\\')).2 = [.invalidReverseSolidus] := by
            simp [applyPathSegment, hsp]
          simp [hget, herr, finishUrlStep, hlt]
        · have hbsf : (s.url.isSpecial && c == '\\') = false := Bool.eq_false_iff.mpr hbs
          have herr : (applyPathSegment s.url s.buffer (some c)).2 = [] := by
            simp [applyPathSegment, hbsf]
          rw [execStmts_condChain_false rfl (by simp only [evalParserCond, h, Option.some_beq_some]; exact hbsf),
            execStmts_condChain_skip rfl, execStmts_applyPathDelimAndAdvance rfl, execStmts_clearBuffer rfl]
          by_cases hq : c = '?'
          · subst hq
            rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_setUrlQueryEmpty rfl, execStmts_setState rfl,
              execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl,
              execStmts_nil]
            simp [hget, herr, finishUrlStep, hlt]
          · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hq]), execStmts_condChain_skip rfl]
            by_cases hh : c = '#'
            · subst hh
              rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
              simp only [List.cons_append, List.nil_append]
              rw [execStmts_setUrlFragmentEmpty rfl, execStmts_setState rfl, execStmts_nil]
              simp [hget, herr, finishUrlStep, hlt]
            · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hh]), execStmts_condChain_skip rfl,
                execStmts_nil]
              simp [hget, herr, hq, hh, finishUrlStep, hlt]
      · have hdf : (c == '/' || (s.url.isSpecial && c == '\\') || (ov.isNone && (c == '?' || c == '#'))) = false :=
          Bool.eq_false_iff.mpr hd
        simp only [hdf, Bool.false_eq_true, ↓reduceIte]
        rw [execStmts_condChain_false rfl (by rw [eval_pathDelim _ _ _ _ _ h, hdf]),
          execStmts_condChain_nil rfl]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_encodeAndAppendPathUnit rfl h, execStmts_nil]
        simp [finishUrlStep, hlt]

private theorem urlStepFull_opaquePath (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .opaquePath) :
    urlStepFull ov hostFn uts enc cs base s = (stepOpaquePath cs s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, opaquePathDef, stepOpaquePath]
  cases h : cs[s.ptr]? with
  | none =>
      have hge := getElem?_none_ge' h
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]),
        execStmts_condChain_false rfl (by simp [evalParserCond, h]),
        execStmts_condChain_false rfl (by simp [evalParserCond, h]),
        execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl, execStmts_nil]
      simp [finishUrlStep, hge, StepOutcome.toFull]
  | some c =>
      have hlt := getElem?_some_lt' h
      by_cases hq : c = '?'
      · subst hq
        rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_setUrlQueryEmpty rfl, execStmts_setState rfl, execStmts_nil]
        simp [finishUrlStep, hlt, StepOutcome.toFull]
      · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hq])]
        by_cases hh : c = '#'
        · subst hh
          rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_setUrlFragmentEmpty rfl, execStmts_setState rfl, execStmts_nil]
          simp [finishUrlStep, hlt, StepOutcome.toFull]
        · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hh])]
          by_cases hsp : c = ' '
          · subst hsp
            rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_valError rfl, execStmts_encodeAndAppendOpaquePathSpace rfl, execStmts_nil]
            have hnext : (cs[s.ptr + 1]? == some '?' || cs[s.ptr + 1]? == some '#') =
                (match cs[s.ptr + 1]? with | some '?' => true | some '#' => true | _ => false) := by
              cases cs[s.ptr + 1]? with
              | none => rfl
              | some d =>
                  by_cases dq : d = '?'
                  · subst dq; simp
                  · by_cases dh : d = '#'
                    · subst dh; simp
                    · simp [dq, dh]
            simp [finishUrlStep, hlt, hnext, StepOutcome.toFull]
          · rw [execStmts_condChain_false rfl (by simp [evalParserCond, h, hsp]),
              execStmts_condChain_true rfl (by simp [evalParserCond, h])]
            simp only [List.cons_append, List.nil_append]
            rw [execStmts_encodeAndAppendOpaquePathChar rfl h, execStmts_nil]
            simp [finishUrlStep, hlt, StepOutcome.toFull]

private theorem urlStepFull_query (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .query) :
    urlStepFull ov hostFn uts enc cs base s = stepQueryFull ov enc cs s := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, queryDef, stepQueryFull]
  have rest_eq :
      finishUrlStep cs s
        (execStmts hostFn uts enc cs base ov { st := s }
          [ .condChain
              [ (.briefOr [.and .stateOverrideNotGiven (.cIs '#'), .cIsEOF],
                  [ .encodeAndAppendQueryFromBuffer, .clearBuffer
                  , .condChain [(.cIs '#', [.setUrlFragmentEmpty, .setState .fragment])] [] ])
              , (.cIsNotEOF, [.appendCToBufferValidated])
              ] [] ]) =
        match cs[s.ptr]? with
        | some ch =>
            if ov.isNone && ch == '#' then
              let encoded := encodeQueryForScheme enc s.url.scheme (String.ofList s.buffer)
              let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded), fragment := some "" }
              .next { s with url := u1, buffer := [], state := .fragment, ptr := s.ptr + 1 }
            else
              let uErrs := validateURLUnitAt cs s.ptr ch
              .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1, errors := s.errors ++ uErrs }
        | none =>
            let encoded := encodeQueryForScheme enc s.url.scheme (String.ofList s.buffer)
            let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded) }
            .done u1 s.errors := by
    cases h : cs[s.ptr]? with
    | none =>
        have hge := getElem?_none_ge' h
        rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
        simp only [List.cons_append, List.nil_append]
        rw [execStmts_encodeAndAppendQueryFromBuffer rfl, execStmts_clearBuffer rfl,
          execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl,
          execStmts_nil]
        simp [finishUrlStep, hge]
    | some c =>
        have hlt := getElem?_some_lt' h
        by_cases hh : ov.isNone && c == '#'
        · simp only [hh, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at hh
          rcases hh with ⟨hov, rfl⟩
          rw [execStmts_condChain_true rfl (by simp [evalParserCond, hov, h])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_encodeAndAppendQueryFromBuffer rfl, execStmts_clearBuffer rfl,
            execStmts_condChain_true rfl (by simp [evalParserCond, h])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_setUrlFragmentEmpty rfl, execStmts_setState rfl, execStmts_nil]
          simp [finishUrlStep, hlt]
        · have hhf : (ov.isNone && c == '#') = false := Bool.eq_false_iff.mpr hh
          simp only [hhf, Bool.false_eq_true, ↓reduceIte]
          rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]; cases ov <;> simp_all),
            execStmts_condChain_true rfl (by simp [evalParserCond, h])]
          simp only [List.cons_append, List.nil_append]
          rw [execStmts_appendCToBufferValidated rfl h, execStmts_nil]
          simp [finishUrlStep, hlt]
  by_cases henc : evalParserCond cs base ov s
      (.and .encodingNotUTF8 (.briefOr [.urlIsNotSpecial, .or (.urlSchemeIs "ws") (.urlSchemeIs "wss")])) = true
  · rw [execStmts_condChain_true rfl henc]
    simp only [List.cons_append, List.nil_append]
    rw [execStmts_forceEncodingUTF8 rfl]
    exact rest_eq
  · have hencf : evalParserCond cs base ov s
        (.and .encodingNotUTF8 (.briefOr [.urlIsNotSpecial, .or (.urlSchemeIs "ws") (.urlSchemeIs "wss")])) = false :=
      Bool.eq_false_iff.mpr henc
    rw [execStmts_condChain_false rfl hencf, execStmts_condChain_skip rfl]
    exact rest_eq

private theorem urlStepFull_fragment (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hst : s.state = .fragment) :
    urlStepFull ov hostFn uts enc cs base s = (stepFragment cs s).toFull s.url := by
  rw [urlStepFull_unfold, hst]
  dsimp only [stateDef, fragmentDef, stepFragment]
  cases h : cs[s.ptr]? with
  | none =>
      have hge := getElem?_none_ge' h
      rw [execStmts_condChain_false rfl (by simp [evalParserCond, h]), execStmts_condChain_skip rfl, execStmts_nil]
      simp [finishUrlStep, hge, StepOutcome.toFull]
  | some c =>
      have hlt := getElem?_some_lt' h
      rw [execStmts_condChain_true rfl (by simp [evalParserCond, h])]
      simp only [List.cons_append, List.nil_append]
      rw [execStmts_encodeAndAppendFragmentChar rfl h, execStmts_nil]
      simp [finishUrlStep, hlt, StepOutcome.toFull]

/-! ## Public Dispatch Equivalence Theorems -/

theorem urlStepFull_eq_dispatch (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) :
    urlStepFull ov hostFn uts enc cs base s =
      match s.state with
      | .schemeStart => stepSchemeStartFull ov cs s
      | .scheme => stepSchemeFull ov cs base s
      | .noScheme => (stepNoScheme cs base s).toFull s.url
      | .specialRelativeOrAuthority => (stepSpecialRelativeOrAuthority cs s).toFull s.url
      | .pathOrAuthority => (stepPathOrAuthority cs s).toFull s.url
      | .relative => (stepRelative cs base s).toFull s.url
      | .relativeSlash => (stepRelativeSlash cs base s).toFull s.url
      | .specialAuthoritySlashes => (stepSpecialAuthoritySlashes cs s).toFull s.url
      | .specialAuthorityIgnoreSlashes => (stepSpecialAuthorityIgnoreSlashes cs s).toFull s.url
      | .authority => (stepAuthority cs s).toFull s.url
      | .host | .hostname => stepHostFull ov hostFn uts cs s
      | .port => stepPortFull ov cs s
      | .file => (stepFile cs base s).toFull s.url
      | .fileSlash => (stepFileSlash cs base s).toFull s.url
      | .fileHost => stepFileHostFull ov hostFn uts cs s
      | .pathStart => stepPathStartFull ov cs s
      | .path => stepPathFull ov cs s
      | .opaquePath => (stepOpaquePath cs s).toFull s.url
      | .query => stepQueryFull ov enc cs s
      | .fragment => (stepFragment cs s).toFull s.url := by
  cases h : s.state with
  | schemeStart => exact urlStepFull_schemeStart ov hostFn uts enc cs base s h
  | scheme => exact urlStepFull_scheme ov hostFn uts enc cs base s h
  | noScheme => exact urlStepFull_noScheme ov hostFn uts enc cs base s h
  | specialRelativeOrAuthority => exact urlStepFull_specialRelativeOrAuthority ov hostFn uts enc cs base s h
  | pathOrAuthority => exact urlStepFull_pathOrAuthority ov hostFn uts enc cs base s h
  | relative => exact urlStepFull_relative ov hostFn uts enc cs base s h
  | relativeSlash => exact urlStepFull_relativeSlash ov hostFn uts enc cs base s h
  | specialAuthoritySlashes => exact urlStepFull_specialAuthoritySlashes ov hostFn uts enc cs base s h
  | specialAuthorityIgnoreSlashes => exact urlStepFull_specialAuthorityIgnoreSlashes ov hostFn uts enc cs base s h
  | authority => exact urlStepFull_authority ov hostFn uts enc cs base s h
  | host => exact urlStepFull_host ov hostFn uts enc cs base s (.inl h)
  | hostname => exact urlStepFull_host ov hostFn uts enc cs base s (.inr h)
  | port => exact urlStepFull_port ov hostFn uts enc cs base s h
  | file => exact urlStepFull_file ov hostFn uts enc cs base s h
  | fileSlash => exact urlStepFull_fileSlash ov hostFn uts enc cs base s h
  | fileHost => exact urlStepFull_fileHost ov hostFn uts enc cs base s h
  | pathStart => exact urlStepFull_pathStart ov hostFn uts enc cs base s h
  | path => exact urlStepFull_path ov hostFn uts enc cs base s h
  | opaquePath => exact urlStepFull_opaquePath ov hostFn uts enc cs base s h
  | query => exact urlStepFull_query ov hostFn uts enc cs base s h
  | fragment => exact urlStepFull_fragment ov hostFn uts enc cs base s h

private theorem stepSchemeStart_eq_full_none (cs : List Char) (s : URLMachineState) :
    (stepSchemeStartFull none cs s).toStepOutcome = stepSchemeStart cs s := by
  dsimp only [stepSchemeStartFull, stepSchemeStart]
  cases cs[s.ptr]? with
  | none => rfl
  | some c => by_cases ha : isASCIIAlpha c <;> simp [ha, FullStepOutcome.toStepOutcome]

private theorem stepScheme_eq_full_none (cs : List Char) (base : Option URLRecord) (s : URLMachineState) :
    (stepSchemeFull none cs base s).toStepOutcome = stepScheme cs base s := by
  dsimp only [stepSchemeFull, stepScheme]
  cases cs[s.ptr]? with
  | none => rfl
  | some c =>
      by_cases ha : isASCIIAlnum c || c == '+' || c == '-' || c == '.'
      · simp [ha, FullStepOutcome.toStepOutcome]
      · by_cases hc : c = ':'
        · subst hc
          simp only [ha, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.isSome_none]
          by_cases hfile : String.ofList s.buffer == "file"
          · simp [hfile, FullStepOutcome.toStepOutcome]
          · simp only [hfile, Bool.false_eq_true, ↓reduceIte]
            by_cases hsp : ({ s.url with scheme := String.ofList s.buffer } : URLRecord).isSpecial
            · simp [hsp, FullStepOutcome.toStepOutcome]
            · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
              by_cases hrem : cs[s.ptr + 1]? == some '/' <;> simp [hrem, FullStepOutcome.toStepOutcome]
        · simp [ha, hc, FullStepOutcome.toStepOutcome]

private theorem stepHost_eq_full_none (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s : URLMachineState) :
    (stepHostFull none hostFn uts cs s).toStepOutcome = stepHost hostFn uts cs s := by
  dsimp only [stepHostFull, stepHost, finishHostFull]
  simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases cs[s.ptr]? with
  | none =>
      by_cases hsp : s.url.isSpecial && s.buffer.isEmpty
      · simp [hsp, FullStepOutcome.toStepOutcome]
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        cases (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;> rfl
  | some c =>
      by_cases hcol : c = ':'
      · subst hcol
        by_cases hib : s.insideBrackets
        · simp [hib, FullStepOutcome.toStepOutcome]
        · by_cases hbuf : s.buffer.isEmpty
          · simp [hib, hbuf, FullStepOutcome.toStepOutcome]
          · simp only [hib, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hbuf]
            cases (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;> rfl
      · have hcb : (c == ':' && !s.insideBrackets) = false := by simp [hcol]
        simp only [hcb, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\')
        · simp only [hd, ↓reduceIte]
          by_cases hsp : s.url.isSpecial && s.buffer.isEmpty
          · simp [hsp, FullStepOutcome.toStepOutcome]
          · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
            cases (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;> rfl
        · simp [hd, FullStepOutcome.toStepOutcome]

private theorem stepPort_eq_full_none (cs : List Char) (s : URLMachineState) :
    (stepPortFull none cs s).toStepOutcome = stepPort cs s := by
  dsimp only [stepPortFull, stepPort, finishPortFull]
  cases cs[s.ptr]? with
  | none =>
      by_cases hbuf : !s.buffer.isEmpty
      · simp [hbuf]; cases parsePortBuffer s.url.scheme s.buffer <;> rfl
      · simp [hbuf, FullStepOutcome.toStepOutcome]
  | some c =>
      by_cases hd : isASCIIDigit c
      · simp [hd, FullStepOutcome.toStepOutcome]
      · by_cases hdelim : c == '/' || c == '?' || c == '#' || (s.url.isSpecial && c == '\\')
        · simp only [hd, hdelim, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hbuf : !s.buffer.isEmpty
          · simp [hbuf]; cases parsePortBuffer s.url.scheme s.buffer <;> rfl
          · simp [hbuf, FullStepOutcome.toStepOutcome]
        · simp [hd, hdelim, FullStepOutcome.toStepOutcome]

private theorem stepFileHost_eq_full_none (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s : URLMachineState) :
    (stepFileHostFull none hostFn uts cs s).toStepOutcome = stepFileHost hostFn uts cs s := by
  dsimp only [stepFileHostFull, stepFileHost, finishFileHostFull]
  have finish_eq :
      (if Option.isNone (none : Option ParserState) && isWindowsDriveLetter (String.ofList s.buffer) then
        FullStepOutcome.next { s with state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
       else if s.buffer.isEmpty then
        let u1 := { s.url with host := some .empty }
        if (none : Option ParserState).isSome then .done u1 s.errors
        else .next { s with url := u1, state := .pathStart }
       else
        let hRes := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
        let errs1 := s.errors ++ hRes.errors
        match hRes.value with
        | none => .fail s.url errs1
        | some h =>
            let h' := match h with | .domain "localhost" => .empty | _ => h
            let u1 := { s.url with host := some h' }
            if (none : Option ParserState).isSome then .done u1 errs1
            else .next { s with url := u1, buffer := [], state := .pathStart, errors := errs1 }).toStepOutcome =
      (if isWindowsDriveLetter (String.ofList s.buffer) then
        StepOutcome.next { s with state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
       else if s.buffer.isEmpty then
        .next { s with url := { s.url with host := some .empty }, state := .pathStart }
       else
        let res := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
        let errs1 := s.errors ++ res.errors
        match res.value with
        | none => .fail errs1
        | some h =>
            let h' := match h with | .domain "localhost" => .empty | _ => h
            .next { s with url := { s.url with host := some h' }, buffer := [], state := .pathStart, errors := errs1 }) := by
    by_cases hwd : isWindowsDriveLetter (String.ofList s.buffer)
    · simp [hwd, FullStepOutcome.toStepOutcome]
    · by_cases hb : s.buffer.isEmpty
      · simp [hwd, hb, FullStepOutcome.toStepOutcome]
      · simp only [Option.isNone_none, Bool.true_and, hwd, hb, Bool.false_eq_true, ↓reduceIte,
          Option.isSome_none]
        cases (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;> rfl
  cases cs[s.ptr]? with
  | none => exact finish_eq
  | some c =>
      by_cases hd : c == '/' || c == '\\' || c == '?' || c == '#'
      · simp only [hd, ↓reduceIte]; exact finish_eq
      · simp [hd, FullStepOutcome.toStepOutcome]

private theorem stepPathStart_eq_full_none (cs : List Char) (s : URLMachineState) :
    (stepPathStartFull none cs s).toStepOutcome = stepPathStart cs s := by
  dsimp only [stepPathStartFull, stepPathStart]
  by_cases hsp : s.url.isSpecial
  · simp only [hsp, ↓reduceIte]
    cases cs[s.ptr]? with
    | none => rfl
    | some c => by_cases h1 : c = '/' <;> by_cases h2 : c = '\\' <;> simp [h1, h2, FullStepOutcome.toStepOutcome]
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
    cases cs[s.ptr]? with
    | none => simp [FullStepOutcome.toStepOutcome]
    | some c =>
        by_cases hq : c = '?' <;> by_cases hh : c = '#' <;> by_cases hs : c = '/' <;>
          simp [hq, hh, hs, FullStepOutcome.toStepOutcome]

private theorem stepPath_eq_full_none (cs : List Char) (s : URLMachineState) :
    (stepPathFull none cs s).toStepOutcome = stepPath cs s := by
  dsimp only [stepPathFull, stepPath]
  cases cs[s.ptr]? with
  | none => rfl
  | some c =>
      by_cases h1 : c = '/' <;> by_cases h2 : c = '?' <;> by_cases h3 : c = '#' <;>
        by_cases h4 : s.url.isSpecial <;> by_cases h5 : c = '\\' <;>
        simp [h1, h2, h3, h4, h5, FullStepOutcome.toStepOutcome]

private theorem stepQuery_eq_full_none (enc : QueryEncoder) (cs : List Char) (s : URLMachineState) :
    (stepQueryFull none enc cs s).toStepOutcome = stepQuery enc cs s := by
  dsimp only [stepQueryFull, stepQuery]
  cases cs[s.ptr]? with
  | none => rfl
  | some c => by_cases h : c = '#' <;> simp [h, FullStepOutcome.toStepOutcome]

private theorem toStepOutcome_toFull (u : URLRecord) (o : StepOutcome) :
    (o.toFull u).toStepOutcome = o := by
  cases o <;> rfl

theorem urlStep_eq_dispatch (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) :
    urlStep hostFn uts enc cs base s =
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
      | .fragment => stepFragment cs s := by
  rw [urlStep_eq_toStepOutcome, urlStepFull_eq_dispatch]
  cases s.state <;> simp only [
    stepSchemeStart_eq_full_none, stepScheme_eq_full_none,
    stepHost_eq_full_none, stepPort_eq_full_none, stepFileHost_eq_full_none,
    stepPathStart_eq_full_none, stepPath_eq_full_none, stepQuery_eq_full_none,
    toStepOutcome_toFull]

end URL.Proofs.ParserSteps

