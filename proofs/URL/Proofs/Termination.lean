import URL.Proofs.Eval
import URL.Proofs.StateInvariants

/-!
# Termination, Un-overridden Semantics, and Step Equivalence Proofs

Bridges the Bikeshed-compiled state machine in `URL.Generated`
(`basicURLParserFullWith_step_*`, `basicURLParserFullWith_dispatch`,
`basicURLParserFullWith`, `basicURLParserFull`) to clean algebraic step
functions (`*Clean`) and `basicURLParserLoop`, proves lexicographic termination
`urlStepClean_next_decreases`, and proves `basicURLParserFull_no_override`
equating `(basicURLParserFullWith ... none none).toParseOutcome` to
`basicURLParserWith` for every WHATWG `Encoding`.
-/

namespace URL

/-! ## Clean Algebraic Step Views (for `stateOverride = none`) -/

def stepSchemeStartClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if isASCIIAlpha ch then
        .next { s with buffer := s.buffer ++ [asciiLowerChar ch], state := .scheme, ptr := s.ptr + 1 }
      else
        .next { s with state := .noScheme }
  | none =>
      .next { s with state := .noScheme }

def stepSchemeClean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.' then
        .next { s with buffer := s.buffer ++ [asciiLowerChar ch], ptr := s.ptr + 1 }
      else if ch == ':' then
        let schemeStr := toASCIIStringOrEmpty (String.ofList s.buffer)
        let u1 := { s.url with scheme := schemeStr }
        if schemeStr.val == "file" then
          let hasSlashes := cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/'
          let errs1 :=
            if hasSlashes then s.errors
            else s.errors ++ [.specialSchemeMissingFollowingSolidus]
          .next { s with url := u1, buffer := [], state := .file, ptr := s.ptr + 1, errors := errs1 }
        else if u1.isSpecial then
          let nextState :=
            match base with
            | some b => if b.scheme == schemeStr then .specialRelativeOrAuthority else .specialAuthoritySlashes
            | none => .specialAuthoritySlashes
          .next { s with url := u1, buffer := [], state := nextState, ptr := s.ptr + 1 }
        else if cs[s.ptr + 1]? == some '/' then
          .next { s with url := u1, buffer := [], state := .pathOrAuthority, ptr := s.ptr + 2 }
        else
          .next { s with url := { u1 with path := .opaque Infra.ASCIIString.empty }, buffer := [], state := .opaquePath, ptr := s.ptr + 1 }
      else
        .next { s with buffer := [], state := .noScheme, ptr := 0 }
  | none =>
      .next { s with buffer := [], state := .noScheme, ptr := 0 }

def stepNoSchemeClean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match base with
  | none => .fail (s.errors ++ [.missingSchemeNonRelativeURL])
  | some b =>
      if b.opaquePath then
        match cs[s.ptr]? with
        | some '#' =>
            .next { s with
              url := { s.url with scheme := b.scheme, path := b.path, query := b.query, fragment := some Infra.ASCIIString.empty },
              state := .fragment,
              ptr := s.ptr + 1 }
        | _ => .fail (s.errors ++ [.missingSchemeNonRelativeURL])
      else if b.scheme.val != "file" then
        .next { s with state := .relative }
      else
        .next { s with state := .file }

def stepRelativeClean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match base with
  | none => .fail s.errors
  | some b =>
      let u1 := { s.url with scheme := b.scheme }
      match cs[s.ptr]? with
      | some '/' => .next { s with url := u1, state := .relativeSlash, ptr := s.ptr + 1 }
      | some '\\' =>
          if u1.isSpecial then
            .next { s with url := u1, state := .relativeSlash, ptr := s.ptr + 1, errors := s.errors ++ [.invalidReverseSolidus] }
          else
            let u2 := { u1 with
              username := b.username, password := b.password,
              host := b.host, port := b.port, path := b.path, query := b.query }
            .next { s with url := shortenPathModel { u2 with query := none }, state := .path }
      | some '?' =>
          let u2 := { u1 with
            username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path, query := some Infra.ASCIIString.empty }
          .next { s with url := u2, state := .query, ptr := s.ptr + 1 }
      | some '#' =>
          let u2 := { u1 with
            username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path, query := b.query, fragment := some Infra.ASCIIString.empty }
          .next { s with url := u2, state := .fragment, ptr := s.ptr + 1 }
      | some _ =>
          let u2 := { u1 with
            username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path, query := none }
          .next { s with url := shortenPathModel u2, state := .path }
      | none =>
          let u2 := { u1 with
            username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path, query := b.query }
          .done u2 s.errors

def stepRelativeSlashClean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match base with
  | none => .fail s.errors
  | some b =>
      match cs[s.ptr]? with
      | some '/' =>
          if s.url.isSpecial then
            .next { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 1 }
          else
            .next { s with state := .authority, ptr := s.ptr + 1 }
      | some '\\' =>
          if s.url.isSpecial then
            .next { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 1, errors := s.errors ++ [.invalidReverseSolidus] }
          else
            .next { s with
              url := { s.url with username := b.username, password := b.password, host := b.host, port := b.port },
              state := .path }
      | _ =>
          .next { s with
            url := { s.url with username := b.username, password := b.password, host := b.host, port := b.port },
            state := .path }

def stepAuthorityClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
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
  | some ch =>
      if ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') then
        if s.atSignSeen && s.buffer.isEmpty then
          .fail (s.errors ++ [.hostMissing])
        else
          .next { s with buffer := [], state := .host, ptr := s.ptr - s.buffer.length }
      else
        .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
  | none =>
      if s.atSignSeen && s.buffer.isEmpty then
        .fail (s.errors ++ [.hostMissing])
      else
        .next { s with buffer := [], state := .host, ptr := s.ptr - s.buffer.length }

def stepHostClean (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ':' =>
      if !s.insideBrackets then
        if s.buffer.isEmpty then
          .fail (s.errors ++ [.hostMissing])
        else
          let hRes := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
          let errs1 := s.errors ++ hRes.errors
          match hRes.value with
          | none => .fail errs1
          | some h =>
              .next { s with url := { s.url with host := some h }, buffer := [], state := .port, ptr := s.ptr + 1, errors := errs1 }
      else
        .next { s with buffer := s.buffer ++ [':'], ptr := s.ptr + 1 }
  | some ch =>
      if ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') then
        if s.url.isSpecial && s.buffer.isEmpty then
          .fail (s.errors ++ [.hostMissing])
        else
          let hRes := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
          let errs1 := s.errors ++ hRes.errors
          match hRes.value with
          | none => .fail errs1
          | some h =>
              .next { s with url := { s.url with host := some h }, buffer := [], state := .pathStart, errors := errs1 }
      else
        let inside' :=
          if ch == '[' then true
          else if ch == ']' then false
          else s.insideBrackets
        .next { s with buffer := s.buffer ++ [ch], insideBrackets := inside', ptr := s.ptr + 1 }
  | none =>
      if s.url.isSpecial && s.buffer.isEmpty then
        .fail (s.errors ++ [.hostMissing])
      else
        let hRes := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
        let errs1 := s.errors ++ hRes.errors
        match hRes.value with
        | none => .fail errs1
        | some h =>
            .next { s with url := { s.url with host := some h }, buffer := [], state := .pathStart, errors := errs1 }

def stepPortClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if isASCIIDigit ch then
        .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
      else if ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') then
        if s.buffer.isEmpty then
          .next { s with state := .pathStart }
        else
          match parsePortBuffer s.url.scheme s.buffer with
          | .error e => .fail (s.errors ++ [e])
          | .ok portVal =>
              .next { s with url := { s.url with port := portVal }, buffer := [], state := .pathStart }
      else
        .fail (s.errors ++ [.portInvalid])
  | none =>
      if s.buffer.isEmpty then
        .next { s with state := .pathStart }
      else
        match parsePortBuffer s.url.scheme s.buffer with
        | .error e => .fail (s.errors ++ [e])
        | .ok portVal =>
            .next { s with url := { s.url with port := portVal }, buffer := [], state := .pathStart }

theorem utf8PercentEncodeCharList_fragment_isASCII (ch : Char) :
    isASCIIString (String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet ch)) = true :=
  utf8PercentEncodeCharList_isASCII_of_superset (fun b h => by
    have hlt : b.toNat < 256 := b.toNat_lt
    have hvalid : Nat.isValidChar b.toNat := Or.inl (by omega)
    have hto : (Char.ofNat b.toNat).toNat = b.toNat := by
      simp [Char.ofNat, hvalid, Char.toNat, Char.ofNatAux]
    simp [inFragmentEncodeSet, inC0EncodeSet, hto, h]) ch

def stepFileClean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  let u1 := { s.url with scheme := asciiFile, host := some .empty }
  match cs[s.ptr]? with
  | some '/' =>
      .next { s with url := u1, state := .fileSlash, ptr := s.ptr + 1 }
  | some '\\' =>
      .next { s with url := u1, state := .fileSlash, ptr := s.ptr + 1, errors := s.errors ++ [.invalidReverseSolidus] }
  | c? =>
      match base with
      | some b =>
          if b.scheme.val == "file" then
            let u2 := { u1 with host := b.host, path := b.path, query := b.query }
            match c? with
            | some '?' =>
                .next { s with url := { u2 with query := some Infra.ASCIIString.empty }, state := .query, ptr := s.ptr + 1 }
            | some '#' =>
                .next { s with url := { u2 with fragment := some Infra.ASCIIString.empty }, state := .fragment, ptr := s.ptr + 1 }
            | some _ =>
                let u3 := { u2 with query := none }
                if !(startsWithWindowsDriveLetterList (cs.drop s.ptr)) then
                  .next { s with url := shortenPathModel u3, state := .path }
                else
                  .next { s with url := { u3 with path := .list [] }, state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetter] }
            | none => .done u2 s.errors
          else
            .next { s with url := u1, state := .path }
      | none =>
          .next { s with url := u1, state := .path }

def stepFileSlashClean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '/' =>
      .next { s with state := .fileHost, ptr := s.ptr + 1 }
  | some '\\' =>
      .next { s with state := .fileHost, ptr := s.ptr + 1, errors := s.errors ++ [.invalidReverseSolidus] }
  | _ =>
      let u1 :=
        match base with
        | some b =>
            if b.scheme.val == "file" then
              let uBase := { s.url with host := b.host }
              if !(startsWithWindowsDriveLetterList (cs.drop s.ptr)) then
                match b.path with
                | .list (p0 :: _) =>
                    if isNormalizedWindowsDriveLetter p0.val then
                      { uBase with path := appendPathSegment uBase.path p0 }
                    else uBase
                | _ => uBase
              else uBase
            else s.url
        | none => s.url
      .next { s with url := u1, state := .path }

def stepFileHostClean (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if ch == '/' || ch == '\\' || ch == '?' || ch == '#' then
        if isWindowsDriveLetter (String.ofList s.buffer) then
          .next { s with state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
        else if s.buffer.isEmpty then
          .next { s with url := { s.url with host := some .empty }, state := .pathStart }
        else
          let hRes := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
          let errs1 := s.errors ++ hRes.errors
          match hRes.value with
          | none => .fail errs1
          | some h =>
              let h' := match h with | .domain d => if d.val.val == "localhost" then .empty else .domain d | _ => h
              .next { s with url := { s.url with host := some h' }, buffer := [], state := .pathStart, errors := errs1 }
      else
        .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
  | none =>
      if isWindowsDriveLetter (String.ofList s.buffer) then
        .next { s with state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
      else if s.buffer.isEmpty then
        .next { s with url := { s.url with host := some .empty }, state := .pathStart }
      else
        let hRes := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
        let errs1 := s.errors ++ hRes.errors
        match hRes.value with
        | none => .fail errs1
        | some h =>
            let h' := match h with | .domain d => if d.val.val == "localhost" then .empty else .domain d | _ => h
            .next { s with url := { s.url with host := some h' }, buffer := [], state := .pathStart, errors := errs1 }

def stepPathStartClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  if s.url.isSpecial then
    match cs[s.ptr]? with
    | some '/' => .next { s with state := .path, ptr := s.ptr + 1 }
    | some '\\' => .next { s with state := .path, ptr := s.ptr + 1, errors := s.errors ++ [.invalidReverseSolidus] }
    | _ => .next { s with state := .path }
  else
    match cs[s.ptr]? with
    | some '?' => .next { s with url := { s.url with query := some Infra.ASCIIString.empty }, state := .query, ptr := s.ptr + 1 }
    | some '#' => .next { s with url := { s.url with fragment := some Infra.ASCIIString.empty }, state := .fragment, ptr := s.ptr + 1 }
    | some '/' => .next { s with state := .path, ptr := s.ptr + 1 }
    | some _ => .next { s with state := .path }
    | none => .done s.url s.errors

def stepPathClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') then
        let (u1, segErrs) := applyPathSegment s.url s.buffer (some ch)
        let errs1 := s.errors ++ segErrs
        if ch == '?' then
          .next { s with url := { u1 with query := some Infra.ASCIIString.empty }, buffer := [], state := .query, ptr := s.ptr + 1, errors := errs1 }
        else if ch == '#' then
          .next { s with url := { u1 with fragment := some Infra.ASCIIString.empty }, buffer := [], state := .fragment, ptr := s.ptr + 1, errors := errs1 }
        else
          .next { s with url := u1, buffer := [], ptr := s.ptr + 1, errors := errs1 }
      else
        let uErrs := validateURLUnitAt cs s.ptr ch
        let encCh := utf8PercentEncodeCharList inPathEncodeSet ch
        .next { s with buffer := s.buffer ++ encCh, ptr := s.ptr + 1, errors := s.errors ++ uErrs }
  | none =>
      let (u1, segErrs) := applyPathSegment s.url s.buffer none
      .done u1 (s.errors ++ segErrs)

def stepOpaquePathClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '?' =>
      .next { s with url := { s.url with query := some Infra.ASCIIString.empty }, state := .query, ptr := s.ptr + 1 }
  | some '#' =>
      .next { s with url := { s.url with fragment := some Infra.ASCIIString.empty }, state := .fragment, ptr := s.ptr + 1 }
  | some ' ' =>
      let nextDelim := cs[s.ptr + 1]? == some '?' || cs[s.ptr + 1]? == some '#'
      let piece : Infra.ASCIIString := if nextDelim then ⟨"%20", by decide⟩ else ⟨" ", by decide⟩
      .next { s with url := { s.url with path := appendOpaquePath s.url.path piece }, ptr := s.ptr + 1, errors := s.errors ++ [.invalidURLUnit] }
  | some ch =>
      let uErrs := validateURLUnitAt cs s.ptr ch
      let piece : Infra.ASCIIString := ⟨String.ofList (utf8PercentEncodeCharList inC0EncodeSet ch), utf8PercentEncodeCharList_c0_isASCII ch⟩
      .next { s with url := { s.url with path := appendOpaquePath s.url.path piece }, ptr := s.ptr + 1, errors := s.errors ++ uErrs }
  | none =>
      .done s.url s.errors

def stepQueryClean (enc : QueryEncoder) (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '#' =>
      let encoded := encodeQueryForSchemeRaw enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD Infra.ASCIIString.empty ++ encoded), fragment := some Infra.ASCIIString.empty }
      .next { s with url := u1, buffer := [], state := .fragment, ptr := s.ptr + 1 }
  | some ch =>
      let uErrs := validateURLUnitAt cs s.ptr ch
      .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1, errors := s.errors ++ uErrs }
  | none =>
      let encoded := encodeQueryForSchemeRaw enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD Infra.ASCIIString.empty ++ encoded) }
      .done u1 s.errors

def stepFragmentClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      let uErrs := validateURLUnitAt cs s.ptr ch
      let piece : Infra.ASCIIString := ⟨String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet ch), utf8PercentEncodeCharList_fragment_isASCII ch⟩
      .next { s with url := { s.url with fragment := some (s.url.fragment.getD Infra.ASCIIString.empty ++ piece) }, ptr := s.ptr + 1, errors := s.errors ++ uErrs }
  | none =>
      .done s.url s.errors

def stepSpecialRelativeOrAuthorityClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if ch == '/' && cs[s.ptr + 1]? == some '/' then
        .next { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 2 }
      else
        .next { s with state := .relative, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }
  | none =>
      .next { s with state := .relative, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }

def stepPathOrAuthorityClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if ch == '/' then
        .next { s with state := .authority, ptr := s.ptr + 1 }
      else
        .next { s with state := .path }
  | none =>
      .next { s with state := .path }

def stepSpecialAuthoritySlashesClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if ch == '/' && cs[s.ptr + 1]? == some '/' then
        .next { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 2 }
      else
        .next { s with state := .specialAuthorityIgnoreSlashes, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }
  | none =>
      .next { s with state := .specialAuthorityIgnoreSlashes, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }

def stepSpecialAuthorityIgnoreSlashesClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if ch != '/' && ch != '\\' then
        .next { s with state := .authority }
      else
        .next { s with ptr := s.ptr + 1, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }
  | none =>
      .next { s with state := .authority }

def urlStepClean (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) : StepOutcome :=
  match s.state with
  | .schemeStart => stepSchemeStartClean cs s
  | .scheme => stepSchemeClean cs base s
  | .noScheme => stepNoSchemeClean cs base s
  | .specialRelativeOrAuthority => stepSpecialRelativeOrAuthorityClean cs s
  | .pathOrAuthority => stepPathOrAuthorityClean cs s
  | .relative => stepRelativeClean cs base s
  | .relativeSlash => stepRelativeSlashClean cs base s
  | .specialAuthoritySlashes => stepSpecialAuthoritySlashesClean cs s
  | .specialAuthorityIgnoreSlashes => stepSpecialAuthorityIgnoreSlashesClean cs s
  | .authority => stepAuthorityClean cs s
  | .host | .hostname => stepHostClean hostFn uts cs s
  | .port => stepPortClean cs s
  | .file => stepFileClean cs base s
  | .fileSlash => stepFileSlashClean cs base s
  | .fileHost => stepFileHostClean hostFn uts cs s
  | .pathStart => stepPathStartClean cs s
  | .path => stepPathClean cs s
  | .opaquePath => stepOpaquePathClean cs s
  | .query => stepQueryClean enc cs s
  | .fragment => stepFragmentClean cs s

/-! ## StepM Execution Bridge (`URL.Generated` = `*Clean`) -/

/-- Converts clean machine state plus active `Encoding` into compiled `URLStepState`. -/
abbrev toStepState (actualEnc : Encoding.Encoding) (cs : List Char) (s : URLMachineState) : URLStepState :=
  { state := s.state
    env :=
      { encoding := actualEnc
        url := s.url
        buffer := String.ofList s.buffer
        atSignSeen := s.atSignSeen
        insideBrackets := s.insideBrackets
        passwordTokenSeen := s.passwordTokenSeen }
    input := cs
    pointer := (s.ptr : Int)
    errors := s.errors }

/-- Tracks how `env.encoding` evolves relative to the output encoding `enc0` (only overridden
    to UTF-8 inside `.query`/`.fragment` for non-special or `ws`/`wss` URLs). -/
def encodingMatches (enc0 : Encoding.Encoding) (s : URLMachineState) (actualEnc : Encoding.Encoding) : Prop :=
  actualEnc = enc0 ∨
    (actualEnc = .utf8 ∧ s.state ∈ [URLParserState.query, .fragment] ∧
      (!s.url.isSpecial || s.url.scheme.val == "ws" || s.url.scheme.val == "wss") = true)

def stepRunMatchesClean (enc0 : Encoding.Encoding) (cs : List Char)
    (res : Except Bikeshed2Lean.StepExit Unit × URLStepState) (out : StepOutcome) : Prop :=
  match res, out with
  | (.error .done, s'), .done u errs => s'.env.url = u ∧ s'.errors = errs
  | (.error .fail, s'), .fail errs => s'.errors = errs
  | (.ok (), s'), .done u errs =>
      s'.pointer ≥ (cs.length : Int) ∧ s'.input = cs ∧ s'.env.url = u ∧ s'.errors = errs
  | (.ok (), s'), .next m' =>
      s'.pointer < (cs.length : Int) ∧
        ∃ actualEnc', encodingMatches enc0 m' actualEnc' ∧
          { s' with pointer := s'.pointer + 1 } = toStepState actualEnc' cs m'
  | _, _ => False

private abbrev URLStepM := Bikeshed2Lean.StepM URLParserState ValidationError URLParserEnv

private theorem run_bind_getMachineState {α : Type} (f : URLStepState → URLStepM α) (s : URLStepState) :
    (Bikeshed2Lean.getMachineState >>= f).run.run s = (f s).run.run s := rfl

private theorem run_bind_getState {α : Type} (f : URLParserState → URLStepM α) (s : URLStepState) :
    (Bikeshed2Lean.getState >>= f).run.run s = (f s.state).run.run s := rfl

private theorem run_bind_getEnv {α : Type} (f : URLParserEnv → URLStepM α) (s : URLStepState) :
    (Bikeshed2Lean.getEnv >>= f).run.run s = (f s.env).run.run s := rfl

private theorem run_bind_setState {α : Type} (st : URLParserState) (f : Unit → URLStepM α) (s : URLStepState) :
    (Bikeshed2Lean.setState st >>= f).run.run s = (f ()).run.run { s with state := st } := rfl

private theorem run_setState (st : URLParserState) (s : URLStepState) :
    (Bikeshed2Lean.setState st : URLStepM Unit).run.run s = (.ok (), { s with state := st }) := rfl

private theorem run_bind_setEnv {α : Type} (e : URLParserEnv)
    (f : Unit → URLStepM α) (s : URLStepState) :
    (Bikeshed2Lean.setEnv e >>= f).run.run s = (f ()).run.run { s with env := e } := rfl

private theorem run_setEnv (e : URLParserEnv) (s : URLStepState) :
    (Bikeshed2Lean.setEnv e : URLStepM Unit).run.run s = (.ok (), { s with env := e }) := rfl

private theorem run_bind_modifyEnv {α : Type} (g : URLParserEnv → URLParserEnv)
    (f : Unit → URLStepM α) (s : URLStepState) :
    (Bikeshed2Lean.modifyEnv g >>= f).run.run s = (f ()).run.run { s with env := g s.env } := rfl

private theorem run_modifyEnv (g : URLParserEnv → URLParserEnv) (s : URLStepState) :
    (Bikeshed2Lean.modifyEnv g : URLStepM Unit).run.run s = (.ok (), { s with env := g s.env }) := rfl

private theorem run_bind_currentChar {α : Type} (f : Option Char → URLStepM α) (s : URLStepState) :
    (Bikeshed2Lean.currentChar >>= f).run.run s =
      (f (if s.pointer < 0 then none else s.input[s.pointer.toNat]?)).run.run s := by
  by_cases h : s.pointer < 0 <;>
    simp [Bikeshed2Lean.currentChar, Bikeshed2Lean.MonadParse.getParseState, Bind.bind,
      ExceptT.bind, ExceptT.bindCont, StateT.bind, Pure.pure, ExceptT.pure, StateT.pure,
      get, getThe, StateT.get, MonadState.get, MonadStateOf.get, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map, ExceptT.run, StateT.run,
      ExceptT.mk, h]

private theorem run_bind_currentChar_none {α : Type} {cs : List Char} {ptr : Nat}
    (h0 : cs[ptr]? = none) (f : Option Char → URLStepM α) (s : URLStepState)
    (hin : s.input = cs) (hp : s.pointer = (ptr : Int)) :
    (Bikeshed2Lean.currentChar >>= f).run.run s = (f none).run.run s := by
  rw [run_bind_currentChar, hin, hp]
  have hnn : ¬((ptr : Int) < 0) := by omega
  have htn : (ptr : Int).toNat = ptr := rfl
  simp only [hnn, htn, ↓reduceIte, h0]

private theorem run_bind_currentChar_some {α : Type} {cs : List Char} {ptr : Nat} {ch : Char}
    (h0 : cs[ptr]? = some ch) (f : Option Char → URLStepM α) (s : URLStepState)
    (hin : s.input = cs) (hp : s.pointer = (ptr : Int)) :
    (Bikeshed2Lean.currentChar >>= f).run.run s = (f (some ch)).run.run s := by
  rw [run_bind_currentChar, hin, hp]
  have hnn : ¬((ptr : Int) < 0) := by omega
  have htn : (ptr : Int).toNat = ptr := rfl
  simp only [hnn, htn, ↓reduceIte, h0]

private theorem run_bind_remaining {α : Type} (f : List Char → URLStepM α) (s : URLStepState) :
    (Bikeshed2Lean.remaining >>= f).run.run s =
      (f (if s.pointer < 0 then s.input else s.input.drop (s.pointer.toNat + 1))).run.run s := by
  by_cases h : s.pointer < 0 <;>
    simp [Bikeshed2Lean.remaining, Bikeshed2Lean.MonadParse.getParseState, Bind.bind,
      ExceptT.bind, ExceptT.bindCont, StateT.bind, Pure.pure, ExceptT.pure, StateT.pure,
      get, getThe, StateT.get, MonadState.get, MonadStateOf.get, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, ExceptT.lift, Functor.map, StateT.map, ExceptT.run, StateT.run,
      ExceptT.mk, h]

private theorem run_bind_remaining_nat {α : Type} {cs : List Char} {ptr : Nat}
    (f : List Char → URLStepM α) (s : URLStepState)
    (hin : s.input = cs) (hp : s.pointer = (ptr : Int)) :
    (Bikeshed2Lean.remaining >>= f).run.run s = (f (cs.drop (ptr + 1))).run.run s := by
  rw [run_bind_remaining, hin, hp]
  have hnn : ¬((ptr : Int) < 0) := by omega
  have htn : (ptr : Int).toNat = ptr := rfl
  simp only [hnn, htn, ↓reduceIte]

private theorem run_bind_increasePointer {α : Type} (n : Nat) (f : Unit → URLStepM α) (s : URLStepState) :
    ((Bikeshed2Lean.increasePointer n : URLStepM Unit) >>= f).run.run s =
      (f ()).run.run { s with pointer := s.pointer + (n : Int) } := rfl

private theorem run_increasePointer (n : Nat) (s : URLStepState) :
    (Bikeshed2Lean.increasePointer n : URLStepM Unit).run.run s =
      (.ok (), { s with pointer := s.pointer + (n : Int) }) := rfl

private theorem run_bind_decreasePointer {α : Type} (n : Nat) (f : Unit → URLStepM α) (s : URLStepState) :
    ((Bikeshed2Lean.decreasePointer n : URLStepM Unit) >>= f).run.run s =
      (f ()).run.run { s with pointer := s.pointer - (n : Int) } := rfl

private theorem run_decreasePointer (n : Nat) (s : URLStepState) :
    (Bikeshed2Lean.decreasePointer n : URLStepM Unit).run.run s =
      (.ok (), { s with pointer := s.pointer - (n : Int) }) := rfl

private theorem run_bind_startOver {α : Type} (f : Unit → URLStepM α) (s : URLStepState) :
    ((Bikeshed2Lean.startOver : URLStepM Unit) >>= f).run.run s =
      (f ()).run.run { s with pointer := -1 } := rfl

private theorem run_startOver (s : URLStepState) :
    (Bikeshed2Lean.startOver : URLStepM Unit).run.run s = (.ok (), { s with pointer := -1 }) := rfl

private theorem run_bind_recordError {α : Type} (e : ValidationError) (f : Unit → URLStepM α) (s : URLStepState) :
    (Bikeshed2Lean.MonadParse.recordError e >>= f).run.run s =
      (f ()).run.run { s with errors := s.errors ++ [e] } := rfl

private theorem run_recordError (e : ValidationError) (s : URLStepState) :
    (Bikeshed2Lean.MonadParse.recordError e : URLStepM Unit).run.run s =
      (.ok (), { s with errors := s.errors ++ [e] }) := rfl

private theorem run_bind_recordErrors {α : Type} (es : List ValidationError)
    (f : Unit → URLStepM α) (s : URLStepState) :
    (Bikeshed2Lean.recordErrors es >>= f).run.run s =
      (f ()).run.run { s with errors := s.errors ++ es } := rfl

private theorem run_recordErrors (es : List ValidationError) (s : URLStepState) :
    (Bikeshed2Lean.recordErrors es : URLStepM Unit).run.run s =
      (.ok (), { s with errors := s.errors ++ es }) := rfl

private theorem run_finish (s : URLStepState) :
    (Bikeshed2Lean.finish : URLStepM Unit).run.run s = (.error .done, s) := rfl

private theorem run_fail (s : URLStepState) :
    (Bikeshed2Lean.MonadParse.fail : URLStepM Unit).run.run s = (.error .fail, s) := rfl

private theorem run_bind_fail {α β : Type} (f : α → URLStepM β) (s : URLStepState) :
    ((Bikeshed2Lean.MonadParse.fail : URLStepM α) >>= f).run.run s = (.error .fail, s) := rfl

private theorem run_pure_val {α : Type} (a : α) (s : URLStepState) :
    (pure a : URLStepM α).run.run s = (.ok a, s) := rfl

private theorem run_pure (s : URLStepState) :
    (pure () : URLStepM Unit).run.run s = (.ok (), s) := rfl

private theorem run_bind_pure {α β : Type} (a : α) (f : α → URLStepM β) (s : URLStepState) :
    ((pure a : URLStepM α) >>= f).run.run s = (f a).run.run s := rfl

private theorem run_bind_ite {α β : Type} (c : Prop) [Decidable c]
    (t e : URLStepM α) (f : α → URLStepM β) (s : URLStepState) :
    (((if c then t else e) >>= f) : URLStepM β).run.run s =
      if c then (t >>= f).run.run s else (e >>= f).run.run s := by
  split <;> rfl

private theorem stepM_run_bind {α β : Type} (m : URLStepM α) (f : α → URLStepM β) (s : URLStepState) :
    (m >>= f).run.run s =
      match m.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  change (ExceptT.run (ExceptT.bind m f)).run s = _
  simp only [ExceptT.bind, ExceptT.run_mk, StateT.run_bind]
  cases hm : m.run.run s with
  | mk r s' =>
      change StateT.run (ExceptT.bindCont f (m.run.run s).1) (m.run.run s).2 = _
      rw [hm]
      cases r <;> rfl

private theorem run_bind_dite {α β : Type} (c : Prop) [Decidable c]
    (t : c → URLStepM α) (e : ¬c → URLStepM α) (f : α → URLStepM β) (s : URLStepState) :
    (((if h : c then t h else e h) >>= f) : URLStepM β).run.run s =
      if h : c then (t h >>= f).run.run s else (e h >>= f).run.run s := by
  split <;> rfl

private theorem stepM_run_dite {α : Type} (c : Prop) [Decidable c]
    (t : c → URLStepM α) (e : ¬c → URLStepM α) (s : URLStepState) :
    ((if h : c then t h else e h) : URLStepM α).run.run s =
      if h : c then (t h).run.run s else (e h).run.run s := by
  split <;> rfl

private theorem appendOption_ascii_eq (opt : Option Infra.ASCIIString) (s : Infra.ASCIIString) :
    Bikeshed2Lean.appendOption opt s = some (opt.getD Infra.ASCIIString.empty ++ s) := by
  cases opt with
  | none =>
      exact congrArg some (Infra.ASCIIString.ext (by simp [Infra.ASCIIString.empty]))
  | some a => rfl

private theorem stepM_run_ite {α : Type} (c : Prop) [Decidable c]
    (t e : URLStepM α) (s : URLStepState) :
    ((if c then t else e) : URLStepM α).run.run s =
      if c then t.run.run s else e.run.run s := by
  split <;> rfl

private theorem option_none_beq_some (c : Char) : ((none : Option Char) == some c) = false := rfl
private theorem option_none_bne_some (c : Char) : ((none : Option Char) != some c) = true := rfl
private theorem option_some_beq_some (a b : Char) : ((some a : Option Char) == some b) = (a == b) := rfl
private theorem option_some_bne_some (a b : Char) : ((some a : Option Char) != some b) = (a != b) := rfl

private theorem bool_beq_true (b : Bool) : (b == true) = b := by cases b <;> rfl
private theorem bool_beq_false (b : Bool) : (b == false) = !b := by cases b <;> rfl
private theorem bool_true_beq (b : Bool) : (true == b) = b := by cases b <;> rfl
private theorem bool_false_beq (b : Bool) : (false == b) = !b := by cases b <;> rfl
private theorem bool_bne_true (b : Bool) : (b != true) = !b := by cases b <;> rfl
private theorem bool_bne_false (b : Bool) : (b != false) = b := by cases b <;> rfl

private theorem char_slash_beq_bslash : ('/' == '\\') = false := rfl
private theorem char_bslash_beq_slash : ('\\' == '/') = false := rfl
private theorem char_q_beq_slash : ('?' == '/') = false := rfl
private theorem char_q_beq_bslash : ('?' == '\\') = false := rfl
private theorem char_hash_beq_slash : ('#' == '/') = false := rfl
private theorem char_hash_beq_bslash : ('#' == '\\') = false := rfl
private theorem char_hash_beq_q : ('#' == '?') = false := rfl
private theorem char_q_beq_hash : ('?' == '#') = false := rfl
private theorem char_space_beq_q : (' ' == '?') = false := rfl
private theorem char_space_beq_hash : (' ' == '#') = false := rfl
private theorem char_colon_beq_lbrack : (':' == '[') = false := rfl
private theorem char_colon_beq_rbrack : (':' == ']') = false := rfl
private theorem char_lbrack_beq_rbrack : ('[' == ']') = false := rfl
private theorem char_rbrack_beq_lbrack : (']' == '[') = false := rfl
private theorem char_slash_bne_bslash : ('/' != '\\') = true := rfl
private theorem char_bslash_bne_slash : ('\\' != '/') = true := rfl
private theorem char_q_bne_slash : ('?' != '/') = true := rfl
private theorem char_hash_bne_slash : ('#' != '/') = true := rfl
private theorem char_slash_beq_q : ('/' == '?') = false := rfl
private theorem char_slash_beq_hash : ('/' == '#') = false := rfl
private theorem char_bslash_beq_q : ('\\' == '?') = false := rfl
private theorem char_bslash_beq_hash : ('\\' == '#') = false := rfl
private theorem char_colon_beq_slash : (':' == '/') = false := rfl
private theorem char_colon_beq_bslash : (':' == '\\') = false := rfl
private theorem char_colon_beq_q : (':' == '?') = false := rfl
private theorem char_colon_beq_hash : (':' == '#') = false := rfl

private theorem int_ofNat_not_neg (n : Nat) : ¬((n : Int) < 0) := by omega

private theorem int_ofNat_toNat (n : Nat) : (n : Int).toNat = n := rfl

private theorem getElem?_none_ge {α : Type} {xs : List α} {i : Nat}
    (h : xs[i]? = none) : xs.length ≤ i :=
  List.getElem?_eq_none_iff.mp h

private theorem getElem?_some_lt' {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp h).1

private theorem string_push_ofList (cs : List Char) (c : Char) :
    (String.ofList cs).push c = String.ofList (cs ++ [c]) := by
  apply String.ext
  simp

private theorem string_append_ofList (a b : List Char) :
    String.ofList a ++ String.ofList b = String.ofList (a ++ b) := by
  apply String.ext
  simp

private theorem string_ofList_beq_empty (cs : List Char) :
    (String.ofList cs == "") = cs.isEmpty := by
  cases cs with
  | nil => rfl
  | cons c rest => simp

private theorem string_ofList_bne_empty (cs : List Char) :
    (String.ofList cs != "") = !cs.isEmpty := by
  simp [bne, string_ofList_beq_empty]

private theorem stringCodePointLength_ofList (cs : List Char) :
    Infra.stringCodePointLength (String.ofList cs) = cs.length := by
  simp [Infra.stringCodePointLength]

private theorem head?_drop_eq {α : Type} (xs : List α) (n : Nat) :
    (xs.drop n).head? = xs[n]? := by
  induction xs generalizing n with
  | nil => simp
  | cons x rest ih =>
      cases n with
      | zero => rfl
      | succ m => simp [ih m]

private theorem isPrefixOf_slashes_eq (cs : List Char) (ptr : Nat) :
    ((("//" : String).toList).isPrefixOf (cs.drop (ptr + 1))) =
      (cs[ptr + 1]? == some '/' && cs[ptr + 2]? == some '/') := by
  have h1 : (cs.drop (ptr + 1))[0]? = cs[ptr + 1]? := by simp
  have h2 : (cs.drop (ptr + 1))[1]? = cs[ptr + 2]? := by simp [Nat.add_assoc]
  have hss : ("//" : String).toList = ['/', '/'] := rfl
  rw [← h1, ← h2, hss]
  cases cs.drop (ptr + 1) with
  | nil => rfl
  | cons a rest =>
      cases rest with
      | nil => simp [List.isPrefixOf]
      | cons b _ =>
          simp only [List.isPrefixOf]
          have hba : ('/' == a) = (a == '/') := by
            by_cases h : a = '/'
            · subst h; rfl
            · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
          have hbb : ('/' == b) = (b == '/') := by
            by_cases h : b = '/'
            · subst h; rfl
            · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
          simp [hba, hbb]

private theorem startsWithTwo_drop_eq (cs : List Char) (ptr : Nat) :
    Bikeshed2Lean.startsWithTwo Infra.isASCIIHexDigit (cs.drop (ptr + 1)) =
      hasTwoHexAfter cs ptr := by
  unfold hasTwoHexAfter
  have h1 : (cs.drop (ptr + 1))[0]? = cs[ptr + 1]? := by simp
  have h2 : (cs.drop (ptr + 1))[1]? = cs[ptr + 2]? := by simp [Nat.add_assoc]
  rw [← h1, ← h2]
  cases cs.drop (ptr + 1) with
  | nil => rfl
  | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b _ => rfl

private theorem forEachLoop_range'_push (cs : List Char) (start len : Nat) (acc : String)
    (hle : start + len ≤ cs.length) :
    @Bikeshed2Lean.forEachLoop Nat String String (List.range' start len)
      (fun i result_1 => Bikeshed2Lean.LoopStep.next (result_1.push cs[i]!)) acc =
      .ok (String.ofList (acc.toList ++ (cs.drop start).take len)) := by
  induction len generalizing start acc with
  | zero =>
      simp [Bikeshed2Lean.forEachLoop, String.ofList_toList]
  | succ m ih =>
      simp only [List.range'_succ, Bikeshed2Lean.forEachLoop]
      have hlt : start < cs.length := by omega
      have hget : cs[start]! = cs[start] := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
      rw [hget, ih (start + 1) (acc.push cs[start]) (by omega)]
      congr 1
      have hdrop : cs.drop start = cs[start] :: cs.drop (start + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
      rw [hdrop, List.take_succ_cons]
      simp [List.append_assoc]

private theorem codePointSubstringToEnd_ofList (cs : List Char) (ptr : Nat) (h : ptr ≤ cs.length) :
    Infra.codePointSubstringToEnd ptr (String.ofList cs) = String.ofList (cs.drop ptr) := by
  unfold Infra.codePointSubstringToEnd Infra.codePointSubstringByPositions
    Infra.codePointSubstring Infra.rangeExclusive
  simp only [stringCodePointLength_ofList, Bikeshed2Lean.StringLike.toChars_string,
    Bikeshed2Lean.StringLike.push_string, Bikeshed2Lean.StringLike.empty_string,
    String.toList_ofList]
  by_cases hlt : ptr < cs.length
  · have hlt' : ptr < ptr + (cs.length - ptr) := by omega
    have hsub : ptr + (cs.length - ptr) - ptr = cs.length - ptr := by omega
    simp only [hlt', ↓reduceIte, hsub]
    rw [forEachLoop_range'_push cs ptr (cs.length - ptr) "" (by omega)]
    have htake : (cs.drop ptr).take (cs.length - ptr) = cs.drop ptr := by
      rw [List.take_of_length_le (by simp)]
    simp [htake]
  · have heq : ptr = cs.length := by omega
    subst heq
    simp [Bikeshed2Lean.forEachLoop]

private theorem replaceAt_drive_eq (buf : List Char) (h : isWindowsDriveLetter (String.ofList buf) = true) :
    String.ofList (Bikeshed2Lean.replaceAt buf 1 ':') = normalizeWindowsDriveLetter (String.ofList buf) := by
  unfold isWindowsDriveLetter at h
  simp only [String.toList_ofList, Bool.and_eq_true, beq_iff_eq] at h
  have hlen : buf.length = 2 := h.1
  match buf with
  | [c1, c2] =>
      simp [Bikeshed2Lean.replaceAt, normalizeWindowsDriveLetter]
  | [] => simp at hlen
  | [_] => simp at hlen
  | _ :: _ :: _ :: _ => simp at hlen

private theorem urlPath_shortenPath_non_opaque {u : URLRecord} (h : u.opaquePath = false) :
    (shortenPathModel u).opaquePath = false := by
  unfold shortenPathModel
  cases hp : u.path with
  | «opaque» _ => simp [URLRecord.opaquePath, hp] at h
  | list _ =>
      dsimp only
      split
      · exact h
      · rfl

private theorem appendPathSegment_non_opaque {p : URLPath} (h : p.isOpaque = false) (seg : Infra.ASCIIString) :
    (appendPathSegment p seg).isOpaque = false := by
  cases p with
  | «opaque» _ => simp [URLPath.isOpaque] at h
  | list _ => rfl

private theorem applyPathSegment_non_opaque {u : URLRecord} (h : u.opaquePath = false)
    (buf : List Char) (c : Option Char) :
    (applyPathSegment u buf c).1.opaquePath = false := by
  unfold applyPathSegment
  dsimp only
  split
  · split
    · exact appendPathSegment_non_opaque (urlPath_shortenPath_non_opaque h) Infra.ASCIIString.empty
    · exact urlPath_shortenPath_non_opaque h
  · split
    · exact appendPathSegment_non_opaque h Infra.ASCIIString.empty
    · split
      · exact appendPathSegment_non_opaque h _
      · exact h

private abbrev localhostDomain : Domain := ⟨⟨"localhost", by decide⟩, by decide⟩

private theorem host_beq_localhost (h : Host) :
    (h == (localhostDomain : Host)) =
      match h with
      | .domain d => d.val.val == "localhost"
      | _ => false := by
  cases h with
  | domain d =>
      rcases d with ⟨⟨sv, hva⟩, hne⟩
      by_cases hv : sv = "localhost"
      · subst hv
        change (Host.domain ⟨⟨"localhost", hva⟩, hne⟩ == Host.domain ⟨⟨"localhost", _⟩, _⟩) = true
        simp
      · have hneH : Host.domain ⟨⟨sv, hva⟩, hne⟩ ≠ (localhostDomain : Host) := by
          intro hEq
          have h1 := Host.domain.inj hEq
          have h2 := congrArg (fun x : Domain => x.val.val) h1
          exact hv h2
        simp [beq_false_of_ne hneH, beq_false_of_ne hv]
  | ipv4 _ => rfl
  | ipv6 _ => rfl
  | «opaque» _ => rfl
  | empty => rfl

private theorem forEachStepM_userinfo_eq (raw : List Char) (st : URLStepState) :
    (Bikeshed2Lean.forEachStepM raw (fun codePoint => do
      let env ← Bikeshed2Lean.getEnv
      if (codePoint == ':' && !env.passwordTokenSeen) = true then do
        Bikeshed2Lean.modifyEnv fun env =>
          { encoding := env.encoding, url := env.url, buffer := env.buffer, atSignSeen := env.atSignSeen,
            insideBrackets := env.insideBrackets, passwordTokenSeen := true }
        pure (Bikeshed2Lean.LoopStep.next ())
      else do
        let encodedCodePoints ← pure (utf8PercentEncodeScalar codePoint PercentEncodeSet.userinfo)
        if env.passwordTokenSeen = true then do
          Bikeshed2Lean.modifyEnv fun env =>
            { encoding := env.encoding,
              url :=
                { scheme := env.url.scheme, username := env.url.username,
                  password := ⟨env.url.password.val ++ encodedCodePoints.val, by
                    have _h1 := env.url.password.valid; have _h2 := encodedCodePoints.valid
                    simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
                      String.toList_append, List.all_append, Bool.and_eq_true] at _h1 _h2 ⊢
                    exact ⟨_h1, _h2⟩⟩,
                  host := env.url.host, port := env.url.port, path := env.url.path, query := env.url.query,
                  fragment := env.url.fragment },
              buffer := env.buffer, atSignSeen := env.atSignSeen, insideBrackets := env.insideBrackets,
              passwordTokenSeen := env.passwordTokenSeen }
          pure (Bikeshed2Lean.LoopStep.next ())
        else do
          Bikeshed2Lean.modifyEnv fun env =>
            { encoding := env.encoding,
              url :=
                { scheme := env.url.scheme,
                  username := ⟨env.url.username.val ++ encodedCodePoints.val, by
                    have _h1 := env.url.username.valid; have _h2 := encodedCodePoints.valid
                    simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
                      String.toList_append, List.all_append, Bool.and_eq_true] at _h1 _h2 ⊢
                    exact ⟨_h1, _h2⟩⟩,
                  password := env.url.password, host := env.url.host, port := env.url.port,
                  path := env.url.path, query := env.url.query, fragment := env.url.fragment },
              buffer := env.buffer, atSignSeen := env.atSignSeen, insideBrackets := env.insideBrackets,
              passwordTokenSeen := env.passwordTokenSeen }
          pure (Bikeshed2Lean.LoopStep.next ())
    ) : URLStepM Unit).run.run st =
      let res : Bool × Infra.ASCIIString × Infra.ASCIIString := raw.foldl
        (fun (p : Bool × Infra.ASCIIString × Infra.ASCIIString) (cp : Char) =>
          if cp == ':' && !p.1 then (true, p.2.1, p.2.2)
          else
            let enc : Infra.ASCIIString :=
              ⟨String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp),
               utf8PercentEncodeCharList_userinfo_isASCII cp⟩
            if p.1 then (true, p.2.1, p.2.2 ++ enc) else (false, p.2.1 ++ enc, p.2.2))
        (st.env.passwordTokenSeen, st.env.url.username, st.env.url.password)
      (.ok (), { st with
        env := { st.env with
          passwordTokenSeen := res.1
          url := { st.env.url with username := res.2.1, password := res.2.2 } } }) := by
  induction raw generalizing st with
  | nil => rfl
  | cons cp rest ih =>
      dsimp only [Bikeshed2Lean.forEachStepM, List.foldl_cons]
      rw [stepM_run_bind]
      simp only [run_bind_getEnv]
      by_cases hcol : (cp == ':' && !st.env.passwordTokenSeen) = true
      · simp only [hcol, ↓reduceIte, run_bind_modifyEnv, run_pure_val]
        exact ih { st with env := { st.env with passwordTokenSeen := true } }
      · have hcolf : (cp == ':' && !st.env.passwordTokenSeen) = false := Bool.eq_false_iff.mpr hcol
        simp only [hcolf, Bool.false_eq_true, ↓reduceIte, run_bind_pure]
        have henc : (utf8PercentEncodeScalar cp PercentEncodeSet.userinfo).val =
            String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp) :=
          utf8PercentEncodeScalar_eq cp .userinfo (by decide)
        cases hpwd : st.env.passwordTokenSeen
        · simp only [Bool.false_eq_true, ↓reduceIte, run_bind_modifyEnv, run_pure_val]
          have happ : ∀ hv, (⟨st.env.url.username.val ++ (utf8PercentEncodeScalar cp PercentEncodeSet.userinfo).val, hv⟩ : Infra.ASCIIString) =
              st.env.url.username ++ ⟨String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp), utf8PercentEncodeCharList_userinfo_isASCII cp⟩ :=
            fun _ => Infra.ASCIIString.ext (by dsimp only; rw [henc]; rfl)
          rw [happ]
          have hrec := ih { st with env := { st.env with url := { st.env.url with username := st.env.url.username ++ ⟨String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp), utf8PercentEncodeCharList_userinfo_isASCII cp⟩ } } }
          simpa only [hpwd] using hrec
        · simp only [↓reduceIte, run_bind_modifyEnv, run_pure_val]
          have happ : ∀ hv, (⟨st.env.url.password.val ++ (utf8PercentEncodeScalar cp PercentEncodeSet.userinfo).val, hv⟩ : Infra.ASCIIString) =
              st.env.url.password ++ ⟨String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp), utf8PercentEncodeCharList_userinfo_isASCII cp⟩ :=
            fun _ => Infra.ASCIIString.ext (by dsimp only; rw [henc]; rfl)
          rw [happ]
          have hrec := ih { st with env := { st.env with url := { st.env.url with password := st.env.url.password ++ ⟨String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp), utf8PercentEncodeCharList_userinfo_isASCII cp⟩ } } }
          simpa only [hpwd] using hrec

private theorem run_bind_forEachStepM_userinfo {α : Type} (raw : List Char)
    (f : Unit → URLStepM α) (st : URLStepState) :
    ((Bikeshed2Lean.forEachStepM raw (fun codePoint => do
      let env ← Bikeshed2Lean.getEnv
      if (codePoint == ':' && !env.passwordTokenSeen) = true then do
        Bikeshed2Lean.modifyEnv fun env =>
          { encoding := env.encoding, url := env.url, buffer := env.buffer, atSignSeen := env.atSignSeen,
            insideBrackets := env.insideBrackets, passwordTokenSeen := true }
        pure (Bikeshed2Lean.LoopStep.next ())
      else do
        let encodedCodePoints ← pure (utf8PercentEncodeScalar codePoint PercentEncodeSet.userinfo)
        if env.passwordTokenSeen = true then do
          Bikeshed2Lean.modifyEnv fun env =>
            { encoding := env.encoding,
              url :=
                { scheme := env.url.scheme, username := env.url.username,
                  password := ⟨env.url.password.val ++ encodedCodePoints.val, by
                    have _h1 := env.url.password.valid; have _h2 := encodedCodePoints.valid
                    simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
                      String.toList_append, List.all_append, Bool.and_eq_true] at _h1 _h2 ⊢
                    exact ⟨_h1, _h2⟩⟩,
                  host := env.url.host, port := env.url.port, path := env.url.path, query := env.url.query,
                  fragment := env.url.fragment },
              buffer := env.buffer, atSignSeen := env.atSignSeen, insideBrackets := env.insideBrackets,
              passwordTokenSeen := env.passwordTokenSeen }
          pure (Bikeshed2Lean.LoopStep.next ())
        else do
          Bikeshed2Lean.modifyEnv fun env =>
            { encoding := env.encoding,
              url :=
                { scheme := env.url.scheme,
                  username := ⟨env.url.username.val ++ encodedCodePoints.val, by
                    have _h1 := env.url.username.valid; have _h2 := encodedCodePoints.valid
                    simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
                      String.toList_append, List.all_append, Bool.and_eq_true] at _h1 _h2 ⊢
                    exact ⟨_h1, _h2⟩⟩,
                  password := env.url.password, host := env.url.host, port := env.url.port,
                  path := env.url.path, query := env.url.query, fragment := env.url.fragment },
              buffer := env.buffer, atSignSeen := env.atSignSeen, insideBrackets := env.insideBrackets,
              passwordTokenSeen := env.passwordTokenSeen }
          pure (Bikeshed2Lean.LoopStep.next ())
    ) : URLStepM Unit) >>= f).run.run st =
      let res : Bool × Infra.ASCIIString × Infra.ASCIIString := raw.foldl
        (fun (p : Bool × Infra.ASCIIString × Infra.ASCIIString) (cp : Char) =>
          if cp == ':' && !p.1 then (true, p.2.1, p.2.2)
          else
            let enc : Infra.ASCIIString :=
              ⟨String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp),
               utf8PercentEncodeCharList_userinfo_isASCII cp⟩
            if p.1 then (true, p.2.1, p.2.2 ++ enc) else (false, p.2.1 ++ enc, p.2.2))
        (st.env.passwordTokenSeen, st.env.url.username, st.env.url.password)
      (f ()).run.run { st with
        env := { st.env with
          passwordTokenSeen := res.1
          url := { st.env.url with username := res.2.1, password := res.2.2 } } } := by
  rw [stepM_run_bind, forEachStepM_userinfo_eq]

private theorem validateURLUnit_step_errors (cs : List Char) (ptr : Nat) (ch : Char) (errs : List ValidationError) :
    (if (ch == '%') && !hasTwoHexAfter cs ptr then
       (if !isURLCodePoint ch && ch != '%' then errs ++ [.invalidURLUnit] else errs) ++ [.invalidURLUnit]
     else
       if !isURLCodePoint ch && ch != '%' then errs ++ [.invalidURLUnit] else errs) =
      errs ++ validateURLUnitAt cs ptr ch := by
  unfold validateURLUnitAt
  by_cases hpct : ch = '%'
  · subst hpct
    cases h2 : hasTwoHexAfter cs ptr <;> simp
  · have hpctf : (ch == '%') = false := beq_false_of_ne hpct
    have hpctne : (ch != '%') = true := by simp [bne, hpctf]
    cases hucp : isURLCodePoint ch <;> simp [hpctf, hpctne]

local syntax "simp_stepm" : tactic
local macro_rules
  | `(tactic| simp_stepm) =>
    `(tactic| (simp only [
        run_bind_getMachineState, run_bind_getState, run_bind_getEnv,
        run_bind_setState, run_setState,
        run_bind_setEnv, run_setEnv,
        run_bind_modifyEnv, run_modifyEnv,
        run_bind_dite, stepM_run_dite,
        run_bind_currentChar, run_bind_remaining,
        run_bind_increasePointer, run_increasePointer,
        run_bind_decreasePointer, run_decreasePointer,
        run_bind_startOver, run_startOver,
        run_bind_recordError, run_recordError,
        run_bind_recordErrors, run_recordErrors,
        run_finish, run_fail, run_bind_fail, run_pure, run_bind_pure,
        option_none_beq_some, option_none_bne_some, option_some_beq_some, option_some_bne_some,
        bool_beq_true, bool_beq_false, bool_true_beq, bool_false_beq, bool_bne_true, bool_bne_false,
        char_slash_beq_bslash, char_bslash_beq_slash,
        char_q_beq_slash, char_q_beq_bslash,
        char_hash_beq_slash, char_hash_beq_bslash, char_hash_beq_q, char_q_beq_hash,
        char_space_beq_q, char_space_beq_hash,
        char_colon_beq_lbrack, char_colon_beq_rbrack, char_lbrack_beq_rbrack, char_rbrack_beq_lbrack,
        char_slash_bne_bslash, char_bslash_bne_slash, char_q_bne_slash, char_hash_bne_slash,
        char_slash_beq_q, char_slash_beq_hash, char_bslash_beq_q, char_bslash_beq_hash,
        char_colon_beq_slash, char_colon_beq_bslash, char_colon_beq_q, char_colon_beq_hash,
        int_ofNat_not_neg, int_ofNat_toNat,
        string_push_ofList, string_append_ofList, string_ofList_beq_empty, string_ofList_bne_empty,
        stringCodePointLength_ofList, String.toList_ofList,
        head?_drop_eq, isPrefixOf_slashes_eq, startsWithTwo_drop_eq,
        Option.isNone_none, Option.isSome_none, Option.isNone_some, Option.isSome_some, Option.getD_some,
        Bool.or_self, Bool.and_self, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
        Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
        Bool.not_true, Bool.not_false, Bool.false_eq_true,
        beq_self_eq_true, bne_self_eq_false, ↓reduceIte, ↓reduceDIte]))

local syntax "close_next_enc" term : tactic
local macro_rules
  | `(tactic| close_next_enc $e) =>
    `(tactic| (
      (try simp_stepm)
      simp only [stepRunMatchesClean, List.append_nil, asciiFile, Infra.ASCIIString.empty]
      (try dsimp only)
      refine ⟨by (try dsimp only); omega, $e, ?_, ?_⟩
      · left; rfl
      · congr 1 <;> (try dsimp only) <;> (try omega)))

local syntax "close_done" : tactic
local macro_rules
  | `(tactic| close_done) =>
    `(tactic| (
      (try simp_stepm)
      simp only [stepRunMatchesClean, asciiFile, Infra.ASCIIString.empty]
      (try dsimp only)
      refine ⟨by omega, by simp, by simp, by simp⟩))

/-! ### Individual State Handler Bridge Theorems -/

private theorem stepSchemeStart_matches_clean (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .schemeStart (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_schemeStart base none (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepSchemeStartClean cs s) := by
  unfold basicURLParserFullWith_step_schemeStart stepSchemeStartClean
  simp_stepm
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      close_next_enc enc0
  | some ch =>
      have _ := getElem?_some_lt' h0
      by_cases hα : Infra.isASCIIAlpha ch = true
      · simp only [isASCIIAlpha, hα, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
      · have hαf : Infra.isASCIIAlpha ch = false := Bool.eq_false_iff.mpr hα
        simp only [isASCIIAlpha, hαf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0

private theorem stepScheme_matches_clean (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .scheme (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_scheme base none (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepSchemeClean cs base s) := by
  have hbuf_asc : isASCIIString (String.ofList s.buffer) = true := hinv.2.2
  unfold basicURLParserFullWith_step_scheme stepSchemeClean
  simp_stepm
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      close_next_enc enc0
  | some ch =>
      have _ := getElem?_some_lt' h0
      simp_stepm
      by_cases hal : (Infra.isASCIIAlphanumeric ch || ch == '+' || ch == '-' || ch == '.') = true
      · simp only [isASCIIAlnum, hal, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
      · have half : (Infra.isASCIIAlphanumeric ch || ch == '+' || ch == '-' || ch == '.') = false :=
          Bool.eq_false_iff.mpr hal
        simp only [isASCIIAlnum, half, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        by_cases hcol : ch = ':'
        · subst hcol
          simp_stepm
          simp only [toASCIIStringOrEmpty_of_isASCII hbuf_asc]
          by_cases hfile : (String.ofList s.buffer == "file") = true
          · simp only [hfile, ↓reduceDIte, ↓reduceIte]
            by_cases hsl : (cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/') = true
            · simp only [hsl, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
            · have hslf : (cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/') = false :=
                Bool.eq_false_iff.mpr hsl
              simp only [hslf, Bool.not_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
          · have hfilef : (String.ofList s.buffer == "file") = false := Bool.eq_false_iff.mpr hfile
            simp only [hfilef, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            by_cases hsp : ({ s.url with scheme := ⟨String.ofList s.buffer, hbuf_asc⟩ } : URLRecord).isSpecial = true
            · simp only [hsp, ↓reduceDIte, ↓reduceIte]
              cases base with
              | none => close_next_enc enc0
              | some b =>
                  simp_stepm
                  by_cases hbs : (b.scheme == ⟨String.ofList s.buffer, hbuf_asc⟩) = true
                  · simp only [hbs, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
                  · have hbsf : (b.scheme == ⟨String.ofList s.buffer, hbuf_asc⟩) = false := Bool.eq_false_iff.mpr hbs
                    simp only [hbsf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
            · have hspf : ({ s.url with scheme := ⟨String.ofList s.buffer, hbuf_asc⟩ } : URLRecord).isSpecial = false :=
                Bool.eq_false_iff.mpr hsp
              simp only [hspf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
              by_cases hnxt : (cs[s.ptr + 1]? == some '/') = true
              · have _ : s.ptr + 1 < cs.length := getElem?_some_lt' (eq_of_beq hnxt)
                simp only [hnxt, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
              · have hnxtf : (cs[s.ptr + 1]? == some '/') = false := Bool.eq_false_iff.mpr hnxt
                simp only [hnxtf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
        · have hcolf : (ch == ':') = false := beq_false_of_ne hcol
          simp only [hcolf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0

private theorem stepNoScheme_matches_clean (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .noScheme (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_noScheme base (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepNoSchemeClean cs base s) := by
  unfold basicURLParserFullWith_step_noScheme stepNoSchemeClean
  simp_stepm
  cases base with
  | none => simp_stepm; simp [stepRunMatchesClean]
  | some b =>
      dsimp only
      simp_stepm
      by_cases hop : b.opaquePath = true
      · simp only [hop, ↓reduceIte]; simp_stepm
        cases h0 : cs[s.ptr]? with
        | none =>
            have _ := getElem?_none_ge h0
            simp_stepm; simp [stepRunMatchesClean]
        | some ch =>
            have _ := getElem?_some_lt' h0
            by_cases hh : ch = '#'
            · subst hh; close_next_enc enc0
            · have hhne : (ch != '#') = true := by simp [bne, beq_false_of_ne hh]
              simp_stepm; simp only [hhne, ↓reduceDIte]
              simp [hh, stepRunMatchesClean]
      · have hopf : b.opaquePath = false := Bool.eq_false_iff.mpr hop
        simp only [hopf, Bool.false_eq_true, ↓reduceIte]; simp_stepm
        by_cases hbf : (b.scheme.val != "file") = true
        · simp only [hbf, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
        · have hbff : (b.scheme.val != "file") = false := Bool.eq_false_iff.mpr hbf
          simp only [hbff, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0

private theorem stepSpecialRelativeOrAuthority_matches_clean (enc0 : Encoding.Encoding) (cs : List Char)
    (base : Option URLRecord) (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .specialRelativeOrAuthority (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_specialRelativeOrAuthority base (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepSpecialRelativeOrAuthorityClean cs s) := by
  unfold basicURLParserFullWith_step_specialRelativeOrAuthority stepSpecialRelativeOrAuthorityClean
  simp_stepm
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      close_next_enc enc0
  | some ch =>
      have _ := getElem?_some_lt' h0
      simp_stepm
      by_cases hsl : (ch == '/' && cs[s.ptr + 1]? == some '/') = true
      · have h1 : cs[s.ptr + 1]? = some '/' := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsl).2
        have _ := getElem?_some_lt' h1
        simp only [hsl, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
      · have hslf : (ch == '/' && cs[s.ptr + 1]? == some '/') = false := Bool.eq_false_iff.mpr hsl
        simp only [hslf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0

private theorem stepPathOrAuthority_matches_clean (enc0 : Encoding.Encoding) (cs : List Char)
    (base : Option URLRecord) (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .pathOrAuthority (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_pathOrAuthority base (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepPathOrAuthorityClean cs s) := by
  unfold basicURLParserFullWith_step_pathOrAuthority stepPathOrAuthorityClean
  simp_stepm
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      close_next_enc enc0
  | some ch =>
      have _ := getElem?_some_lt' h0
      simp_stepm
      by_cases hsl : ch = '/'
      · subst hsl; close_next_enc enc0
      · have hslf : (ch == '/') = false := beq_false_of_ne hsl
        simp only [hslf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0

private theorem stepRelative_matches_clean (enc0 : Encoding.Encoding) (cs : List Char) (b : URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv (some b) .relative (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_relative (some b) (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepRelativeClean cs (some b) s) := by
  unfold basicURLParserFullWith_step_relative stepRelativeClean
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      rw [run_bind_currentChar_none h0 _ _ rfl rfl]
      simp_stepm
      close_done
  | some ch =>
      have _ := getElem?_some_lt' h0
      rw [run_bind_currentChar_some h0 _ _ rfl rfl]
      by_cases h1 : ch = '/'
      · subst h1; close_next_enc enc0
      · by_cases h2 : ch = '\\'
        · subst h2
          simp_stepm
          by_cases hsp : ({ s.url with scheme := b.scheme } : URLRecord).isSpecial = true
          · simp only [hsp, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
          · have hspf : ({ s.url with scheme := b.scheme } : URLRecord).isSpecial = false :=
              Bool.eq_false_iff.mpr hsp
            simp only [hspf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            (try simp_stepm)
            rw [URLRecord.shortenPath_eq_model]
            close_next_enc enc0
        · by_cases h3 : ch = '?'
          · subst h3; close_next_enc enc0
          · by_cases h4 : ch = '#'
            · subst h4; close_next_enc enc0
            · have hf1 : (ch == '/') = false := beq_false_of_ne h1
              have hf2 : (ch == '\\') = false := beq_false_of_ne h2
              have hf3 : (ch == '?') = false := beq_false_of_ne h3
              have hf4 : (ch == '#') = false := beq_false_of_ne h4
              simp_stepm
              simp only [hf1, hf2, hf3, hf4, Bool.false_eq_true, Bool.and_false, ↓reduceDIte]
              (try simp_stepm)
              rw [URLRecord.shortenPath_eq_model]
              close_next_enc enc0

private theorem stepRelativeSlash_matches_clean (enc0 : Encoding.Encoding) (cs : List Char) (b : URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv (some b) .relativeSlash (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_relativeSlash (some b) (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepRelativeSlashClean cs (some b) s) := by
  unfold basicURLParserFullWith_step_relativeSlash stepRelativeSlashClean
  simp_stepm
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      close_next_enc enc0
  | some ch =>
      have _ := getElem?_some_lt' h0
      by_cases h1 : ch = '/'
      · subst h1
        simp_stepm
        by_cases hsp : s.url.isSpecial = true
        · simp only [hsp, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
        · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
          simp only [hspf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
      · by_cases h2 : ch = '\\'
        · subst h2
          simp_stepm
          by_cases hsp : s.url.isSpecial = true
          · simp only [hsp, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
          · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
            simp only [hspf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
        · have hf1 : (ch == '/') = false := beq_false_of_ne h1
          have hf2 : (ch == '\\') = false := beq_false_of_ne h2
          (try simp_stepm)
          simp only [hf1, hf2, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceDIte]
          (try simp_stepm)
          split
          · next heq => cases heq; contradiction
          · next heq => cases heq; contradiction
          · close_next_enc enc0

private theorem stepSpecialAuthoritySlashes_matches_clean (enc0 : Encoding.Encoding) (cs : List Char)
    (base : Option URLRecord) (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .specialAuthoritySlashes (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_specialAuthoritySlashes base (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepSpecialAuthoritySlashesClean cs s) := by
  unfold basicURLParserFullWith_step_specialAuthoritySlashes stepSpecialAuthoritySlashesClean
  simp_stepm
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      close_next_enc enc0
  | some ch =>
      have _ := getElem?_some_lt' h0
      simp_stepm
      by_cases hsl : (ch == '/' && cs[s.ptr + 1]? == some '/') = true
      · have h1 : cs[s.ptr + 1]? = some '/' := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsl).2
        have _ := getElem?_some_lt' h1
        simp only [hsl, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
      · have hslf : (ch == '/' && cs[s.ptr + 1]? == some '/') = false := Bool.eq_false_iff.mpr hsl
        simp only [hslf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0

private theorem stepSpecialAuthorityIgnoreSlashes_matches_clean (enc0 : Encoding.Encoding) (cs : List Char)
    (base : Option URLRecord) (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .specialAuthorityIgnoreSlashes (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_specialAuthorityIgnoreSlashes base (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepSpecialAuthorityIgnoreSlashesClean cs s) := by
  unfold basicURLParserFullWith_step_specialAuthorityIgnoreSlashes stepSpecialAuthorityIgnoreSlashesClean
  simp_stepm
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      close_next_enc enc0
  | some ch =>
      have _ := getElem?_some_lt' h0
      simp_stepm
      by_cases hns : (ch != '/' && ch != '\\') = true
      · simp only [hns, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
      · have hnsf : (ch != '/' && ch != '\\') = false := Bool.eq_false_iff.mpr hns
        simp only [hnsf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0

private theorem stepAuthority_matches_clean (enc0 : Encoding.Encoding) (cs : List Char)
    (base : Option URLRecord) (s : URLMachineState)
    (hptr : s.ptr ≤ cs.length) (hbuf : s.buffer.length ≤ s.ptr)
    (hinv : basicURLParserFullWith_inv base .authority (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_authority base (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepAuthorityClean cs s) := by
  unfold basicURLParserFullWith_step_authority stepAuthorityClean
  simp_stepm
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      simp_stepm
      by_cases hem : (s.atSignSeen && s.buffer.isEmpty) = true
      · simp only [hem, ↓reduceDIte, ↓reduceIte]
        (try simp_stepm)
        simp [stepRunMatchesClean]
      · have hemf : (s.atSignSeen && s.buffer.isEmpty) = false := Bool.eq_false_iff.mpr hem
        simp only [hemf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        close_next_enc enc0
  | some ch =>
      have _ := getElem?_some_lt' h0
      by_cases hat : ch = '@'
      · subst hat
        (try simp_stepm)
        cases hatSeen : s.atSignSeen
        · (try simp_stepm)
          rw [run_bind_forEachStepM_userinfo]
          dsimp only
          simp only [foldUserinfoBuffer, Bool.false_eq_true, ↓reduceIte]
          close_next_enc enc0
        · (try simp_stepm)
          rw [run_bind_forEachStepM_userinfo]
          dsimp only
          have h40 : ("%40" ++ String.ofList s.buffer).toList = ['%', '4', '0'] ++ s.buffer := by simp
          simp only [foldUserinfoBuffer, ↓reduceIte, h40]
          close_next_enc enc0
      · have hatf : (ch == '@') = false := beq_false_of_ne hat
        (try simp_stepm)
        simp only [hatf, Bool.false_eq_true, ↓reduceDIte]
        (try simp_stepm)
        by_cases hdelim : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
        · simp only [Bool.or_assoc] at hdelim ⊢
          simp only [hdelim, ↓reduceDIte, ↓reduceIte]
          by_cases hem : (s.atSignSeen && s.buffer.isEmpty) = true
          · simp only [hem, ↓reduceDIte, ↓reduceIte]
            (try simp_stepm); simp [stepRunMatchesClean]
          · have hemf : (s.atSignSeen && s.buffer.isEmpty) = false := Bool.eq_false_iff.mpr hem
            simp only [hemf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            close_next_enc enc0
        · have hdelimf : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false :=
            Bool.eq_false_iff.mpr hdelim
          simp only [Bool.or_assoc] at hdelimf ⊢
          simp only [hdelimf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
          close_next_enc enc0

private theorem stepHost_matches_clean (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .host (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_host hostFn uts base none (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepHostClean hostFn uts cs s) := by
  unfold basicURLParserFullWith_step_host stepHostClean
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      rw [run_bind_currentChar_none h0 _ _ rfl rfl]
      simp_stepm
      by_cases hsp : (s.url.isSpecial && s.buffer.isEmpty) = true
      · simp only [hsp, ↓reduceDIte, ↓reduceIte]; (try simp_stepm); simp [stepRunMatchesClean]
      · have hspf : (s.url.isSpecial && s.buffer.isEmpty) = false := Bool.eq_false_iff.mpr hsp
        simp only [hspf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        (try simp_stepm)
        cases hv : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
        | none =>
            simp only [URLRecord.isNotSpecial, hv]
            (try simp_stepm); simp [stepRunMatchesClean]
        | some h =>
            simp only [URLRecord.isNotSpecial, hv]
            close_next_enc enc0
  | some ch =>
      have _ := getElem?_some_lt' h0
      rw [run_bind_currentChar_some h0 _ _ rfl rfl]
      by_cases hcol : ch = ':'
      · subst hcol
        cases hib : s.insideBrackets
        · simp_stepm
          simp only [hib, Bool.not_false, ↓reduceDIte]
          cases hbuf : s.buffer.isEmpty
          · simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            (try simp_stepm)
            cases hv : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
            | none =>
                simp only [URLRecord.isNotSpecial, hv]
                (try simp_stepm); simp [stepRunMatchesClean]
            | some h =>
                simp only [URLRecord.isNotSpecial, hv]
                close_next_enc enc0
          · simp only [↓reduceDIte, ↓reduceIte]
            (try simp_stepm); simp [stepRunMatchesClean]
        · simp_stepm
          simp only [hib, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
          close_next_enc enc0
      · have hcolf : (ch == ':') = false := beq_false_of_ne hcol
        simp_stepm
        simp only [hcolf, Bool.false_and, Bool.false_eq_true, ↓reduceDIte]
        by_cases hdelim : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
        · simp only [hdelim, ↓reduceDIte, ↓reduceIte]
          (try simp_stepm)
          by_cases hsp : (s.url.isSpecial && s.buffer.isEmpty) = true
          · simp only [hsp, ↓reduceDIte, ↓reduceIte]; (try simp_stepm); simp [stepRunMatchesClean]
          · have hspf : (s.url.isSpecial && s.buffer.isEmpty) = false := Bool.eq_false_iff.mpr hsp
            simp only [hspf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            (try simp_stepm)
            cases hv : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
            | none =>
                simp only [URLRecord.isNotSpecial, hv]
                (try simp_stepm); simp [stepRunMatchesClean]
            | some h =>
                simp only [URLRecord.isNotSpecial, hv]
                close_next_enc enc0
        · have hdelimf : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false :=
            Bool.eq_false_iff.mpr hdelim
          simp only [hdelimf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
          by_cases hlb : ch = '['
          · subst hlb; close_next_enc enc0
          · by_cases hrb : ch = ']'
            · subst hrb; close_next_enc enc0
            · have hlf : (ch == '[') = false := beq_false_of_ne hlb
              have hrf : (ch == ']') = false := beq_false_of_ne hrb
              simp only [hlf, hrf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
              close_next_enc enc0

local macro "solve_port_flush" enc0:ident "," s:ident : tactic => `(tactic| (
  (try simp_stepm)
  cases hbuf : ($s).buffer.isEmpty
  · (try simp_stepm)
    unfold parsePortBuffer parseDecNatList parseRadixNatList
    dsimp only
    by_cases hge : Bikeshed2Lean.parseRadixNat 10 ($s).buffer ≥ 65536
    · simp only [hge, ↓reduceDIte, ↓reduceIte]; (try simp_stepm); simp [stepRunMatchesClean]
    · simp only [hge, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
      by_cases hdef : (some (UInt16.ofNat (Bikeshed2Lean.parseRadixNat 10 ($s).buffer)) == defaultPort ($s).url.scheme) = true
      · simp only [hdef, ↓reduceDIte, ↓reduceIte]; close_next_enc $enc0
      · have hdeff : (some (UInt16.ofNat (Bikeshed2Lean.parseRadixNat 10 ($s).buffer)) == defaultPort ($s).url.scheme) = false :=
          Bool.eq_false_iff.mpr hdef
        simp only [hdeff, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc $enc0
  · (try simp_stepm); close_next_enc $enc0
))

private theorem stepPort_matches_clean (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .port (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_port base none (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepPortClean cs s) := by
  unfold basicURLParserFullWith_step_port stepPortClean
  simp_stepm
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      solve_port_flush enc0, s
  | some ch =>
      have _ := getElem?_some_lt' h0
      (try simp_stepm)
      by_cases hdig : Infra.isASCIIDigit ch = true
      · simp only [isASCIIDigit, hdig, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
      · have hdigf : Infra.isASCIIDigit ch = false := Bool.eq_false_iff.mpr hdig
        simp only [isASCIIDigit, hdigf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        (try simp_stepm)
        by_cases hdelim : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
        · simp only [hdelim, ↓reduceDIte, ↓reduceIte]
          solve_port_flush enc0, s
        · have hdelimf : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false :=
            Bool.eq_false_iff.mpr hdelim
          simp only [hdelimf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
          (try simp_stepm); simp [stepRunMatchesClean]

private theorem stepFileClean_other {cs : List Char} {base : Option URLRecord} {s : URLMachineState} {ch : Char}
    (h0 : cs[s.ptr]? = some ch) (h1 : ch ≠ '/') (h2 : ch ≠ '\\') :
    stepFileClean cs base s =
      let u1 := { s.url with scheme := asciiFile, host := some .empty }
      match base with
      | some b =>
          if b.scheme.val == "file" then
            let u2 := { u1 with host := b.host, path := b.path, query := b.query }
            match (some ch : Option Char) with
            | some '?' => .next { s with url := { u2 with query := some Infra.ASCIIString.empty }, state := .query, ptr := s.ptr + 1 }
            | some '#' => .next { s with url := { u2 with fragment := some Infra.ASCIIString.empty }, state := .fragment, ptr := s.ptr + 1 }
            | some _ =>
                let u3 := { u2 with query := none }
                if !(startsWithWindowsDriveLetterList (cs.drop s.ptr)) then
                  .next { s with url := shortenPathModel u3, state := .path }
                else
                  .next { s with url := { u3 with path := .list [] }, state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetter] }
            | none => .done u2 s.errors
          else
            .next { s with url := u1, state := .path }
      | none =>
          .next { s with url := u1, state := .path } := by
  unfold stepFileClean
  rw [h0]
  dsimp only
  split
  · next heq => cases heq; contradiction
  · next heq => cases heq; contradiction
  · rfl

private theorem stepFileClean_other_q {cs : List Char} {b : URLRecord} {s : URLMachineState} {ch : Char}
    (h0 : cs[s.ptr]? = some ch) (h1 : ch ≠ '/') (h2 : ch ≠ '\\') (h3 : ch ≠ '?') (h4 : ch ≠ '#')
    (hbf : (b.scheme.val == "file") = true) :
    stepFileClean cs (some b) s =
      let u3 := { s.url with scheme := asciiFile, host := b.host, path := b.path, query := none }
      if !(startsWithWindowsDriveLetterList (cs.drop s.ptr)) then
        .next { s with url := shortenPathModel u3, state := .path }
      else
        .next { s with url := { u3 with path := .list [] }, state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetter] } := by
  rw [stepFileClean_other h0 h1 h2]
  simp only [hbf, ↓reduceIte]

private theorem stepFile_matches_clean_none (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (h0 : cs[s.ptr]? = none)
    (hinv : basicURLParserFullWith_inv base .file (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_file base (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepFileClean cs base s) := by
  have _ := getElem?_none_ge h0
  unfold basicURLParserFullWith_step_file stepFileClean
  simp only [run_bind_currentChar, toStepState, int_ofNat_not_neg, int_ofNat_toNat, ↓reduceIte, h0]
  simp_stepm
  cases base with
  | none => close_next_enc enc0
  | some b =>
      simp_stepm
      by_cases hbf : (b.scheme.val == "file") = true
      · simp only [hbf, ↓reduceDIte, ↓reduceIte]; close_done
      · have hbff : (b.scheme.val == "file") = false := Bool.eq_false_iff.mpr hbf
        simp only [hbff, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0

private theorem stepFile_matches_clean_some_fileBase (enc0 : Encoding.Encoding) (cs : List Char) (b : URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) {ch : Char} (h0 : cs[s.ptr]? = some ch)
    (h1 : ch ≠ '/') (h2 : ch ≠ '\\') (hbf : (b.scheme.val == "file") = true)
    (hinv : basicURLParserFullWith_inv (some b) .file (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_file (some b) (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepFileClean cs (some b) s) := by
  have _ := getElem?_some_lt' h0
  have hf1 : (ch == '/') = false := beq_false_of_ne h1
  have hf2 : (ch == '\\') = false := beq_false_of_ne h2
  by_cases h3 : ch = '?'
  · subst h3
    rw [stepFileClean_other h0 h1 h2]
    unfold basicURLParserFullWith_step_file
    simp only [run_bind_currentChar, toStepState, int_ofNat_not_neg, int_ofNat_toNat, ↓reduceIte, h0,
      run_bind_getMachineState, run_bind_setEnv, option_some_beq_some, hf1, hf2,
      Bool.or_self, Bool.false_eq_true, Option.isSome_some, Option.getD_some, Bool.true_and, hbf,
      beq_self_eq_true, run_setState, ↓reduceDIte]
    close_next_enc enc0
  · by_cases h4 : ch = '#'
    · subst h4
      rw [stepFileClean_other h0 h1 h2]
      unfold basicURLParserFullWith_step_file
      simp only [run_bind_currentChar, toStepState, int_ofNat_not_neg, int_ofNat_toNat, ↓reduceIte, h0,
        run_bind_getMachineState, run_bind_setEnv, option_some_beq_some, hf1, hf2, char_hash_beq_q,
        Bool.or_self, Bool.false_eq_true, Option.isSome_some, Option.getD_some, Bool.true_and, hbf,
        beq_self_eq_true, run_setState, ↓reduceDIte]
      close_next_enc enc0
    · rw [stepFileClean_other_q h0 h1 h2 h3 h4 hbf]
      have hf3 : (ch == '?') = false := beq_false_of_ne h3
      have hf4 : (ch == '#') = false := beq_false_of_ne h4
      have hsub := codePointSubstringToEnd_ofList cs s.ptr hptr
      unfold basicURLParserFullWith_step_file
      simp only [run_bind_currentChar, toStepState, int_ofNat_not_neg, int_ofNat_toNat, ↓reduceIte, h0,
        run_bind_getMachineState, run_bind_setEnv, option_some_beq_some, hf1, hf2, hf3, hf4,
        Bool.or_self, Bool.false_eq_true, Option.isSome_some, Option.getD_some, Bool.true_and, hbf, hsub,
        Option.isSome_some, ↓reduceDIte]
      by_cases hwin : startsWithWindowsDriveLetter (String.ofList (cs.drop s.ptr)) = true
      · simp only [startsWithWindowsDriveLetterList, hwin, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
          run_bind_recordError, run_bind_setEnv, run_bind_setState, run_decreasePointer]
        close_next_enc enc0
      · have hwinf : startsWithWindowsDriveLetter (String.ofList (cs.drop s.ptr)) = false :=
          Bool.eq_false_iff.mpr hwin
        simp only [startsWithWindowsDriveLetterList, hwinf, Bool.not_false, ↓reduceDIte, ↓reduceIte,
          run_bind_setEnv, run_bind_setState, run_decreasePointer]
        rw [URLRecord.shortenPath_eq_model]
        close_next_enc enc0

private theorem stepFile_matches_clean (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .file (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_file base (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepFileClean cs base s) := by
  cases h0 : cs[s.ptr]? with
  | none => exact stepFile_matches_clean_none enc0 cs base s hptr h0 hinv
  | some ch =>
      have _ := getElem?_some_lt' h0
      by_cases h1 : ch = '/'
      · subst h1
        unfold basicURLParserFullWith_step_file stepFileClean
        simp only [run_bind_currentChar, toStepState, int_ofNat_not_neg, int_ofNat_toNat, ↓reduceIte, h0,
          run_bind_getMachineState, run_bind_setEnv, option_some_beq_some, beq_self_eq_true,
          char_slash_beq_bslash, Bool.true_or, Bool.false_eq_true, run_setState, ↓reduceDIte]
        close_next_enc enc0
      · by_cases h2 : ch = '\\'
        · subst h2
          unfold basicURLParserFullWith_step_file stepFileClean
          simp only [run_bind_currentChar, toStepState, int_ofNat_not_neg, int_ofNat_toNat, ↓reduceIte, h0,
            run_bind_getMachineState, run_bind_setEnv, option_some_beq_some, beq_self_eq_true,
            char_bslash_beq_slash, Bool.false_or, run_bind_recordError, run_setState, ↓reduceDIte]
          close_next_enc enc0
        · cases base with
          | none =>
              rw [stepFileClean_other h0 h1 h2]
              have hf1 : (ch == '/') = false := beq_false_of_ne h1
              have hf2 : (ch == '\\') = false := beq_false_of_ne h2
              unfold basicURLParserFullWith_step_file
              simp only [run_bind_currentChar, toStepState, int_ofNat_not_neg, int_ofNat_toNat, ↓reduceIte, h0,
                run_bind_getMachineState, run_bind_setEnv, option_some_beq_some, hf1, hf2,
                Bool.or_self, Bool.false_eq_true, Option.isSome_none, Bool.false_and,
                run_bind_setState, run_decreasePointer, ↓reduceDIte]
              close_next_enc enc0
          | some b =>
              by_cases hbf : (b.scheme.val == "file") = true
              · exact stepFile_matches_clean_some_fileBase enc0 cs b s hptr h0 h1 h2 hbf hinv
              · rw [stepFileClean_other h0 h1 h2]
                have hf1 : (ch == '/') = false := beq_false_of_ne h1
                have hf2 : (ch == '\\') = false := beq_false_of_ne h2
                have hbff : (b.scheme.val == "file") = false := Bool.eq_false_iff.mpr hbf
                unfold basicURLParserFullWith_step_file
                simp only [run_bind_currentChar, toStepState, int_ofNat_not_neg, int_ofNat_toNat, ↓reduceIte, h0,
                  run_bind_getMachineState, run_bind_setEnv, option_some_beq_some, hf1, hf2,
                  Bool.or_self, Bool.false_eq_true, Option.isSome_some, Option.getD_some, Bool.true_and,
                  hbff, run_bind_setState, run_decreasePointer, ↓reduceDIte]
                close_next_enc enc0

private theorem stepFileSlashClean_other {cs : List Char} {base : Option URLRecord} {s : URLMachineState} {ch : Char}
    (h0 : cs[s.ptr]? = some ch) (h1 : ch ≠ '/') (h2 : ch ≠ '\\') :
    stepFileSlashClean cs base s =
      let u1 :=
        match base with
        | some b =>
            if b.scheme.val == "file" then
              let uBase := { s.url with host := b.host }
              if !(startsWithWindowsDriveLetterList (cs.drop s.ptr)) then
                match b.path with
                | .list (p0 :: _) =>
                    if isNormalizedWindowsDriveLetter p0.val then
                      { uBase with path := appendPathSegment uBase.path p0 }
                    else uBase
                | _ => uBase
              else uBase
            else s.url
        | none => s.url
      .next { s with url := u1, state := .path } := by
  unfold stepFileSlashClean
  rw [h0]
  split
  · next heq => cases heq; contradiction
  · next heq => cases heq; contradiction
  · rfl

private theorem stepFileSlash_matches_clean (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .fileSlash (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_fileSlash base (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepFileSlashClean cs base s) := by
  have hno : s.url.opaquePath = false := hinv.2.2
  have hbase_inv : Option.elim base True URLRecord.Invariant := hinv.2.1
  unfold basicURLParserFullWith_step_fileSlash
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      rw [run_bind_currentChar_none h0 _ _ rfl rfl]
      unfold stepFileSlashClean; rw [h0]
      cases base with
      | none => simp_stepm; close_next_enc enc0
      | some b =>
          by_cases hbf : (b.scheme.val == "file") = true
          · have hbsp : b.isSpecial = true := by
              simp [URLRecord.isSpecial, isSpecialScheme, eq_of_beq hbf]
            have hb_list : b.path.isList = true := hbase_inv hbsp
            rcases b with ⟨bs, bu, bpwd, bh, bport, bpath, bq, bfrag⟩
            cases bpath with
            | «opaque» _ => simp [URLPath.isList] at hb_list
            | list ps =>
                rcases s with ⟨⟨sch, us, pw, ho, po, spath, sq, sf⟩, st, buf, as, ib, pts, ptr, errs⟩
                dsimp only at hptr h0 hno hbf
                cases spath with
                | «opaque» _ => simp [URLRecord.opaquePath] at hno
                | list sps =>
                    simp_stepm
                    simp only [hbf, ↓reduceDIte, ↓reduceIte, codePointSubstringToEnd_ofList cs ptr hptr]
                    cases ps with
                    | nil =>
                        simp only [List.length_nil, Nat.not_lt_zero, decide_false,
                          Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceDIte]
                        cases startsWithWindowsDriveLetter (String.ofList (cs.drop ptr)) <;>
                          simp [startsWithWindowsDriveLetterList] <;> close_next_enc enc0
                    | cons p0 prest =>
                        have hlenpos : (p0 :: prest).length > 0 := Nat.succ_pos _
                        have hget0 : (p0 :: prest)[0]! = p0 := rfl
                        simp only [hlenpos, decide_true, Bool.and_true, hget0]
                        cases hwin : startsWithWindowsDriveLetter (String.ofList (cs.drop ptr))
                        · simp only [startsWithWindowsDriveLetterList, hwin, Bool.not_false, Bool.true_and]
                          cases hnorm : isNormalizedWindowsDriveLetter p0.val
                          · simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
                          · simp only [↓reduceDIte, ↓reduceIte]; close_next_enc enc0
                        · simp only [startsWithWindowsDriveLetterList, hwin, Bool.not_true, Bool.false_and,
                            Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                          close_next_enc enc0
          · have hbff : (b.scheme.val == "file") = false := Bool.eq_false_iff.mpr hbf
            simp_stepm
            simp only [hbff, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
  | some ch =>
      have _ := getElem?_some_lt' h0
      rw [run_bind_currentChar_some h0 _ _ rfl rfl]
      by_cases h1 : ch = '/'
      · subst h1; unfold stepFileSlashClean; rw [h0]; close_next_enc enc0
      · by_cases h2 : ch = '\\'
        · subst h2; unfold stepFileSlashClean; rw [h0]; close_next_enc enc0
        · rw [stepFileSlashClean_other h0 h1 h2]
          have hf1 : (ch == '/') = false := beq_false_of_ne h1
          have hf2 : (ch == '\\') = false := beq_false_of_ne h2
          cases base with
          | none =>
              simp_stepm
              simp only [hf1, hf2, Bool.or_self, Bool.false_eq_true, ↓reduceDIte]
              close_next_enc enc0
          | some b =>
              by_cases hbf : (b.scheme.val == "file") = true
              · have hbsp : b.isSpecial = true := by
                  simp [URLRecord.isSpecial, isSpecialScheme, eq_of_beq hbf]
                have hb_list : b.path.isList = true := hbase_inv hbsp
                rcases b with ⟨bs, bu, bpwd, bh, bport, bpath, bq, bfrag⟩
                cases bpath with
                | «opaque» _ => simp [URLPath.isList] at hb_list
                | list ps =>
                    rcases s with ⟨⟨sch, us, pw, ho, po, spath, sq, sf⟩, st, buf, as, ib, pts, ptr, errs⟩
                    dsimp only at hptr h0 hno hbf
                    cases spath with
                    | «opaque» _ => simp [URLRecord.opaquePath] at hno
                    | list sps =>
                        simp_stepm
                        simp only [hf1, hf2, Bool.or_self, Bool.false_eq_true, ↓reduceDIte]
                        simp only [hbf, ↓reduceDIte, ↓reduceIte, codePointSubstringToEnd_ofList cs ptr hptr]
                        cases ps with
                        | nil =>
                            simp only [List.length_nil, Nat.not_lt_zero, decide_false,
                              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceDIte]
                            cases startsWithWindowsDriveLetter (String.ofList (cs.drop ptr)) <;>
                              simp [startsWithWindowsDriveLetterList] <;> close_next_enc enc0
                        | cons p0 prest =>
                            have hlenpos : (p0 :: prest).length > 0 := Nat.succ_pos _
                            have hget0 : (p0 :: prest)[0]! = p0 := rfl
                            simp only [hlenpos, decide_true, Bool.and_true, hget0]
                            cases hwin : startsWithWindowsDriveLetter (String.ofList (cs.drop ptr))
                            · simp only [startsWithWindowsDriveLetterList, hwin, Bool.not_false, Bool.true_and]
                              cases hnorm : isNormalizedWindowsDriveLetter p0.val
                              · simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; close_next_enc enc0
                              · simp only [↓reduceDIte, ↓reduceIte]; close_next_enc enc0
                            · simp only [startsWithWindowsDriveLetterList, hwin, Bool.not_true, Bool.false_and,
                                Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                              close_next_enc enc0
              · have hbff : (b.scheme.val == "file") = false := Bool.eq_false_iff.mpr hbf
                simp_stepm
                simp only [hf1, hf2, Bool.or_self, hbff, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                close_next_enc enc0

local macro "solve_filehost_flush" hostFn:ident "," uts:ident "," enc0:ident "," s:ident : tactic => `(tactic| (
  (try simp_stepm)
  by_cases hwin : isWindowsDriveLetter (String.ofList ($s).buffer) = true
  · simp only [hwin, ↓reduceDIte, ↓reduceIte]; close_next_enc $enc0
  · have hwinf : isWindowsDriveLetter (String.ofList ($s).buffer) = false := Bool.eq_false_iff.mpr hwin
    simp only [hwinf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
    by_cases hbuf : ($s).buffer.isEmpty = true
    · simp only [hbuf, ↓reduceDIte, ↓reduceIte]
      close_next_enc $enc0
    · have hbuff : ($s).buffer.isEmpty = false := Bool.eq_false_iff.mpr hbuf
      simp only [hbuff, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
      cases hv : (($hostFn) ($uts) (String.ofList ($s).buffer) (!($s).url.isSpecial)).value with
      | none =>
          simp only [URLRecord.isNotSpecial, hv]
          (try simp_stepm); simp [stepRunMatchesClean]
      | some h =>
          simp only [URLRecord.isNotSpecial, hv]
          have hbeq := host_beq_localhost h
          cases h with
          | domain d =>
              by_cases hloc : (d.val.val == "localhost") = true
              · simp only [hloc] at hbeq
                simp only [hbeq, hloc, ↓reduceIte]
                (try simp_stepm); close_next_enc $enc0
              · have hlocf : (d.val.val == "localhost") = false := Bool.eq_false_iff.mpr hloc
                simp only [hlocf] at hbeq
                simp only [hbeq, hlocf, Bool.false_eq_true, ↓reduceIte]
                (try simp_stepm); close_next_enc $enc0
          | ipv4 a => simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; close_next_enc $enc0
          | ipv6 ps => simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; close_next_enc $enc0
          | «opaque» o => simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; close_next_enc $enc0
          | empty => simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; close_next_enc $enc0
))

private theorem stepFileHost_matches_clean (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .fileHost (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_fileHost hostFn uts base none (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepFileHostClean hostFn uts cs s) := by
  unfold basicURLParserFullWith_step_fileHost stepFileHostClean
  simp_stepm
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      solve_filehost_flush hostFn, uts, enc0, s
  | some ch =>
      have _ := getElem?_some_lt' h0
      simp_stepm
      by_cases hdelim : (ch == '/' || ch == '\\' || ch == '?' || ch == '#') = true
      · simp only [hdelim, ↓reduceDIte, ↓reduceIte]
        solve_filehost_flush hostFn, uts, enc0, s
      · have hdelimf : (ch == '/' || ch == '\\' || ch == '?' || ch == '#') = false :=
          Bool.eq_false_iff.mpr hdelim
        simp only [hdelimf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        close_next_enc enc0

private theorem stepPathStartClean_special_other {cs : List Char} {s : URLMachineState} {ch : Char}
    (hsp : s.url.isSpecial = true) (h0 : cs[s.ptr]? = some ch) (h1 : ch ≠ '/') (h2 : ch ≠ '\\') :
    stepPathStartClean cs s = .next { s with state := .path } := by
  unfold stepPathStartClean
  simp only [hsp, ↓reduceIte, h0]
  split
  · next heq => cases heq; contradiction
  · next heq => cases heq; contradiction
  · rfl

private theorem stepPathStartClean_nonspecial_other {cs : List Char} {s : URLMachineState} {ch : Char}
    (hspf : s.url.isSpecial = false) (h0 : cs[s.ptr]? = some ch)
    (h1 : ch ≠ '?') (h2 : ch ≠ '#') (h3 : ch ≠ '/') :
    stepPathStartClean cs s = .next { s with state := .path } := by
  unfold stepPathStartClean
  simp only [hspf, Bool.false_eq_true, ↓reduceIte, h0]

private theorem stepPathStart_matches_clean (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .pathStart (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_pathStart base none (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepPathStartClean cs s) := by
  unfold basicURLParserFullWith_step_pathStart
  simp_stepm
  by_cases hsp : s.url.isSpecial = true
  · simp only [hsp, ↓reduceDIte]
    cases h0 : cs[s.ptr]? with
    | none =>
        have _ := getElem?_none_ge h0
        unfold stepPathStartClean; simp only [hsp, ↓reduceIte, h0]
        close_next_enc enc0
    | some ch =>
        have _ := getElem?_some_lt' h0
        by_cases h1 : ch = '/'
        · subst h1; unfold stepPathStartClean; simp only [hsp, ↓reduceIte, h0]; close_next_enc enc0
        · by_cases h2 : ch = '\\'
          · subst h2; unfold stepPathStartClean; simp only [hsp, ↓reduceIte, h0]; close_next_enc enc0
          · rw [stepPathStartClean_special_other hsp h0 h1 h2]
            have hf1 : (ch != '/') = true := by simp [bne, beq_false_of_ne h1]
            have hf2 : (ch != '\\') = true := by simp [bne, beq_false_of_ne h2]
            have hf2eq : (ch == '\\') = false := beq_false_of_ne h2
            (try simp_stepm)
            simp only [hf1, hf2, hf2eq, Bool.and_self, Bool.false_eq_true, ↓reduceDIte]
            close_next_enc enc0
  · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
    simp only [hspf, Bool.false_eq_true, ↓reduceDIte]
    cases h0 : cs[s.ptr]? with
    | none =>
        have _ := getElem?_none_ge h0
        unfold stepPathStartClean; simp only [hspf, Bool.false_eq_true, ↓reduceIte, h0]
        close_done
    | some ch =>
        have _ := getElem?_some_lt' h0
        by_cases h1 : ch = '?'
        · subst h1; unfold stepPathStartClean; simp only [hspf, Bool.false_eq_true, ↓reduceIte, h0]; close_next_enc enc0
        · by_cases h2 : ch = '#'
          · subst h2; unfold stepPathStartClean; simp only [hspf, Bool.false_eq_true, ↓reduceIte, h0]; close_next_enc enc0
          · by_cases h3 : ch = '/'
            · subst h3; unfold stepPathStartClean; simp only [hspf, Bool.false_eq_true, ↓reduceIte, h0]; close_next_enc enc0
            · rw [stepPathStartClean_nonspecial_other hspf h0 h1 h2 h3]
              have hf1 : (ch == '?') = false := beq_false_of_ne h1
              have hf2 : (ch == '#') = false := beq_false_of_ne h2
              have hf3 : (ch != '/') = true := by simp [bne, beq_false_of_ne h3]
              simp_stepm
              simp only [hf1, hf2, hf3, Bool.false_eq_true, ↓reduceDIte]
              close_next_enc enc0

private theorem replaceAt_isASCII {buf : List Char} (hbuf : Infra.isASCIIString (String.ofList buf) = true) :
    isASCIIString (String.ofList (Bikeshed2Lean.replaceAt buf 1 ':')) = true := by
  simp only [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
    String.toList_ofList, List.all_eq_true] at hbuf ⊢
  intro c hc
  rcases Bikeshed2Lean.mem_replaceAt buf 1 ':' hc with hm | rfl
  · exact hbuf c hm
  · decide

private theorem shortenPath_list_eq (sch us pw : Infra.ASCIIString) (ho : Option Host) (po : Option UInt16)
    (ps : List Infra.ASCIIString) (sq sf : Option Infra.ASCIIString)
    (h : URLRecord.opaquePath ⟨sch, us, pw, ho, po, .list ps, sq, sf⟩ = false) :
    URLRecord.shortenPath ⟨sch, us, pw, ho, po, .list ps, sq, sf⟩ h =
      ⟨sch, us, pw, ho, po, .list (if ((sch.val == "file") && (ps.length == 1) && isNormalizedWindowsDriveLetter ps[0]!.val) = true then ps else ps.dropLast), sq, sf⟩ := by
  unfold URLRecord.shortenPath Infra.listSize
  dsimp only
  split <;> rfl

private theorem shortenPathModel_list_eq (sch us pw : Infra.ASCIIString) (ho : Option Host) (po : Option UInt16)
    (ps : List Infra.ASCIIString) (sq sf : Option Infra.ASCIIString) :
    shortenPathModel ⟨sch, us, pw, ho, po, .list ps, sq, sf⟩ =
      ⟨sch, us, pw, ho, po, .list (if ((sch.val == "file") && (ps.length == 1) && isNormalizedWindowsDriveLetter ps[0]!.val) = true then ps else ps.dropLast), sq, sf⟩ := by
  unfold shortenPathModel
  dsimp only
  split <;> rfl

private theorem stepPath_matches_clean_none (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (h0 : cs[s.ptr]? = none)
    (hinv : basicURLParserFullWith_inv base .path (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_path base none (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepPathClean cs s) := by
  rcases s with ⟨⟨sch, us, pw, ho, po, spath, sq, sf⟩, st, buf, as, ib, pts, ptr, errs⟩
  dsimp only at hptr h0
  have _ := getElem?_none_ge h0
  have hno : URLRecord.opaquePath ⟨sch, us, pw, ho, po, spath, sq, sf⟩ = false := hinv.2.2.1
  have hbuf_asc : Infra.isASCIIString (String.ofList buf) = true := hinv.2.2.2
  cases spath with
  | «opaque» _ => simp [URLRecord.opaquePath] at hno
  | list ps =>
      unfold basicURLParserFullWith_step_path stepPathClean
      rw [run_bind_currentChar_none h0 _ _ rfl rfl]
      simp only [h0]
      unfold applyPathSegment
      simp_stepm
      simp only [isDoubleDotSegmentStr, isSingleDotSegmentStr, isASCIIString, hbuf_asc, ↓reduceDIte]
      by_cases hdd : isDoubleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = true
      · simp only [hdd, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
        have hp : (URLRecord.shortenPath ⟨sch, us, pw, ho, po, .list ps, sq, sf⟩ hno).path =
            .list (if ((sch.val == "file") && (ps.length == 1) && isNormalizedWindowsDriveLetter ps[0]!.val) = true then ps else ps.dropLast) :=
          congrArg URLRecord.path (shortenPath_list_eq sch us pw ho po ps sq sf hno)
        split
        · next _ps hps =>
            rw [hp, URLPath.list.injEq] at hps
            subst hps
            rw [shortenPath_list_eq, shortenPathModel_list_eq]
            simp only [appendPathSegment]
            close_done
        · next _ hbad =>
            rw [hp] at hbad; cases hbad
      · have hddf : isDoubleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = false := Bool.eq_false_iff.mpr hdd
        simp only [hddf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        by_cases hsd : isSingleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = true
        · simp only [hsd, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
          dsimp only [appendPathSegment]
          close_done
        · have hsdf : isSingleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = false := Bool.eq_false_iff.mpr hsd
          simp only [hsdf, Bool.false_eq_true, Bool.not_false, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
          by_cases hdrv : ((sch.val == "file") && ps.isEmpty && isWindowsDriveLetter (String.ofList buf)) = true
          · have hwin : isWindowsDriveLetter (String.ofList buf) = true := (Bool.and_eq_true _ _ |>.mp hdrv).2
            simp only [URLRecord.pathList, hdrv, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
            have hrep := replaceAt_drive_eq buf hwin
            have hasc_rep : isASCIIString (normalizeWindowsDriveLetter (String.ofList buf)) = true := by
              rw [← hrep]; exact replaceAt_isASCII hbuf_asc
            simp only [toASCIIStringOrEmpty_of_isASCII hasc_rep, appendPathSegment]
            have hstr_eq : (⟨String.ofList (Bikeshed2Lean.replaceAt buf 1 ':'), replaceAt_isASCII hbuf_asc⟩ : Infra.ASCIIString) =
                ⟨normalizeWindowsDriveLetter (String.ofList buf), hasc_rep⟩ := Infra.ASCIIString.ext hrep
            rw [hstr_eq]
            close_done
          · have hdrvf : ((sch.val == "file") && ps.isEmpty && isWindowsDriveLetter (String.ofList buf)) = false :=
              Bool.eq_false_iff.mpr hdrv
            simp only [URLRecord.pathList, hdrvf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
            simp only [toASCIIStringOrEmpty_of_isASCII hbuf_asc, appendPathSegment]
            close_done

private theorem stepPath_matches_clean_delim (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) {ch : Char} (h0 : cs[s.ptr]? = some ch)
    (hdelim : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true)
    (hinv : basicURLParserFullWith_inv base .path (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_path base none (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepPathClean cs s) := by
  rcases s with ⟨⟨sch, us, pw, ho, po, spath, sq, sf⟩, st, buf, as, ib, pts, ptr, errs⟩
  dsimp only at hptr h0 hdelim
  have _ := getElem?_some_lt' h0
  have hno : URLRecord.opaquePath ⟨sch, us, pw, ho, po, spath, sq, sf⟩ = false := hinv.2.2.1
  have hbuf_asc : Infra.isASCIIString (String.ofList buf) = true := hinv.2.2.2
  cases spath with
  | «opaque» _ => simp [URLRecord.opaquePath] at hno
  | list ps =>
      have hch_cases : ch = '/' ∨ ch = '?' ∨ ch = '#' ∨
          (ch = '\\' ∧ URLRecord.isSpecial ⟨sch, us, pw, ho, po, .list ps, sq, sf⟩ = true) := by
        cases h1 : ch == '/'
        · cases h2 : ch == '?'
          · cases h3 : ch == '#'
            · simp only [h1, h2, h3, Bool.false_or, Bool.and_eq_true] at hdelim
              exact Or.inr (Or.inr (Or.inr ⟨eq_of_beq hdelim.2, hdelim.1⟩))
            · exact Or.inr (Or.inr (Or.inl (eq_of_beq h3)))
          · exact Or.inr (Or.inl (eq_of_beq h2))
        · exact Or.inl (eq_of_beq h1)
      have hsh_path : (URLRecord.shortenPath ⟨sch, us, pw, ho, po, .list ps, sq, sf⟩ hno).path =
          .list (if ((sch.val == "file") && (ps.length == 1) && isNormalizedWindowsDriveLetter ps[0]!.val) = true then ps else ps.dropLast) :=
        congrArg URLRecord.path (shortenPath_list_eq sch us pw ho po ps sq sf hno)
      rcases hch_cases with rfl | rfl | rfl | ⟨rfl, hsp_ps⟩
      · unfold basicURLParserFullWith_step_path stepPathClean
        rw [run_bind_currentChar_some h0 _ _ rfl rfl]
        simp only [h0]
        unfold applyPathSegment
        simp_stepm
        simp only [isDoubleDotSegmentStr, isSingleDotSegmentStr, isASCIIString, hbuf_asc, ↓reduceDIte]
        by_cases hdd : isDoubleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = true
        · simp only [hdd, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
          rw [shortenPath_list_eq, shortenPathModel_list_eq]
          close_next_enc enc0
        · have hddf : isDoubleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = false := Bool.eq_false_iff.mpr hdd
          simp only [hddf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
          by_cases hsd : isSingleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = true
          · simp only [hsd]; close_next_enc enc0
          · have hsdf : isSingleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = false := Bool.eq_false_iff.mpr hsd
            simp only [hsdf]; (try simp_stepm)
            by_cases hdrv : ((sch.val == "file") && ps.isEmpty && isWindowsDriveLetter (String.ofList buf)) = true
            · have hwin : isWindowsDriveLetter (String.ofList buf) = true := (Bool.and_eq_true _ _ |>.mp hdrv).2
              simp only [URLRecord.pathList, hdrv, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
              have hrep := replaceAt_drive_eq buf hwin
              have hasc_rep : isASCIIString (normalizeWindowsDriveLetter (String.ofList buf)) = true := by
                rw [← hrep]; exact replaceAt_isASCII hbuf_asc
              simp only [toASCIIStringOrEmpty_of_isASCII hasc_rep, appendPathSegment]
              have hstr_eq : (⟨String.ofList (Bikeshed2Lean.replaceAt buf 1 ':'), replaceAt_isASCII hbuf_asc⟩ : Infra.ASCIIString) =
                  ⟨normalizeWindowsDriveLetter (String.ofList buf), hasc_rep⟩ := Infra.ASCIIString.ext hrep
              rw [hstr_eq]; close_next_enc enc0
            · have hdrvf : ((sch.val == "file") && ps.isEmpty && isWindowsDriveLetter (String.ofList buf)) = false :=
                Bool.eq_false_iff.mpr hdrv
              simp only [URLRecord.pathList, hdrvf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
              simp only [toASCIIStringOrEmpty_of_isASCII hbuf_asc, appendPathSegment]
              close_next_enc enc0
      · unfold basicURLParserFullWith_step_path stepPathClean
        rw [run_bind_currentChar_some h0 _ _ rfl rfl]
        simp only [h0]
        unfold applyPathSegment
        simp_stepm
        simp only [isDoubleDotSegmentStr, isSingleDotSegmentStr, isASCIIString, hbuf_asc, ↓reduceDIte]
        by_cases hdd : isDoubleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = true
        · simp only [hdd, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
          split
          · next _ps hps =>
              rw [hsh_path, URLPath.list.injEq] at hps
              subst hps
              rw [shortenPath_list_eq, shortenPathModel_list_eq]
              simp only [appendPathSegment]
              close_next_enc enc0
          · next _ hbad =>
              rw [hsh_path] at hbad; cases hbad
        · have hddf : isDoubleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = false := Bool.eq_false_iff.mpr hdd
          simp only [hddf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
          by_cases hsd : isSingleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = true
          · simp only [hsd, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
            simp only [appendPathSegment]; close_next_enc enc0
          · have hsdf : isSingleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = false := Bool.eq_false_iff.mpr hsd
            simp only [hsdf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
            by_cases hdrv : ((sch.val == "file") && ps.isEmpty && isWindowsDriveLetter (String.ofList buf)) = true
            · have hwin : isWindowsDriveLetter (String.ofList buf) = true := (Bool.and_eq_true _ _ |>.mp hdrv).2
              simp only [URLRecord.pathList, hdrv, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
              have hrep := replaceAt_drive_eq buf hwin
              have hasc_rep : isASCIIString (normalizeWindowsDriveLetter (String.ofList buf)) = true := by
                rw [← hrep]; exact replaceAt_isASCII hbuf_asc
              simp only [toASCIIStringOrEmpty_of_isASCII hasc_rep, appendPathSegment]
              have hstr_eq : (⟨String.ofList (Bikeshed2Lean.replaceAt buf 1 ':'), replaceAt_isASCII hbuf_asc⟩ : Infra.ASCIIString) =
                  ⟨normalizeWindowsDriveLetter (String.ofList buf), hasc_rep⟩ := Infra.ASCIIString.ext hrep
              rw [hstr_eq]; close_next_enc enc0
            · have hdrvf : ((sch.val == "file") && ps.isEmpty && isWindowsDriveLetter (String.ofList buf)) = false :=
                Bool.eq_false_iff.mpr hdrv
              simp only [URLRecord.pathList, hdrvf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
              simp only [toASCIIStringOrEmpty_of_isASCII hbuf_asc, appendPathSegment]
              close_next_enc enc0
      · unfold basicURLParserFullWith_step_path stepPathClean
        rw [run_bind_currentChar_some h0 _ _ rfl rfl]
        simp only [h0]
        unfold applyPathSegment
        simp_stepm
        simp only [isDoubleDotSegmentStr, isSingleDotSegmentStr, isASCIIString, hbuf_asc, ↓reduceDIte]
        by_cases hdd : isDoubleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = true
        · simp only [hdd, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
          split
          · next _ps hps =>
              rw [hsh_path, URLPath.list.injEq] at hps
              subst hps
              rw [shortenPath_list_eq, shortenPathModel_list_eq]
              simp only [appendPathSegment]
              close_next_enc enc0
          · next _ hbad =>
              rw [hsh_path] at hbad; cases hbad
        · have hddf : isDoubleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = false := Bool.eq_false_iff.mpr hdd
          simp only [hddf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
          by_cases hsd : isSingleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = true
          · simp only [hsd, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
            simp only [appendPathSegment]; close_next_enc enc0
          · have hsdf : isSingleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = false := Bool.eq_false_iff.mpr hsd
            simp only [hsdf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
            by_cases hdrv : ((sch.val == "file") && ps.isEmpty && isWindowsDriveLetter (String.ofList buf)) = true
            · have hwin : isWindowsDriveLetter (String.ofList buf) = true := (Bool.and_eq_true _ _ |>.mp hdrv).2
              simp only [URLRecord.pathList, hdrv, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
              have hrep := replaceAt_drive_eq buf hwin
              have hasc_rep : isASCIIString (normalizeWindowsDriveLetter (String.ofList buf)) = true := by
                rw [← hrep]; exact replaceAt_isASCII hbuf_asc
              simp only [toASCIIStringOrEmpty_of_isASCII hasc_rep, appendPathSegment]
              have hstr_eq : (⟨String.ofList (Bikeshed2Lean.replaceAt buf 1 ':'), replaceAt_isASCII hbuf_asc⟩ : Infra.ASCIIString) =
                  ⟨normalizeWindowsDriveLetter (String.ofList buf), hasc_rep⟩ := Infra.ASCIIString.ext hrep
              rw [hstr_eq]; close_next_enc enc0
            · have hdrvf : ((sch.val == "file") && ps.isEmpty && isWindowsDriveLetter (String.ofList buf)) = false :=
                Bool.eq_false_iff.mpr hdrv
              simp only [URLRecord.pathList, hdrvf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
              simp only [toASCIIStringOrEmpty_of_isASCII hbuf_asc, appendPathSegment]
              close_next_enc enc0
      · have hsp_sh : (URLRecord.shortenPath ⟨sch, us, pw, ho, po, .list ps, sq, sf⟩ hno).isSpecial = true := by
          rw [shortenPath_list_eq]; exact hsp_ps
        unfold basicURLParserFullWith_step_path stepPathClean
        rw [run_bind_currentChar_some h0 _ _ rfl rfl]
        simp only [h0, hsp_ps, hsp_sh]
        unfold applyPathSegment
        simp_stepm
        simp only [hsp_ps, ↓reduceIte, isDoubleDotSegmentStr, isSingleDotSegmentStr, isASCIIString, hbuf_asc, ↓reduceDIte]
        by_cases hdd : isDoubleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = true
        · simp only [hdd, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
          rw [shortenPath_list_eq, shortenPathModel_list_eq]
          close_next_enc enc0
        · have hddf : isDoubleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = false := Bool.eq_false_iff.mpr hdd
          simp only [hddf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
          by_cases hsd : isSingleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = true
          · simp only [hsd, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            close_next_enc enc0
          · have hsdf : isSingleDotSegment ⟨String.ofList buf, hbuf_asc⟩ = false := Bool.eq_false_iff.mpr hsd
            simp only [hsdf]; (try simp_stepm)
            by_cases hdrv : ((sch.val == "file") && ps.isEmpty && isWindowsDriveLetter (String.ofList buf)) = true
            · have hwin : isWindowsDriveLetter (String.ofList buf) = true := (Bool.and_eq_true _ _ |>.mp hdrv).2
              simp only [URLRecord.pathList, hdrv, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
              have hrep := replaceAt_drive_eq buf hwin
              have hasc_rep : isASCIIString (normalizeWindowsDriveLetter (String.ofList buf)) = true := by
                rw [← hrep]; exact replaceAt_isASCII hbuf_asc
              simp only [toASCIIStringOrEmpty_of_isASCII hasc_rep, appendPathSegment]
              have hstr_eq : (⟨String.ofList (Bikeshed2Lean.replaceAt buf 1 ':'), replaceAt_isASCII hbuf_asc⟩ : Infra.ASCIIString) =
                  ⟨normalizeWindowsDriveLetter (String.ofList buf), hasc_rep⟩ := Infra.ASCIIString.ext hrep
              rw [hstr_eq]; close_next_enc enc0
            · have hdrvf : ((sch.val == "file") && ps.isEmpty && isWindowsDriveLetter (String.ofList buf)) = false :=
                Bool.eq_false_iff.mpr hdrv
              simp only [URLRecord.pathList, hdrvf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
              simp only [toASCIIStringOrEmpty_of_isASCII hbuf_asc, appendPathSegment]
              close_next_enc enc0

private theorem stepPath_matches_clean (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .path (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_path base none (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepPathClean cs s) := by
  cases h0 : cs[s.ptr]? with
  | none => exact stepPath_matches_clean_none enc0 cs base s hptr h0 hinv
  | some ch =>
      by_cases hdelim : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
      · exact stepPath_matches_clean_delim enc0 cs base s hptr h0 hdelim hinv
      · have _ := getElem?_some_lt' h0
        have hdelimf : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false :=
          Bool.eq_false_iff.mpr hdelim
        have hdelimf' : ((ch == '/') || (s.url.isSpecial && (ch == '\\')) || ((ch == '?') || (ch == '#'))) = false := by
          cases h1 : ch == '/' <;> cases h2 : ch == '?' <;> cases h3 : ch == '#' <;>
            cases h4 : s.url.isSpecial <;> cases h5 : ch == '\\' <;> simp_all
        unfold basicURLParserFullWith_step_path stepPathClean
        rw [run_bind_currentChar_some h0 _ _ rfl rfl]
        simp only [h0]
        simp_stepm
        simp only [hdelimf, hdelimf', Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        (try simp_stepm)
        have henc : (utf8PercentEncodeScalar ch PercentEncodeSet.path).val =
            String.ofList (utf8PercentEncodeCharList inPathEncodeSet ch) :=
          utf8PercentEncodeScalar_eq ch .path (by decide)
        rw [henc]
        by_cases hc1 : (!isURLCodePoint ch && ch != '%') = true <;>
          by_cases hc2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true
        · simp only [hc1, ↓reduceDIte]; (try simp_stepm)
          simp only [hc2, ↓reduceDIte]; (try simp_stepm)
          have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
          simp only [hc1, hc2, ↓reduceIte] at herr
          rw [herr]; close_next_enc enc0
        · have hc2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr hc2
          simp only [hc1, ↓reduceDIte]; (try simp_stepm)
          simp only [hc2f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
          have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
          simp only [hc1, hc2f, Bool.false_eq_true, ↓reduceIte] at herr
          rw [herr]; close_next_enc enc0
        · have hc1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr hc1
          simp only [hc1f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
          simp only [hc2, ↓reduceDIte]; (try simp_stepm)
          have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
          simp only [hc1f, hc2, Bool.false_eq_true, ↓reduceIte] at herr
          rw [herr]; close_next_enc enc0
        · have hc1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr hc1
          have hc2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr hc2
          simp only [hc1f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
          simp only [hc2f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
          have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
          simp only [hc1f, hc2f, Bool.false_eq_true, ↓reduceIte] at herr
          rw [← herr]; close_next_enc enc0

private theorem stepOpaquePath_matches_clean (enc0 : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hinv : basicURLParserFullWith_inv base .opaquePath (toStepState enc0 cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_opaquePath base (toStepState enc0 cs s).env hinv).run.run (toStepState enc0 cs s))
      (stepOpaquePathClean cs s) := by
  rcases s with ⟨⟨sch, us, pw, ho, po, spath, sq, sf⟩, st, buf, as, ib, pts, ptr, errs⟩
  dsimp only at hptr
  have hop : URLRecord.opaquePath ⟨sch, us, pw, ho, po, spath, sq, sf⟩ = true := hinv.2.2
  cases spath with
  | list _ => simp [URLRecord.opaquePath] at hop
  | «opaque» opq =>
      unfold basicURLParserFullWith_step_opaquePath stepOpaquePathClean
      cases h0 : cs[ptr]? with
      | none =>
          have _ := getElem?_none_ge h0
          rw [run_bind_currentChar_none h0 _ _ rfl rfl]
          simp_stepm
          close_done
      | some ch =>
          have _ := getElem?_some_lt' h0
          rw [run_bind_currentChar_some h0 _ _ rfl rfl, run_bind_remaining_nat _ _ rfl rfl]
          by_cases h1 : ch = '?'
          · subst h1; close_next_enc enc0
          · by_cases h2 : ch = '#'
            · subst h2; close_next_enc enc0
            · by_cases h3 : ch = ' '
              · subst h3
                simp_stepm
                by_cases hnd : (cs[ptr + 1]? == some '?' || cs[ptr + 1]? == some '#') = true
                · simp only [hnd, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
                  dsimp only [appendOpaquePath]
                  close_next_enc enc0
                · have hndf : (cs[ptr + 1]? == some '?' || cs[ptr + 1]? == some '#') = false :=
                    Bool.eq_false_iff.mpr hnd
                  simp only [hndf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; (try simp_stepm)
                  dsimp only [appendOpaquePath]
                  have hpush : (⟨opq.val.push ' ', by
                      have _hv := opq.valid
                      simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
                        String.toList_push, List.all_append, List.all_cons, List.all_nil,
                        Bool.and_true, Bool.and_eq_true] at _hv ⊢
                      refine ⟨_hv, ?_⟩; decide⟩ : Infra.ASCIIString) =
                      opq ++ ⟨" ", by decide⟩ :=
                    Infra.ASCIIString.ext (by apply String.ext; simp)
                  rw [hpush]
                  close_next_enc enc0
              · have hf1 : (ch == '?') = false := beq_false_of_ne h1
                have hf2 : (ch == '#') = false := beq_false_of_ne h2
                have hf3 : (ch == ' ') = false := beq_false_of_ne h3
                simp_stepm
                simp only [hf1, hf2, hf3, Bool.false_eq_true, ↓reduceDIte]
                (try simp_stepm)
                have henc : (utf8PercentEncodeScalar ch PercentEncodeSet.c0Control).val =
                    String.ofList (utf8PercentEncodeCharList inC0EncodeSet ch) :=
                  utf8PercentEncodeScalar_eq ch .c0Control (by decide)
                have hcat : (⟨opq.val ++ (utf8PercentEncodeScalar ch PercentEncodeSet.c0Control).val, by
                    have _h1 := opq.valid
                    have _h2 := (utf8PercentEncodeScalar ch PercentEncodeSet.c0Control).valid
                    simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
                      String.toList_append, List.all_append, Bool.and_eq_true] at _h1 _h2 ⊢
                    exact ⟨_h1, _h2⟩⟩ : Infra.ASCIIString) =
                    opq ++ ⟨String.ofList (utf8PercentEncodeCharList inC0EncodeSet ch), utf8PercentEncodeCharList_c0_isASCII ch⟩ :=
                  Infra.ASCIIString.ext (by simp [henc])
                simp only [appendOpaquePath]
                by_cases hc1 : (!isURLCodePoint ch && ch != '%') = true <;>
                  by_cases hc2 : (ch == '%' && !hasTwoHexAfter cs ptr) = true
                · simp only [hc1, ↓reduceDIte]; (try simp_stepm)
                  simp only [hc2, ↓reduceDIte]; (try simp_stepm)
                  have herr := validateURLUnit_step_errors cs ptr ch errs
                  simp only [hc1, hc2, ↓reduceIte] at herr
                  rw [herr, hcat]; close_next_enc enc0
                · have hc2f : (ch == '%' && !hasTwoHexAfter cs ptr) = false := Bool.eq_false_iff.mpr hc2
                  simp only [hc1, ↓reduceDIte]; (try simp_stepm)
                  simp only [hc2f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
                  have herr := validateURLUnit_step_errors cs ptr ch errs
                  simp only [hc1, hc2f, Bool.false_eq_true, ↓reduceIte] at herr
                  rw [herr, hcat]; close_next_enc enc0
                · have hc1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr hc1
                  simp only [hc1f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
                  simp only [hc2, ↓reduceDIte]; (try simp_stepm)
                  have herr := validateURLUnit_step_errors cs ptr ch errs
                  simp only [hc1f, hc2, Bool.false_eq_true, ↓reduceIte] at herr
                  rw [herr, hcat]; close_next_enc enc0
                · have hc1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr hc1
                  have hc2f : (ch == '%' && !hasTwoHexAfter cs ptr) = false := Bool.eq_false_iff.mpr hc2
                  simp only [hc1f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
                  simp only [hc2f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
                  have herr := validateURLUnit_step_errors cs ptr ch errs
                  simp only [hc1f, hc2f, Bool.false_eq_true, ↓reduceIte] at herr
                  rw [← herr, hcat]; close_next_enc enc0

private theorem stepQuery_matches_clean (enc0 actualEnc : Encoding.Encoding) (cs : List Char)
    (base : Option URLRecord) (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .query)
    (henc : encodingMatches enc0 s actualEnc)
    (hinv : basicURLParserFullWith_inv base .query (toStepState actualEnc cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_query base none (toStepState actualEnc cs s).env hinv).run.run (toStepState actualEnc cs s))
      (stepQueryClean enc0.toQueryEncoder cs s) := by
  let forceUTF8 : Bool := (!s.url.isSpecial || s.url.scheme.val == "ws" || s.url.scheme.val == "wss")
  let effEnc : Encoding.Encoding := if actualEnc != .utf8 && forceUTF8 then .utf8 else actualEnc
  have heff_match : ∀ (st' : URLParserState) (s' : URLMachineState),
      st' ∈ [URLParserState.query, .fragment] → s'.state = st' → s'.url.scheme = s.url.scheme →
      encodingMatches enc0 s' effEnc := by
    intro st' s' hmem hst' hsch'
    have hsp' : s'.url.isSpecial = s.url.isSpecial := by simp [URLRecord.isSpecial, hsch']
    dsimp only [effEnc, forceUTF8]
    by_cases hf : (!s.url.isSpecial || s.url.scheme.val == "ws" || s.url.scheme.val == "wss") = true
    · cases actualEnc with
      | utf8 =>
          right; exact ⟨rfl, hst' ▸ hmem, by simpa [hsp', hsch'] using hf⟩
      | replacement =>
          simp only [show (Encoding.replacement != Encoding.utf8) = true from rfl, hf, Bool.and_self, ↓reduceIte]
          right; exact ⟨rfl, hst' ▸ hmem, by simpa [hsp', hsch'] using hf⟩
      | utf16be =>
          simp only [show (Encoding.utf16be != Encoding.utf8) = true from rfl, hf, Bool.and_self, ↓reduceIte]
          right; exact ⟨rfl, hst' ▸ hmem, by simpa [hsp', hsch'] using hf⟩
      | utf16le =>
          simp only [show (Encoding.utf16le != Encoding.utf8) = true from rfl, hf, Bool.and_self, ↓reduceIte]
          right; exact ⟨rfl, hst' ▸ hmem, by simpa [hsp', hsch'] using hf⟩
      | custom n f =>
          simp only [show (Encoding.Encoding.custom n f != Encoding.utf8) = true from rfl, hf, Bool.and_self, ↓reduceIte]
          right; exact ⟨rfl, hst' ▸ hmem, by simpa [hsp', hsch'] using hf⟩
    · have hff : (!s.url.isSpecial || s.url.scheme.val == "ws" || s.url.scheme.val == "wss") = false :=
        Bool.eq_false_iff.mpr hf
      simp only [hff, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rcases henc with rfl | ⟨_, _, hforce⟩
      · left; rfl
      · rw [hff] at hforce; cases hforce
  have heff_query : ∀ (h_assert : effEnc = .utf8 ∨
        (if s.url.isSpecial then PercentEncodeSet.specialQuery else .query) = .specialQuery ∨
        (if s.url.isSpecial then PercentEncodeSet.specialQuery else .query) = .formUrlencoded),
      percentEncodeAfterEncoding effEnc (String.ofList s.buffer)
        (if s.url.isSpecial then .specialQuery else .query) h_assert =
      encodeQueryForSchemeRaw enc0.toQueryEncoder s.url.scheme (String.ofList s.buffer) := by
    intro h_assert
    unfold encodeQueryForSchemeRaw utf8QueryEncoder Encoding.Encoding.toQueryEncoder
    dsimp only [effEnc, forceUTF8, URLRecord.isSpecial] at h_assert ⊢
    by_cases hf : (!isSpecialScheme s.url.scheme || (s.url.scheme.val == "ws" || s.url.scheme.val == "wss")) = true
    · have hf' : (!isSpecialScheme s.url.scheme || s.url.scheme.val == "ws" || s.url.scheme.val == "wss") = true := by
        simpa [Bool.or_assoc] using hf
      simp only [hf, hf', Bool.and_true, ↓reduceIte]
      cases actualEnc with
      | utf8 =>
          have hself : (Encoding.utf8 != Encoding.utf8) = false := rfl
          simp only [hself, Bool.false_eq_true, ↓reduceIte]
          by_cases hs : isSpecialScheme s.url.scheme = true <;> simp [hs]
      | replacement =>
          simp only [show (Encoding.replacement != Encoding.utf8) = true from rfl, ↓reduceIte]
          by_cases hs : isSpecialScheme s.url.scheme = true <;> simp [hs]
      | utf16be =>
          simp only [show (Encoding.utf16be != Encoding.utf8) = true from rfl, ↓reduceIte]
          by_cases hs : isSpecialScheme s.url.scheme = true <;> simp [hs]
      | utf16le =>
          simp only [show (Encoding.utf16le != Encoding.utf8) = true from rfl, ↓reduceIte]
          by_cases hs : isSpecialScheme s.url.scheme = true <;> simp [hs]
      | custom n f =>
          simp only [show (Encoding.Encoding.custom n f != Encoding.utf8) = true from rfl, ↓reduceIte]
          by_cases hs : isSpecialScheme s.url.scheme = true <;> simp [hs]
    · have hff : (!isSpecialScheme s.url.scheme || (s.url.scheme.val == "ws" || s.url.scheme.val == "wss")) = false :=
        Bool.eq_false_iff.mpr hf
      have hff' : (!isSpecialScheme s.url.scheme || s.url.scheme.val == "ws" || s.url.scheme.val == "wss") = false := by
        simpa [Bool.or_assoc] using hff
      simp only [hff, hff', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rcases henc with rfl | ⟨_, _, hforce⟩
      · by_cases hs : isSpecialScheme s.url.scheme = true
        · simp [hs]
        · simp [Bool.or_eq_false_iff] at hff; exact absurd hff.1 hs
      · simp only [URLRecord.isSpecial, hff'] at hforce; cases hforce
  unfold basicURLParserFullWith_step_query stepQueryClean
  have hcond_eq :
      ((actualEnc != .utf8) && (URLRecord.isNotSpecial s.url || (s.url.scheme.val == "ws" || s.url.scheme.val == "wss"))) =
      (actualEnc != .utf8 && forceUTF8) := by
    simp only [forceUTF8, URLRecord.isNotSpecial, Bool.or_assoc]
  by_cases hfe : (actualEnc != .utf8 && forceUTF8) = true
  · have hfe' : ((actualEnc != .utf8) && (URLRecord.isNotSpecial s.url || (s.url.scheme.val == "ws" || s.url.scheme.val == "wss"))) = true := by
      rw [hcond_eq]; exact hfe
    have heff_val : effEnc = .utf8 := by simp [effEnc, hfe]
    rw [heff_val] at heff_match heff_query
    cases h0 : cs[s.ptr]? with
    | none =>
        have _ := getElem?_none_ge h0
        rw [run_bind_currentChar_none h0 _ _ rfl rfl]
        simp_stepm
        simp only [hfe', ↓reduceDIte, appendOption_ascii_eq]
        rw [heff_query]
        close_done
    | some ch =>
        have _ := getElem?_some_lt' h0
        rw [run_bind_currentChar_some h0 _ _ rfl rfl]
        by_cases hh : ch = '#'
        · subst hh
          simp_stepm
          simp only [hfe', ↓reduceDIte, appendOption_ascii_eq, stepRunMatchesClean]
          rw [heff_query]
          refine ⟨by (try dsimp only); omega, Encoding.utf8, heff_match .fragment _ (by simp) rfl rfl, ?_⟩
          congr 1
        · have hhf : (ch == '#') = false := beq_false_of_ne hh
          simp_stepm
          simp only [hfe', hhf, Bool.false_eq_true, ↓reduceDIte]
          (try simp_stepm)
          by_cases hc1 : (!isURLCodePoint ch && ch != '%') = true <;>
            by_cases hc2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true
          · simp only [hc1, hc2, ↓reduceDIte]; (try simp_stepm)
            have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
            simp only [hc1, hc2, ↓reduceIte] at herr
            rw [herr]; simp only [stepRunMatchesClean]
            exact ⟨by (try dsimp only); omega, Encoding.utf8, heff_match .query _ (by simp) hst rfl, by congr 1⟩
          · have hc2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr hc2
            simp only [hc1, hc2f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
            have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
            simp only [hc1, hc2f, Bool.false_eq_true, ↓reduceIte] at herr
            rw [herr]; simp only [stepRunMatchesClean]
            exact ⟨by (try dsimp only); omega, Encoding.utf8, heff_match .query _ (by simp) hst rfl, by congr 1⟩
          · have hc1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr hc1
            simp only [hc1f, hc2, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
            have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
            simp only [hc1f, hc2, Bool.false_eq_true, ↓reduceIte] at herr
            rw [herr]; simp only [stepRunMatchesClean]
            exact ⟨by (try dsimp only); omega, Encoding.utf8, heff_match .query _ (by simp) hst rfl, by congr 1⟩
          · have hc1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr hc1
            have hc2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr hc2
            simp only [hc1f, hc2f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
            have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
            simp only [hc1f, hc2f, Bool.false_eq_true, ↓reduceIte] at herr
            rw [← herr]; simp only [stepRunMatchesClean]
            exact ⟨by (try dsimp only); omega, Encoding.utf8, heff_match .query _ (by simp) hst rfl, by congr 1⟩
  · have hfef : (actualEnc != .utf8 && forceUTF8) = false := Bool.eq_false_iff.mpr hfe
    have hfef' : ((actualEnc != .utf8) && (URLRecord.isNotSpecial s.url || (s.url.scheme.val == "ws" || s.url.scheme.val == "wss"))) = false := by
      rw [hcond_eq]; exact hfef
    have heff_val : effEnc = actualEnc := by simp [effEnc, hfef]
    rw [heff_val] at heff_match heff_query
    cases h0 : cs[s.ptr]? with
    | none =>
        have _ := getElem?_none_ge h0
        rw [run_bind_currentChar_none h0 _ _ rfl rfl]
        simp_stepm
        simp only [hfef', Bool.false_eq_true, ↓reduceDIte, appendOption_ascii_eq]
        rw [heff_query]
        close_done
    | some ch =>
        have _ := getElem?_some_lt' h0
        rw [run_bind_currentChar_some h0 _ _ rfl rfl]
        by_cases hh : ch = '#'
        · subst hh
          simp_stepm
          simp only [hfef', Bool.false_eq_true, ↓reduceDIte, appendOption_ascii_eq, stepRunMatchesClean]
          rw [heff_query]
          refine ⟨by (try dsimp only); omega, actualEnc, heff_match .fragment _ (by simp) rfl rfl, ?_⟩
          congr 1
        · have hhf : (ch == '#') = false := beq_false_of_ne hh
          simp_stepm
          simp only [hfef', hhf, Bool.false_eq_true, ↓reduceDIte]
          (try simp_stepm)
          by_cases hc1 : (!isURLCodePoint ch && ch != '%') = true <;>
            by_cases hc2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true
          · simp only [hc1, hc2, ↓reduceDIte]; (try simp_stepm)
            have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
            simp only [hc1, hc2, ↓reduceIte] at herr
            rw [herr]; simp only [stepRunMatchesClean]
            exact ⟨by (try dsimp only); omega, actualEnc, heff_match .query _ (by simp) hst rfl, by congr 1⟩
          · have hc2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr hc2
            simp only [hc1, hc2f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
            have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
            simp only [hc1, hc2f, Bool.false_eq_true, ↓reduceIte] at herr
            rw [herr]; simp only [stepRunMatchesClean]
            exact ⟨by (try dsimp only); omega, actualEnc, heff_match .query _ (by simp) hst rfl, by congr 1⟩
          · have hc1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr hc1
            simp only [hc1f, hc2, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
            have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
            simp only [hc1f, hc2, Bool.false_eq_true, ↓reduceIte] at herr
            rw [herr]; simp only [stepRunMatchesClean]
            exact ⟨by (try dsimp only); omega, actualEnc, heff_match .query _ (by simp) hst rfl, by congr 1⟩
          · have hc1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr hc1
            have hc2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr hc2
            simp only [hc1f, hc2f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
            have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
            simp only [hc1f, hc2f, Bool.false_eq_true, ↓reduceIte] at herr
            rw [← herr]; simp only [stepRunMatchesClean]
            exact ⟨by (try dsimp only); omega, actualEnc, heff_match .query _ (by simp) hst rfl, by congr 1⟩

private theorem stepFragment_matches_clean (enc0 actualEnc : Encoding.Encoding) (cs : List Char)
    (base : Option URLRecord) (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .fragment)
    (henc : encodingMatches enc0 s actualEnc)
    (hinv : basicURLParserFullWith_inv base .fragment (toStepState actualEnc cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_step_fragment base (toStepState actualEnc cs s).env hinv).run.run (toStepState actualEnc cs s))
      (stepFragmentClean cs s) := by
  unfold basicURLParserFullWith_step_fragment stepFragmentClean
  cases h0 : cs[s.ptr]? with
  | none =>
      have _ := getElem?_none_ge h0
      rw [run_bind_currentChar_none h0 _ _ rfl rfl]
      simp_stepm
      close_done
  | some ch =>
      have _ := getElem?_some_lt' h0
      rw [run_bind_currentChar_some h0 _ _ rfl rfl]
      simp_stepm
      have hencCh : utf8PercentEncodeScalar ch PercentEncodeSet.fragment =
          ⟨String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet ch),
           utf8PercentEncodeCharList_fragment_isASCII ch⟩ :=
        Infra.ASCIIString.ext (utf8PercentEncodeScalar_eq ch .fragment (by decide))
      rw [hencCh]
      simp only [appendOption_ascii_eq]
      have henc' : ∀ errs', encodingMatches enc0
          { s with
            url := { s.url with fragment := some (s.url.fragment.getD Infra.ASCIIString.empty ++
              ⟨String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet ch),
               utf8PercentEncodeCharList_fragment_isASCII ch⟩) },
            ptr := s.ptr + 1,
            errors := errs' } actualEnc := by
        intro errs'
        rcases henc with rfl | ⟨rfl, _, hforce⟩
        · left; rfl
        · right; exact ⟨rfl, by simp [hst], hforce⟩
      by_cases hc1 : (!isURLCodePoint ch && ch != '%') = true <;>
        by_cases hc2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true
      · simp only [hc1, ↓reduceDIte]; (try simp_stepm)
        simp only [hc2, ↓reduceDIte]; (try simp_stepm)
        have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
        simp only [hc1, hc2, ↓reduceIte] at herr
        rw [herr]
        simp only [stepRunMatchesClean]
        exact ⟨by omega, actualEnc, henc' _, by congr 1⟩
      · have hc2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr hc2
        simp only [hc1, ↓reduceDIte]; (try simp_stepm)
        simp only [hc2f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
        have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
        simp only [hc1, hc2f, Bool.false_eq_true, ↓reduceIte] at herr
        rw [herr]
        simp only [stepRunMatchesClean]
        exact ⟨by omega, actualEnc, henc' _, by congr 1⟩
      · have hc1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr hc1
        simp only [hc1f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
        simp only [hc2, ↓reduceDIte]; (try simp_stepm)
        have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
        simp only [hc1f, hc2, Bool.false_eq_true, ↓reduceIte] at herr
        rw [herr]
        simp only [stepRunMatchesClean]
        exact ⟨by omega, actualEnc, henc' _, by congr 1⟩
      · have hc1f : (!isURLCodePoint ch && ch != '%') = false := Bool.eq_false_iff.mpr hc1
        have hc2f : (ch == '%' && !hasTwoHexAfter cs s.ptr) = false := Bool.eq_false_iff.mpr hc2
        simp only [hc1f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
        simp only [hc2f, Bool.false_eq_true, ↓reduceDIte]; (try simp_stepm)
        have herr := validateURLUnit_step_errors cs s.ptr ch s.errors
        simp only [hc1f, hc2f, Bool.false_eq_true, ↓reduceIte] at herr
        rw [← herr]
        simp only [stepRunMatchesClean]
        exact ⟨by omega, actualEnc, henc' _, by congr 1⟩

/-! ## Machine Invariant and Dispatch Equivalence -/

def machineInv (base : Option URLRecord) (s : URLMachineState) : Prop :=
  (s.state = .authority → s.buffer.length ≤ s.ptr) ∧
  (s.state ∈ [URLParserState.schemeStart, .noScheme, .specialRelativeOrAuthority,
              .pathOrAuthority, .relative, .relativeSlash,
              .specialAuthoritySlashes, .specialAuthorityIgnoreSlashes] → s.buffer = []) ∧
  (s.state ∈ [URLParserState.specialRelativeOrAuthority, .relative, .relativeSlash] →
    ∃ b, base = some b ∧ b.opaquePath = false) ∧
  (s.state = .opaquePath → s.url.opaquePath = true) ∧
  (s.state ≠ .opaquePath ∧ s.state ≠ .query ∧ s.state ≠ .fragment → s.url.opaquePath = false)

private theorem encodingMatches_eq_of_not_qf {enc0 actualEnc : Encoding.Encoding} {s : URLMachineState}
    (henc : encodingMatches enc0 s actualEnc)
    (hnq : s.state ≠ .query) (hnf : s.state ≠ .fragment) : actualEnc = enc0 := by
  rcases henc with rfl | ⟨_, hmem, _⟩
  · rfl
  · simp [hnq, hnf] at hmem

theorem dispatch_matches_clean
    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc0 actualEnc : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hinv : machineInv base s)
    (henc : encodingMatches enc0 s actualEnc)
    (hinv_gen : basicURLParserFullWith_inv base s.state (toStepState actualEnc cs s).env) :
    stepRunMatchesClean enc0 cs
      ((basicURLParserFullWith_dispatch hostFn uts base none s.state (toStepState actualEnc cs s).env hinv_gen).run.run
        (toStepState actualEnc cs s))
      (urlStepClean hostFn uts enc0.toQueryEncoder cs base s) := by
  rcases s with ⟨url, st, buf, as, ib, pts, ptr, errs⟩
  cases st
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepSchemeStart_matches_clean actualEnc cs base ⟨url, .schemeStart, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepScheme_matches_clean actualEnc cs base ⟨url, .scheme, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepNoScheme_matches_clean actualEnc cs base ⟨url, .noScheme, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepSpecialRelativeOrAuthority_matches_clean actualEnc cs base ⟨url, .specialRelativeOrAuthority, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepPathOrAuthority_matches_clean actualEnc cs base ⟨url, .pathOrAuthority, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    rcases hinv.2.2.1 (by simp) with ⟨b, rfl, _⟩
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepRelative_matches_clean actualEnc cs b ⟨url, .relative, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    rcases hinv.2.2.1 (by simp) with ⟨b, rfl, _⟩
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepRelativeSlash_matches_clean actualEnc cs b ⟨url, .relativeSlash, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepSpecialAuthoritySlashes_matches_clean actualEnc cs base ⟨url, .specialAuthoritySlashes, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepSpecialAuthorityIgnoreSlashes_matches_clean actualEnc cs base ⟨url, .specialAuthorityIgnoreSlashes, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepAuthority_matches_clean actualEnc cs base ⟨url, .authority, buf, as, ib, pts, ptr, errs⟩ hptr (hinv.1 rfl) hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepHost_matches_clean hostFn uts actualEnc cs base ⟨url, .host, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, basicURLParserFullWith_step_hostname, urlStepClean] using
      stepHost_matches_clean hostFn uts actualEnc cs base ⟨url, .hostname, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepPort_matches_clean actualEnc cs base ⟨url, .port, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepFile_matches_clean actualEnc cs base ⟨url, .file, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepFileSlash_matches_clean actualEnc cs base ⟨url, .fileSlash, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepFileHost_matches_clean hostFn uts actualEnc cs base ⟨url, .fileHost, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepPathStart_matches_clean actualEnc cs base ⟨url, .pathStart, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepPath_matches_clean actualEnc cs base ⟨url, .path, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · have ha := encodingMatches_eq_of_not_qf henc (by simp) (by simp); subst ha
    simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepOpaquePath_matches_clean actualEnc cs base ⟨url, .opaquePath, buf, as, ib, pts, ptr, errs⟩ hptr hinv_gen
  · simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepQuery_matches_clean enc0 actualEnc cs base ⟨url, .query, buf, as, ib, pts, ptr, errs⟩ hptr rfl henc hinv_gen
  · simpa [basicURLParserFullWith_dispatch, urlStepClean] using
      stepFragment_matches_clean enc0 actualEnc cs base ⟨url, .fragment, buf, as, ib, pts, ptr, errs⟩ hptr rfl henc hinv_gen

/-! ## Lexicographic Termination of `urlStepClean` -/

private theorem getElem?_some_lt {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp h).1

private theorem stepHostClean_next_decreases
    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (cs : List Char) (s s' : URLMachineState)
    (hptr : s.ptr ≤ cs.length) (hrank : s.state.rank = 13)
    (hstep : stepHostClean hostFn uts cs s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  have hlt_of_some : ∀ {i : Nat} {x : Char}, cs[i]? = some x → i < cs.length :=
    fun h => getElem?_some_lt h
  unfold stepHostClean at hstep
  split at hstep
  · next h0 =>
    have _ := hlt_of_some h0
    split at hstep
    · split at hstep
      · cases hstep
      · dsimp only at hstep; split at hstep <;> cases hstep
        dsimp only; exact ⟨by omega, by left; rw [hrank]; decide⟩
    · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨rfl, by omega⟩⟩
  · next h0 =>
    have _ := hlt_of_some h0
    split at hstep
    · split at hstep
      · cases hstep
      · dsimp only at hstep; split at hstep <;> cases hstep
        dsimp only; exact ⟨by omega, by left; rw [hrank]; decide⟩
    · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨rfl, by omega⟩⟩
  · split at hstep
    · cases hstep
    · dsimp only at hstep; split at hstep <;> cases hstep
      dsimp only; exact ⟨hptr, by left; rw [hrank]; decide⟩

theorem urlStepClean_next_decreases
    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s s' : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hstep : urlStepClean hostFn uts enc cs base s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  have hlt_of_some : ∀ {i : Nat} {x : Char}, cs[i]? = some x → i < cs.length :=
    fun h => getElem?_some_lt h
  cases hst : s.state <;> simp only [urlStepClean, hst] at hstep
  · unfold stepSchemeStartClean at hstep
    split at hstep
    · next _ h0 =>
      have _ := hlt_of_some h0
      split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [URLParserState.rank]⟩
    · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
  · unfold stepSchemeClean at hstep
    split at hstep
    · next ch h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
      · split at hstep
        · dsimp only at hstep
          cases hfile : ((toASCIIStringOrEmpty (String.ofList s.buffer)).val == "file") <;>
            simp only [hfile, Bool.false_eq_true, ↓reduceIte] at hstep
          · cases hspec : ({ s.url with scheme := toASCIIStringOrEmpty (String.ofList s.buffer) } : URLRecord).isSpecial <;>
              simp only [hspec, Bool.false_eq_true, ↓reduceIte] at hstep
            · cases hslash : (cs[s.ptr + 1]? == some '/') <;>
                simp only [hslash, Bool.false_eq_true, ↓reduceIte] at hstep
              · cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
              · have _ := hlt_of_some (eq_of_beq hslash)
                cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
            · cases hstep; dsimp only
              refine ⟨by omega, by left; split <;> (try split) <;> simp [URLParserState.rank]⟩
          · cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
        · cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
    · cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
  · unfold stepNoSchemeClean at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · split at hstep
        · next h0 =>
          have _ := hlt_of_some h0
          cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
        · cases hstep
      · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨hptr, by left; simp [URLParserState.rank]⟩
  · unfold stepSpecialRelativeOrAuthorityClean at hstep
    cases h0 : cs[s.ptr]? with
    | none => simp [h0] at hstep; cases hstep; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
    | some ch =>
        have _ := hlt_of_some h0
        simp only [h0] at hstep
        by_cases hc : (ch == '/' && cs[s.ptr + 1]? == some '/') = true
        · simp only [hc, ↓reduceIte] at hstep
          have h1 : cs[s.ptr + 1]? = some '/' := eq_of_beq (Bool.and_eq_true _ _ |>.mp hc).2
          have _ := hlt_of_some h1
          cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
  · unfold stepPathOrAuthorityClean at hstep
    cases h0 : cs[s.ptr]? with
    | none => simp [h0] at hstep; cases hstep; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
    | some ch =>
        have _ := hlt_of_some h0
        simp only [h0] at hstep
        split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [URLParserState.rank]⟩
  · unfold stepRelativeClean at hstep
    cases base with
    | none => cases hstep
    | some b =>
      dsimp only at hstep
      split at hstep
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · next h0 =>
        have _ := hlt_of_some h0
        cases hspec : ({ s.url with scheme := b.scheme } : URLRecord).isSpecial <;>
          simp only [hspec, Bool.false_eq_true, ↓reduceIte] at hstep <;>
          cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · cases hstep
  · unfold stepRelativeSlashClean at hstep
    cases base with
    | none => cases hstep
    | some b =>
      dsimp only at hstep
      split at hstep
      · next h0 =>
        have _ := hlt_of_some h0
        split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · next h0 =>
        have _ := hlt_of_some h0
        split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
  · unfold stepSpecialAuthoritySlashesClean at hstep
    cases h0 : cs[s.ptr]? with
    | none => simp [h0] at hstep; cases hstep; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
    | some ch =>
        have _ := hlt_of_some h0
        simp only [h0] at hstep
        by_cases hc : (ch == '/' && cs[s.ptr + 1]? == some '/') = true
        · simp only [hc, ↓reduceIte] at hstep
          have h1 : cs[s.ptr + 1]? = some '/' := eq_of_beq (Bool.and_eq_true _ _ |>.mp hc).2
          have _ := hlt_of_some h1
          cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
  · unfold stepSpecialAuthorityIgnoreSlashesClean at hstep
    cases h0 : cs[s.ptr]? with
    | none => simp [h0] at hstep; cases hstep; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
    | some ch =>
        have _ := hlt_of_some h0
        simp only [h0] at hstep
        split at hstep
        · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
        · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
  · unfold stepAuthorityClean at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · split at hstep <;> cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · split at hstep <;> cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
  · simpa [hst] using stepHostClean_next_decreases hostFn uts cs s s' hptr (by rw [hst]; rfl) hstep
  · simpa [hst] using stepHostClean_next_decreases hostFn uts cs s s' hptr (by rw [hst]; rfl) hstep
  · unfold stepPortClean at hstep
    split at hstep
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
      · split at hstep
        · split at hstep
          · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
          · split at hstep <;> cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
        · cases hstep
    · split at hstep
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
      · split at hstep <;> cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
  · unfold stepFileClean at hstep
    dsimp only at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
    · split at hstep
      · split at hstep
        · split at hstep
          · next h_some => have _ := hlt_of_some h_some; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
          · next h_some => have _ := hlt_of_some h_some; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
          · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨hptr, by left; simp [URLParserState.rank]⟩
          · cases hstep
        · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
  · unfold stepFileSlashClean at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
    · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
  · unfold stepFileHostClean at hstep
    split at hstep
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · split at hstep
        · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
        · split at hstep
          · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
          · dsimp only at hstep; split at hstep <;> cases hstep
            dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · split at hstep
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
      · split at hstep
        · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
        · dsimp only at hstep; split at hstep <;> cases hstep
          dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
  · unfold stepPathStartClean at hstep
    split at hstep
    · split at hstep
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
    · split at hstep
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [URLParserState.rank]⟩
      · cases hstep
  · unfold stepPathClean at hstep
    split at hstep
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · dsimp only at hstep
        split at hstep
        · cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
        · split at hstep <;> cases hstep <;> dsimp only
          · exact ⟨by omega, by left; simp [URLParserState.rank]⟩
          · exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep
  · unfold stepOpaquePathClean at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep
  · unfold stepQueryClean at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [URLParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep
  · unfold stepFragmentClean at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep

/-! ## Clean Loop Driver, Wrappers, and Full-Parser Equivalence -/

def preprocessInputList (cs : List Char) : List Char × List ValidationError :=
  let errs1 : List ValidationError :=
    if hasLeadingOrTrailing isC0OrSpace cs then [.invalidURLUnit] else []
  let cs1 := trimC0SpaceList cs
  let errs2 : List ValidationError :=
    if cs1.any isASCIITabOrNewline then errs1 ++ [.invalidURLUnit] else errs1
  (cs1.filter (fun c => !isASCIITabOrNewline c), errs2)

def basicURLParserLoop (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) : ParseOutcome URLRecord :=
  match hstep : urlStepClean hostFn uts enc cs base s with
  | .done u errs => { value := some u, errors := errs }
  | .fail errs => { value := none, errors := errs }
  | .next s' =>
      have hdec := urlStepClean_next_decreases hostFn uts enc cs base s s' hptr hstep
      basicURLParserLoop hostFn uts enc cs base s' hdec.1
termination_by (s.state.rank, cs.length - s.ptr)
decreasing_by
  rcases hdec.2 with hlt | ⟨heq, hrem⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]; exact Prod.Lex.right _ hrem

def basicURLParserWith (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (input : String) (base : Option URLRecord) :
    ParseOutcome URLRecord :=
  let (cs, preErrs) := preprocessInputList input.toList
  basicURLParserLoop hostFn uts enc cs base
    { url := ({} : URLRecord), state := .schemeStart, buffer := [],
      atSignSeen := false, insideBrackets := false, passwordTokenSeen := false,
      ptr := 0, errors := preErrs } (Nat.zero_le _)

def basicURLParser_patched (uts : UTS46Oracle) (enc : QueryEncoder)
    (input : String) (base : Option URLRecord) : ParseOutcome URLRecord :=
  basicURLParserWith hostParser_patched uts enc input base

theorem loop_done {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStepClean hostFn uts enc cs base s = .done u errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := some u, errors := errs } := by
  rw [basicURLParserLoop.eq_def]
  split <;> simp_all

theorem loop_fail {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {errs : List ValidationError}
    (hstep : urlStepClean hostFn uts enc cs base s = .fail errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := none, errors := errs } := by
  rw [basicURLParserLoop.eq_def]
  split <;> simp_all

theorem loop_next {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s s' : URLMachineState} {hptr : s.ptr ≤ cs.length}
    (hstep : urlStepClean hostFn uts enc cs base s = .next s')
    (hptr' : s'.ptr ≤ cs.length := (urlStepClean_next_decreases hostFn uts enc cs base s s' hptr hstep).1) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      basicURLParserLoop hostFn uts enc cs base s' hptr' := by
  rw [basicURLParserLoop.eq_def]
  split
  · next h => rw [hstep] at h; cases h
  · next h => rw [hstep] at h; cases h
  · next s'' h => rw [hstep] at h; cases h; rfl

private theorem urlStepClean_machineInv
    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → b.isSpecial = true → b.opaquePath = false)
    (s s' : URLMachineState) (hinv : machineInv base s)
    (hstep : urlStepClean hostFn uts enc cs base s = .next s') :
    machineInv base s' := by
  unfold urlStepClean at hstep
  cases hst : s.state
  · simp only [hst] at hstep
    have hbuf0 := hinv.2.1 (by simp [hst])
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    unfold stepSchemeStartClean at hstep
    split at hstep
    · split at hstep <;> cases hstep <;> simp [machineInv, hbuf0, hno]
    · cases hstep; simp [machineInv, hbuf0, hno]
  · simp only [hst] at hstep
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    simp only [URLRecord.opaquePath] at hno
    unfold stepSchemeClean at hstep
    split at hstep
    · split at hstep
      · cases hstep; simp [machineInv, hst, URLRecord.opaquePath, hno]
      · split at hstep
        · dsimp only at hstep
          split at hstep
          · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
          · split at hstep
            · next hsp =>
                cases base with
                | none =>
                    cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
                | some b =>
                    dsimp only at hstep
                    by_cases hbs : (b.scheme == toASCIIStringOrEmpty (String.ofList s.buffer)) = true
                    · simp only [hbs, ↓reduceIte] at hstep
                      cases hstep
                      have hbsp : b.isSpecial = true := by
                        simp only [URLRecord.isSpecial] at hsp ⊢
                        rw [eq_of_beq hbs]; exact hsp
                      have hbno := hbase b rfl hbsp
                      simp only [URLRecord.opaquePath] at hbno
                      simp [machineInv, URLRecord.opaquePath, hno, hbno]
                    · have hbsf : (b.scheme == toASCIIStringOrEmpty (String.ofList s.buffer)) = false := Bool.eq_false_iff.mpr hbs
                      simp only [hbsf, Bool.false_eq_true, ↓reduceIte] at hstep
                      cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
            · split at hstep
              · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
              · cases hstep; simp [machineInv, URLRecord.opaquePath, URLPath.isOpaque]
        · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
    · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
  · simp only [hst] at hstep
    have hbuf0 := hinv.2.1 (by simp [hst])
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    unfold stepNoSchemeClean at hstep
    cases base with
    | none => cases hstep
    | some b =>
        dsimp only at hstep
        cases hop : b.opaquePath
        · simp only [hop, Bool.false_eq_true, ↓reduceIte] at hstep
          split at hstep <;> cases hstep <;> simp [machineInv, hbuf0, hno, hop]
        · simp only [hop, ↓reduceIte] at hstep
          split at hstep <;> cases hstep; simp [machineInv]
  · simp only [hst] at hstep
    have hbuf0 := hinv.2.1 (by simp [hst])
    have hb := hinv.2.2.1 (by simp [hst])
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    unfold stepSpecialRelativeOrAuthorityClean at hstep
    split at hstep
    · split at hstep <;> cases hstep <;> simp [machineInv, hbuf0, hb, hno]
    · cases hstep; simp [machineInv, hbuf0, hb, hno]
  · simp only [hst] at hstep
    have hbuf0 := hinv.2.1 (by simp [hst])
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    unfold stepPathOrAuthorityClean at hstep
    split at hstep
    · split at hstep <;> cases hstep <;> simp [machineInv, hbuf0, hno]
    · cases hstep; simp [machineInv, hbuf0, hno]
  · simp only [hst] at hstep
    have hbuf0 := hinv.2.1 (by simp [hst])
    have hb := hinv.2.2.1 (by simp [hst])
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    simp only [URLRecord.opaquePath] at hno
    rcases hb with ⟨b, rfl, hbno⟩
    have hbno' := hbno
    simp only [URLRecord.opaquePath] at hbno'
    unfold stepRelativeClean at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep; simp [machineInv, hbuf0, URLRecord.opaquePath, hno, hbno']
    · split at hstep <;> cases hstep
      · simp [machineInv, hbuf0, URLRecord.opaquePath, hno, hbno']
      · have hsh := urlPath_shortenPath_non_opaque (u := { s.url with scheme := b.scheme, username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := none }) hbno
        simp [machineInv, hsh]
    · cases hstep; simp [machineInv]
    · cases hstep; simp [machineInv]
    · cases hstep
      have hsh := urlPath_shortenPath_non_opaque (u := { s.url with scheme := b.scheme, username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := none }) hbno
      simp [machineInv, hsh]
    · cases hstep
  · simp only [hst] at hstep
    have hbuf0 := hinv.2.1 (by simp [hst])
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    simp only [URLRecord.opaquePath] at hno
    unfold stepRelativeSlashClean at hstep
    cases base with
    | none => cases hstep
    | some b =>
        dsimp only at hstep
        split at hstep
        · split at hstep <;> cases hstep <;> simp [machineInv, hbuf0, URLRecord.opaquePath, hno]
        · split at hstep <;> cases hstep <;> simp [machineInv, hbuf0, URLRecord.opaquePath, hno]
        · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
  · simp only [hst] at hstep
    have hbuf0 := hinv.2.1 (by simp [hst])
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    unfold stepSpecialAuthoritySlashesClean at hstep
    split at hstep
    · split at hstep <;> cases hstep <;> simp [machineInv, hbuf0, hno]
    · cases hstep; simp [machineInv, hbuf0, hno]
  · simp only [hst] at hstep
    have hbuf0 := hinv.2.1 (by simp [hst])
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    unfold stepSpecialAuthorityIgnoreSlashesClean at hstep
    split at hstep
    · split at hstep <;> cases hstep <;> simp [machineInv, hst, hbuf0, hno]
    · cases hstep; simp [machineInv, hbuf0, hno]
  · simp only [hst] at hstep
    have hbuf_le := hinv.1 hst
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    simp only [URLRecord.opaquePath] at hno
    unfold stepAuthorityClean at hstep
    split at hstep
    · cases hstep; simp [machineInv, hst, URLRecord.opaquePath, hno]
    · split at hstep
      · split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
      · cases hstep; simp [machineInv, hst, URLRecord.opaquePath, hno]; omega
    · split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
  · simp only [hst] at hstep
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    simp only [URLRecord.opaquePath] at hno
    unfold stepHostClean at hstep
    split at hstep
    · split at hstep
      · split at hstep
        · cases hstep
        · dsimp only at hstep; split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
      · cases hstep; simp [machineInv, hst, URLRecord.opaquePath, hno]
    · split at hstep
      · split at hstep
        · cases hstep
        · dsimp only at hstep; split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
      · cases hstep; simp [machineInv, hst, URLRecord.opaquePath, hno]
    · split at hstep
      · cases hstep
      · dsimp only at hstep; split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
  · simp only [hst] at hstep
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    simp only [URLRecord.opaquePath] at hno
    unfold stepHostClean at hstep
    split at hstep
    · split at hstep
      · split at hstep
        · cases hstep
        · dsimp only at hstep; split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
      · cases hstep; simp [machineInv, hst, URLRecord.opaquePath, hno]
    · split at hstep
      · split at hstep
        · cases hstep
        · dsimp only at hstep; split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
      · cases hstep; simp [machineInv, hst, URLRecord.opaquePath, hno]
    · split at hstep
      · cases hstep
      · dsimp only at hstep; split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
  · simp only [hst] at hstep
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    simp only [URLRecord.opaquePath] at hno
    unfold stepPortClean at hstep
    split at hstep
    · split at hstep
      · cases hstep; simp [machineInv, hst, URLRecord.opaquePath, hno]
      · split at hstep
        · split at hstep
          · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
          · split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
        · cases hstep
    · split at hstep
      · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
      · split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
  · simp only [hst] at hstep
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    simp only [URLRecord.opaquePath] at hno
    unfold stepFileClean at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
    · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
    · cases base with
      | none => cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
      | some b =>
          dsimp only at hstep
          by_cases hbf : (b.scheme.val == "file") = true
          · simp only [hbf, ↓reduceIte] at hstep
            have hbsp : b.isSpecial = true := by simp [URLRecord.isSpecial, isSpecialScheme, eq_of_beq hbf]
            have hbno := hbase b rfl hbsp
            split at hstep
            · cases hstep; simp [machineInv]
            · cases hstep; simp [machineInv]
            · split at hstep <;> cases hstep
              · have hsh := urlPath_shortenPath_non_opaque (u := { s.url with scheme := asciiFile, host := b.host, path := b.path, query := none }) hbno
                simp [machineInv, hsh]
              · simp [machineInv, URLRecord.opaquePath, URLPath.isOpaque]
            · cases hstep
          · have hbff : (b.scheme.val == "file") = false := Bool.eq_false_iff.mpr hbf
            simp only [hbff, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
  · simp only [hst] at hstep
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    unfold stepFileSlashClean at hstep
    split at hstep
    · cases hstep; simp [machineInv, hno]
    · cases hstep; simp [machineInv, hno]
    · cases hstep
      simp only [machineInv, reduceCtorEq, false_implies, List.mem_cons, List.not_mem_nil,
        or_self, and_self, true_and, ne_eq, not_false_eq_true, forall_const]
      cases base with
      | none => exact hno
      | some b =>
          dsimp only
          split
          · split
            · split
              · split
                · exact appendPathSegment_non_opaque hno _
                · exact hno
              · exact hno
            · exact hno
          · exact hno
  · simp only [hst] at hstep
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    simp only [URLRecord.opaquePath] at hno
    unfold stepFileHostClean at hstep
    split at hstep
    · split at hstep
      · split at hstep
        · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
        · split at hstep
          · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
          · dsimp only at hstep; split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
      · cases hstep; simp [machineInv, hst, URLRecord.opaquePath, hno]
    · split at hstep
      · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
      · split at hstep
        · cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
        · dsimp only at hstep; split at hstep <;> cases hstep; simp [machineInv, URLRecord.opaquePath, hno]
  · simp only [hst] at hstep
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    unfold stepPathStartClean at hstep
    split at hstep
    · split at hstep <;> cases hstep <;> simp [machineInv, hno]
    · split at hstep <;> cases hstep <;> simp [machineInv, hno]
  · simp only [hst] at hstep
    have hno := hinv.2.2.2.2 ⟨by simp [hst], by simp [hst], by simp [hst]⟩
    unfold stepPathClean at hstep
    split at hstep
    · split at hstep
      · dsimp only at hstep
        split at hstep
        · cases hstep; simp [machineInv]
        · split at hstep <;> cases hstep
          · simp [machineInv]
          · simpa [machineInv, hst] using applyPathSegment_non_opaque hno s.buffer _
      · cases hstep; simp [machineInv, hst, hno]
    · cases hstep
  · simp only [hst] at hstep
    have hop := hinv.2.2.2.1 hst
    unfold stepOpaquePathClean at hstep
    split at hstep
    · cases hstep; simp [machineInv]
    · cases hstep; simp [machineInv]
    · cases hstep
      simp [machineInv, hst, URLRecord.opaquePath, appendOpaquePath, URLPath.isOpaque]
      cases hp : s.url.path with
      | list _ => simp [URLRecord.opaquePath, hp] at hop
      | «opaque» _ => simp
    · cases hstep
      simp [machineInv, hst, URLRecord.opaquePath, appendOpaquePath, URLPath.isOpaque]
      cases hp : s.url.path with
      | list _ => simp [URLRecord.opaquePath, hp] at hop
      | «opaque» _ => simp
    · cases hstep
  · simp only [hst] at hstep
    unfold stepQueryClean at hstep
    split at hstep <;> cases hstep <;> simp [machineInv, hst]
  · simp only [hst] at hstep
    unfold stepFragmentClean at hstep
    split at hstep <;> cases hstep <;> simp [machineInv, hst]

private theorem runStateMachineInv_eq_basicURLParserLoop
    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (w : basicURLParserFullWith_InvBundle hostFn uts)
    (enc0 actualEnc : Encoding.Encoding) (cs : List Char) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → b.isSpecial = true → b.opaquePath = false)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hinv : machineInv base s)
    (henc : encodingMatches enc0 s actualEnc)
    (hs : (w base none none).StrongInv s.state (toStepState actualEnc cs s).env) :
    URLStepResult.toParseOutcome
      (Bikeshed2Lean.runStateMachineInvAux URLParserState.rank
        (basicURLParserFullWith_dispatch hostFn uts base none)
        (basicURLParserFullWith_progress hostFn uts base none)
        (w base none none).StrongInv
        (w base none none).weaken
        (w base none none).preserve_ok
        (toStepState actualEnc cs s) hs) =
      basicURLParserLoop hostFn uts enc0.toQueryEncoder cs base s hptr := by
  have hinv_gen := (w base none none).weaken s.state (toStepState actualEnc cs s).env hs
  have hmatch := dispatch_matches_clean hostFn uts enc0 actualEnc cs base s hptr hinv henc hinv_gen
  rw [Bikeshed2Lean.runStateMachineInvAux.eq_def]
  split
  · next s' hrun =>
      rw [hrun] at hmatch
      cases hclean : urlStepClean hostFn uts enc0.toQueryEncoder cs base s <;> rw [hclean] at hmatch
      · exact False.elim hmatch
      · rw [loop_done hclean]; rcases hmatch with ⟨hu, herrs⟩
        simp [URLStepResult.toParseOutcome, hu, herrs]
      · exact False.elim hmatch
  · next s' hrun =>
      rw [hrun] at hmatch
      cases hclean : urlStepClean hostFn uts enc0.toQueryEncoder cs base s <;> rw [hclean] at hmatch
      · exact False.elim hmatch
      · exact False.elim hmatch
      · rw [loop_fail hclean]; simp only [stepRunMatchesClean] at hmatch
        simp [URLStepResult.toParseOutcome, hmatch]
  · next s' hrun =>
      rw [hrun] at hmatch
      cases hclean : urlStepClean hostFn uts enc0.toQueryEncoder cs base s with
      | fail errs =>
          rw [hclean] at hmatch; exact False.elim hmatch
      | done u errs =>
          rw [hclean] at hmatch
          rw [loop_done hclean]
          rcases hmatch with ⟨hge, hin, hu, herrs⟩
          have hge' : s'.pointer ≥ (s'.input.length : Int) := by rw [hin]; exact hge
          simp [hge', URLStepResult.toParseOutcome, hu, herrs]
      | next m' =>
          rw [hclean] at hmatch
          rcases hmatch with ⟨hlt, actualEnc', henc', hst_eq⟩
          have hin : s'.input = cs := by
            have := congrArg Bikeshed2Lean.StateMachineState.input hst_eq
            simpa [toStepState] using this
          have hnotge : ¬(s'.pointer ≥ (s'.input.length : Int)) := by rw [hin]; omega
          have hdec := urlStepClean_next_decreases hostFn uts enc0.toQueryEncoder cs base s m' hptr hclean
          have hinv' := urlStepClean_machineInv hostFn uts enc0.toQueryEncoder cs base hbase s m' hinv hclean
          have hs'_raw := (w base none none).preserve_ok (toStepState actualEnc cs s) hs s' hrun
          simp only [hnotge, ↓reduceDIte]
          have hstep_eq : ({ s' with pointer := s'.pointer + 1 } : URLStepState) = toStepState actualEnc' cs m' := hst_eq
          have hs' : (w base none none).StrongInv m'.state (toStepState actualEnc' cs m').env := by
            have hst1 : s'.state = m'.state := by
              have := congrArg Bikeshed2Lean.StateMachineState.state hst_eq
              simpa [toStepState] using this
            have henv1 : s'.env = (toStepState actualEnc' cs m').env := by
              have := congrArg Bikeshed2Lean.StateMachineState.env hst_eq
              simpa [toStepState] using this
            rw [← hst1, ← henv1]; exact hs'_raw
          have haux :
              ∀ (s1 s2 : URLStepState)
                (h1 : (w base none none).StrongInv s1.state s1.env)
                (h2 : (w base none none).StrongInv s2.state s2.env),
                s1 = s2 →
                Bikeshed2Lean.runStateMachineInvAux URLParserState.rank
                  (basicURLParserFullWith_dispatch hostFn uts base none)
                  (basicURLParserFullWith_progress hostFn uts base none)
                  (w base none none).StrongInv (w base none none).weaken (w base none none).preserve_ok
                  s1 h1 =
                Bikeshed2Lean.runStateMachineInvAux URLParserState.rank
                  (basicURLParserFullWith_dispatch hostFn uts base none)
                  (basicURLParserFullWith_progress hostFn uts base none)
                  (w base none none).StrongInv (w base none none).weaken (w base none none).preserve_ok
                  s2 h2 := by
            rintro s1 _ h1 h2 rfl; rfl
          rw [haux { s' with pointer := s'.pointer + 1 } (toStepState actualEnc' cs m') hs'_raw hs' hstep_eq,
            loop_next hclean hdec.1]
          exact runStateMachineInv_eq_basicURLParserLoop hostFn uts w enc0 actualEnc' cs base hbase m' hdec.1 hinv' henc' hs'
termination_by (s.state.rank, cs.length - s.ptr)
decreasing_by
  rcases hdec.2 with hlt' | ⟨heq, hrem⟩
  · exact Prod.Lex.left _ _ hlt'
  · rw [heq]; exact Prod.Lex.right _ hrem

/-- Helper deriving `Option.elim base True URLRecord.Invariant` from `hbase`. -/
theorem base_invariant_of_non_opaque {base : Option URLRecord}
    (hbase : ∀ b, base = some b → b.isSpecial = true → b.opaquePath = false) :
    Option.elim base True URLRecord.Invariant := by
  cases base with
  | none => trivial
  | some b =>
      intro hsp
      have hno := hbase b rfl hsp
      cases hp : b.path with
      | list _ => rfl
      | «opaque» _ => simp [URLRecord.opaquePath, hp] at hno

/-- Exact equivalence between the Bikeshed-compiled `basicURLParserFullWith` (with `url = none`,
    `stateOverride = none`) and `basicURLParserWith` for every WHATWG `Encoding`, assuming
    special base URLs have non-opaque paths (an invariant of all parsed URLs). -/
theorem basicURLParserFull_no_override
    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (w : basicURLParserFullWith_InvBundle hostFn uts)
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → b.isSpecial = true → b.opaquePath = false)
    (h_base_inv : Option.elim base True URLRecord.Invariant := base_invariant_of_non_opaque hbase) :
    URLStepResult.toParseOutcome (basicURLParserFullWith hostFn uts w input base encoding none none
        (by simp) (by simp) h_base_inv (by trivial) (by trivial)) =
      basicURLParserWith hostFn uts (Encoding.getOutputEncoding encoding).toQueryEncoder input base := by
  unfold basicURLParserFullWith Bikeshed2Lean.runStateMachineInv basicURLParserWith preprocessInputList trimC0SpaceList
  dsimp only
  simp only [Option.isNone_none, Option.getD_none, ↓reduceIte, List.nil_append, String.toList_ofList]
  let cs0 := (trimList isC0OrSpace input.toList).filter (fun c => !isASCIITabOrNewline c)
  let errs0 : List ValidationError :=
    if (trimList isC0OrSpace input.toList).any isASCIITabOrNewline then
      (if hasLeadingOrTrailing isC0OrSpace input.toList then [.invalidURLUnit] else []) ++ [.invalidURLUnit]
    else if hasLeadingOrTrailing isC0OrSpace input.toList then [.invalidURLUnit] else []
  let m0 : URLMachineState :=
    { url := ({} : URLRecord),
      state := .schemeStart,
      buffer := [],
      atSignSeen := false,
      insideBrackets := false,
      passwordTokenSeen := false,
      ptr := 0,
      errors := errs0 }
  exact runStateMachineInv_eq_basicURLParserLoop hostFn uts w
    (Encoding.getOutputEncoding encoding) (Encoding.getOutputEncoding encoding)
    cs0 base hbase m0 (Nat.zero_le _)
    (by simp [m0, machineInv, URLRecord.opaquePath, URLPath.isOpaque])
    (Or.inl rfl)
    ((w base none none).init m0.state (toStepState (Encoding.getOutputEncoding encoding) cs0 m0).env
      (by simp [m0, basicURLParserFullWith_initPre, basicURLParserFullWith_inv,
                basicURLParserFullWith_stateAssert, URLRecord.Invariant, h_base_inv]))

end URL
