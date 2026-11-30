import URL.Spec.UrlParser
import URL.Spec.Setters
import URL.Proofs.PercentEncoding
import URL.Proofs.HostBridge
import URL.Proofs.HostEquiv

/-!
# Reference State-Machine Form of `basic URL parser` & Setters

Pure single-state functional definitions matching `lean-arch-b/URL/Parser.lean`,
bridged in `URL.Proofs.ParserBridge` to the single-source-of-truth AST in `URL.Spec.UrlParser`
and `URL.Spec.Setters`.
-/

namespace URL

/-- `scheme start state` (`url/url.bs:2342-2358`). -/
def stepSchemeStart (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if isASCIIAlpha ch then
        .next { s with
          buffer := s.buffer ++ [asciiLowerChar ch],
          state := .scheme,
          ptr := s.ptr + 1 }
      else
        .next { s with state := .noScheme }
  | none =>
      .next { s with state := .noScheme }

/-- `scheme state` (`url/url.bs:2360-2444`). -/
def stepScheme (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.' then
        .next { s with buffer := s.buffer ++ [asciiLowerChar ch], ptr := s.ptr + 1 }
      else if ch == ':' then
        let schemeStr := String.ofList s.buffer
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
      else
        .next { s with buffer := [], state := .noScheme, ptr := 0 }
  | none =>
      .next { s with buffer := [], state := .noScheme, ptr := 0 }

/-- `no scheme state` (`url/url.bs:2446-2468`). -/
def stepNoScheme (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match base with
  | none => .fail (s.errors ++ [.missingSchemeNonRelativeURL])
  | some b =>
      if b.opaquePath then
        match cs[s.ptr]? with
        | some '#' =>
            .next { s with
              url := { scheme := b.scheme, path := b.path, query := b.query, fragment := some "" },
              state := .fragment,
              ptr := s.ptr + 1 }
        | _ => .fail (s.errors ++ [.missingSchemeNonRelativeURL])
      else if b.scheme != "file" then
        .next { s with state := .relative }
      else
        .next { s with state := .file }

/-- `special relative or authority state` (`url/url.bs:2470-2479`). -/
def stepSpecialRelativeOrAuthority (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]?, cs[s.ptr + 1]? with
  | some '/', some '/' =>
      .next { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 2 }
  | _, _ =>
      .next { s with
        state := .relative,
        errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }

/-- `path or authority state` (`url/url.bs:2481-2488`). -/
def stepPathOrAuthority (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '/' => .next { s with state := .authority, ptr := s.ptr + 1 }
  | _ => .next { s with state := .path }

/-- `relative state` (`url/url.bs:2490-2537`). -/
def stepRelative (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match base with
  | none => .fail s.errors
  | some b =>
      let u1 := { s.url with scheme := b.scheme }
      match cs[s.ptr]? with
      | some '/' => .next { s with url := u1, state := .relativeSlash, ptr := s.ptr + 1 }
      | some '\\' =>
          if u1.isSpecial then
            .next { s with
              url := u1, state := .relativeSlash, ptr := s.ptr + 1,
              errors := s.errors ++ [.invalidReverseSolidus] }
          else
            let u2 := { u1 with
              username := b.username, password := b.password,
              host := b.host, port := b.port, path := b.path, query := b.query }
            .next { s with url := ({ u2 with query := none }).shortenPath, state := .path }
      | some '?' =>
          let u2 := { u1 with
            username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path, query := some "" }
          .next { s with url := u2, state := .query, ptr := s.ptr + 1 }
      | some '#' =>
          let u2 := { u1 with
            username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path, query := b.query, fragment := some "" }
          .next { s with url := u2, state := .fragment, ptr := s.ptr + 1 }
      | some _ =>
          let u2 := { u1 with
            username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path, query := none }
          .next { s with url := u2.shortenPath, state := .path }
      | none =>
          let u2 := { u1 with
            username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path, query := b.query }
          .done u2 s.errors

/-- `relative slash state` (`url/url.bs:2539-2565`). -/
def stepRelativeSlash (cs : List Char) (base : Option URLRecord) (s : URLMachineState) :
    StepOutcome :=
  match cs[s.ptr]? with
  | some '/' =>
      if s.url.isSpecial then
        .next { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 1 }
      else
        .next { s with state := .authority, ptr := s.ptr + 1 }
  | some '\\' =>
      if s.url.isSpecial then
        .next { s with
          state := .specialAuthorityIgnoreSlashes,
          ptr := s.ptr + 1,
          errors := s.errors ++ [.invalidReverseSolidus] }
      else
        match base with
        | none => .fail s.errors
        | some b =>
            .next { s with
              url := { s.url with
                username := b.username, password := b.password, host := b.host, port := b.port },
              state := .path }
  | _ =>
      match base with
      | none => .fail s.errors
      | some b =>
          .next { s with
            url := { s.url with
              username := b.username, password := b.password, host := b.host, port := b.port },
            state := .path }

/-- `special authority slashes state` (`url/url.bs:2567-2577`). -/
def stepSpecialAuthoritySlashes (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]?, cs[s.ptr + 1]? with
  | some '/', some '/' =>
      .next { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 2 }
  | _, _ =>
      .next { s with
        state := .specialAuthorityIgnoreSlashes,
        errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }

/-- `special authority ignore slashes state` (`url/url.bs:2579-2586`). -/
def stepSpecialAuthorityIgnoreSlashes (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '/' =>
      .next { s with ptr := s.ptr + 1, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }
  | some '\\' =>
      .next { s with ptr := s.ptr + 1, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }
  | _ =>
      .next { s with state := .authority }

/-- `authority state` (`url/url.bs:2588-2646`). -/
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

/-- `host state` (`url/url.bs:2648-2721`). -/
def stepHost (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s : URLMachineState) : StepOutcome :=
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
              .next { s with
                url := { s.url with host := some h },
                buffer := [],
                state := .port,
                ptr := s.ptr + 1,
                errors := errs1 }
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
              .next { s with
                url := { s.url with host := some h },
                buffer := [],
                state := .pathStart,
                errors := errs1 }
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
            .next { s with
              url := { s.url with host := some h },
              buffer := [],
              state := .pathStart,
              errors := errs1 }

/-- `port state` (`url/url.bs:2723-2768`). -/
def stepPort (cs : List Char) (s : URLMachineState) : StepOutcome :=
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
              .next { s with
                url := { s.url with port := portVal },
                buffer := [],
                state := .pathStart }
      else
        .fail (s.errors ++ [.portInvalid])
  | none =>
      if s.buffer.isEmpty then
        .next { s with state := .pathStart }
      else
        match parsePortBuffer s.url.scheme s.buffer with
        | .error e => .fail (s.errors ++ [e])
        | .ok portVal =>
            .next { s with
              url := { s.url with port := portVal },
              buffer := [],
              state := .pathStart }

/-- `file state` (`url/url.bs:2770-2831`). -/
def stepFile (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  let u1 := { s.url with scheme := "file", host := some .empty }
  match cs[s.ptr]? with
  | some '/' =>
      .next { s with url := u1, state := .fileSlash, ptr := s.ptr + 1 }
  | some '\\' =>
      .next { s with
        url := u1, state := .fileSlash, ptr := s.ptr + 1,
        errors := s.errors ++ [.invalidReverseSolidus] }
  | c? =>
      match base with
      | some b =>
          if b.scheme == "file" then
            let u2 := { u1 with host := b.host, path := b.path, query := b.query }
            match c? with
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
            | none => .done u2 s.errors
          else
            .next { s with url := u1, state := .path }
      | none =>
          .next { s with url := u1, state := .path }

/-- `file slash state` (`url/url.bs:2833-2869`). -/
def stepFileSlash (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '/' =>
      .next { s with state := .fileHost, ptr := s.ptr + 1 }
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

/-- `file host state` (`url/url.bs:2871-2920`).
    Preserves `s.buffer` when falling back to `path` for Windows drive letters (`url/url.bs:2884-2885`). -/
def stepFileHost (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if ch == '/' || ch == '\\' || ch == '?' || ch == '#' then
        if isWindowsDriveLetter (String.ofList s.buffer) then
          .next { s with
            state := .path,
            errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
        else if s.buffer.isEmpty then
          .next { s with url := { s.url with host := some .empty }, state := .pathStart }
        else
          let hRes := hostFn uts (String.ofList s.buffer) false
          let errs1 := s.errors ++ hRes.errors
          match hRes.value with
          | none => .fail errs1
          | some h =>
              let h' := match h with | .domain "localhost" => .empty | _ => h
              .next { s with
                url := { s.url with host := some h' },
                buffer := [],
                state := .pathStart,
                errors := errs1 }
      else
        .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
  | none =>
      if isWindowsDriveLetter (String.ofList s.buffer) then
        .next { s with
          state := .path,
          errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
      else if s.buffer.isEmpty then
        .next { s with url := { s.url with host := some .empty }, state := .pathStart }
      else
        let hRes := hostFn uts (String.ofList s.buffer) false
        let errs1 := s.errors ++ hRes.errors
        match hRes.value with
        | none => .fail errs1
        | some h =>
            let h' := match h with | .domain "localhost" => .empty | _ => h
            .next { s with
              url := { s.url with host := some h' },
              buffer := [],
              state := .pathStart,
              errors := errs1 }

/-- `path start state` (`url/url.bs:2922-2957`). -/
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
    | some '?' =>
        .next { s with url := { s.url with query := some "" }, state := .query, ptr := s.ptr + 1 }
    | some '#' =>
        .next { s with url := { s.url with fragment := some "" }, state := .fragment, ptr := s.ptr + 1 }
    | some '/' =>
        .next { s with state := .path, ptr := s.ptr + 1 }
    | some _ =>
        .next { s with state := .path }
    | none =>
        .done s.url s.errors

/-- `path state` (`url/url.bs:2959-3033`). -/
def stepPath (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') then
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

/-- `opaque path state` (`url/url.bs:3035-3070`). -/
def stepOpaquePath (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '?' =>
      .next { s with url := { s.url with query := some "" }, state := .query, ptr := s.ptr + 1 }
  | some '#' =>
      .next { s with url := { s.url with fragment := some "" }, state := .fragment, ptr := s.ptr + 1 }
  | some ' ' =>
      let nextDelim := cs[s.ptr + 1]? == some '?' || cs[s.ptr + 1]? == some '#'
      let piece := if nextDelim then "%20" else " "
      .next { s with
        url := { s.url with path := appendOpaquePath s.url.path piece },
        ptr := s.ptr + 1,
        errors := s.errors ++ [.invalidURLUnit] }
  | some ch =>
      let uErrs := validateURLUnitAt cs s.ptr ch
      let piece := String.ofList (utf8PercentEncodeCharList inC0EncodeSet ch)
      .next { s with
        url := { s.url with path := appendOpaquePath s.url.path piece },
        ptr := s.ptr + 1,
        errors := s.errors ++ uErrs }
  | none =>
      .done s.url s.errors

/-- `query state` (`url/url.bs:3072-3127`). -/
def stepQuery (enc : QueryEncoder) (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '#' =>
      let encoded := encodeQueryForScheme utf8QueryEncoder enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded), fragment := some "" }
      .next { s with url := u1, buffer := [], state := .fragment, ptr := s.ptr + 1 }
  | some ch =>
      let uErrs := validateURLUnitAt cs s.ptr ch
      .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1, errors := s.errors ++ uErrs }
  | none =>
      let encoded := encodeQueryForScheme utf8QueryEncoder enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded) }
      .done u1 s.errors

/-- `fragment state` (`url/url.bs:3128-3146`). -/
def stepFragment (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      let uErrs := validateURLUnitAt cs s.ptr ch
      let piece := String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet ch)
      .next { s with
        url := { s.url with fragment := some (s.url.fragment.getD "" ++ piece) },
        ptr := s.ptr + 1,
        errors := s.errors ++ uErrs }
  | none =>
      .done s.url s.errors

/-- Executes one state-machine step on `cs` starting from `s` (`url/url.bs:2342-3146`). -/
def urlStep (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) : StepOutcome :=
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

private theorem getElem?_some_lt {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp h).1

private theorem stepHost_next_decreases (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s s' : URLMachineState)
    (hptr : s.ptr ≤ cs.length) (hrank : s.state.rank = 13)
    (hstep : stepHost hostFn uts cs s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  have hlt_of_some : ∀ {i : Nat} {x : Char}, cs[i]? = some x → i < cs.length :=
    fun h => getElem?_some_lt h
  unfold stepHost at hstep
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

private theorem urlStep_next_decreases (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s s' : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hstep : urlStep hostFn uts enc cs base s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  have hlt_of_some : ∀ {i : Nat} {x : Char}, cs[i]? = some x → i < cs.length :=
    fun h => getElem?_some_lt h
  cases hst : s.state <;> simp only [urlStep, hst] at hstep
  · -- schemeStart
    unfold stepSchemeStart at hstep
    split at hstep
    · next _ h0 =>
      have _ := hlt_of_some h0
      split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- scheme
    unfold stepScheme at hstep
    split at hstep
    · next ch h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
      · split at hstep
        · dsimp only at hstep
          cases hfile : (String.ofList s.buffer == "file") <;>
            simp only [hfile, Bool.false_eq_true, ↓reduceIte] at hstep
          · cases hspec : ({ s.url with scheme := String.ofList s.buffer } : URLRecord).isSpecial <;>
              simp only [hspec, Bool.false_eq_true, ↓reduceIte] at hstep
            · cases hslash : (cs[s.ptr + 1]? == some '/') <;>
                simp only [hslash, Bool.false_eq_true, ↓reduceIte] at hstep
              · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
              · have _ := hlt_of_some (eq_of_beq hslash)
                cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
            · cases hstep; dsimp only
              refine ⟨by omega, by left; split <;> (try split) <;> simp [ParserState.rank]⟩
          · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
        · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
  · -- noScheme
    unfold stepNoScheme at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · split at hstep
        · next h0 =>
          have _ := hlt_of_some h0
          cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
        · cases hstep
      · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- specialRelativeOrAuthority
    unfold stepSpecialRelativeOrAuthority at hstep
    split at hstep
    · next h0 h1 =>
      have _ := hlt_of_some h1
      cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- pathOrAuthority
    unfold stepPathOrAuthority at hstep
    split at hstep
    · next h0 =>
      have _ := hlt_of_some h0
      cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- relative
    unfold stepRelative at hstep
    cases base with
    | none => cases hstep
    | some b =>
      dsimp only at hstep
      split at hstep
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · next h0 =>
        have _ := hlt_of_some h0
        cases hspec : ({ s.url with scheme := b.scheme } : URLRecord).isSpecial <;>
          simp only [hspec, Bool.false_eq_true, ↓reduceIte] at hstep <;>
          cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · cases hstep
  · -- relativeSlash
    unfold stepRelativeSlash at hstep
    split at hstep
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- specialAuthoritySlashes
    unfold stepSpecialAuthoritySlashes at hstep
    split at hstep
    · next h0 h1 =>
      have _ := hlt_of_some h1
      cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- specialAuthorityIgnoreSlashes
    unfold stepSpecialAuthorityIgnoreSlashes at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- authority
    unfold stepAuthority at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · split at hstep <;> cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · split at hstep <;> cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
  · -- host
    simpa [hst] using stepHost_next_decreases hostFn uts cs s s' hptr (by rw [hst]; rfl) hstep
  · -- hostname
    simpa [hst] using stepHost_next_decreases hostFn uts cs s s' hptr (by rw [hst]; rfl) hstep
  · -- port
    unfold stepPort at hstep
    split at hstep
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
      · split at hstep
        · split at hstep
          · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
          · split at hstep <;> cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
        · cases hstep
    · split at hstep
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
      · split at hstep <;> cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- file
    unfold stepFile at hstep
    dsimp only at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next _ _ =>
      split at hstep
      · split at hstep
        · split at hstep
          · next h_some => have _ := hlt_of_some h_some; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
          · next h_some => have _ := hlt_of_some h_some; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
          · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨hptr, by left; simp [ParserState.rank]⟩
          · cases hstep
        · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- fileSlash
    unfold stepFileSlash at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- fileHost
    unfold stepFileHost at hstep
    split at hstep
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · split at hstep
        · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
        · split at hstep
          · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
          · dsimp only at hstep; split at hstep <;> cases hstep
            dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · split at hstep
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
      · split at hstep
        · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
        · dsimp only at hstep; split at hstep <;> cases hstep
          dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- pathStart
    unfold stepPathStart at hstep
    split at hstep
    · split at hstep
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
    · split at hstep
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
      · cases hstep
  · -- path
    unfold stepPath at hstep
    split at hstep
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · dsimp only at hstep
        split at hstep
        · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
        · split at hstep <;> cases hstep <;> dsimp only
          · exact ⟨by omega, by left; simp [ParserState.rank]⟩
          · exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep
  · -- opaquePath
    unfold stepOpaquePath at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep
  · -- query
    unfold stepQuery at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep
  · -- fragment
    unfold stepFragment at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep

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

/-- Runs `basic URL parser` (`url/url.bs:2306-3149`) parameterized by `hostFn`, `uts`, and `enc`. -/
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

/-- Unmodified WHATWG `basic URL parser` (`url/url.bs:2287-3149`, using `hostParser_unmodified`). -/
def basicURLParser_unmodified (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  basicURLParserWith hostParser_unmodified uts enc input base

/-- Patched WHATWG `basic URL parser` (using `hostParser_patched` fixing `url/url.bs:1140` BOM check). -/
def basicURLParser_patched (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  basicURLParserWith hostParser_patched uts enc input base


theorem toFull_eq_next {u : URLRecord} {res : StepOutcome} {s' : URLMachineState}
    (h : res.toFull u = .next s') : res = .next s' := by
  cases res <;> simp_all [StepOutcome.toFull]

/-- `scheme start state` with `state override` (`url/url.bs:2347-2363`). -/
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

/-- `scheme state` with `state override` (`url/url.bs:2365-2449`). -/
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

/-- `host state` / `hostname state` with `state override` (`url/url.bs:2653-2726`). -/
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

/-- `port state` with `state override` (`url/url.bs:2728-2773`). -/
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
    let hRes := hostFn uts (String.ofList s.buffer) false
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

/-- `file host state` with `state override` (`url/url.bs:2877-2926`). -/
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

/-- `path start state` with `state override` (`url/url.bs:2928-2963`). -/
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

/-- `path state` with `state override` (`url/url.bs:2965-3039`). -/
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

/-- `query state` with `state override` (`url/url.bs:3078-3132`). -/
def stepQueryFull (stateOverride : Option ParserState) (enc : QueryEncoder) (cs : List Char)
    (s : URLMachineState) : FullStepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if stateOverride.isNone && ch == '#' then
        let encoded := encodeQueryForScheme utf8QueryEncoder enc s.url.scheme (String.ofList s.buffer)
        let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded), fragment := some "" }
        .next { s with url := u1, buffer := [], state := .fragment, ptr := s.ptr + 1 }
      else
        let uErrs := validateURLUnitAt cs s.ptr ch
        .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1, errors := s.errors ++ uErrs }
  | none =>
      let encoded := encodeQueryForScheme utf8QueryEncoder enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded) }
      .done u1 s.errors

/-- Executes one state-machine step supporting `state override` (`url/url.bs:2347-3152`). -/
def urlStepFull (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) : FullStepOutcome :=
  match s.state with
  | .schemeStart => stepSchemeStartFull stateOverride cs s
  | .scheme => stepSchemeFull stateOverride cs base s
  | .noScheme => (stepNoScheme cs base s).toFull s.url
  | .specialRelativeOrAuthority => (stepSpecialRelativeOrAuthority cs s).toFull s.url
  | .pathOrAuthority => (stepPathOrAuthority cs s).toFull s.url
  | .relative => (stepRelative cs base s).toFull s.url
  | .relativeSlash => (stepRelativeSlash cs base s).toFull s.url
  | .specialAuthoritySlashes => (stepSpecialAuthoritySlashes cs s).toFull s.url
  | .specialAuthorityIgnoreSlashes => (stepSpecialAuthorityIgnoreSlashes cs s).toFull s.url
  | .authority => (stepAuthority cs s).toFull s.url
  | .host | .hostname => stepHostFull stateOverride hostFn uts cs s
  | .port => stepPortFull stateOverride cs s
  | .file => (stepFile cs base s).toFull s.url
  | .fileSlash => (stepFileSlash cs base s).toFull s.url
  | .fileHost => stepFileHostFull stateOverride hostFn uts cs s
  | .pathStart => stepPathStartFull stateOverride cs s
  | .path => stepPathFull stateOverride cs s
  | .opaquePath => (stepOpaquePath cs s).toFull s.url
  | .query => stepQueryFull stateOverride enc cs s
  | .fragment => (stepFragment cs s).toFull s.url

private theorem finishHostFull_next_decreases (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s s' : URLMachineState)
    (hptr : s.ptr ≤ cs.length) (hrank : s.state.rank = 13)
    (hstep : finishHostFull stateOverride hostFn uts s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  unfold finishHostFull at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · cases hstep
    · dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep <;> cases hstep
        dsimp only; exact ⟨hptr, by left; rw [hrank]; decide⟩

private theorem stepHostFull_next_decreases (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s s' : URLMachineState)
    (hptr : s.ptr ≤ cs.length) (hrank : s.state.rank = 13)
    (hstep : stepHostFull stateOverride hostFn uts cs s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  unfold stepHostFull at hstep
  split at hstep
  · cases hstep; dsimp only; exact ⟨hptr, by left; rw [hrank]; decide⟩
  · cases h0 : cs[s.ptr]? with
    | none =>
        simp only [h0] at hstep
        exact finishHostFull_next_decreases stateOverride hostFn uts cs s s' hptr hrank hstep
    | some ch =>
        have _ := getElem?_some_lt h0
        simp only [h0] at hstep
        split at hstep
        · split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · split at hstep <;> cases hstep
              dsimp only; exact ⟨by omega, by left; rw [hrank]; decide⟩
        · split at hstep
          · exact finishHostFull_next_decreases stateOverride hostFn uts cs s s' hptr hrank hstep
          · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨rfl, by omega⟩⟩

private theorem finishPortFull_next_decreases (stateOverride : Option ParserState)
    (cs : List Char) (s s' : URLMachineState)
    (hptr : s.ptr ≤ cs.length) (hrank : s.state.rank = 11)
    (hstep : finishPortFull stateOverride s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  unfold finishPortFull at hstep
  split at hstep
  · dsimp only at hstep
    split at hstep
    · cases hstep
    · split at hstep <;> cases hstep
      dsimp only; exact ⟨hptr, by left; rw [hrank]; decide⟩
  · split at hstep <;> cases hstep
    dsimp only; exact ⟨hptr, by left; rw [hrank]; decide⟩

private theorem finishFileHostFull_next_decreases (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s s' : URLMachineState)
    (hptr : s.ptr ≤ cs.length) (hrank : s.state.rank = 12)
    (hstep : finishFileHostFull stateOverride hostFn uts s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  unfold finishFileHostFull at hstep
  split at hstep
  · cases hstep; dsimp only; exact ⟨hptr, by left; rw [hrank]; decide⟩
  · split at hstep
    · dsimp only at hstep
      split at hstep <;> cases hstep
      dsimp only; exact ⟨hptr, by left; rw [hrank]; decide⟩
    · dsimp only at hstep
      split at hstep
      · cases hstep
      · split at hstep <;> cases hstep
        dsimp only; exact ⟨hptr, by left; rw [hrank]; decide⟩

theorem urlStepFull_next_decreases (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s s' : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  have hlt_of_some : ∀ {i : Nat} {x : Char}, cs[i]? = some x → i < cs.length :=
    fun h => getElem?_some_lt h
  cases hst : s.state <;> simp only [urlStepFull, hst] at hstep
  · -- schemeStart
    unfold stepSchemeStartFull at hstep
    split at hstep
    · next _ h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨hptr, by left; simp [ParserState.rank]⟩
    · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · -- scheme
    unfold stepSchemeFull at hstep
    split at hstep
    · next ch h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
      · split at hstep
        · dsimp only at hstep
          split at hstep
          · split at hstep <;> cases hstep
          · cases hfile : (String.ofList s.buffer == "file") <;>
              simp only [hfile, Bool.false_eq_true, ↓reduceIte] at hstep
            · cases hspec : ({ s.url with scheme := String.ofList s.buffer } : URLRecord).isSpecial <;>
                simp only [hspec, Bool.false_eq_true, ↓reduceIte] at hstep
              · cases hslash : (cs[s.ptr + 1]? == some '/') <;>
                  simp only [hslash, Bool.false_eq_true, ↓reduceIte] at hstep
                · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
                · have _ := hlt_of_some (eq_of_beq hslash)
                  cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
              · cases hstep; dsimp only
                refine ⟨by omega, by left; split <;> (try split) <;> simp [ParserState.rank]⟩
            · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
        · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [ParserState.rank]⟩
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)
  · simpa [hst] using stepHostFull_next_decreases stateOverride hostFn uts cs s s' hptr (by rw [hst]; rfl) hstep
  · simpa [hst] using stepHostFull_next_decreases stateOverride hostFn uts cs s s' hptr (by rw [hst]; rfl) hstep
  · -- port
    unfold stepPortFull at hstep
    cases h0 : cs[s.ptr]? with
    | none =>
        simp only [h0] at hstep
        simpa [hst] using finishPortFull_next_decreases stateOverride cs s s' hptr (by rw [hst]; rfl) hstep
    | some ch =>
        have _ := hlt_of_some h0
        simp only [h0] at hstep
        split at hstep
        · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
        · split at hstep
          · simpa [hst] using finishPortFull_next_decreases stateOverride cs s s' hptr (by rw [hst]; rfl) hstep
          · cases hstep
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)
  · -- fileHost
    unfold stepFileHostFull at hstep
    cases h0 : cs[s.ptr]? with
    | none =>
        simp only [h0] at hstep
        simpa [hst] using finishFileHostFull_next_decreases stateOverride hostFn uts cs s s' hptr (by rw [hst]; rfl) hstep
    | some ch =>
        have _ := hlt_of_some h0
        simp only [h0] at hstep
        split at hstep
        · simpa [hst] using finishFileHostFull_next_decreases stateOverride hostFn uts cs s s' hptr (by rw [hst]; rfl) hstep
        · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
  · -- pathStart
    unfold stepPathStartFull at hstep
    split at hstep
    · split at hstep
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
    · cases h0 : cs[s.ptr]? with
      | none => simp only [h0] at hstep; cases hstep
      | some ch =>
          have _ := hlt_of_some h0
          simp only [h0] at hstep
          split at hstep
          · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
          · split at hstep
            · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
            · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [ParserState.rank]⟩
  · -- path
    unfold stepPathFull at hstep
    split at hstep
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · dsimp only at hstep
        split at hstep
        · cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
        · split at hstep <;> cases hstep <;> dsimp only
          · exact ⟨by omega, by left; simp [ParserState.rank]⟩
          · exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)
  · -- query
    unfold stepQueryFull at hstep
    cases h0 : cs[s.ptr]? with
    | none => simp only [h0] at hstep; cases hstep
    | some ch =>
        have _ := hlt_of_some h0
        simp only [h0] at hstep
        split at hstep <;> cases hstep <;> dsimp only
        · exact ⟨by omega, by left; simp [ParserState.rank]⟩
        · exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
  · simpa [hst] using urlStep_next_decreases hostFn uts enc cs base s s' hptr (by simpa [urlStep, hst] using toFull_eq_next hstep)

/-- Bounded execution loop of `basic URL parser` supporting `state override`,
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

/-- Full WHATWG `basic URL parser` (`url/url.bs:2292-3155`) parameterized by `hostFn`,
    supporting optional `url` and `stateOverride`. Returns `(url, errors, failed)`. -/
def basicURLParserFullWith (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) (url : Option URLRecord := none)
    (stateOverride : Option ParserState := none) : URLRecord × List ValidationError × Bool :=
  let (cs, preErrs) :=
    match url with
    | none => preprocessInputList input.toList
    | some _ =>
        let rawCs := input.toList
        let errs := if rawCs.any isASCIITabOrNewline then [.invalidURLUnit] else []
        (stripTabNLList rawCs, errs)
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

/-- Patched full WHATWG `basic URL parser` (`url/url.bs:2292-3155`) using `hostParser_patched`. -/
def basicURLParserFull (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) (url : Option URLRecord := none)
    (stateOverride : Option ParserState := none) : URLRecord × List ValidationError × Bool :=
  basicURLParserFullWith hostParser_patched uts enc input base url stateOverride

private theorem stepHostFull_none_eq (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (cs : List Char) (s : URLMachineState) :
    stepHostFull none hostFn uts cs s = (stepHost hostFn uts cs s).toFull s.url := by
  cases h0 : cs[s.ptr]? with
  | none =>
      unfold stepHostFull stepHost finishHostFull
      simp only [h0, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [StepOutcome.toFull]
      · cases (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
          simp [StepOutcome.toFull]
  | some ch =>
      by_cases hcol : ch = ':'
      · subst hcol
        unfold stepHostFull stepHost
        simp only [h0, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Bool.true_and, Bool.not_eq_true']
        cases s.insideBrackets
        · simp only [↓reduceIte, beq_iff_eq, reduceCtorEq]
          split
          · simp [StepOutcome.toFull]
          · cases (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
              simp [StepOutcome.toFull]
        · simp [StepOutcome.toFull]
      · have hne : (ch == ':') = false := beq_false_of_ne hcol
        have hstep_ne : stepHost hostFn uts cs s =
            (if ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') then
              if s.url.isSpecial && s.buffer.isEmpty then .fail (s.errors ++ [.hostMissing])
              else
                let hRes := hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)
                let errs1 := s.errors ++ hRes.errors
                match hRes.value with
                | none => .fail errs1
                | some h => .next { s with url := { s.url with host := some h }, buffer := [], state := .pathStart, errors := errs1 }
            else
              let inside' := if ch == '[' then true else if ch == ']' then false else s.insideBrackets
              .next { s with buffer := s.buffer ++ [ch], insideBrackets := inside', ptr := s.ptr + 1 }) := by
          simp [stepHost, h0]
        rw [hstep_ne]
        unfold stepHostFull finishHostFull
        simp only [h0, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hne]
        split
        · split
          · simp [StepOutcome.toFull]
          · cases (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
              simp [StepOutcome.toFull]
        · simp [StepOutcome.toFull]

private theorem urlStepFull_none_eq
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) :
    urlStepFull none hostFn uts enc cs base s = (urlStep hostFn uts enc cs base s).toFull s.url := by
  cases hst : s.state <;> simp only [urlStepFull, urlStep, hst]
  · -- schemeStart
    unfold stepSchemeStartFull stepSchemeStart
    cases cs[s.ptr]?
    · simp [StepOutcome.toFull]
    · dsimp only; split <;> simp [StepOutcome.toFull]
  · -- scheme
    unfold stepSchemeFull stepScheme
    cases cs[s.ptr]? with
    | none => simp [StepOutcome.toFull]
    | some ch =>
        dsimp only
        by_cases h1 : isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.'
        · simp [h1, StepOutcome.toFull]
        · by_cases h2 : ch == ':'
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, Option.isSome_none]
            split
            · simp [StepOutcome.toFull]
            · split
              · simp [StepOutcome.toFull]
              · split <;> simp [StepOutcome.toFull]
          · simp [h1, h2, StepOutcome.toFull]
  · exact stepHostFull_none_eq hostFn uts cs s
  · exact stepHostFull_none_eq hostFn uts cs s
  · -- port
    unfold stepPortFull stepPort finishPortFull
    simp only [Option.isSome_none, Bool.or_false]
    cases cs[s.ptr]? with
    | none =>
        dsimp only
        by_cases hemp : s.buffer.isEmpty
        · simp [hemp, StepOutcome.toFull]
        · simp only [hemp, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          cases parsePortBuffer s.url.scheme s.buffer <;> simp [StepOutcome.toFull]
    | some ch =>
        dsimp only
        by_cases hdig : isASCIIDigit ch
        · simp [hdig, StepOutcome.toFull]
        · by_cases hdel : ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')
          · simp only [hdig, Bool.false_eq_true, ↓reduceIte, hdel]
            by_cases hemp : s.buffer.isEmpty
            · simp [hemp, StepOutcome.toFull]
            · simp only [hemp, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              cases parsePortBuffer s.url.scheme s.buffer <;> simp [StepOutcome.toFull]
          · simp [hdig, hdel, StepOutcome.toFull]
  · -- fileHost
    unfold stepFileHostFull stepFileHost finishFileHostFull
    simp only [Option.isNone_none, Option.isSome_none, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    cases cs[s.ptr]? with
    | none =>
        dsimp only
        split
        · simp [StepOutcome.toFull]
        · split
          · simp [StepOutcome.toFull]
          · cases (hostFn uts (String.ofList s.buffer) false).value <;>
              simp [StepOutcome.toFull]
    | some ch =>
        dsimp only
        split
        · split
          · simp [StepOutcome.toFull]
          · split
            · simp [StepOutcome.toFull]
            · cases (hostFn uts (String.ofList s.buffer) false).value <;>
                simp [StepOutcome.toFull]
        · simp [StepOutcome.toFull]
  · -- pathStart
    unfold stepPathStartFull stepPathStart
    split
    · cases cs[s.ptr]? with
      | none => simp [StepOutcome.toFull]
      | some ch => split <;> simp [StepOutcome.toFull]
    · cases cs[s.ptr]? with
      | none => simp [StepOutcome.toFull]
      | some ch =>
          dsimp only
          by_cases hq : ch = '?'
          · subst hq; simp [StepOutcome.toFull]
          · by_cases hh : ch = '#'
            · subst hh; simp [StepOutcome.toFull]
            · have hqf : (ch == '?') = false := beq_false_of_ne hq
              have hhf : (ch == '#') = false := beq_false_of_ne hh
              by_cases hs : ch = '/'
              · subst hs; simp [StepOutcome.toFull]
              · have hsf : (ch == '/') = false := beq_false_of_ne hs
                simp only [Option.isNone_none, Bool.true_and, hqf, hhf, hsf, Bool.false_eq_true, ↓reduceIte]
                simp [StepOutcome.toFull]
  · -- path
    unfold stepPathFull stepPath
    cases cs[s.ptr]? with
    | none => simp [StepOutcome.toFull]
    | some ch =>
        dsimp only
        by_cases hs : ch = '/'
        · subst hs; simp [StepOutcome.toFull]
        · by_cases hq : ch = '?'
          · subst hq; simp [StepOutcome.toFull]
          · by_cases hh : ch = '#'
            · subst hh; simp [StepOutcome.toFull]
            · have hsf : (ch == '/') = false := beq_false_of_ne hs
              have hqf : (ch == '?') = false := beq_false_of_ne hq
              have hhf : (ch == '#') = false := beq_false_of_ne hh
              by_cases hbs : s.url.isSpecial && ch == '\\'
              · simp [Option.isNone_none, hsf, hqf, hhf, hbs, StepOutcome.toFull]
              · have hbsf : (s.url.isSpecial && ch == '\\') = false := Bool.eq_false_iff.mpr hbs
                simp [Option.isNone_none, hsf, hqf, hhf, hbsf, StepOutcome.toFull]
  · -- query
    unfold stepQueryFull stepQuery
    cases cs[s.ptr]? with
    | none => simp [StepOutcome.toFull]
    | some ch =>
        dsimp only
        by_cases hhash : ch = '#'
        · subst hhash; simp [StepOutcome.toFull]
        · have hne : (ch == '#') = false := beq_false_of_ne hhash
          simp only [Option.isNone_none, Bool.true_and, hne, Bool.false_eq_true, ↓reduceIte]
          simp [StepOutcome.toFull]

theorem fullLoop_done {stateOverride : Option ParserState}
    {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .done u errs) :
    basicURLParserFullLoop stateOverride hostFn uts enc cs base s hptr = (u, errs, false) := by
  rw [basicURLParserFullLoop.eq_def]
  split <;> simp_all

theorem fullLoop_fail {stateOverride : Option ParserState}
    {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .fail u errs) :
    basicURLParserFullLoop stateOverride hostFn uts enc cs base s hptr = (u, errs, true) := by
  rw [basicURLParserFullLoop.eq_def]
  split <;> simp_all

theorem fullLoop_next {stateOverride : Option ParserState}
    {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s s' : URLMachineState} {hptr : s.ptr ≤ cs.length}
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .next s') (hptr' : s'.ptr ≤ cs.length) :
    basicURLParserFullLoop stateOverride hostFn uts enc cs base s hptr =
      basicURLParserFullLoop stateOverride hostFn uts enc cs base s' hptr' := by
  rw [basicURLParserFullLoop.eq_def]
  split <;> simp_all

private theorem loop_done_raw {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStep hostFn uts enc cs base s = .done u errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := some u, errors := errs } := by
  rw [basicURLParserLoop.eq_def]
  split <;> simp_all

private theorem loop_fail_raw {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {errs : List ValidationError}
    (hstep : urlStep hostFn uts enc cs base s = .fail errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := none, errors := errs } := by
  rw [basicURLParserLoop.eq_def]
  split <;> simp_all

private theorem loop_next_raw {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s s' : URLMachineState} {hptr : s.ptr ≤ cs.length}
    (hstep : urlStep hostFn uts enc cs base s = .next s') (hptr' : s'.ptr ≤ cs.length) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      basicURLParserLoop hostFn uts enc cs base s' hptr' := by
  rw [basicURLParserLoop.eq_def]
  split <;> simp_all

private theorem basicURLParserFullLoop_none
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) :
    (let (res, errs, failed) := basicURLParserFullLoop none hostFn uts enc cs base s hptr
     ⟨if failed then none else some res, errs⟩) =
      basicURLParserLoop hostFn uts enc cs base s hptr := by
  cases h : urlStep hostFn uts enc cs base s with
  | done u errs =>
      have hfull : urlStepFull none hostFn uts enc cs base s = .done u errs := by
        rw [urlStepFull_none_eq, h]; rfl
      rw [fullLoop_done hfull, loop_done_raw h]
      rfl
  | fail errs =>
      have hfull : urlStepFull none hostFn uts enc cs base s = .fail s.url errs := by
        rw [urlStepFull_none_eq, h]; rfl
      rw [fullLoop_fail hfull, loop_fail_raw h]
      rfl
  | next s' =>
      have hdec := urlStep_next_decreases hostFn uts enc cs base s s' hptr h
      have hfull : urlStepFull none hostFn uts enc cs base s = .next s' := by
        rw [urlStepFull_none_eq, h]; rfl
      rw [fullLoop_next hfull hdec.1, loop_next_raw h hdec.1]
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
  unfold basicURLParserFullWith basicURLParserWith
  dsimp only
  cases preprocessInputList input.toList with
  | mk cs preErrs =>
      exact basicURLParserFullLoop_none hostFn uts enc cs base _ (Nat.zero_le _)


def stripLeadingChar (ch : Char) (s : String) : String :=
  match s.toList with
  | c :: rest => if c == ch then String.ofList rest else s
  | [] => s

/-- Apply a `URL` interface attribute setter (`url/url.bs` lines 3784-4025).
    Returns `.error errs` when the `"href"` setter fails to parse (or for an unknown setter),
    and `.ok (res, errs)` with the updated `URLRecord` and validation errors otherwise. -/
def applyURLSetter (uts : UTS46) (enc : QueryEncoder) (setter newValue : String)
    (u0 : URLRecord) : Except (List ValidationError) (URLRecord × List ValidationError) :=
  match setter with
  | "href" =>
      let res := basicURLParser_patched uts enc newValue none
      match res.value with
      | none => .error res.errors
      | some u => .ok (u, res.errors)
  | "protocol" =>
      let (res, errs, _) := basicURLParserFull uts enc (newValue ++ ":") none (some u0) (some .schemeStart)
      .ok (res, errs)
  | "username" =>
      if cannotHaveUsernamePasswordPort u0 then .ok (u0, [])
      else .ok (setUsername u0 newValue, [])
  | "password" =>
      if cannotHaveUsernamePasswordPort u0 then .ok (u0, [])
      else .ok (setPassword u0 newValue, [])
  | "host" =>
      if u0.opaquePath then .ok (u0, [])
      else
        let (res, errs, _) := basicURLParserFull uts enc newValue none (some u0) (some .host)
        .ok (res, errs)
  | "hostname" =>
      if u0.opaquePath then .ok (u0, [])
      else
        let (res, errs, _) := basicURLParserFull uts enc newValue none (some u0) (some .hostname)
        .ok (res, errs)
  | "port" =>
      if cannotHaveUsernamePasswordPort u0 then .ok (u0, [])
      else if newValue == "" then .ok ({ u0 with port := none }, [])
      else
        let (res, errs, _) := basicURLParserFull uts enc newValue none (some u0) (some .port)
        .ok (res, errs)
  | "pathname" =>
      if u0.opaquePath then .ok (u0, [])
      else
        let u1 := { u0 with path := .list [] }
        let (res, errs, _) := basicURLParserFull uts enc newValue none (some u1) (some .pathStart)
        .ok (res, errs)
  | "search" =>
      if newValue == "" then .ok ({ u0 with query := none }, [])
      else
        let input := stripLeadingChar '?' newValue
        let u1 := { u0 with query := some "" }
        let (res, errs, _) := basicURLParserFull uts enc input none (some u1) (some .query)
        .ok (res, errs)
  | "hash" =>
      if newValue == "" then .ok ({ u0 with fragment := none }, [])
      else
        let input := stripLeadingChar '#' newValue
        let u1 := { u0 with fragment := some "" }
        let (res, errs, _) := basicURLParserFull uts enc input none (some u1) (some .fragment)
        .ok (res, errs)
  | _ => .error []

end URL
