import URL.Proofs.Eval

/-!
# Termination, Un-overridden Semantics, and Step Equivalence Proofs

Bridges `URL.Spec.Generated` (`stepSchemeStartFull`..`stepFragment`, `urlStep`,
`basicURLParserLoop`, `basicURLParserFullLoop`) to clean algebraic step functions (`*Clean`),
proves lexicographic termination `urlStep_next_decreases` without any rank-guard failure,
and proves `basicURLParserFull_no_override` equating `basicURLParserFullWith ... none none`
to `basicURLParserWith`.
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
        let schemeStr := String.ofList s.buffer
        let u1 := { s.url with scheme := schemeStr }
        if schemeStr == "file" then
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
          .next { s with url := { u1 with path := .opaque "" }, buffer := [], state := .opaquePath, ptr := s.ptr + 1 }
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
              url := { s.url with scheme := b.scheme, path := b.path, query := b.query, fragment := some "" },
              state := .fragment,
              ptr := s.ptr + 1 }
        | _ => .fail (s.errors ++ [.missingSchemeNonRelativeURL])
      else if b.scheme != "file" then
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

def stepFileClean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) : StepOutcome :=
  let u1 := { s.url with scheme := "file", host := some .empty }
  match cs[s.ptr]? with
  | some '/' =>
      .next { s with url := u1, state := .fileSlash, ptr := s.ptr + 1 }
  | some '\\' =>
      .next { s with url := u1, state := .fileSlash, ptr := s.ptr + 1, errors := s.errors ++ [.invalidReverseSolidus] }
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
              let h' := match h with | .domain "localhost" => .empty | _ => h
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
            let h' := match h with | .domain "localhost" => .empty | _ => h
            .next { s with url := { s.url with host := some h' }, buffer := [], state := .pathStart, errors := errs1 }

def stepPathStartClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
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

def stepPathClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      if ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\') then
        let (u1, segErrs) := applyPathSegment s.url s.buffer (some ch)
        let errs1 := s.errors ++ segErrs
        if ch == '?' then
          .next { s with url := { u1 with query := some "" }, buffer := [], state := .query, ptr := s.ptr + 1, errors := errs1 }
        else if ch == '#' then
          .next { s with url := { u1 with fragment := some "" }, buffer := [], state := .fragment, ptr := s.ptr + 1, errors := errs1 }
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
      .next { s with url := { s.url with query := some "" }, state := .query, ptr := s.ptr + 1 }
  | some '#' =>
      .next { s with url := { s.url with fragment := some "" }, state := .fragment, ptr := s.ptr + 1 }
  | some ' ' =>
      let nextDelim := cs[s.ptr + 1]? == some '?' || cs[s.ptr + 1]? == some '#'
      let piece := if nextDelim then "%20" else " "
      .next { s with url := { s.url with path := appendOpaquePath s.url.path piece }, ptr := s.ptr + 1, errors := s.errors ++ [.invalidURLUnit] }
  | some ch =>
      let uErrs := validateURLUnitAt cs s.ptr ch
      let piece := String.ofList (utf8PercentEncodeCharList inC0EncodeSet ch)
      .next { s with url := { s.url with path := appendOpaquePath s.url.path piece }, ptr := s.ptr + 1, errors := s.errors ++ uErrs }
  | none =>
      .done s.url s.errors

def stepQueryClean (enc : QueryEncoder) (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some '#' =>
      let encoded := encodeQueryForSchemeRaw enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded), fragment := some "" }
      .next { s with url := u1, buffer := [], state := .fragment, ptr := s.ptr + 1 }
  | some ch =>
      let uErrs := validateURLUnitAt cs s.ptr ch
      .next { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1, errors := s.errors ++ uErrs }
  | none =>
      let encoded := encodeQueryForSchemeRaw enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded) }
      .done u1 s.errors

def stepFragmentClean (cs : List Char) (s : URLMachineState) : StepOutcome :=
  match cs[s.ptr]? with
  | some ch =>
      let uErrs := validateURLUnitAt cs s.ptr ch
      let piece := String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet ch)
      .next { s with url := { s.url with fragment := some (s.url.fragment.getD "" ++ piece) }, ptr := s.ptr + 1, errors := s.errors ++ uErrs }
  | none =>
      .done s.url s.errors

def urlStepClean (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) : StepOutcome :=
  match s.state with
  | .schemeStart => stepSchemeStartClean cs s
  | .scheme => stepSchemeClean cs base s
  | .noScheme => stepNoSchemeClean cs base s
  | .specialRelativeOrAuthority => stepSpecialRelativeOrAuthority cs s
  | .pathOrAuthority => stepPathOrAuthority cs s
  | .relative => stepRelativeClean cs base s
  | .relativeSlash => stepRelativeSlashClean cs base s
  | .specialAuthoritySlashes => stepSpecialAuthoritySlashes cs s
  | .specialAuthorityIgnoreSlashes => stepSpecialAuthorityIgnoreSlashes cs s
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

/-! ## Spec-Bridge Theorems (`URL.Spec.Generated` = `*Clean`) -/

theorem stepSchemeStart_eq_clean (cs : List Char) (s : URLMachineState) :
    (stepSchemeStartFull none cs s).toStepOutcome = stepSchemeStartClean cs s := by
  unfold stepSchemeStartFull stepSchemeStartClean
  cases cs[s.ptr]? with
  | none => simp [FullStepOutcome.toStepOutcome]
  | some ch =>
      by_cases ha : isASCIIAlpha ch <;> simp [ha, FullStepOutcome.toStepOutcome]

theorem stepScheme_eq_clean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) :
    (stepSchemeFull none cs base s).toStepOutcome = stepSchemeClean cs base s := by
  unfold stepSchemeFull stepSchemeClean
  cases cs[s.ptr]? with
  | none => simp [FullStepOutcome.toStepOutcome]
  | some ch =>
      by_cases hcont : (isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.') = true
      · simp [hcont, FullStepOutcome.toStepOutcome]
      · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        by_cases hcol : ch = ':'
        · subst hcol
          simp only [beq_self_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
          by_cases hfile : String.ofList s.buffer = "file"
          · simp only [beq_iff_eq.mpr hfile, ↓reduceIte]
            by_cases h1 : cs[s.ptr + 1]? = some '/' <;> by_cases h2 : cs[s.ptr + 2]? = some '/' <;>
              simp [h1, h2, FullStepOutcome.toStepOutcome]
          · have hfb : (String.ofList s.buffer == "file") = false := beq_false_of_ne hfile
            simp only [hfb, Bool.false_eq_true, ↓reduceIte]
            cases base with
            | none =>
                by_cases hsp : ({ s.url with scheme := String.ofList s.buffer } : URLRecord).isSpecial = true
                · simp [hsp, FullStepOutcome.toStepOutcome]
                · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte]
                  by_cases h1 : cs[s.ptr + 1]? = some '/' <;>
                    simp [h1, FullStepOutcome.toStepOutcome]
            | some b =>
                by_cases hsp : ({ s.url with scheme := String.ofList s.buffer } : URLRecord).isSpecial = true
                · by_cases hsame : (b.scheme == String.ofList s.buffer) = true <;>
                    simp [hsp, hsame, FullStepOutcome.toStepOutcome]
                · have hspf : ({ s.url with scheme := String.ofList s.buffer } : URLRecord).isSpecial = false :=
                    Bool.eq_false_iff.mpr hsp
                  by_cases h1 : cs[s.ptr + 1]? = some '/' <;>
                    simp [hspf, h1, FullStepOutcome.toStepOutcome]
        · have hcb : (ch == ':') = false := beq_false_of_ne hcol
          simp [hcb, FullStepOutcome.toStepOutcome]

theorem stepNoScheme_eq_clean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) :
    stepNoScheme cs base s = stepNoSchemeClean cs base s := by
  unfold stepNoScheme stepNoSchemeClean
  cases hcs : cs[s.ptr]? with
  | none =>
      cases base with
      | none => rfl
      | some b =>
          by_cases hop : b.opaquePath = true <;> by_cases hfile : b.scheme = "file" <;>
            simp [hop, hfile]
  | some ch =>
      cases base with
      | none => rfl
      | some b =>
          by_cases hop : b.opaquePath = true <;> by_cases hhash : ch = '#' <;> by_cases hfile : b.scheme = "file" <;>
            simp [hop, hhash, hfile]

theorem stepRelative_eq_clean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) :
    stepRelative cs base s = stepRelativeClean cs base s := by
  unfold stepRelative stepRelativeClean
  cases base with
  | none => rfl
  | some b =>
      cases cs[s.ptr]? with
      | none => rfl
      | some ch =>
          by_cases hs : ch = '/'
          · subst hs; rfl
          · by_cases hbs : ch = '\\'
            · subst hbs
              by_cases hsp : ({ s.url with scheme := b.scheme } : URLRecord).isSpecial = true <;>
                simp [hsp]
            · have hsb : (ch == '/') = false := beq_false_of_ne hs
              have hbsb : (ch == '\\') = false := beq_false_of_ne hbs
              by_cases hq : ch = '?'
              · subst hq; simp
              · by_cases hh : ch = '#'
                · subst hh; simp
                · simp [hsb, hbsb, beq_false_of_ne hq, beq_false_of_ne hh]

theorem stepRelativeSlash_eq_clean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) :
    stepRelativeSlash cs base s = stepRelativeSlashClean cs base s := by
  unfold stepRelativeSlash stepRelativeSlashClean
  cases base with
  | none => rfl
  | some b =>
      cases cs[s.ptr]? with
      | none => rfl
      | some ch =>
          by_cases hs : ch = '/'
          · subst hs; by_cases hsp : s.url.isSpecial <;> simp [hsp]
          · by_cases hbs : ch = '\\'
            · subst hbs; by_cases hsp : s.url.isSpecial <;> simp [hsp]
            · simp [hs, hbs, beq_false_of_ne hs, beq_false_of_ne hbs]

theorem stepAuthority_eq_clean (cs : List Char) (s : URLMachineState) :
    stepAuthority cs s = stepAuthorityClean cs s := by
  unfold stepAuthority stepAuthorityClean foldUserinfoBuffer
  cases cs[s.ptr]? with
  | none => cases s.atSignSeen <;> simp
  | some ch =>
      by_cases hat : ch = '@'
      · subst hat; cases s.atSignSeen <;> simp
      · have hatb : (ch == '@') = false := beq_false_of_ne hat
        simp only [hatb, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
        · have hd' : ((ch == '/' || ch == '?' || ch == '#') || (s.url.isSpecial && ch == '\\')) = true := by
            simpa [Bool.or_assoc] using hd
          simp only [hd', ↓reduceIte]
          cases s.atSignSeen <;> cases s.buffer.isEmpty <;> simp
        · have hdf : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false :=
            Bool.eq_false_iff.mpr hd
          have hd' : ((ch == '/' || ch == '?' || ch == '#') || (s.url.isSpecial && ch == '\\')) = false := by
            simpa [Bool.or_assoc] using hdf
          simp [hd']

theorem stepHost_eq_clean (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (cs : List Char) (s : URLMachineState) :
    (stepHostFull none hostFn uts cs s).toStepOutcome = stepHostClean hostFn uts cs s := by
  unfold stepHostFull stepHostClean
  simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases cs[s.ptr]? with
  | none =>
      by_cases hspb : (s.url.isSpecial && s.buffer.isEmpty) = true
      · simp [hspb, FullStepOutcome.toStepOutcome]
      · simp only [Bool.eq_false_iff.mpr hspb, Bool.false_eq_true, ↓reduceIte]
        cases (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
          simp [FullStepOutcome.toStepOutcome]
  | some ch =>
      by_cases hcol : ch = ':'
      · subst hcol
        cases hib : s.insideBrackets
        · simp only [Bool.not_false, ↓reduceIte, beq_self_eq_true, Bool.true_and]
          by_cases hemp : s.buffer.isEmpty = true
          · simp [hemp, FullStepOutcome.toStepOutcome]
          · simp only [Bool.eq_false_iff.mpr hemp, Bool.false_eq_true, ↓reduceIte]
            cases (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
              simp [FullStepOutcome.toStepOutcome]
        · simp [FullStepOutcome.toStepOutcome]
      · have hcolb : (ch == ':') = false := beq_false_of_ne hcol
        simp only [hcolb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
        · have hd' : ((ch == '/' || ch == '?' || ch == '#') || (s.url.isSpecial && ch == '\\')) = true := by
            simpa [Bool.or_assoc] using hd
          simp only [hd', ↓reduceIte]
          by_cases hspb : (s.url.isSpecial && s.buffer.isEmpty) = true
          · simp [hspb, FullStepOutcome.toStepOutcome]
          · simp only [Bool.eq_false_iff.mpr hspb, Bool.false_eq_true, ↓reduceIte]
            cases (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
              simp [FullStepOutcome.toStepOutcome]
        · have hdf : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false :=
            Bool.eq_false_iff.mpr hd
          have hd' : ((ch == '/' || ch == '?' || ch == '#') || (s.url.isSpecial && ch == '\\')) = false := by
            simpa [Bool.or_assoc] using hdf
          simp only [hd', Bool.false_eq_true, ↓reduceIte]
          by_cases hlb : ch = '['
          · subst hlb; simp [FullStepOutcome.toStepOutcome]
          · by_cases hrb : ch = ']'
            · subst hrb; simp [FullStepOutcome.toStepOutcome]
            · simp [beq_false_of_ne hlb, beq_false_of_ne hrb, FullStepOutcome.toStepOutcome]

theorem stepPort_eq_clean (cs : List Char) (s : URLMachineState) :
    (stepPortFull none cs s).toStepOutcome = stepPortClean cs s := by
  unfold stepPortFull stepPortClean parsePortBuffer
  cases cs[s.ptr]? with
  | none =>
      by_cases hemp : s.buffer.isEmpty = true
      · simp [hemp, FullStepOutcome.toStepOutcome]
      · have hempf : s.buffer.isEmpty = false := Bool.eq_false_iff.mpr hemp
        simp only [hempf, Bool.not_false, ↓reduceIte]
        by_cases hge : parseDecNatList s.buffer ≥ 65536
        · simp [hge, FullStepOutcome.toStepOutcome]
        · by_cases hdef : (some (UInt16.ofNat (parseDecNatList s.buffer)) == defaultPort s.url.scheme) = true <;>
            simp [hge, hdef, FullStepOutcome.toStepOutcome]
  | some ch =>
      by_cases hdig : isASCIIDigit ch = true
      · simp [hdig, FullStepOutcome.toStepOutcome]
      · have hdigf : isASCIIDigit ch = false := Bool.eq_false_iff.mpr hdig
        simp only [hdigf, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
        · have hd' : (((ch == '/' || ch == '?' || ch == '#') || (s.url.isSpecial && ch == '\\')) || Option.isSome (none : Option ParserState)) = true := by
            simp only [Option.isSome_none, Bool.or_false]
            simpa [Bool.or_assoc] using hd
          simp only [hd', ↓reduceIte]
          have hc' : (ch = '/' ∨ ch = '?' ∨ ch = '#' ∨ (s.url.isSpecial = true ∧ ch = '\\')) := by
            simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using hd
          by_cases hemp : s.buffer.isEmpty = true
          · simp only [hemp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rcases hc' with rfl | rfl | rfl | ⟨hsp, rfl⟩ <;> simp_all [FullStepOutcome.toStepOutcome]
          · have hempf : s.buffer.isEmpty = false := Bool.eq_false_iff.mpr hemp
            simp only [hempf, Bool.not_false, ↓reduceIte]
            rcases hc' with rfl | rfl | rfl | ⟨hsp, rfl⟩ <;>
            (by_cases hge : 65536 ≤ parseDecNatList s.buffer
             · simp only [hge, ↓reduceIte, FullStepOutcome.toStepOutcome]
               simp_all
             · by_cases hdef : (some (UInt16.ofNat (parseDecNatList s.buffer)) == defaultPort s.url.scheme) = true <;>
               (simp only [hge, hdef, ↓reduceIte, Bool.false_eq_true, FullStepOutcome.toStepOutcome]
                simp_all))
        · have hdf : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false :=
            Bool.eq_false_iff.mpr hd
          have hd' : (((ch == '/' || ch == '?' || ch == '#') || (s.url.isSpecial && ch == '\\')) || Option.isSome (none : Option ParserState)) = false := by
            simp only [Option.isSome_none, Bool.or_false]
            simpa [Bool.or_assoc] using hdf
          simp only [hd', Bool.false_eq_true, ↓reduceIte, FullStepOutcome.toStepOutcome]
          by_cases hc1 : ch = '/'
          · subst hc1; simp at hd
          · by_cases hc2 : ch = '?'
            · subst hc2; simp at hd
            · by_cases hc3 : ch = '#'
              · subst hc3; simp at hd
              · by_cases hc4 : ch = '\\'
                · subst hc4
                  have hsp : s.url.isSpecial = false := by
                    cases h : s.url.isSpecial
                    · rfl
                    · simp [h] at hd
                  simp [hsp]
                · simp [hc1, hc2, hc3, hc4]

theorem stepFile_eq_clean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) :
    stepFile cs base s = stepFileClean cs base s := by
  unfold stepFile stepFileClean
  cases cs[s.ptr]? with
  | none =>
      cases base with
      | none => rfl
      | some b => by_cases hf : b.scheme = "file" <;> simp [hf]
  | some ch =>
      by_cases hs : ch = '/'
      · subst hs; rfl
      · by_cases hbs : ch = '\\'
        · subst hbs; rfl
        · simp only [beq_false_of_ne hs, beq_false_of_ne hbs, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          cases base with
          | none => simp [hs, hbs]
          | some b =>
              by_cases hf : b.scheme = "file"
              · simp only [beq_iff_eq.mpr hf, ↓reduceIte]
                by_cases hq : ch = '?'
                · subst hq; simp
                · by_cases hh : ch = '#'
                  · subst hh; simp
                  · by_cases hw : startsWithWindowsDriveLetterList (cs.drop s.ptr) = true <;>
                      simp [hs, hbs, hq, hh, hw]
              · simp [hs, hbs, beq_false_of_ne hf]

theorem stepFileSlash_eq_clean (cs : List Char) (base : Option URLRecord) (s : URLMachineState) :
    stepFileSlash cs base s = stepFileSlashClean cs base s := by
  unfold stepFileSlash stepFileSlashClean
  cases cs[s.ptr]? with
  | none =>
      cases base with
      | none => rfl
      | some b =>
          by_cases hf : b.scheme = "file"
          · simp only [beq_iff_eq.mpr hf, ↓reduceIte]
            by_cases h1 : startsWithWindowsDriveLetterList (cs.drop s.ptr)
            · simp [h1]; cases b.path with | «opaque» _ => rfl | list xs => cases xs <;> rfl
            · simp only [h1, Bool.not_false, ↓reduceIte]
              cases b.path with
              | «opaque» _ => rfl
              | list xs =>
                  cases xs with
                  | nil => rfl
                  | cons p0 _ => by_cases h2 : isNormalizedWindowsDriveLetter p0 <;> simp [h2]
          · simp [beq_false_of_ne hf]
  | some ch =>
      by_cases hs : ch = '/'
      · subst hs; rfl
      · by_cases hbs : ch = '\\'
        · subst hbs; rfl
        · simp only [beq_false_of_ne hs, beq_false_of_ne hbs, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          cases base with
          | none => simp [hs, hbs]
          | some b =>
              by_cases hf : b.scheme = "file"
              · simp only [beq_iff_eq.mpr hf, ↓reduceIte]
                by_cases h1 : startsWithWindowsDriveLetterList (cs.drop s.ptr)
                · simp [hs, hbs, h1]; cases b.path with | «opaque» _ => rfl | list xs => cases xs <;> rfl
                · simp only [h1, Bool.not_false, ↓reduceIte]
                  cases b.path with
                  | «opaque» _ => simp [hs, hbs]
                  | list xs =>
                      cases xs with
                      | nil => simp [hs, hbs]
                      | cons p0 _ => by_cases h2 : isNormalizedWindowsDriveLetter p0 <;> simp [hs, hbs, h2]
              · simp [hs, hbs, beq_false_of_ne hf]

theorem stepFileHost_eq_clean (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (cs : List Char) (s : URLMachineState) :
    (stepFileHostFull none hostFn uts cs s).toStepOutcome = stepFileHostClean hostFn uts cs s := by
  unfold stepFileHostFull stepFileHostClean
  simp only [Option.isNone_none, Bool.true_and]
  cases cs[s.ptr]? with
  | none =>
      by_cases hwin : isWindowsDriveLetter (String.ofList s.buffer) = true
      · simp [hwin, FullStepOutcome.toStepOutcome]
      · simp only [Bool.eq_false_iff.mpr hwin, Bool.false_eq_true, ↓reduceIte]
        by_cases hemp : s.buffer.isEmpty = true
        · simp [hemp, FullStepOutcome.toStepOutcome]
        · simp only [Bool.eq_false_iff.mpr hemp, Bool.false_eq_true, ↓reduceIte]
          cases hres : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
          | none => simp [FullStepOutcome.toStepOutcome]
          | some h =>
              by_cases hl : h = .domain "localhost"
              · subst hl; simp [FullStepOutcome.toStepOutcome]
              · simp [beq_false_of_ne hl, FullStepOutcome.toStepOutcome]
  | some ch =>
      by_cases hd : (ch == '/' || ch == '\\' || ch == '?' || ch == '#') = true
      · simp only [hd, ↓reduceIte]
        by_cases hwin : isWindowsDriveLetter (String.ofList s.buffer) = true
        · simp [hwin, FullStepOutcome.toStepOutcome]
        · simp only [Bool.eq_false_iff.mpr hwin, Bool.false_eq_true, ↓reduceIte]
          by_cases hemp : s.buffer.isEmpty = true
          · simp [hemp, FullStepOutcome.toStepOutcome]
          · simp only [Bool.eq_false_iff.mpr hemp, Bool.false_eq_true, ↓reduceIte]
            cases hres : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value with
            | none => simp [FullStepOutcome.toStepOutcome]
            | some h =>
                by_cases hl : h = .domain "localhost"
                · subst hl; simp [FullStepOutcome.toStepOutcome]
                · simp [beq_false_of_ne hl, FullStepOutcome.toStepOutcome]
      · simp [Bool.eq_false_iff.mpr hd, FullStepOutcome.toStepOutcome]

theorem stepPathStart_eq_clean (cs : List Char) (s : URLMachineState) :
    (stepPathStartFull none cs s).toStepOutcome = stepPathStartClean cs s := by
  unfold stepPathStartFull stepPathStartClean
  cases cs[s.ptr]? with
  | none =>
      by_cases hsp : s.url.isSpecial <;> simp [hsp, FullStepOutcome.toStepOutcome]
  | some ch =>
      by_cases hsp : s.url.isSpecial = true
      · by_cases hs : ch = '/'
        · subst hs; simp [hsp, FullStepOutcome.toStepOutcome]
        · by_cases hbs : ch = '\\'
          · subst hbs; simp [hsp, FullStepOutcome.toStepOutcome]
          · simp [hsp, hs, hbs, FullStepOutcome.toStepOutcome]
      · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
        by_cases hq : ch = '?'
        · subst hq; simp [hspf, FullStepOutcome.toStepOutcome]
        · by_cases hh : ch = '#'
          · subst hh; simp [hspf, FullStepOutcome.toStepOutcome]
          · by_cases hs : ch = '/'
            · subst hs; simp [hspf, FullStepOutcome.toStepOutcome]
            · simp [hspf, hq, hh, hs, FullStepOutcome.toStepOutcome]

theorem stepPath_eq_clean (cs : List Char) (s : URLMachineState) :
    (stepPathFull none cs s).toStepOutcome = stepPathClean cs s := by
  unfold stepPathFull stepPathClean applyPathSegment
  cases cs[s.ptr]? with
  | none =>
      by_cases hdd : isDoubleDotSegment (String.ofList s.buffer) = true
      · simp [hdd, FullStepOutcome.toStepOutcome]
      · have hddf : isDoubleDotSegment (String.ofList s.buffer) = false := Bool.eq_false_iff.mpr hdd
        by_cases hsd : isSingleDotSegment (String.ofList s.buffer) = true
        · simp [hddf, hsd, FullStepOutcome.toStepOutcome]
        · have hsdf : isSingleDotSegment (String.ofList s.buffer) = false := Bool.eq_false_iff.mpr hsd
          simp only [hddf, hsdf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          split <;> simp [FullStepOutcome.toStepOutcome]
  | some ch =>
      by_cases hdelim : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true
      · have hdelim' : ((ch == '/') || (s.url.isSpecial && ch == '\\') || (Option.isNone (none : Option ParserState) && (ch == '?' || ch == '#'))) = true := by
          simp only [Option.isNone_none, Bool.true_and]
          simp only [Bool.or_eq_true] at hdelim ⊢
          rcases hdelim with ((h1 | h2) | h3) | h4
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
          · exact Or.inl (Or.inr h4)
        simp only [hdelim, hdelim', ↓reduceIte]
        have hsh_sp : s.url.shortenPath.isSpecial = s.url.isSpecial := by
          unfold URLRecord.shortenPath URLRecord.isSpecial
          cases s.url.path <;> dsimp <;> try split <;> rfl
        by_cases hdd : isDoubleDotSegment (String.ofList s.buffer) = true
        · simp only [hdd, ↓reduceIte, hsh_sp]
          by_cases hq : ch = '?'
          · subst hq; simp [FullStepOutcome.toStepOutcome]
          · by_cases hh : ch = '#'
            · subst hh; simp [FullStepOutcome.toStepOutcome]
            · by_cases hs : ch = '/'
              · subst hs; simp [FullStepOutcome.toStepOutcome]
              · by_cases hbs : ch = '\\'
                · subst hbs; by_cases hsp : s.url.isSpecial <;> simp [hsp, FullStepOutcome.toStepOutcome]
                · simp [hq, hh, hs, hbs, FullStepOutcome.toStepOutcome]
        · have hddf : isDoubleDotSegment (String.ofList s.buffer) = false := Bool.eq_false_iff.mpr hdd
          by_cases hsd : isSingleDotSegment (String.ofList s.buffer) = true
          · simp only [hddf, hsd, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.not_true]
            by_cases hs : ch = '/'
            · subst hs; simp [FullStepOutcome.toStepOutcome]
            · by_cases hbs : ch = '\\'
              · subst hbs; by_cases hsp : s.url.isSpecial <;> simp [hsp, FullStepOutcome.toStepOutcome]
              · have hs1 : (ch == '/') = false := beq_false_of_ne hs
                have hs2 : (s.url.isSpecial && ch == '\\') = false := by simp [beq_false_of_ne hbs]
                simp only [hs1, hs2, Bool.not_false, Bool.and_self, ↓reduceIte]
                by_cases hq : ch = '?'
                · subst hq; simp [FullStepOutcome.toStepOutcome]
                · by_cases hh : ch = '#'
                  · subst hh; simp [FullStepOutcome.toStepOutcome]
                  · simp [hs, hbs, beq_false_of_ne hq, beq_false_of_ne hh, FullStepOutcome.toStepOutcome]
          · have hsdf : isSingleDotSegment (String.ofList s.buffer) = false := Bool.eq_false_iff.mpr hsd
            simp only [hddf, hsdf, Bool.false_eq_true, Bool.false_and, ↓reduceIte, Bool.not_false]
            by_cases hq : ch = '?'
            · subst hq; by_cases hw : (s.url.scheme == "file" && s.url.pathList.isEmpty && isWindowsDriveLetter (String.ofList s.buffer)) <;> simp [hw, FullStepOutcome.toStepOutcome]
            · by_cases hh : ch = '#'
              · subst hh; by_cases hw : (s.url.scheme == "file" && s.url.pathList.isEmpty && isWindowsDriveLetter (String.ofList s.buffer)) <;> simp [hw, FullStepOutcome.toStepOutcome]
              · by_cases hs : ch = '/'
                · subst hs; by_cases hw : (s.url.scheme == "file" && s.url.pathList.isEmpty && isWindowsDriveLetter (String.ofList s.buffer)) <;> simp [hw, FullStepOutcome.toStepOutcome]
                · by_cases hbs : ch = '\\'
                  · subst hbs; by_cases hsp : s.url.isSpecial <;> by_cases hw : (s.url.scheme == "file" && s.url.pathList.isEmpty && isWindowsDriveLetter (String.ofList s.buffer)) <;> simp [hsp, hw, FullStepOutcome.toStepOutcome]
                  · by_cases hw : (s.url.scheme == "file" && s.url.pathList.isEmpty && isWindowsDriveLetter (String.ofList s.buffer)) <;> simp [hw, beq_false_of_ne hq, beq_false_of_ne hh, beq_false_of_ne hbs, FullStepOutcome.toStepOutcome]
      · have hdelim_f : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false := Bool.eq_false_iff.mpr hdelim
        have hdelim'_f : ((ch == '/') || (s.url.isSpecial && ch == '\\') || (Option.isNone (none : Option ParserState) && (ch == '?' || ch == '#'))) = false := by
          simp only [Option.isNone_none, Bool.true_and]
          simp only [Bool.or_eq_false_iff] at hdelim_f ⊢
          exact ⟨⟨hdelim_f.1.1.1, hdelim_f.2⟩, hdelim_f.1.1.2, hdelim_f.1.2⟩
        simp only [hdelim_f, hdelim'_f, Bool.false_eq_true, ↓reduceIte, validateURLUnitAt]
        by_cases hbad1 : (!isURLCodePoint ch && ch != '%') = true <;>
        by_cases hbad2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true <;>
        (try (cases hb : ch == '%' <;> simp_all [FullStepOutcome.toStepOutcome])) <;>
        simp_all [FullStepOutcome.toStepOutcome]

theorem stepOpaquePath_eq_clean (cs : List Char) (s : URLMachineState) :
    stepOpaquePath cs s = stepOpaquePathClean cs s := by
  unfold stepOpaquePath stepOpaquePathClean validateURLUnitAt
  cases cs[s.ptr]? with
  | none => rfl
  | some ch =>
      by_cases hq : ch = '?'
      · subst hq; rfl
      · by_cases hh : ch = '#'
        · subst hh; rfl
        · by_cases hsp : ch = ' '
          · subst hsp
            by_cases hnd : (cs[s.ptr + 1]? == some '?' || cs[s.ptr + 1]? == some '#') = true <;>
              simp [hnd]
          · simp only [beq_false_of_ne hq, beq_false_of_ne hh, beq_false_of_ne hsp, Bool.false_eq_true, ↓reduceIte]
            by_cases hbad1 : (!isURLCodePoint ch && ch != '%') = true <;>
            by_cases hbad2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true <;>
            (try (cases hb : ch == '%' <;> simp_all)) <;>
            simp [hbad1, hbad2]

theorem stepQuery_eq_clean (enc : QueryEncoder) (cs : List Char) (s : URLMachineState) :
    (stepQueryFull none enc cs s).toStepOutcome = stepQueryClean enc cs s := by
  unfold stepQueryFull stepQueryClean encodeQueryForSchemeRaw validateURLUnitAt URLRecord.isSpecial
  cases cs[s.ptr]? with
  | none =>
      by_cases hc : (!isSpecialScheme s.url.scheme || (s.url.scheme == "ws" || s.url.scheme == "wss")) = true
      · simp [hc, FullStepOutcome.toStepOutcome]
      · simp [Bool.eq_false_iff.mpr hc, FullStepOutcome.toStepOutcome]
  | some ch =>
      by_cases hc : (!isSpecialScheme s.url.scheme || (s.url.scheme == "ws" || s.url.scheme == "wss")) = true
      · by_cases hh : ch = '#'
        · subst hh; simp [hc, FullStepOutcome.toStepOutcome]
        · simp only [hc, ↓reduceIte, Option.isNone_none, Bool.true_and, beq_false_of_ne hh, Bool.false_eq_true]
          by_cases hbad1 : (!isURLCodePoint ch && ch != '%') = true <;>
          by_cases hbad2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true <;>
          (try (cases hb : ch == '%' <;> simp_all)) <;>
          simp_all [FullStepOutcome.toStepOutcome]
      · have hcf : (!isSpecialScheme s.url.scheme || (s.url.scheme == "ws" || s.url.scheme == "wss")) = false :=
          Bool.eq_false_iff.mpr hc
        by_cases hh : ch = '#'
        · subst hh; simp [hcf, FullStepOutcome.toStepOutcome]
        · simp only [hcf, Bool.false_eq_true, ↓reduceIte, Option.isNone_none, Bool.true_and, beq_false_of_ne hh]
          by_cases hbad1 : (!isURLCodePoint ch && ch != '%') = true <;>
          by_cases hbad2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true <;>
          (try (cases hb : ch == '%' <;> simp_all)) <;>
          simp_all [FullStepOutcome.toStepOutcome]

theorem stepFragment_eq_clean (cs : List Char) (s : URLMachineState) :
    stepFragment cs s = stepFragmentClean cs s := by
  unfold stepFragment stepFragmentClean validateURLUnitAt
  cases cs[s.ptr]? with
  | none => rfl
  | some ch =>
      by_cases hbad1 : (!isURLCodePoint ch && ch != '%') = true <;>
      by_cases hbad2 : (ch == '%' && !hasTwoHexAfter cs s.ptr) = true <;>
      (try (cases hb : ch == '%' <;> simp_all)) <;>
      simp [hbad1, hbad2]

private theorem toFull_toStepOutcome (u : URLRecord) :
    ∀ res : StepOutcome, (res.toFull u).toStepOutcome = res
  | .next _ => rfl
  | .done _ _ => rfl
  | .fail _ => rfl

theorem urlStep_eq_clean (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) :
    urlStep hostFn uts enc cs base s = urlStepClean hostFn uts enc cs base s := by
  cases hst : s.state <;> simp only [urlStep, urlStepFull, urlStepClean, hst]
  · exact stepSchemeStart_eq_clean cs s
  · exact stepScheme_eq_clean cs base s
  · rw [toFull_toStepOutcome]; exact stepNoScheme_eq_clean cs base s
  · exact toFull_toStepOutcome s.url _
  · exact toFull_toStepOutcome s.url _
  · rw [toFull_toStepOutcome]; exact stepRelative_eq_clean cs base s
  · rw [toFull_toStepOutcome]; exact stepRelativeSlash_eq_clean cs base s
  · exact toFull_toStepOutcome s.url _
  · exact toFull_toStepOutcome s.url _
  · rw [toFull_toStepOutcome]; exact stepAuthority_eq_clean cs s
  · exact stepHost_eq_clean hostFn uts cs s
  · exact stepHost_eq_clean hostFn uts cs s
  · exact stepPort_eq_clean cs s
  · rw [toFull_toStepOutcome]; exact stepFile_eq_clean cs base s
  · rw [toFull_toStepOutcome]; exact stepFileSlash_eq_clean cs base s
  · exact stepFileHost_eq_clean hostFn uts cs s
  · exact stepPathStart_eq_clean cs s
  · exact stepPath_eq_clean cs s
  · rw [toFull_toStepOutcome]; exact stepOpaquePath_eq_clean cs s
  · exact stepQuery_eq_clean enc cs s
  · rw [toFull_toStepOutcome]; exact stepFragment_eq_clean cs s

/-! ## Termination & Unfolding Lemmas -/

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
      split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · unfold stepSchemeClean at hstep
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
  · unfold stepNoSchemeClean at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · split at hstep
        · next h0 =>
          have _ := hlt_of_some h0
          cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
        · cases hstep
      · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · unfold stepSpecialRelativeOrAuthority at hstep
    cases h0 : cs[s.ptr]? with
    | none => simp [h0] at hstep; cases hstep; exact ⟨hptr, by left; simp [ParserState.rank]⟩
    | some ch =>
        have _ := hlt_of_some h0
        simp only [h0] at hstep
        by_cases hc : (ch == '/' && cs[s.ptr + 1]? == some '/') = true
        · simp only [hc, ↓reduceIte] at hstep
          have h1 : cs[s.ptr + 1]? = some '/' := eq_of_beq (Bool.and_eq_true _ _ |>.mp hc).2
          have _ := hlt_of_some h1
          cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · unfold stepPathOrAuthority at hstep
    cases h0 : cs[s.ptr]? with
    | none => simp [h0] at hstep; cases hstep; exact ⟨hptr, by left; simp [ParserState.rank]⟩
    | some ch =>
        have _ := hlt_of_some h0
        simp only [h0] at hstep
        split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [ParserState.rank]⟩
  · unfold stepRelativeClean at hstep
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
  · unfold stepRelativeSlashClean at hstep
    cases base with
    | none => cases hstep
    | some b =>
      dsimp only at hstep
      split at hstep
      · next h0 =>
        have _ := hlt_of_some h0
        split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · next h0 =>
        have _ := hlt_of_some h0
        split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · unfold stepSpecialAuthoritySlashes at hstep
    cases h0 : cs[s.ptr]? with
    | none => simp [h0] at hstep; cases hstep; exact ⟨hptr, by left; simp [ParserState.rank]⟩
    | some ch =>
        have _ := hlt_of_some h0
        simp only [h0] at hstep
        by_cases hc : (ch == '/' && cs[s.ptr + 1]? == some '/') = true
        · simp only [hc, ↓reduceIte] at hstep
          have h1 : cs[s.ptr + 1]? = some '/' := eq_of_beq (Bool.and_eq_true _ _ |>.mp hc).2
          have _ := hlt_of_some h1
          cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · unfold stepSpecialAuthorityIgnoreSlashes at hstep
    cases h0 : cs[s.ptr]? with
    | none => simp [h0] at hstep; cases hstep; exact ⟨hptr, by left; simp [ParserState.rank]⟩
    | some ch =>
        have _ := hlt_of_some h0
        simp only [h0] at hstep
        split at hstep
        · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
        · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
  · unfold stepAuthorityClean at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · next h0 =>
      have _ := hlt_of_some h0
      split at hstep
      · split at hstep <;> cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · split at hstep <;> cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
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
          · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
          · split at hstep <;> cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
        · cases hstep
    · split at hstep
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
      · split at hstep <;> cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · unfold stepFileClean at hstep
    dsimp only at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · split at hstep
      · split at hstep
        · split at hstep
          · next h_some => have _ := hlt_of_some h_some; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
          · next h_some => have _ := hlt_of_some h_some; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
          · split at hstep <;> cases hstep <;> dsimp only <;> exact ⟨hptr, by left; simp [ParserState.rank]⟩
          · cases hstep
        · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
      · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · unfold stepFileSlashClean at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · cases hstep; dsimp only; exact ⟨hptr, by left; simp [ParserState.rank]⟩
  · unfold stepFileHostClean at hstep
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
  · unfold stepPathStartClean at hstep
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
  · unfold stepPathClean at hstep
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
  · unfold stepOpaquePathClean at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep
  · unfold stepQueryClean at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by left; simp [ParserState.rank]⟩
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep
  · unfold stepFragmentClean at hstep
    split at hstep
    · next h0 => have _ := hlt_of_some h0; cases hstep; dsimp only; exact ⟨by omega, by right; refine ⟨by rw [hst], by omega⟩⟩
    · cases hstep

theorem urlStep_next_decreases
    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s s' : URLMachineState) (hptr : s.ptr ≤ cs.length)
    (hstep : urlStep hostFn uts enc cs base s = .next s') :
    s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) := by
  rw [urlStep_eq_clean] at hstep
  exact urlStepClean_next_decreases hostFn uts enc cs base s s' hptr hstep

theorem loop_done {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStepClean hostFn uts enc cs base s = .done u errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := some u, errors := errs } := by
  rw [basicURLParserLoop.eq_def, urlStep_eq_clean, hstep]

theorem loop_fail {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {errs : List ValidationError}
    (hstep : urlStepClean hostFn uts enc cs base s = .fail errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := none, errors := errs } := by
  rw [basicURLParserLoop.eq_def, urlStep_eq_clean, hstep]

theorem loop_next {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s s' : URLMachineState} {hptr : s.ptr ≤ cs.length}
    (hstep : urlStepClean hostFn uts enc cs base s = .next s')
    (hptr' : s'.ptr ≤ cs.length := (urlStepClean_next_decreases hostFn uts enc cs base s s' hptr hstep).1) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      basicURLParserLoop hostFn uts enc cs base s' hptr' := by
  have hdec := urlStepClean_next_decreases hostFn uts enc cs base s s' hptr hstep
  rw [basicURLParserLoop.eq_def, urlStep_eq_clean, hstep]
  dsimp only
  split
  · rfl
  · next hneg => exact False.elim (hneg hdec)

/-! ## Equivalence of `basicURLParserFullWith ... none none` and `basicURLParserWith` -/

private theorem fullLoop_done {stateOverride : Option ParserState}
    {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .done u errs) :
    basicURLParserFullLoop stateOverride hostFn uts enc cs base s hptr = (u, errs, false) := by
  rw [basicURLParserFullLoop.eq_def, hstep]

private theorem fullLoop_fail {stateOverride : Option ParserState}
    {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .fail u errs) :
    basicURLParserFullLoop stateOverride hostFn uts enc cs base s hptr = (u, errs, true) := by
  rw [basicURLParserFullLoop.eq_def, hstep]

private theorem fullLoop_next {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s s' : URLMachineState} {hptr : s.ptr ≤ cs.length}
    (hstep : urlStepFull none hostFn uts enc cs base s = .next s')
    (hdec : s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr))) :
    basicURLParserFullLoop none hostFn uts enc cs base s hptr =
      basicURLParserFullLoop none hostFn uts enc cs base s' hdec.1 := by
  rw [basicURLParserFullLoop.eq_def, hstep]
  dsimp only
  split
  · rfl
  · next hneg => exact False.elim (hneg hdec)

private theorem loop_done_raw {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStep hostFn uts enc cs base s = .done u errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := some u, errors := errs } := by
  rw [basicURLParserLoop.eq_def, hstep]

private theorem loop_fail_raw {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {errs : List ValidationError}
    (hstep : urlStep hostFn uts enc cs base s = .fail errs) :
    basicURLParserLoop hostFn uts enc cs base s hptr = { value := none, errors := errs } := by
  rw [basicURLParserLoop.eq_def, hstep]

private theorem loop_next_raw {hostFn : UTS46Oracle → String → Bool → ParseOutcome Host}
    {uts : UTS46Oracle} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s s' : URLMachineState} {hptr : s.ptr ≤ cs.length}
    (hstep : urlStep hostFn uts enc cs base s = .next s')
    (hdec : s'.ptr ≤ cs.length ∧
      (s'.state.rank < s.state.rank ∨
        (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr))) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      basicURLParserLoop hostFn uts enc cs base s' hdec.1 := by
  rw [basicURLParserLoop.eq_def, hstep]
  dsimp only
  split
  · rfl
  · next hneg => exact False.elim (hneg hdec)

theorem basicURLParserFullLoop_none
    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) :
    (let (res, errs, failed) := basicURLParserFullLoop none hostFn uts enc cs base s hptr
     ⟨if failed then none else some res, errs⟩) =
      basicURLParserLoop hostFn uts enc cs base s hptr := by
  cases hfull : urlStepFull none hostFn uts enc cs base s with
  | done u errs =>
      have h : urlStep hostFn uts enc cs base s = .done u errs := by
        simp [urlStep, hfull, FullStepOutcome.toStepOutcome]
      rw [fullLoop_done hfull, loop_done_raw h]
      rfl
  | fail u errs =>
      have h : urlStep hostFn uts enc cs base s = .fail errs := by
        simp [urlStep, hfull, FullStepOutcome.toStepOutcome]
      rw [fullLoop_fail hfull, loop_fail_raw h]
      rfl
  | next s' =>
      have h : urlStep hostFn uts enc cs base s = .next s' := by
        simp [urlStep, hfull, FullStepOutcome.toStepOutcome]
      have hdec := urlStep_next_decreases hostFn uts enc cs base s s' hptr h
      rw [fullLoop_next hfull hdec, loop_next_raw h hdec]
      exact basicURLParserFullLoop_none hostFn uts enc cs base s' hdec.1
termination_by (s.state.rank, cs.length - s.ptr)
decreasing_by
  rcases hdec.2 with hlt | ⟨heq, hrem⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]; exact Prod.Lex.right _ hrem

theorem basicURLParserFull_no_override
    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (input : String) (base : Option URLRecord) :
    (let (res, errs, failed) := basicURLParserFullWith hostFn uts enc input base none none
     ⟨if failed then none else some res, errs⟩) =
      basicURLParserWith hostFn uts enc input base := by
  unfold basicURLParserFullWith basicURLParserWith
  dsimp only
  cases preprocessInputList input.toList with
  | mk cs preErrs =>
      exact basicURLParserFullLoop_none hostFn uts enc cs base _ (Nat.zero_le _)

end URL
