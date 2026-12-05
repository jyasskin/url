module

public import URL.Proofs.Termination

/-!
# Big-Step Phased Decomposition of `basic URL parser`

Decomposes the 20-state `basicURLParserLoop` into five algebraic slice-and-parse phases:
1. `preprocessInputList` (trimming C0/space & stripping tabs/newlines)
2. `scanSchemePrefixList` / `phaseClassifyPrefix` (scheme extraction vs relative / `#frag` / `file`)
3. `phaseAuthority` / `phaseHostPort` / `phaseFileHost` (authority userinfo `@`, host, `:port`)
4. `phasePathStart` / `phasePath` / `phaseOpaquePath` (path segment folding & dot/drive rules)
5. `phaseQuery` / `phaseFragment` (query & fragment slicing and encoding)

Main theorem `basicURLParserWith_eq_phasedParserWith` proves exact equality of both the
parsed `URLRecord` and the full `ValidationError` list for every input, base, `UTS46Oracle`, and
`QueryEncoder`.
-/

namespace URL.Proofs

open URL

@[expose] public section

/-- Single-character URL-unit validation using the remaining tail of the current slice.
    Equivalent to `validateURLUnitAt` whenever any terminating delimiter is not an ASCII hex digit. -/
def validateURLUnitHead (ch : Char) (rest : List Char) : List ValidationError :=
  let hasTwoHex :=
    match rest with
    | h1 :: h2 :: _ => isASCIIHexDigit h1 && isASCIIHexDigit h2
    | _ => false
  if (!isURLCodePoint ch && ch != '%') || (ch == '%' && !hasTwoHex) then
    [.invalidURLUnit]
  else
    []

/-- Collects `invalidURLUnit` errors across a slice terminated by non-hex delimiters. -/
def validateURLUnitsList : List Char → List ValidationError
  | [] => []
  | ch :: rest => validateURLUnitHead ch rest ++ validateURLUnitsList rest

/-- Authority/host/port termination predicate (`url/url.bs:2627-2628, 2682-2683, 2732-2733`). -/
def isAuthDelim (isSpecial : Bool) (c : Char) : Bool :=
  c == '/' || c == '?' || c == '#' || (isSpecial && c == '\\')

/-- File-host termination predicate (`url/url.bs:2875`). -/
def isFileHostDelim (c : Char) : Bool :=
  c == '/' || c == '\\' || c == '?' || c == '#'

/-- Splits a host+port authority suffix at the first `:` outside `[` `]` (`url/url.bs:2657, 2715-2717`). -/
def splitHostPort : Bool → List Char → List Char × Option (List Char)
  | _, [] => ([], none)
  | false, ':' :: rest => ([], some rest)
  | insideB, c :: rest =>
      let inside' :=
        if c == '[' then true
        else if c == ']' then false
        else insideB
      let (h, p?) := splitHostPort inside' rest
      (c :: h, p?)

/-- Folds `@`-separated userinfo segments (`url/url.bs:2592-2620`). -/
def foldUserinfoSegments : Bool → Bool → Infra.ASCIIString → Infra.ASCIIString → List (List Char) → Bool × Infra.ASCIIString × Infra.ASCIIString
  | _, pwdSeen, u, p, [] => (pwdSeen, u, p)
  | atSeen, pwdSeen, u, p, seg :: rest =>
      let (pwdSeen', u', p') := foldUserinfoBuffer atSeen pwdSeen u p seg
      foldUserinfoSegments true pwdSeen' u' p' rest

/-- Strips leading `/` and `\` characters in `special authority ignore slashes` (`url/url.bs:2579-2586`). -/
def stripLeadingIgnoreSlashes : List Char → List Char × List ValidationError
  | '/' :: rest =>
      let (tail, errs) := stripLeadingIgnoreSlashes rest
      (tail, .specialSchemeMissingFollowingSolidus :: errs)
  | '\\' :: rest =>
      let (tail, errs) := stripLeadingIgnoreSlashes rest
      (tail, .specialSchemeMissingFollowingSolidus :: errs)
  | cs => (cs, [])

/-- Phase 5b: fragment parsing (`url/url.bs:3128-3146`). -/
def phaseFragment (url : URLRecord) (errs : List ValidationError) (cs : List Char) :
    ParseOutcome URLRecord :=
  let fragEnc : Infra.ASCIIString :=
    ⟨utf8PercentEncodeString (String.ofList cs) inFragmentEncodeSet,
     utf8PercentEncodeString_fragment_isASCII (String.ofList cs)⟩
  { value := some { url with fragment := some (url.fragment.getD Infra.ASCIIString.empty ++ fragEnc) },
    errors := errs ++ validateURLUnitsList cs }

/-- Phase 5a: query parsing followed by fragment (`url/url.bs:3072-3127`). -/
def phaseQuery (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) : ParseOutcome URLRecord :=
  match splitFirstChar (· == '#') cs with
  | (qChars, none) =>
      let encoded := encodeQueryForSchemeRaw enc url.scheme (String.ofList qChars)
      { value := some { url with query := some (url.query.getD Infra.ASCIIString.empty ++ encoded) },
        errors := errs ++ validateURLUnitsList qChars }
  | (qChars, some (_, fChars)) =>
      let encoded := encodeQueryForSchemeRaw enc url.scheme (String.ofList qChars)
      let u1 := { url with query := some (url.query.getD Infra.ASCIIString.empty ++ encoded), fragment := some Infra.ASCIIString.empty }
      phaseFragment u1 (errs ++ validateURLUnitsList qChars) fChars

/-- Phase 4b: opaque path parsing (`url/url.bs:3035-3070`). -/
def phaseOpaquePath (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) : ParseOutcome URLRecord :=
  match splitFirstChar (fun c => c == '?' || c == '#') cs with
  | (opChars, none) =>
      let body : Infra.ASCIIString := ⟨encodeOpaquePathChars false opChars, encodeOpaquePathChars_isASCII false opChars⟩
      { value := some { url with path := appendOpaquePath url.path body },
        errors := errs ++ validateURLUnitsList opChars }
  | (opChars, some (d, tail)) =>
      let body : Infra.ASCIIString := ⟨encodeOpaquePathChars true opChars, encodeOpaquePathChars_isASCII true opChars⟩
      let errs1 := errs ++ validateURLUnitsList opChars
      if d == '?' then
        phaseQuery enc { url with path := appendOpaquePath url.path body, query := some Infra.ASCIIString.empty } errs1 tail
      else
        phaseFragment { url with path := appendOpaquePath url.path body, fragment := some Infra.ASCIIString.empty } errs1 tail

/-- Phase 4a helper: processes path characters before `?` or `#`, ending on `endDelim`. -/
def phasePathBody (url : URLRecord) (errs : List ValidationError) (buf : List Char)
    (endDelim : Option Char) : List Char → URLRecord × List ValidationError
  | [] =>
      let (u1, segErrs) := applyPathSegment url buf endDelim
      (u1, errs ++ segErrs)
  | ch :: rest =>
      if ch == '/' || (url.isSpecial && ch == '\\') then
        let (u1, segErrs) := applyPathSegment url buf (some ch)
        phasePathBody u1 (errs ++ segErrs) [] endDelim rest
      else
        let uErrs := validateURLUnitHead ch rest
        let buf' := buf ++ utf8PercentEncodeCharList inPathEncodeSet ch
        phasePathBody url (errs ++ uErrs) buf' endDelim rest

/-- Phase 4a: hierarchical path parsing (`url/url.bs:2959-3033`). -/
def phasePath (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (initBuf : List Char) (cs : List Char) : ParseOutcome URLRecord :=
  let (pChars, tail?) := splitFirstChar (fun c => c == '?' || c == '#') cs
  let endDelim := tail?.map (·.1)
  let (u1, errs1) := phasePathBody url errs initBuf endDelim pChars
  match tail? with
  | none => { value := some u1, errors := errs1 }
  | some (d, rest) =>
      if d == '?' then
        phaseQuery enc { u1 with query := some Infra.ASCIIString.empty } errs1 rest
      else
        phaseFragment { u1 with fragment := some Infra.ASCIIString.empty } errs1 rest

/-- Phase 4 entry: `path start state` (`url/url.bs:2922-2957`). -/
def phasePathStart (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) : ParseOutcome URLRecord :=
  if url.isSpecial then
    match cs with
    | '/' :: rest => phasePath enc url errs [] rest
    | '\\' :: rest => phasePath enc url (errs ++ [.invalidReverseSolidus]) [] rest
    | _ => phasePath enc url errs [] cs
  else
    match cs with
    | '?' :: rest => phaseQuery enc { url with query := some Infra.ASCIIString.empty } errs rest
    | '#' :: rest => phaseFragment { url with fragment := some Infra.ASCIIString.empty } errs rest
    | '/' :: rest => phasePath enc url errs [] rest
    | [] => { value := some url, errors := errs }
    | ch :: rest => phasePath enc url errs [] (ch :: rest)

/-- Phase 3c: `port state` over a delimiter-free port slice (`url/url.bs:2723-2768`). -/
def phasePort (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (pChars afterAuth : List Char) : ParseOutcome URLRecord :=
  if pChars.all isASCIIDigit then
    if pChars.isEmpty then
      phasePathStart enc url errs afterAuth
    else
      match parsePortBuffer url.scheme pChars with
      | .error e => { value := none, errors := errs ++ [e] }
      | .ok portVal => phasePathStart enc { url with port := portVal } errs afterAuth
  else
    { value := none, errors := errs ++ [.portInvalid] }

/-- Phase 3b: `host state` + optional `port state` (`url/url.bs:2648-2721`). -/
def phaseHostPort (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (hostPort afterAuth : List Char) : ParseOutcome URLRecord :=
  match splitHostPort false hostPort with
  | (hChars, some pChars) =>
      if hChars.isEmpty then
        { value := none, errors := errs ++ [.hostMissing] }
      else
        let hRes := hostFn uts (String.ofList hChars) (!url.isSpecial)
        let errs1 := errs ++ hRes.errors
        match hRes.value with
        | none => { value := none, errors := errs1 }
        | some h => phasePort enc { url with host := some h } errs1 pChars afterAuth
  | (hChars, none) =>
      if url.isSpecial && hChars.isEmpty then
        { value := none, errors := errs ++ [.hostMissing] }
      else
        let hRes := hostFn uts (String.ofList hChars) (!url.isSpecial)
        let errs1 := errs ++ hRes.errors
        match hRes.value with
        | none => { value := none, errors := errs1 }
        | some h => phasePathStart enc { url with host := some h } errs1 afterAuth

/-- Phase 3a: `authority state` (`url/url.bs:2588-2646`). -/
def phaseAuthority (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) : ParseOutcome URLRecord :=
  let (authChars, tail?) := splitFirstChar (isAuthDelim url.isSpecial) cs
  let afterAuth :=
    match tail? with
    | none => []
    | some (d, rest) => d :: rest
  match splitLastChar (· == '@') authChars with
  | none => phaseHostPort hostFn uts enc url errs authChars afterAuth
  | some (pre, _, hostPort) =>
      let segs := splitOnChar '@' pre
      let (_, u', p') := foldUserinfoSegments false false url.username url.password segs
      let errs1 := errs ++ List.replicate segs.length .invalidCredentials
      if hostPort.isEmpty then
        { value := none, errors := errs1 ++ [.hostMissing] }
      else
        phaseHostPort hostFn uts enc { url with username := u', password := p' }
          errs1 hostPort afterAuth

/-- Phase 3 helper: `special authority ignore slashes state` followed by `authority`. -/
def phaseIgnoreSlashesAuthority (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) : ParseOutcome URLRecord :=
  let (rest, slashErrs) := stripLeadingIgnoreSlashes cs
  phaseAuthority hostFn uts enc url (errs ++ slashErrs) rest

/-- Phase 3d: `file host state` (`url/url.bs:2871-2920`). -/
def phaseFileHost (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) : ParseOutcome URLRecord :=
  let (fhChars, tail?) := splitFirstChar isFileHostDelim cs
  let afterFH :=
    match tail? with
    | none => []
    | some (d, rest) => d :: rest
  if isWindowsDriveLetter (String.ofList fhChars) then
    phasePath enc url (errs ++ [.fileInvalidWindowsDriveLetterHost]) fhChars afterFH
  else if fhChars.isEmpty then
    phasePathStart enc { url with host := some .empty } errs afterFH
  else
    let hRes := hostFn uts (String.ofList fhChars) (!url.isSpecial)
    let errs1 := errs ++ hRes.errors
    match hRes.value with
    | none => { value := none, errors := errs1 }
    | some h =>
        let h' := match h with | .domain d => if d.val.val == "localhost" then .empty else .domain d | _ => h
        phasePathStart enc { url with host := some h' } errs1 afterFH

/-- Phase 2 (`file slash state`, `url/url.bs:2833-2869`). -/
def phaseFileSlash (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (base : Option URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) : ParseOutcome URLRecord :=
  match cs with
  | '/' :: rest => phaseFileHost hostFn uts enc url errs rest
  | '\\' :: rest => phaseFileHost hostFn uts enc url (errs ++ [.invalidReverseSolidus]) rest
  | _ =>
      let u1 :=
        match base with
        | some b =>
            if b.scheme.val == "file" then
              let uBase := { url with host := b.host }
              if !(startsWithWindowsDriveLetterList cs) then
                match b.path with
                | .list (p0 :: _) =>
                    if isNormalizedWindowsDriveLetter p0.val then
                      { uBase with path := appendPathSegment uBase.path p0 }
                    else
                      uBase
                | _ => uBase
              else
                uBase
            else
              url
        | none => url
      phasePath enc u1 errs [] cs

/-- Phase 2 (`file state`, `url/url.bs:2770-2831`). -/
def phaseFile (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (base : Option URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) : ParseOutcome URLRecord :=
  let u1 := { url with scheme := asciiFile, host := some .empty }
  match cs with
  | '/' :: rest => phaseFileSlash hostFn uts enc base u1 errs rest
  | '\\' :: rest => phaseFileSlash hostFn uts enc base u1 (errs ++ [.invalidReverseSolidus]) rest
  | _ =>
      match base with
      | some b =>
          if b.scheme.val == "file" then
            let u2 := { u1 with host := b.host, path := b.path, query := b.query }
            match cs with
            | [] => { value := some u2, errors := errs }
            | '?' :: rest => phaseQuery enc { u2 with query := some Infra.ASCIIString.empty } errs rest
            | '#' :: rest => phaseFragment { u2 with fragment := some Infra.ASCIIString.empty } errs rest
            | _ =>
                let u3 := { u2 with query := none }
                if !(startsWithWindowsDriveLetterList cs) then
                  phasePath enc (shortenPathModel u3) errs [] cs
                else
                  phasePath enc { u3 with path := .list [] }
                    (errs ++ [.fileInvalidWindowsDriveLetter]) [] cs
          else
            phasePath enc u1 errs [] cs
      | none =>
          phasePath enc u1 errs [] cs

/-- Phase 2 (`relative slash state`, `url/url.bs:2539-2565`). -/
def phaseRelativeSlash (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (b : URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) : ParseOutcome URLRecord :=
  match cs with
  | '/' :: rest =>
      if url.isSpecial then
        phaseIgnoreSlashesAuthority hostFn uts enc url errs rest
      else
        phaseAuthority hostFn uts enc url errs rest
  | '\\' :: rest =>
      if url.isSpecial then
        phaseIgnoreSlashesAuthority hostFn uts enc url (errs ++ [.invalidReverseSolidus]) rest
      else
        phasePath enc
          { url with username := b.username, password := b.password, host := b.host, port := b.port }
          errs [] ('\\' :: rest)
  | _ =>
      phasePath enc
        { url with username := b.username, password := b.password, host := b.host, port := b.port }
        errs [] cs

/-- Phase 2 (`relative state`, `url/url.bs:2490-2537`). -/
def phaseRelative (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (b : URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) : ParseOutcome URLRecord :=
  let u1 := { url with scheme := b.scheme }
  match cs with
  | '/' :: rest => phaseRelativeSlash hostFn uts enc b u1 errs rest
  | '\\' :: rest =>
      if u1.isSpecial then
        phaseRelativeSlash hostFn uts enc b u1 (errs ++ [.invalidReverseSolidus]) rest
      else
        let u2 := { u1 with
          username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path, query := none }
        phasePath enc (shortenPathModel u2) errs [] ('\\' :: rest)
  | '?' :: rest =>
      let u2 := { u1 with
        username := b.username, password := b.password,
        host := b.host, port := b.port, path := b.path, query := some Infra.ASCIIString.empty }
      phaseQuery enc u2 errs rest
  | '#' :: rest =>
      let u2 := { u1 with
        username := b.username, password := b.password,
        host := b.host, port := b.port, path := b.path, query := b.query, fragment := some Infra.ASCIIString.empty }
      phaseFragment u2 errs rest
  | [] =>
      let u2 := { u1 with
        username := b.username, password := b.password,
        host := b.host, port := b.port, path := b.path, query := b.query }
      { value := some u2, errors := errs }
  | ch :: rest =>
      let u2 := { u1 with
        username := b.username, password := b.password,
        host := b.host, port := b.port, path := b.path, query := none }
      phasePath enc (shortenPathModel u2) errs [] (ch :: rest)

/-- Phase 2 (`no scheme state`, `url/url.bs:2446-2468`). -/
def phaseNoScheme (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (base : Option URLRecord)
    (errs : List ValidationError) (cs : List Char) : ParseOutcome URLRecord :=
  match base with
  | none => { value := none, errors := errs ++ [.missingSchemeNonRelativeURL] }
  | some b =>
      if b.opaquePath then
        match cs with
        | '#' :: rest =>
            phaseFragment
              { scheme := b.scheme, path := b.path, query := b.query, fragment := some Infra.ASCIIString.empty }
              errs rest
        | _ => { value := none, errors := errs ++ [.missingSchemeNonRelativeURL] }
      else if b.scheme.val != "file" then
        phaseRelative hostFn uts enc b {} errs cs
      else
        phaseFile hostFn uts enc base {} errs cs

/-- Big-step 5-phase URL parser parameterized by host parser `hostFn`. -/
def phasedParserWith (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (input : String) (base : Option URLRecord := none) :
    ParseOutcome URLRecord :=
  let (cs, preErrs) := preprocessInputList input.toList
  match scanSchemePrefixList cs with
  | none => phaseNoScheme hostFn uts enc base preErrs cs
  | some (schemeStr, afterColon) =>
      let schemeASCII := toASCIIStringOrEmpty schemeStr
      let u1 : URLRecord := { scheme := schemeASCII }
      if schemeASCII.val == "file" then
        let errs1 :=
          if afterColon.take 2 == ['/', '/'] then preErrs
          else preErrs ++ [.specialSchemeMissingFollowingSolidus]
        phaseFile hostFn uts enc base u1 errs1 afterColon
      else if u1.isSpecial then
        match base with
        | some b =>
            if b.scheme == schemeASCII then
              match afterColon with
              | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority hostFn uts enc u1 preErrs rest
              | _ =>
                  phaseRelative hostFn uts enc b u1
                    (preErrs ++ [.specialSchemeMissingFollowingSolidus]) afterColon
            else
              match afterColon with
              | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority hostFn uts enc u1 preErrs rest
              | _ =>
                  phaseIgnoreSlashesAuthority hostFn uts enc u1
                    (preErrs ++ [.specialSchemeMissingFollowingSolidus]) afterColon
        | none =>
            match afterColon with
            | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority hostFn uts enc u1 preErrs rest
            | _ =>
                phaseIgnoreSlashesAuthority hostFn uts enc u1
                  (preErrs ++ [.specialSchemeMissingFollowingSolidus]) afterColon
      else
        match afterColon with
        | '/' :: '/' :: rest => phaseAuthority hostFn uts enc u1 preErrs rest
        | '/' :: rest => phasePath enc u1 preErrs [] rest
        | _ => phaseOpaquePath enc { u1 with path := .opaque Infra.ASCIIString.empty } preErrs afterColon

/-- Patched 5-phase parser matching `basicURLParser_patched`. -/
def phasedParser_patched (uts : UTS46Oracle) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  phasedParserWith hostParser_patched uts enc input base

/-! ## Algebraic Equivalence: State Machine ↔ Phased Parser -/

private theorem string_ofList_append (a b : List Char) :
    String.ofList (a ++ b) = String.ofList a ++ String.ofList b := by
  apply String.ext
  simp

private theorem validateURLUnitAt_eq_head (cs : List Char) (ptr : Nat) (ch : Char) :
    validateURLUnitAt cs ptr ch = validateURLUnitHead ch (cs.drop (ptr + 1)) := by
  unfold validateURLUnitAt validateURLUnitHead hasTwoHexAfter
  have h1 : cs[ptr + 1]? = (cs.drop (ptr + 1))[0]? := by
    simp [List.getElem?_drop]
  have h2 : cs[ptr + 2]? = (cs.drop (ptr + 1))[1]? := by
    simp [List.getElem?_drop]
  rw [h1, h2]
  cases hrest : cs.drop (ptr + 1) with
  | nil => simp
  | cons a rest1 =>
      cases rest1 with
      | nil => simp
      | cons b rest2 => simp

private theorem validateURLUnitHead_append_nonhex (x : Char) (pre : List Char) (d : Char)
    (post : List Char) (hnonhex : isASCIIHexDigit d = false) :
    validateURLUnitHead x (pre ++ d :: post) = validateURLUnitHead x pre := by
  unfold validateURLUnitHead
  cases pre with
  | nil =>
      cases post <;> simp [hnonhex]
  | cons y ys =>
      cases ys with
      | nil => simp [hnonhex]
      | cons z zs => simp

private theorem validateURLUnitsList_append_nonhex (pre : List Char) (d : Char) (post : List Char)
    (hnonhex : isASCIIHexDigit d = false) :
    validateURLUnitsList (pre ++ d :: post) =
      validateURLUnitsList pre ++ validateURLUnitsList (d :: post) := by
  induction pre with
  | nil => simp [validateURLUnitsList]
  | cons x xs ih =>
      simp only [List.cons_append]
      conv => lhs; unfold validateURLUnitsList
      conv => rhs; lhs; unfold validateURLUnitsList
      rw [validateURLUnitHead_append_nonhex x xs d post hnonhex, ih, List.append_assoc]

private theorem drop_succ_eq {cs : List Char} {ptr : Nat} {ch : Char}
    (h : cs[ptr]? = some ch) :
    cs.drop ptr = ch :: cs.drop (ptr + 1) := by
  have hlt : ptr < cs.length := (List.getElem?_eq_some_iff.mp h).1
  have hch : cs[ptr] = ch := (List.getElem?_eq_some_iff.mp h).2
  simpa [hch] using List.drop_eq_getElem_cons hlt

private theorem loop_fragment (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .fragment)
    (hfrag : ∃ f, s.url.fragment = some f) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      phaseFragment s.url s.errors (cs.drop s.ptr) := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      have hstep : urlStepClean hostFn uts enc cs base s = .done s.url s.errors := by
        simp [urlStepClean, hst, stepFragmentClean, h0]
      rw [loop_done hstep]
      rcases hfrag with ⟨f, hf⟩
      simp only [hdrop, phaseFragment, hf, Option.getD_some, validateURLUnitsList, List.append_nil,
        Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq, and_true]
      have hemp : (⟨utf8PercentEncodeString (String.ofList []) inFragmentEncodeSet,
          utf8PercentEncodeString_fragment_isASCII (String.ofList [])⟩ : Infra.ASCIIString) =
          Infra.ASCIIString.empty :=
        Infra.ASCIIString.ext (by simp [utf8PercentEncodeString, utf8PercentEncodeList, utf8EncodeList,
          utf8PercentEncodeBytes, Infra.ASCIIString.empty])
      rw [hemp]
      have hfapp : f ++ Infra.ASCIIString.empty = f := Infra.ASCIIString.ext (by simp [Infra.ASCIIString.empty])
      rw [hfapp]
      cases hurl : s.url
      simp_all
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      let piece : Infra.ASCIIString :=
        ⟨String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet ch),
         utf8PercentEncodeCharList_fragment_isASCII ch⟩
      let s' : URLMachineState :=
        { s with
          url := { s.url with fragment := some (s.url.fragment.getD Infra.ASCIIString.empty ++ piece) },
          ptr := s.ptr + 1,
          errors := s.errors ++ validateURLUnitAt cs s.ptr ch }
      have hsptr : s'.ptr = s.ptr + 1 := rfl
      have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
        simp [urlStepClean, hst, stepFragmentClean, h0, s', piece]
      rw [loop_next hstep (by omega)]
      have ih := loop_fragment hostFn uts enc cs base s' (by omega) hst ⟨_, rfl⟩
      rw [ih]
      simp only [s', hdrop, phaseFragment, validateURLUnitsList, validateURLUnitAt_eq_head,
        List.append_assoc, Option.getD_some]
      have henc : piece ++ ⟨utf8PercentEncodeString (String.ofList (cs.drop (s.ptr + 1))) inFragmentEncodeSet,
            utf8PercentEncodeString_fragment_isASCII _⟩ =
          ⟨utf8PercentEncodeString (String.ofList (ch :: cs.drop (s.ptr + 1))) inFragmentEncodeSet,
            utf8PercentEncodeString_fragment_isASCII _⟩ := by
        apply Infra.ASCIIString.ext
        simp only [Infra.ASCIIString.happend_val, piece, utf8PercentEncodeString, String.toList_ofList,
          utf8PercentEncodeList_cons, string_ofList_append]
      rw [← henc]
      have hassoc : ∀ a b c : Infra.ASCIIString, (a ++ b) ++ c = a ++ (b ++ c) := fun a b c =>
        Infra.ASCIIString.ext (by simp [String.append_assoc])
      rw [hassoc]
termination_by cs.length - s.ptr

private theorem loop_query (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .query) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      match splitFirstChar (· == '#') (cs.drop s.ptr) with
      | (qChars, none) =>
          let encoded := encodeQueryForSchemeRaw enc s.url.scheme (String.ofList (s.buffer ++ qChars))
          { value := some { s.url with query := some (s.url.query.getD Infra.ASCIIString.empty ++ encoded) },
            errors := s.errors ++ validateURLUnitsList qChars }
      | (qChars, some (_, fChars)) =>
          let encoded := encodeQueryForSchemeRaw enc s.url.scheme (String.ofList (s.buffer ++ qChars))
          let u1 := { s.url with query := some (s.url.query.getD Infra.ASCIIString.empty ++ encoded), fragment := some Infra.ASCIIString.empty }
          phaseFragment u1 (s.errors ++ validateURLUnitsList qChars) fChars := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      let encoded := encodeQueryForSchemeRaw enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD Infra.ASCIIString.empty ++ encoded) }
      have hstep : urlStepClean hostFn uts enc cs base s = .done u1 s.errors := by
        simp [urlStepClean, hst, stepQueryClean, h0, encoded, u1]
      rw [loop_done hstep]
      simp [hdrop, Bikeshed2Lean.splitFirst, validateURLUnitsList, u1, encoded]
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hhash : ch = '#'
      · subst hhash
        let encoded := encodeQueryForSchemeRaw enc s.url.scheme (String.ofList s.buffer)
        let u1 := { s.url with query := some (s.url.query.getD Infra.ASCIIString.empty ++ encoded), fragment := some Infra.ASCIIString.empty }
        let s' : URLMachineState :=
          { s with url := u1, buffer := [], state := .fragment, ptr := s.ptr + 1 }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepQueryClean, h0, s', u1, encoded]
        rw [loop_next hstep (by omega), loop_fragment hostFn uts enc cs base s' (by omega) rfl ⟨Infra.ASCIIString.empty, rfl⟩]
        simp [hdrop, Bikeshed2Lean.splitFirst, validateURLUnitsList, s', u1, encoded]
      · let s' : URLMachineState :=
          { s with
            buffer := s.buffer ++ [ch],
            ptr := s.ptr + 1,
            errors := s.errors ++ validateURLUnitAt cs s.ptr ch }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepQueryClean, h0, s']
        rw [loop_next hstep (by omega)]
        have ih := loop_query hostFn uts enc cs base s' (by omega) hst
        rw [ih]
        have hbeq : (ch == '#') = false := beq_false_of_ne hhash
        rw [hdrop]
        simp only [splitFirstChar, Bikeshed2Lean.splitFirst, hbeq, Bool.false_eq_true, ↓reduceIte]
        cases hsp : Bikeshed2Lean.splitFirst (· == '#') (cs.drop (s.ptr + 1)) with
        | mk qTail tail? =>
            cases tail? with
            | none =>
                have hnone := (splitFirstChar_eq_none_iff (· == '#') (cs.drop (s.ptr + 1))).mp
                  (congrArg Prod.snd hsp)
                have hqeq : qTail = cs.drop (s.ptr + 1) := by
                  have h1 := hnone.1; rw [show splitFirstChar (· == '#') (cs.drop (s.ptr + 1)) = (qTail, none) from hsp] at h1; exact h1
                simp only [s', validateURLUnitsList, validateURLUnitAt_eq_head, ← hqeq,
                  List.singleton_append, List.append_assoc]
            | some p =>
                rcases p with ⟨d, fTail⟩
                have hsome := (splitFirstChar_eq_some_iff (· == '#') (cs.drop (s.ptr + 1)) qTail d fTail).mp hsp
                have hd : d = '#' := eq_of_beq hsome.2.2
                subst hd
                have hnh : isASCIIHexDigit '#' = false := by decide
                have hrest_eq : cs.drop (s.ptr + 1) = qTail ++ '#' :: fTail := hsome.1
                simp only [s', validateURLUnitsList, validateURLUnitAt_eq_head, hrest_eq,
                  validateURLUnitHead_append_nonhex _ _ '#' _ hnh, List.singleton_append,
                  List.append_assoc]
termination_by cs.length - s.ptr

private theorem loop_opaquePath (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .opaquePath)
    (hbuf : s.buffer = []) (hpath : ∃ p, s.url.path = .opaque p) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      phaseOpaquePath enc s.url s.errors (cs.drop s.ptr) := by
  rcases hpath with ⟨pstr, hpstr⟩
  have hnil : appendOpaquePath s.url.path Infra.ASCIIString.empty = s.url.path := by
    cases hurl : s.url
    simp only [hurl] at hpstr
    subst hpstr
    simp only [appendOpaquePath]
    congr 1
    exact Infra.ASCIIString.ext (by simp [Infra.ASCIIString.empty])
  have hemp_enc : ∀ b, (⟨encodeOpaquePathChars b [], encodeOpaquePathChars_isASCII b []⟩ : Infra.ASCIIString) =
      Infra.ASCIIString.empty := fun _ => Infra.ASCIIString.ext rfl
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      have hstep : urlStepClean hostFn uts enc cs base s = .done s.url s.errors := by
        simp [urlStepClean, hst, stepOpaquePathClean, h0]
      rw [loop_done hstep]
      simp [hdrop, phaseOpaquePath, Bikeshed2Lean.splitFirst, hemp_enc, hnil, validateURLUnitsList]
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hq : ch = '?'
      · subst hq
        let s' : URLMachineState :=
          { s with url := { s.url with query := some Infra.ASCIIString.empty }, state := .query, ptr := s.ptr + 1 }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepOpaquePathClean, h0, s']
        rw [loop_next hstep (by omega), loop_query hostFn uts enc cs base s' (by omega) rfl]
        simp [hdrop, phaseOpaquePath, Bikeshed2Lean.splitFirst, hemp_enc, validateURLUnitsList,
          phaseQuery, s', hbuf, hnil]
      · by_cases hhash : ch = '#'
        · subst hhash
          let s' : URLMachineState :=
            { s with url := { s.url with fragment := some Infra.ASCIIString.empty }, state := .fragment, ptr := s.ptr + 1 }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepOpaquePathClean, h0, s']
          rw [loop_next hstep (by omega), loop_fragment hostFn uts enc cs base s' (by omega) rfl ⟨Infra.ASCIIString.empty, rfl⟩]
          simp [hdrop, phaseOpaquePath, Bikeshed2Lean.splitFirst, hemp_enc, validateURLUnitsList,
            s', hnil]
        · have append_assoc_opaque : ∀ p (a b : Infra.ASCIIString), appendOpaquePath (appendOpaquePath p a) b = appendOpaquePath p (a ++ b) := by
            intro p a b
            cases p with
            | list _ => rfl
            | «opaque» o =>
                simp only [appendOpaquePath]
                congr 1
                exact Infra.ASCIIString.ext (by simp [String.append_assoc])
          have hucp : isURLCodePoint ' ' = false := by decide
          by_cases hsp : ch = ' '
          · subst hsp
            let nextDelim := cs[s.ptr + 1]? == some '?' || cs[s.ptr + 1]? == some '#'
            let piece : Infra.ASCIIString := if nextDelim then ⟨"%20", by decide⟩ else ⟨" ", by decide⟩
            let s' : URLMachineState :=
              { s with
                url := { s.url with path := appendOpaquePath s.url.path piece },
                ptr := s.ptr + 1,
                errors := s.errors ++ [.invalidURLUnit] }
            have hsptr : s'.ptr = s.ptr + 1 := rfl
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepOpaquePathClean, h0, s', piece, nextDelim]
            rw [loop_next hstep (by omega)]
            have ih := loop_opaquePath hostFn uts enc cs base s' (by omega) hst hbuf
              ⟨pstr ++ piece, by simp [s', hpstr, appendOpaquePath]⟩
            rw [ih, hdrop]
            simp only [phaseOpaquePath, Bikeshed2Lean.splitFirst,
              show ((' ' == '?' || ' ' == '#') : Bool) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            have h1 : cs[s.ptr + 1]? = (cs.drop (s.ptr + 1))[0]? := by simp [List.getElem?_drop]
            cases hrest : cs.drop (s.ptr + 1) with
            | nil =>
                have hnd : nextDelim = false := by simp [nextDelim, h1, hrest]
                have hsp_eq : (⟨" ", by decide⟩ ++ ⟨encodeOpaquePathChars false [], encodeOpaquePathChars_isASCII false []⟩ : Infra.ASCIIString) =
                    ⟨encodeOpaquePathChars false [' '], encodeOpaquePathChars_isASCII false [' ']⟩ :=
                  Infra.ASCIIString.ext (by simp [encodeOpaquePathChars])
                simp [s', piece, hnd, Bikeshed2Lean.splitFirst, validateURLUnitsList,
                  validateURLUnitHead, hucp, append_assoc_opaque, hsp_eq]
            | cons c2 rest2 =>
                by_cases hc2 : c2 == '?' || c2 == '#'
                · have hnd : nextDelim = true := by
                    simp [nextDelim, h1, hrest]
                    rcases Bool.or_eq_true_iff.mp hc2 with hq2 | hh2
                    · exact Or.inl (eq_of_beq hq2)
                    · exact Or.inr (eq_of_beq hh2)
                  have hp20_eq : (⟨"%20", by decide⟩ ++ ⟨encodeOpaquePathChars true [], encodeOpaquePathChars_isASCII true []⟩ : Infra.ASCIIString) =
                      ⟨encodeOpaquePathChars true [' '], encodeOpaquePathChars_isASCII true [' ']⟩ :=
                    Infra.ASCIIString.ext (by simp [encodeOpaquePathChars])
                  simp only [Bikeshed2Lean.splitFirst, hc2, ↓reduceIte, s', piece, hnd]
                  cases Bool.or_eq_true_iff.mp hc2 with
                  | inl hq2 =>
                      have := eq_of_beq hq2; subst this
                      simp [validateURLUnitsList, validateURLUnitHead, hucp,
                        append_assoc_opaque, hp20_eq]
                  | inr hh2 =>
                      have := eq_of_beq hh2; subst this
                      simp [validateURLUnitsList, validateURLUnitHead, hucp,
                        append_assoc_opaque, hp20_eq]
                · have hc2f : (c2 == '?' || c2 == '#') = false := Bool.eq_false_iff.mpr hc2
                  have hnd : nextDelim = false := by
                    simp only [nextDelim, h1, hrest, List.getElem?_cons_zero, Bool.or_eq_false_iff]
                    simp only [Bool.or_eq_false_iff] at hc2f
                    exact ⟨by simpa [beq_iff_eq] using hc2f.1, by simpa [beq_iff_eq] using hc2f.2⟩
                  simp only [Bikeshed2Lean.splitFirst, hc2f, Bool.false_eq_true, ↓reduceIte]
                  cases hsp2 : Bikeshed2Lean.splitFirst (fun c => c == '?' || c == '#') rest2 with
                  | mk op2 tail2? =>
                      have henc_space : ∀ b, (⟨encodeOpaquePathChars b (' ' :: c2 :: op2), encodeOpaquePathChars_isASCII b (' ' :: c2 :: op2)⟩ : Infra.ASCIIString) =
                          ⟨" ", by decide⟩ ++ ⟨encodeOpaquePathChars b (c2 :: op2), encodeOpaquePathChars_isASCII b (c2 :: op2)⟩ := by
                        intro b; apply Infra.ASCIIString.ext; cases op2 <;> simp [encodeOpaquePathChars]
                      cases tail2? with
                      | none =>
                          have hnone := (splitFirstChar_eq_none_iff (fun c => c == '?' || c == '#') rest2).mp
                            (congrArg Prod.snd hsp2)
                          have hrest_eq : op2 = rest2 := by
                            have h1 := hnone.1; rw [show splitFirstChar (fun c => c == '?' || c == '#') rest2 = (op2, none) from hsp2] at h1; exact h1
                          simp [s', piece, hnd, append_assoc_opaque, validateURLUnitsList,
                            validateURLUnitHead, hucp]
                          rw [henc_space false]
                      | some p2 =>
                          rcases p2 with ⟨d2, tail3⟩
                          have hsome := (splitFirstChar_eq_some_iff (fun c => c == '?' || c == '#') rest2 op2 d2 tail3).mp hsp2
                          have hrest_eq : rest2 = op2 ++ d2 :: tail3 := hsome.1
                          have hd2_nh : isASCIIHexDigit d2 = false := by
                            rcases Bool.or_eq_true_iff.mp hsome.2.2 with hq2 | hh2
                            · rw [eq_of_beq hq2]; decide
                            · rw [eq_of_beq hh2]; decide
                          simp only [s', piece, hnd, Bool.false_eq_true, ↓reduceIte, henc_space,
                            append_assoc_opaque, validateURLUnitsList, validateURLUnitHead, hucp,
                            List.append_assoc]
                          split <;> simp
          · have hnd_ch : (ch == '?' || ch == '#') = false := by
              simp [hq, hhash]
            let piece : Infra.ASCIIString :=
              ⟨String.ofList (utf8PercentEncodeCharList inC0EncodeSet ch),
               utf8PercentEncodeCharList_c0_isASCII ch⟩
            let s' : URLMachineState :=
              { s with
                url := { s.url with path := appendOpaquePath s.url.path piece },
                ptr := s.ptr + 1,
                errors := s.errors ++ validateURLUnitAt cs s.ptr ch }
            have hsptr : s'.ptr = s.ptr + 1 := rfl
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepOpaquePathClean, h0, s', piece]
            rw [loop_next hstep (by omega)]
            have ih := loop_opaquePath hostFn uts enc cs base s' (by omega) hst hbuf
              ⟨pstr ++ piece, by simp [s', hpstr, appendOpaquePath]⟩
            rw [ih, hdrop]
            simp only [phaseOpaquePath, splitFirstChar, Bikeshed2Lean.splitFirst, hnd_ch, Bool.false_eq_true, ↓reduceIte]
            cases hsp2 : Bikeshed2Lean.splitFirst (fun c => c == '?' || c == '#') (cs.drop (s.ptr + 1)) with
            | mk opTail tail? =>
                have henc_ch : ∀ b, (⟨encodeOpaquePathChars b (ch :: opTail), encodeOpaquePathChars_isASCII b (ch :: opTail)⟩ : Infra.ASCIIString) =
                    piece ++ ⟨encodeOpaquePathChars b opTail, encodeOpaquePathChars_isASCII b opTail⟩ := by
                  intro b
                  apply Infra.ASCIIString.ext
                  cases opTail with
                  | nil =>
                      by_cases hpct : ch = '%'
                      · subst hpct; simp [piece, encodeOpaquePathChars, utf8PercentEncodeCharList,
                          utf8EncodeCharList, utf8PercentEncodeBytes, utf8PercentEncodeByte, inC0EncodeSet]
                      · simp [piece, encodeOpaquePathChars]
                  | cons x xs =>
                      simp [piece, encodeOpaquePathChars]
                cases tail? with
                | none =>
                    have hnone := (splitFirstChar_eq_none_iff (fun c => c == '?' || c == '#') (cs.drop (s.ptr + 1))).mp
                      (congrArg Prod.snd hsp2)
                    have hrest_eq : opTail = cs.drop (s.ptr + 1) := by
                      have h1 := hnone.1; rw [show splitFirstChar (fun c => c == '?' || c == '#') (cs.drop (s.ptr + 1)) = (opTail, none) from hsp2] at h1; exact h1
                    simp [s', append_assoc_opaque, validateURLUnitsList,
                      validateURLUnitAt_eq_head, List.append_assoc]
                    exact ⟨by rw [henc_ch false], by rw [hrest_eq]⟩
                | some p2 =>
                    rcases p2 with ⟨d2, tail3⟩
                    have hsome := (splitFirstChar_eq_some_iff (fun c => c == '?' || c == '#') (cs.drop (s.ptr + 1)) opTail d2 tail3).mp hsp2
                    have hd2_nh : isASCIIHexDigit d2 = false := by
                      rcases Bool.or_eq_true_iff.mp hsome.2.2 with hq2 | hh2
                      · rw [eq_of_beq hq2]; decide
                      · rw [eq_of_beq hh2]; decide
                    have hrest_eq : cs.drop (s.ptr + 1) = opTail ++ d2 :: tail3 := hsome.1
                    simp only [s', henc_ch, append_assoc_opaque, validateURLUnitsList,
                      validateURLUnitAt_eq_head, hrest_eq,
                      validateURLUnitHead_append_nonhex _ _ d2 _ hd2_nh, List.append_assoc]
termination_by cs.length - s.ptr

private theorem shortenPathModel_scheme (u : URLRecord) : (shortenPathModel u).scheme = u.scheme := by
  unfold shortenPathModel
  cases u.path <;> dsimp only <;> (try split) <;> rfl

private theorem applyPathSegment_scheme (u : URLRecord) (buf : List Char) (c : Option Char) :
    (applyPathSegment u buf c).1.scheme = u.scheme := by
  unfold applyPathSegment
  dsimp only
  split
  · split <;> simp [shortenPathModel_scheme]
  · split
    · simp
    · split <;> simp

private theorem applyPathSegment_isSpecial (u : URLRecord) (buf : List Char) (c : Option Char) :
    (applyPathSegment u buf c).1.isSpecial = u.isSpecial := by
  simp [URLRecord.isSpecial, applyPathSegment_scheme]

private theorem splitFirstChar_append_none (p : Char → Bool) (pre post : List Char)
    (hpre : ∀ c ∈ pre, p c = false) (hpost : (splitFirstChar p post).2 = none) :
    splitFirstChar p (pre ++ post) = (pre ++ post, none) := by
  induction pre with
  | nil => exact Prod.ext ((splitFirstChar_eq_none_iff p post).mp hpost).1 hpost
  | cons x xs ih =>
      simp [Bikeshed2Lean.splitFirst, hpre x (by simp), ih (fun c hc => hpre c (by simp [hc]))]

private theorem splitFirstChar_append_some (p : Char → Bool) (pre post p1 : List Char)
    (d : Char) (p2 : List Char) (hpre : ∀ c ∈ pre, p c = false)
    (hpost : splitFirstChar p post = (p1, some (d, p2))) :
    splitFirstChar p (pre ++ post) = (pre ++ p1, some (d, p2)) := by
  have hs := (splitFirstChar_eq_some_iff p post p1 d p2).mp hpost
  refine (splitFirstChar_eq_some_iff p (pre ++ post) (pre ++ p1) d p2).mpr ?_
  refine ⟨by rw [hs.1, List.append_assoc], ?_, hs.2.2⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hpre x h
  · exact hs.2.1 x h

private theorem splitLastChar_append_none (p : Char → Bool) (pre post : List Char)
    (hpre : ∀ c ∈ pre, p c = false) (hpost : splitLastChar p post = none) :
    splitLastChar p (pre ++ post) = none := by
  rw [splitLastChar_eq_none_iff] at hpost ⊢
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hpre x h
  · exact hpost x h

private theorem splitLastChar_append_some (p : Char → Bool) (pre post p1 : List Char)
    (d : Char) (p2 : List Char)
    (hpost : splitLastChar p post = some (p1, d, p2)) :
    splitLastChar p (pre ++ post) = some (pre ++ p1, d, p2) := by
  rw [splitLastChar_eq_some_iff] at hpost ⊢
  exact ⟨by rw [hpost.1, List.append_assoc], hpost.2.1, hpost.2.2⟩

private theorem splitOnChar_none (sep : Char) (xs : List Char) (h : ∀ c ∈ xs, c ≠ sep) :
    splitOnChar sep xs = [xs] := by
  induction xs with
  | nil => simp [splitOnChar]
  | cons x xs ih =>
      have hx : x ≠ sep := h x (by simp)
      have hxs : ∀ c ∈ xs, c ≠ sep := fun c hc => h c (by simp [hc])
      simp [splitOnChar, beq_false_of_ne hx, ih hxs]

private theorem splitOnChar_append_no_left (sep : Char) (pre suf : List Char)
    (hpre : ∀ c ∈ pre, c ≠ sep) :
    splitOnChar sep (pre ++ sep :: suf) = pre :: splitOnChar sep suf := by
  induction pre with
  | nil => simp [splitOnChar]
  | cons x xs ih =>
      have hx : x ≠ sep := hpre x (by simp)
      have hxs : ∀ c ∈ xs, c ≠ sep := fun c hc => hpre c (by simp [hc])
      simp [splitOnChar, beq_false_of_ne hx, ih hxs]

private theorem loop_path (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .path) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      phasePath enc s.url s.errors s.buffer (cs.drop s.ptr) := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      have hstep : urlStepClean hostFn uts enc cs base s =
          .done (applyPathSegment s.url s.buffer none).1
            (s.errors ++ (applyPathSegment s.url s.buffer none).2) := by
        simp [urlStepClean, hst, stepPathClean, h0]
      rw [loop_done hstep]
      simp [hdrop, phasePath, Bikeshed2Lean.splitFirst, phasePathBody]
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hq : ch = '?'
      · subst hq
        let ap := applyPathSegment s.url s.buffer (some '?')
        let s' : URLMachineState :=
          { s with
            url := { ap.1 with query := some Infra.ASCIIString.empty },
            buffer := [],
            state := .query,
            ptr := s.ptr + 1,
            errors := s.errors ++ ap.2 }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepPathClean, h0, s', ap]
        rw [loop_next hstep (by omega), loop_query hostFn uts enc cs base s' (by omega) rfl]
        simp [hdrop, phasePath, Bikeshed2Lean.splitFirst, phasePathBody, phaseQuery, s', ap]
      · by_cases hhash : ch = '#'
        · subst hhash
          let ap := applyPathSegment s.url s.buffer (some '#')
          let s' : URLMachineState :=
            { s with
              url := { ap.1 with fragment := some Infra.ASCIIString.empty },
              buffer := [],
              state := .fragment,
              ptr := s.ptr + 1,
              errors := s.errors ++ ap.2 }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepPathClean, h0, s', ap]
          rw [loop_next hstep (by omega), loop_fragment hostFn uts enc cs base s' (by omega) rfl ⟨Infra.ASCIIString.empty, rfl⟩]
          simp [hdrop, phasePath, Bikeshed2Lean.splitFirst, phasePathBody, s', ap]
        · have hqh : (ch == '?' || ch == '#') = false := by simp [hq, hhash]
          by_cases hseg : ch == '/' || (s.url.isSpecial && ch == '\\')
          · let ap := applyPathSegment s.url s.buffer (some ch)
            let s' : URLMachineState :=
              { s with
                url := ap.1,
                buffer := [],
                ptr := s.ptr + 1,
                errors := s.errors ++ ap.2 }
            have hsptr : s'.ptr = s.ptr + 1 := rfl
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              have hc : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true := by
                rcases Bool.or_eq_true_iff.mp hseg with h1 | h2
                · simp [h1]
                · simp [h2]
              simp [urlStepClean, hst, stepPathClean, h0, hc, hq, hhash, s', ap]
            rw [loop_next hstep (by omega)]
            have ih := loop_path hostFn uts enc cs base s' (by omega) hst
            rw [ih, hdrop]
            simp only [phasePath, Bikeshed2Lean.splitFirst, hqh, Bool.false_eq_true, ↓reduceIte]
            cases splitFirstChar (fun c => c == '?' || c == '#') (cs.drop (s.ptr + 1)) with
            | mk pTail tail? =>
                have hspec : ap.1.isSpecial = s.url.isSpecial :=
                  applyPathSegment_isSpecial s.url s.buffer (some ch)
                cases tail? with
                | none =>
                    simp only [s', ap, phasePathBody, hseg, ↓reduceIte]
                | some p =>
                    rcases p with ⟨d, rest⟩
                    simp only [s', ap, phasePathBody, hseg, ↓reduceIte]
          · have hsegf : (ch == '/' || (s.url.isSpecial && ch == '\\')) = false :=
              Bool.eq_false_iff.mpr hseg
            have hc : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false := by
              rcases Bool.or_eq_false_iff.mp hsegf with ⟨h1, h2⟩
              simp [h1, h2, hq, hhash]
            let s' : URLMachineState :=
              { s with
                buffer := s.buffer ++ utf8PercentEncodeCharList inPathEncodeSet ch,
                ptr := s.ptr + 1,
                errors := s.errors ++ validateURLUnitAt cs s.ptr ch }
            have hsptr : s'.ptr = s.ptr + 1 := rfl
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepPathClean, h0, hc, s']
            rw [loop_next hstep (by omega)]
            have ih := loop_path hostFn uts enc cs base s' (by omega) hst
            rw [ih, hdrop]
            simp only [phasePath, Bikeshed2Lean.splitFirst, hqh, Bool.false_eq_true, ↓reduceIte]
            cases hsp2 : Bikeshed2Lean.splitFirst (fun c => c == '?' || c == '#') (cs.drop (s.ptr + 1)) with
            | mk pTail tail? =>
                cases tail? with
                | none =>
                    have hnone := (splitFirstChar_eq_none_iff (fun c => c == '?' || c == '#')
                      (cs.drop (s.ptr + 1))).mp (congrArg Prod.snd hsp2)
                    have hpeq : pTail = cs.drop (s.ptr + 1) := by
                      have h1 := hnone.1; rw [show splitFirstChar (fun c => c == '?' || c == '#') (cs.drop (s.ptr + 1)) = (pTail, none) from hsp2] at h1; exact h1
                    simp only [s', phasePathBody, hsegf, Bool.false_eq_true, ↓reduceIte,
                      validateURLUnitAt_eq_head, ← hpeq]
                | some p2 =>
                    rcases p2 with ⟨d2, tail3⟩
                    have hsome := (splitFirstChar_eq_some_iff (fun c => c == '?' || c == '#')
                      (cs.drop (s.ptr + 1)) pTail d2 tail3).mp hsp2
                    have hd2_nh : isASCIIHexDigit d2 = false := by
                      rcases Bool.or_eq_true_iff.mp hsome.2.2 with hq2 | hh2
                      · rw [eq_of_beq hq2]; decide
                      · rw [eq_of_beq hh2]; decide
                    simp only [s', phasePathBody, hsegf, Bool.false_eq_true, ↓reduceIte,
                      validateURLUnitAt_eq_head, hsome.1,
                      validateURLUnitHead_append_nonhex _ _ d2 _ hd2_nh]
termination_by cs.length - s.ptr

private theorem loop_pathStart (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .pathStart)
    (hbuf : s.buffer = []) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      phasePathStart enc s.url s.errors (cs.drop s.ptr) := by
  cases hspec : s.url.isSpecial
  · cases h0 : cs[s.ptr]? with
    | none =>
        have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
        have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
        have hstep : urlStepClean hostFn uts enc cs base s = .done s.url s.errors := by
          simp [urlStepClean, hst, stepPathStartClean, hspec, h0]
        rw [loop_done hstep]
        simp [hdrop, phasePathStart, hspec]
    | some ch =>
        have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
        have hdrop := drop_succ_eq h0
        by_cases hq : ch = '?'
        · subst hq
          let s' : URLMachineState :=
            { s with url := { s.url with query := some Infra.ASCIIString.empty }, state := .query, ptr := s.ptr + 1 }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepPathStartClean, hspec, h0, s']
          rw [loop_next hstep (by omega), loop_query hostFn uts enc cs base s' (by omega) rfl]
          simp [hdrop, phasePathStart, phaseQuery, hspec, s', hbuf]
        · by_cases hhash : ch = '#'
          · subst hhash
            let s' : URLMachineState :=
              { s with url := { s.url with fragment := some Infra.ASCIIString.empty }, state := .fragment, ptr := s.ptr + 1 }
            have hsptr : s'.ptr = s.ptr + 1 := rfl
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepPathStartClean, hspec, h0, s']
            rw [loop_next hstep (by omega), loop_fragment hostFn uts enc cs base s' (by omega) rfl ⟨Infra.ASCIIString.empty, rfl⟩]
            simp [hdrop, phasePathStart, hspec, s']
          · by_cases hsl : ch = '/'
            · subst hsl
              let s' : URLMachineState := { s with state := .path, ptr := s.ptr + 1 }
              have hsptr : s'.ptr = s.ptr + 1 := rfl
              have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
                simp [urlStepClean, hst, stepPathStartClean, hspec, h0, s']
              rw [loop_next hstep (by omega), loop_path hostFn uts enc cs base s' (by omega) rfl]
              simp [hdrop, phasePathStart, hspec, s', hbuf]
            · let s' : URLMachineState := { s with state := .path }
              have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
                simp only [urlStepClean, hst, stepPathStartClean, hspec, h0]
                split <;> simp_all [s']
              rw [loop_next hstep hptr, loop_path hostFn uts enc cs base s' hptr rfl]
              simp [hdrop, phasePathStart, hspec, s', hbuf]
  · cases h0 : cs[s.ptr]? with
    | none =>
        have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
        have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
        let s' : URLMachineState := { s with state := .path }
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepPathStartClean, hspec, h0, s']
        rw [loop_next hstep hptr, loop_path hostFn uts enc cs base s' hptr rfl]
        simp [hdrop, phasePathStart, hspec, s', hbuf]
    | some ch =>
        have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
        have hdrop := drop_succ_eq h0
        by_cases hsl : ch = '/'
        · subst hsl
          let s' : URLMachineState := { s with state := .path, ptr := s.ptr + 1 }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepPathStartClean, hspec, h0, s']
          rw [loop_next hstep (by omega), loop_path hostFn uts enc cs base s' (by omega) rfl]
          simp [hdrop, phasePathStart, hspec, s', hbuf]
        · by_cases hbsl : ch = '\\'
          · subst hbsl
            let s' : URLMachineState :=
              { s with state := .path, ptr := s.ptr + 1, errors := s.errors ++ [.invalidReverseSolidus] }
            have hsptr : s'.ptr = s.ptr + 1 := rfl
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepPathStartClean, hspec, h0, s']
            rw [loop_next hstep (by omega), loop_path hostFn uts enc cs base s' (by omega) rfl]
            simp [hdrop, phasePathStart, hspec, s', hbuf]
          · let s' : URLMachineState := { s with state := .path }
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepPathStartClean, hspec, h0, hsl, hbsl, s']
            rw [loop_next hstep hptr, loop_path hostFn uts enc cs base s' hptr rfl]
            simp [hdrop, phasePathStart, hspec, hsl, hbsl, s', hbuf]

private theorem loop_port (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .port)
    (hbuf : ∀ c ∈ s.buffer, isASCIIDigit c = true) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      let (pTail, tail?) := splitFirstChar (isAuthDelim s.url.isSpecial) (cs.drop s.ptr)
      let afterAuth := match tail? with | none => [] | some (d, rest) => d :: rest
      phasePort enc s.url s.errors (s.buffer ++ pTail) afterAuth := by
  have hall_buf : s.buffer.all isASCIIDigit = true := List.all_eq_true.mpr hbuf
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      simp only [hdrop, Bikeshed2Lean.splitFirst, List.append_nil, phasePort, hall_buf, ↓reduceIte]
      by_cases hemp : s.buffer.isEmpty
      · let s' : URLMachineState := { s with state := .pathStart }
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepPortClean, h0, hemp, s']
        have hbnil : s.buffer = [] := List.isEmpty_iff.mp hemp
        rw [loop_next hstep hptr, loop_pathStart hostFn uts enc cs base s' hptr rfl hbnil]
        simp [hdrop, hemp, s']
      · cases hp : parsePortBuffer s.url.scheme s.buffer with
        | error e =>
            have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ [e]) := by
              simp [urlStepClean, hst, stepPortClean, h0, hemp, hp]
            rw [loop_fail hstep]
            simp [hemp]
        | ok pv =>
            let s' : URLMachineState :=
              { s with url := { s.url with port := pv }, buffer := [], state := .pathStart }
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepPortClean, h0, hemp, hp, s']
            rw [loop_next hstep hptr, loop_pathStart hostFn uts enc cs base s' hptr rfl rfl]
            simp [hdrop, hemp, s']
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hdig : isASCIIDigit ch
      · have hnd : isAuthDelim s.url.isSpecial ch = false := by
          unfold isAuthDelim
          have h1 : ch ≠ '/' := fun h => by subst h; revert hdig; decide
          have h2 : ch ≠ '?' := fun h => by subst h; revert hdig; decide
          have h3 : ch ≠ '#' := fun h => by subst h; revert hdig; decide
          have h4 : ch ≠ '\\' := fun h => by subst h; revert hdig; decide
          simp [h1, h2, h3, h4]
        let s' : URLMachineState :=
          { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepPortClean, h0, hdig, s']
        have hbuf' : ∀ c ∈ s'.buffer, isASCIIDigit c = true := by
          intro c hc
          simp only [s', List.mem_append, List.mem_singleton] at hc
          rcases hc with h | rfl
          · exact hbuf c h
          · exact hdig
        rw [loop_next hstep (by omega)]
        have ih := loop_port hostFn uts enc cs base s' (by omega) hst hbuf'
        rw [ih, hdrop]
        simp only [Bikeshed2Lean.splitFirst, hnd, Bool.false_eq_true, ↓reduceIte, s', List.append_assoc,
          List.singleton_append]
      · by_cases hdelim : isAuthDelim s.url.isSpecial ch
        · rw [hdrop]
          simp only [Bikeshed2Lean.splitFirst, hdelim, ↓reduceIte, phasePort, List.append_nil, hall_buf]
          have hd_step : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true :=
            hdelim
          by_cases hemp : s.buffer.isEmpty
          · let s' : URLMachineState := { s with state := .pathStart }
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepPortClean, h0, hdig, hd_step, hemp, s']
            have hbnil : s.buffer = [] := List.isEmpty_iff.mp hemp
            rw [loop_next hstep hptr, loop_pathStart hostFn uts enc cs base s' hptr rfl hbnil]
            simp [hdrop, hemp, s']
          · cases hp : parsePortBuffer s.url.scheme s.buffer with
            | error e =>
                have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ [e]) := by
                  simp [urlStepClean, hst, stepPortClean, h0, hdig, hd_step, hemp, hp]
                rw [loop_fail hstep]
                simp [hemp]
            | ok pv =>
                let s' : URLMachineState :=
                  { s with url := { s.url with port := pv }, buffer := [], state := .pathStart }
                have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
                  simp [urlStepClean, hst, stepPortClean, h0, hdig, hd_step, hemp, hp, s']
                rw [loop_next hstep hptr, loop_pathStart hostFn uts enc cs base s' hptr rfl rfl]
                simp [hdrop, hemp, s']
        · have hd_step : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = false :=
            Bool.eq_false_iff.mpr hdelim
          have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ [.portInvalid]) := by
            simp [urlStepClean, hst, stepPortClean, h0, hdig, hd_step]
          rw [loop_fail hstep, hdrop]
          simp only [Bikeshed2Lean.splitFirst, Bool.eq_false_iff.mpr hdelim, Bool.false_eq_true, ↓reduceIte,
            phasePort]
          have hnot_all : (s.buffer ++ ch :: (splitFirstChar (isAuthDelim s.url.isSpecial) (cs.drop (s.ptr + 1))).1).all isASCIIDigit = false := by
            simp [List.all_append, hdig]
          simp [hnot_all]
termination_by cs.length - s.ptr

private def phaseHostPortSplit (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (hChars : List Char) (p? : Option (List Char)) (afterAuth : List Char) : ParseOutcome URLRecord :=
  match p? with
  | some pChars =>
      if hChars.isEmpty then
        { value := none, errors := errs ++ [.hostMissing] }
      else
        let hRes := hostFn uts (String.ofList hChars) (!url.isSpecial)
        let errs1 := errs ++ hRes.errors
        match hRes.value with
        | none => { value := none, errors := errs1 }
        | some h => phasePort enc { url with host := some h } errs1 pChars afterAuth
  | none =>
      if url.isSpecial && hChars.isEmpty then
        { value := none, errors := errs ++ [.hostMissing] }
      else
        let hRes := hostFn uts (String.ofList hChars) (!url.isSpecial)
        let errs1 := errs ++ hRes.errors
        match hRes.value with
        | none => { value := none, errors := errs1 }
        | some h => phasePathStart enc { url with host := some h } errs1 afterAuth

private theorem phaseHostPort_eq_split (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (hostPort afterAuth : List Char) :
    phaseHostPort hostFn uts enc url errs hostPort afterAuth =
      let (hChars, p?) := splitHostPort false hostPort
      phaseHostPortSplit hostFn uts enc url errs hChars p? afterAuth := by
  unfold phaseHostPort phaseHostPortSplit
  cases splitHostPort false hostPort
  rename_i p
  cases p <;> rfl

private theorem loop_host (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .host) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      let (hpTail, tail?) := splitFirstChar (isAuthDelim s.url.isSpecial) (cs.drop s.ptr)
      let afterAuth := match tail? with | none => [] | some (d, rest) => d :: rest
      let (hTail, p?) := splitHostPort s.insideBrackets hpTail
      phaseHostPortSplit hostFn uts enc s.url s.errors (s.buffer ++ hTail) p? afterAuth := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      simp only [hdrop, Bikeshed2Lean.splitFirst, splitHostPort, List.append_nil, phaseHostPortSplit]
      by_cases hsp_emp : s.url.isSpecial && s.buffer.isEmpty
      · have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ [.hostMissing]) := by
          simp [urlStepClean, hst, stepHostClean, h0, hsp_emp]
        rw [loop_fail hstep]
        simp [hsp_emp]
      · simp only [hsp_emp, Bool.false_eq_true, ↓reduceIte]
        cases hres : hostFn uts (String.ofList s.buffer) (!s.url.isSpecial) with
        | mk h? herrs =>
            cases h? with
            | none =>
                have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ herrs) := by
                  simp [urlStepClean, hst, stepHostClean, h0, hsp_emp, hres]
                rw [loop_fail hstep]
            | some h =>
                let u' := { s.url with host := some h }
                let s' : URLMachineState :=
                  { s with url := u', buffer := [], state := .pathStart, errors := s.errors ++ herrs }
                have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
                  simp [urlStepClean, hst, stepHostClean, h0, hsp_emp, hres, s', u']
                rw [loop_next hstep hptr, loop_pathStart hostFn uts enc cs base s' hptr rfl rfl]
                simp [hdrop, s', u']
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hcol : ch = ':'
      · subst hcol
        have hnd : isAuthDelim s.url.isSpecial ':' = false := by
          unfold isAuthDelim; cases s.url.isSpecial <;> decide
        rw [hdrop]
        simp only [Bikeshed2Lean.splitFirst, hnd, Bool.false_eq_true, ↓reduceIte]
        by_cases hin : s.insideBrackets
        · let s' : URLMachineState :=
            { s with buffer := s.buffer ++ [':'], ptr := s.ptr + 1 }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepHostClean, h0, hin, s']
          rw [loop_next hstep (by omega)]
          have ih := loop_host hostFn uts enc cs base s' (by omega) hst
          rw [ih]
          simp [hin, splitHostPort, s', List.append_assoc]
        · have hinf : s.insideBrackets = false := Bool.eq_false_iff.mpr hin
          simp only [hinf, splitHostPort, List.append_nil, phaseHostPortSplit]
          by_cases hemp : s.buffer.isEmpty
          · have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ [.hostMissing]) := by
              simp [urlStepClean, hst, stepHostClean, h0, hinf, hemp]
            rw [loop_fail hstep]
            simp [hemp]
          · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
            cases hres : hostFn uts (String.ofList s.buffer) (!s.url.isSpecial) with
            | mk h? herrs =>
                cases h? with
                | none =>
                    have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ herrs) := by
                      simp [urlStepClean, hst, stepHostClean, h0, hinf, hemp, hres]
                    rw [loop_fail hstep]
                | some h =>
                    let u' := { s.url with host := some h }
                    let s' : URLMachineState :=
                      { s with url := u', buffer := [], state := .port, ptr := s.ptr + 1, errors := s.errors ++ herrs }
                    have hsptr : s'.ptr = s.ptr + 1 := rfl
                    have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
                      simp [urlStepClean, hst, stepHostClean, h0, hinf, hemp, hres, s', u']
                    rw [loop_next hstep (by omega),
                      loop_port hostFn uts enc cs base s' (by omega) rfl (fun _ hmem => nomatch hmem)]
                    simp [s', u', URLRecord.isSpecial]
      · by_cases hdelim : isAuthDelim s.url.isSpecial ch
        · have hd_step : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true :=
            hdelim
          rw [hdrop]
          simp only [Bikeshed2Lean.splitFirst, hdelim, ↓reduceIte, splitHostPort, List.append_nil,
            phaseHostPortSplit]
          by_cases hsp_emp : s.url.isSpecial && s.buffer.isEmpty
          · have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ [.hostMissing]) := by
              simp [urlStepClean, hst, stepHostClean, h0, hd_step, hsp_emp]
            rw [loop_fail hstep]
            simp [hsp_emp]
          · simp only [hsp_emp, Bool.false_eq_true, ↓reduceIte]
            cases hres : hostFn uts (String.ofList s.buffer) (!s.url.isSpecial) with
            | mk h? herrs =>
                cases h? with
                | none =>
                    have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ herrs) := by
                      simp [urlStepClean, hst, stepHostClean, h0, hd_step, hsp_emp, hres]
                    rw [loop_fail hstep]
                | some h =>
                    let u' := { s.url with host := some h }
                    let s' : URLMachineState :=
                      { s with url := u', buffer := [], state := .pathStart, errors := s.errors ++ herrs }
                    have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
                      simp [urlStepClean, hst, stepHostClean, h0, hd_step, hsp_emp, hres, s', u']
                    rw [loop_next hstep hptr, loop_pathStart hostFn uts enc cs base s' hptr rfl rfl]
                    simp [hdrop, s', u']
        · have hnd : isAuthDelim s.url.isSpecial ch = false := Bool.eq_false_iff.mpr hdelim
          let inside' :=
            if ch == '[' then true else if ch == ']' then false else s.insideBrackets
          let s' : URLMachineState :=
            { s with buffer := s.buffer ++ [ch], insideBrackets := inside', ptr := s.ptr + 1 }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp only [urlStepClean, hst, stepHostClean, h0]
            simp only [isAuthDelim] at hdelim
            split <;> simp_all [s', inside']
          rw [loop_next hstep (by omega)]
          have ih := loop_host hostFn uts enc cs base s' (by omega) hst
          rw [ih, hdrop]
          simp only [Bikeshed2Lean.splitFirst, hnd, Bool.false_eq_true, ↓reduceIte, s', inside']
          cases hin : s.insideBrackets
          · by_cases hcbr : ch = '['
            · subst hcbr; simp [splitHostPort, List.append_assoc]
            · by_cases hrb : ch = ']'
              · subst hrb; simp [splitHostPort, List.append_assoc]
              · simp [splitHostPort, hcol, hcbr, hrb, List.append_assoc]
          · simp [splitHostPort, List.append_assoc]
termination_by cs.length - s.ptr

private def phaseAuthorityWithState (atSeen pwdSeen : Bool)
    (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (restAuth afterAuth : List Char) : ParseOutcome URLRecord :=
  match splitLastChar (· == '@') restAuth with
  | none =>
      if atSeen && restAuth.isEmpty then
        { value := none, errors := errs ++ [.hostMissing] }
      else
        phaseHostPort hostFn uts enc url errs restAuth afterAuth
  | some (pre, _, hostPort) =>
      let segs := splitOnChar '@' pre
      let (_, u', p') := foldUserinfoSegments atSeen pwdSeen url.username url.password segs
      let errs1 := errs ++ List.replicate segs.length .invalidCredentials
      if hostPort.isEmpty then
        { value := none, errors := errs1 ++ [.hostMissing] }
      else
        phaseHostPort hostFn uts enc { url with username := u', password := p' }
          errs1 hostPort afterAuth

private theorem phaseAuthority_eq_withState (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    phaseAuthority hostFn uts enc url errs cs =
      let (authChars, tail?) := splitFirstChar (isAuthDelim url.isSpecial) cs
      let afterAuth := match tail? with | none => [] | some (d, rest) => d :: rest
      phaseAuthorityWithState false false hostFn uts enc url errs authChars afterAuth := by
  unfold phaseAuthority phaseAuthorityWithState
  dsimp only
  cases splitLastChar (· == '@') (splitFirstChar (isAuthDelim url.isSpecial) cs).1 with
  | none => simp
  | some _ => rfl

private theorem loop_authority (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .authority)
    (hbr : s.insideBrackets = false)
    (hlen : s.buffer.length ≤ s.ptr)
    (hdrop_buf : cs.drop (s.ptr - s.buffer.length) = s.buffer ++ cs.drop s.ptr)
    (hnodelim : ∀ c ∈ s.buffer, isAuthDelim s.url.isSpecial c = false ∧ c ≠ '@') :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      let (restTail, tail?) := splitFirstChar (isAuthDelim s.url.isSpecial) (cs.drop s.ptr)
      let afterAuth := match tail? with | none => [] | some (d, rest) => d :: rest
      phaseAuthorityWithState s.atSignSeen s.passwordTokenSeen hostFn uts enc s.url s.errors
        (s.buffer ++ restTail) afterAuth := by
  have hno_at_buf : ∀ c ∈ s.buffer, (c == '@') = false := fun c hc => beq_false_of_ne (hnodelim c hc).2
  have hno_delim_buf : ∀ c ∈ s.buffer, isAuthDelim s.url.isSpecial c = false := fun c hc => (hnodelim c hc).1
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      have hlast_none : splitLastChar (· == '@') s.buffer = none :=
        (splitLastChar_eq_none_iff (· == '@') s.buffer).mpr hno_at_buf
      simp only [hdrop, Bikeshed2Lean.splitFirst, List.append_nil, phaseAuthorityWithState, hlast_none]
      by_cases hat_emp : s.atSignSeen && s.buffer.isEmpty
      · have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ [.hostMissing]) := by
          simp [urlStepClean, hst, stepAuthorityClean, h0, hat_emp]
        rw [loop_fail hstep]
        simp [hat_emp]
      · let s' : URLMachineState :=
          { s with buffer := [], state := .host, ptr := s.ptr - s.buffer.length }
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepAuthorityClean, h0, hat_emp, s']
        have hptr' : s'.ptr ≤ cs.length := by dsimp [s']; omega
        rw [loop_next hstep hptr', loop_host hostFn uts enc cs base s' hptr' rfl]
        have hdrop' : cs.drop s'.ptr = s.buffer := by simpa [s', hdrop] using hdrop_buf
        have hsp_buf : splitFirstChar (isAuthDelim s.url.isSpecial) s.buffer = (s.buffer, none) := by
          simpa using splitFirstChar_append_none (isAuthDelim s.url.isSpecial) s.buffer [] hno_delim_buf (by simp [Bikeshed2Lean.splitFirst])
        simp [hat_emp, hdrop', hsp_buf, s', hbr, phaseHostPort_eq_split]
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hat : ch = '@'
      · subst hat
        have hnd : isAuthDelim s.url.isSpecial '@' = false := by
          unfold isAuthDelim; cases s.url.isSpecial <;> decide
        let f := foldUserinfoBuffer s.atSignSeen s.passwordTokenSeen s.url.username s.url.password s.buffer
        let s' : URLMachineState :=
          { s with
            url := { s.url with username := f.2.1, password := f.2.2 },
            buffer := [],
            atSignSeen := true,
            passwordTokenSeen := f.1,
            ptr := s.ptr + 1,
            errors := s.errors ++ [.invalidCredentials] }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepAuthorityClean, h0, s', f]
        rw [loop_next hstep (by omega)]
        have ih := loop_authority hostFn uts enc cs base s' (by omega) hst hbr
          (by simp [s']) (by simp [s']) (fun _ hmem => nomatch hmem)
        have hspec_eq : ({ s.url with username := f.2.1, password := f.2.2 }).isSpecial = s.url.isSpecial := rfl
        dsimp only [s', phaseAuthorityWithState] at ih
        rw [hspec_eq, List.nil_append] at ih
        cases hsp2 : Bikeshed2Lean.splitFirst (isAuthDelim s.url.isSpecial) (cs.drop (s.ptr + 1)) with
        | mk restTail2 tail? =>
            rw [hsp2] at ih
            rw [ih, hdrop]
            simp only [Bikeshed2Lean.splitFirst, hnd, Bool.false_eq_true, ↓reduceIte, hsp2,
              phaseAuthorityWithState]
            cases hlast2 : splitLastChar (· == '@') restTail2 with
            | none =>
                have hlast_full : splitLastChar (· == '@') (s.buffer ++ '@' :: restTail2) =
                    some (s.buffer, '@', restTail2) := by
                  have hright : splitLastChar (· == '@') ('@' :: restTail2) = some ([], '@', restTail2) := by
                    simp [Bikeshed2Lean.splitLast, hlast2]
                  simpa using
                    splitLastChar_append_some (· == '@') s.buffer ('@' :: restTail2) [] '@' restTail2 hright
                have hsegs : splitOnChar '@' s.buffer = [s.buffer] :=
                  splitOnChar_none '@' s.buffer (fun c hc => (hnodelim c hc).2)
                simp [hlast_full, hsegs, foldUserinfoSegments, f]
            | some p =>
                rcases p with ⟨pre2, d2, hostPort⟩
                have hd2 : d2 = '@' := eq_of_beq ((splitLastChar_eq_some_iff (· == '@') restTail2 pre2 d2 hostPort).mp hlast2).2.1
                subst hd2
                have hlast_full : splitLastChar (· == '@') (s.buffer ++ '@' :: restTail2) =
                    some (s.buffer ++ '@' :: pre2, '@', hostPort) := by
                  have hright : splitLastChar (· == '@') ('@' :: restTail2) = some ('@' :: pre2, '@', hostPort) := by
                    simp [Bikeshed2Lean.splitLast, hlast2]
                  exact splitLastChar_append_some (· == '@') s.buffer ('@' :: restTail2) ('@' :: pre2) '@' hostPort hright
                have hsegs : splitOnChar '@' (s.buffer ++ '@' :: pre2) = s.buffer :: splitOnChar '@' pre2 :=
                  splitOnChar_append_no_left '@' s.buffer pre2 (fun c hc => (hnodelim c hc).2)
                rw [hlast_full]
                dsimp only
                rw [hsegs]
                simp [foldUserinfoSegments, List.length_cons, List.replicate_succ,
                  List.append_assoc, List.isEmpty_iff, f]
      · by_cases hdelim : isAuthDelim s.url.isSpecial ch
        · have hd_step : (ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')) = true :=
            hdelim
          have hlast_none : splitLastChar (· == '@') s.buffer = none :=
            (splitLastChar_eq_none_iff (· == '@') s.buffer).mpr hno_at_buf
          rw [hdrop]
          simp only [Bikeshed2Lean.splitFirst, hdelim, ↓reduceIte, List.append_nil, phaseAuthorityWithState,
            hlast_none]
          by_cases hat_emp : s.atSignSeen && s.buffer.isEmpty
          · have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ [.hostMissing]) := by
              simp [urlStepClean, hst, stepAuthorityClean, h0, hd_step, hat_emp]
            rw [loop_fail hstep]
            simp [hat_emp]
          · let s' : URLMachineState :=
              { s with buffer := [], state := .host, ptr := s.ptr - s.buffer.length }
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepAuthorityClean, h0, hd_step, hat_emp, s']
            have hptr' : s'.ptr ≤ cs.length := by dsimp [s']; omega
            rw [loop_next hstep hptr', loop_host hostFn uts enc cs base s' hptr' rfl]
            have hdrop' : cs.drop s'.ptr = s.buffer ++ ch :: cs.drop (s.ptr + 1) := by
              simpa [s', hdrop] using hdrop_buf
            have hsp_buf : splitFirstChar (isAuthDelim s.url.isSpecial) (s.buffer ++ ch :: cs.drop (s.ptr + 1)) =
                (s.buffer, some (ch, cs.drop (s.ptr + 1))) := by
              simpa using splitFirstChar_append_some (isAuthDelim s.url.isSpecial) s.buffer (ch :: cs.drop (s.ptr + 1))
                [] ch (cs.drop (s.ptr + 1)) hno_delim_buf (by simp [Bikeshed2Lean.splitFirst, hdelim])
            simp [hat_emp, hdrop', hsp_buf, s', hbr, phaseHostPort_eq_split]
        · have hnd : isAuthDelim s.url.isSpecial ch = false := Bool.eq_false_iff.mpr hdelim
          let s' : URLMachineState := { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp only [urlStepClean, hst, stepAuthorityClean, h0]
            split
            · contradiction
            · simp [s', hst]
          have hlen' : s'.buffer.length ≤ s'.ptr := by simp [s']; omega
          have hdrop' : cs.drop (s'.ptr - s'.buffer.length) = s'.buffer ++ cs.drop s'.ptr := by
            have hsub : s'.ptr - s'.buffer.length = s.ptr - s.buffer.length := by simp [s']
            rw [hsub, hdrop_buf, hdrop]
            simp [s', List.append_assoc]
          have hnodelim' : ∀ c ∈ s'.buffer, isAuthDelim s'.url.isSpecial c = false ∧ c ≠ '@' := by
            intro c hc
            simp only [s', List.mem_append, List.mem_singleton] at hc
            rcases hc with h | rfl
            · exact hnodelim c h
            · exact ⟨hnd, hat⟩
          rw [loop_next hstep (by omega)]
          have ih := loop_authority hostFn uts enc cs base s' (by omega) hst hbr hlen' hdrop' hnodelim'
          rw [ih, hdrop]
          simp only [Bikeshed2Lean.splitFirst, hnd, Bool.false_eq_true, ↓reduceIte, s', List.append_assoc,
            List.singleton_append]
termination_by cs.length - s.ptr

private def fileLocalhost : Host → Host
  | .domain d => if d.val.val == "localhost" then .empty else .domain d
  | h => h

private def phaseFileHostSplit (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (fhChars afterFH : List Char) : ParseOutcome URLRecord :=
  if isWindowsDriveLetter (String.ofList fhChars) then
    phasePath enc url (errs ++ [.fileInvalidWindowsDriveLetterHost]) fhChars afterFH
  else if fhChars.isEmpty then
    phasePathStart enc { url with host := some .empty } errs afterFH
  else
    let hRes := hostFn uts (String.ofList fhChars) (!url.isSpecial)
    let errs1 := errs ++ hRes.errors
    match hRes.value with
    | none => { value := none, errors := errs1 }
    | some h =>
        phasePathStart enc { url with host := some (fileLocalhost h) } errs1 afterFH

private theorem phaseFileHost_eq_split (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    phaseFileHost hostFn uts enc url errs cs =
      let (fhChars, tail?) := splitFirstChar isFileHostDelim cs
      let afterFH := match tail? with | none => [] | some (d, rest) => d :: rest
      phaseFileHostSplit hostFn uts enc url errs fhChars afterFH := by
  unfold phaseFileHost phaseFileHostSplit
  dsimp only
  cases splitFirstChar isFileHostDelim cs
  split
  · rfl
  · split
    · rfl
    · cases (hostFn uts _ (!url.isSpecial)).value with
      | none => rfl
      | some h =>
        cases h
        · rename_i d; by_cases hd : d.val.val = "localhost" <;> simp [hd, fileLocalhost]
        all_goals rfl

private theorem loop_fileHost (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .fileHost) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      let (fhTail, tail?) := splitFirstChar isFileHostDelim (cs.drop s.ptr)
      let afterFH := match tail? with | none => [] | some (d, rest) => d :: rest
      phaseFileHostSplit hostFn uts enc s.url s.errors (s.buffer ++ fhTail) afterFH := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      simp only [hdrop, Bikeshed2Lean.splitFirst, List.append_nil, phaseFileHostSplit]
      by_cases hwd : isWindowsDriveLetter (String.ofList s.buffer)
      · let s' : URLMachineState :=
          { s with state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepFileHostClean, h0, hwd, s']
        rw [loop_next hstep hptr, loop_path hostFn uts enc cs base s' hptr rfl]
        simp [hdrop, hwd, s']
      · by_cases hemp : s.buffer.isEmpty
        · let s' : URLMachineState :=
            { s with url := { s.url with host := some .empty }, state := .pathStart }
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepFileHostClean, h0, hwd, hemp, s']
          have hbnil : s.buffer = [] := List.isEmpty_iff.mp hemp
          rw [loop_next hstep hptr, loop_pathStart hostFn uts enc cs base s' hptr rfl hbnil]
          simp [hdrop, hwd, hemp, s']
        · simp only [hwd, hemp, Bool.false_eq_true, ↓reduceIte]
          cases hres : hostFn uts (String.ofList s.buffer) (!s.url.isSpecial) with
          | mk h? herrs =>
              cases h? with
              | none =>
                  have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ herrs) := by
                    simp [urlStepClean, hst, stepFileHostClean, h0, hwd, hemp, hres]
                  rw [loop_fail hstep]
              | some h =>
                  let u' := { s.url with host := some (fileLocalhost h) }
                  let s' : URLMachineState :=
                    { s with url := u', buffer := [], state := .pathStart, errors := s.errors ++ herrs }
                  have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
                    cases h
                    · rename_i d; by_cases hd : d.val.val = "localhost" <;> simp [urlStepClean, hst, stepFileHostClean, h0, hwd, hemp, hres, s', u', fileLocalhost, hd]
                    all_goals simp [urlStepClean, hst, stepFileHostClean, h0, hwd, hemp, hres, s', u', fileLocalhost]
                  rw [loop_next hstep hptr, loop_pathStart hostFn uts enc cs base s' hptr rfl rfl]
                  simp [hdrop, s', u']
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hdelim : isFileHostDelim ch
      · have hd_step : (ch == '/' || ch == '\\' || ch == '?' || ch == '#') = true := hdelim
        rw [hdrop]
        simp only [Bikeshed2Lean.splitFirst, hdelim, ↓reduceIte, List.append_nil, phaseFileHostSplit]
        by_cases hwd : isWindowsDriveLetter (String.ofList s.buffer)
        · let s' : URLMachineState :=
            { s with state := .path, errors := s.errors ++ [.fileInvalidWindowsDriveLetterHost] }
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepFileHostClean, h0, hd_step, hwd, s']
          rw [loop_next hstep hptr, loop_path hostFn uts enc cs base s' hptr rfl]
          simp [hdrop, hwd, s']
        · by_cases hemp : s.buffer.isEmpty
          · let s' : URLMachineState :=
              { s with url := { s.url with host := some .empty }, state := .pathStart }
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepFileHostClean, h0, hd_step, hwd, hemp, s']
            have hbnil : s.buffer = [] := List.isEmpty_iff.mp hemp
            rw [loop_next hstep hptr, loop_pathStart hostFn uts enc cs base s' hptr rfl hbnil]
            simp [hdrop, hwd, hemp, s']
          · simp only [hwd, hemp, Bool.false_eq_true, ↓reduceIte]
            cases hres : hostFn uts (String.ofList s.buffer) (!s.url.isSpecial) with
            | mk h? herrs =>
                cases h? with
                | none =>
                    have hstep : urlStepClean hostFn uts enc cs base s = .fail (s.errors ++ herrs) := by
                      simp [urlStepClean, hst, stepFileHostClean, h0, hd_step, hwd, hemp, hres]
                    rw [loop_fail hstep]
                | some h =>
                    let u' := { s.url with host := some (fileLocalhost h) }
                    let s' : URLMachineState :=
                      { s with url := u', buffer := [], state := .pathStart, errors := s.errors ++ herrs }
                    have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
                      cases h
                      · rename_i d; by_cases hd : d.val.val = "localhost" <;> simp [urlStepClean, hst, stepFileHostClean, h0, hd_step, hwd, hemp, hres, s', u', fileLocalhost, hd]
                      all_goals simp [urlStepClean, hst, stepFileHostClean, h0, hd_step, hwd, hemp, hres, s', u', fileLocalhost]
                    rw [loop_next hstep hptr, loop_pathStart hostFn uts enc cs base s' hptr rfl rfl]
                    simp [hdrop, s', u']
      · have hnd : isFileHostDelim ch = false := Bool.eq_false_iff.mpr hdelim
        let s' : URLMachineState := { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp only [urlStepClean, hst, stepFileHostClean, h0]
          simp only [isFileHostDelim] at hdelim
          split <;> simp_all [s']
        rw [loop_next hstep (by omega)]
        have ih := loop_fileHost hostFn uts enc cs base s' (by omega) hst
        rw [ih, hdrop]
        simp only [Bikeshed2Lean.splitFirst, hnd, Bool.false_eq_true, ↓reduceIte, s', List.append_assoc,
          List.singleton_append]
termination_by cs.length - s.ptr

private theorem loop_ignoreSlashesAuthority (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .specialAuthorityIgnoreSlashes)
    (hbr : s.insideBrackets = false) (hat : s.atSignSeen = false)
    (hpwd : s.passwordTokenSeen = false) (hbuf : s.buffer = []) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      phaseIgnoreSlashesAuthority hostFn uts enc s.url s.errors (cs.drop s.ptr) := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      let s' : URLMachineState := { s with state := .authority }
      have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
        simp [urlStepClean, hst, stepSpecialAuthorityIgnoreSlashesClean, h0, s']
      rw [loop_next hstep hptr,
        loop_authority hostFn uts enc cs base s' hptr rfl hbr (by simp [s', hbuf])
          (by simp [s', hbuf]) (fun _ hmem => by simp [s', hbuf] at hmem)]
      simp [hdrop, phaseIgnoreSlashesAuthority, stripLeadingIgnoreSlashes, phaseAuthority_eq_withState,
        s', hat, hpwd, hbuf]
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        let s' : URLMachineState :=
          { s with ptr := s.ptr + 1, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepSpecialAuthorityIgnoreSlashesClean, h0, s']
        rw [loop_next hstep (by omega)]
        have ih := loop_ignoreSlashesAuthority hostFn uts enc cs base s' (by omega) hst hbr hat hpwd hbuf
        rw [ih, hdrop]
        simp [phaseIgnoreSlashesAuthority, stripLeadingIgnoreSlashes, s', List.append_assoc]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          let s' : URLMachineState :=
            { s with ptr := s.ptr + 1, errors := s.errors ++ [.specialSchemeMissingFollowingSolidus] }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepSpecialAuthorityIgnoreSlashesClean, h0, s']
          rw [loop_next hstep (by omega)]
          have ih := loop_ignoreSlashesAuthority hostFn uts enc cs base s' (by omega) hst hbr hat hpwd hbuf
          rw [ih, hdrop]
          simp [phaseIgnoreSlashesAuthority, stripLeadingIgnoreSlashes, s', List.append_assoc]
        · let s' : URLMachineState := { s with state := .authority }
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepSpecialAuthorityIgnoreSlashesClean, h0, hsl, hbsl, s']
          rw [loop_next hstep hptr,
            loop_authority hostFn uts enc cs base s' hptr rfl hbr (by simp [s', hbuf])
              (by simp [s', hbuf]) (fun _ hmem => by simp [s', hbuf] at hmem)]
          rw [hdrop]
          simp [phaseIgnoreSlashesAuthority, stripLeadingIgnoreSlashes, hsl, hbsl,
            phaseAuthority_eq_withState, s', hat, hpwd, hbuf]
termination_by cs.length - s.ptr

private theorem loop_specialAuthoritySlashes (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .specialAuthoritySlashes)
    (hbr : s.insideBrackets = false) (hat : s.atSignSeen = false)
    (hpwd : s.passwordTokenSeen = false) (hbuf : s.buffer = []) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      match cs.drop s.ptr with
      | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority hostFn uts enc s.url s.errors rest
      | tail =>
          phaseIgnoreSlashesAuthority hostFn uts enc s.url
            (s.errors ++ [.specialSchemeMissingFollowingSolidus]) tail := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      let errs' := s.errors ++ [.specialSchemeMissingFollowingSolidus]
      let s' : URLMachineState := { s with state := .specialAuthorityIgnoreSlashes, errors := errs' }
      have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
        simp [urlStepClean, hst, stepSpecialAuthoritySlashesClean, h0, s', errs']
      rw [loop_next hstep hptr,
        loop_ignoreSlashesAuthority hostFn uts enc cs base s' hptr rfl hbr hat hpwd hbuf]
      simp [hdrop, s', errs']
  | some c0 =>
      have hlt0 : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop0 := drop_succ_eq h0
      cases h1 : cs[s.ptr + 1]? with
      | none =>
          have hge1 : cs.length ≤ s.ptr + 1 := List.getElem?_eq_none_iff.mp h1
          have hdrop1 : cs.drop (s.ptr + 1) = [] := List.drop_of_length_le hge1
          let errs' := s.errors ++ [.specialSchemeMissingFollowingSolidus]
          let s' : URLMachineState := { s with state := .specialAuthorityIgnoreSlashes, errors := errs' }
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepSpecialAuthoritySlashesClean, h0, h1, s', errs']
          rw [loop_next hstep hptr,
            loop_ignoreSlashesAuthority hostFn uts enc cs base s' hptr rfl hbr hat hpwd hbuf]
          simp [hdrop0, hdrop1, s', errs']
      | some c1 =>
          have hlt1 : s.ptr + 1 < cs.length := (List.getElem?_eq_some_iff.mp h1).1
          have hdrop1 := drop_succ_eq h1
          by_cases hc : c0 = '/' ∧ c1 = '/'
          · rcases hc with ⟨rfl, rfl⟩
            let s' : URLMachineState := { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 2 }
            have hsptr : s'.ptr = s.ptr + 2 := rfl
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepSpecialAuthoritySlashesClean, h0, h1, s']
            rw [loop_next hstep (by omega),
              loop_ignoreSlashesAuthority hostFn uts enc cs base s' (by omega) rfl hbr hat hpwd hbuf]
            have hdrop01 : cs.drop s.ptr = '/' :: '/' :: cs.drop (s.ptr + 2) := by
              rw [hdrop0, hdrop1]
            simp [hdrop01, s']
          · have hneq : ¬(c0 = '/' ∧ c1 = '/') := hc
            let errs' := s.errors ++ [.specialSchemeMissingFollowingSolidus]
            let s' : URLMachineState := { s with state := .specialAuthorityIgnoreSlashes, errors := errs' }
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepSpecialAuthoritySlashesClean, h0, h1, s', errs']
              intro hc0 hc1; exact hc ⟨hc0, hc1⟩
            rw [loop_next hstep hptr,
              loop_ignoreSlashesAuthority hostFn uts enc cs base s' hptr rfl hbr hat hpwd hbuf]
            have hdrop01 : cs.drop s.ptr = c0 :: c1 :: cs.drop (s.ptr + 2) := by
              rw [hdrop0, hdrop1]
            rw [hdrop01]
            by_cases hc0 : c0 = '/'
            · subst hc0
              have hc1 : c1 ≠ '/' := fun h => hneq ⟨rfl, h⟩
              simp [hc1, s', errs']
            · simp [hc0, s', errs']

private theorem loop_fileSlash (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .fileSlash)
    (hbuf : s.buffer = []) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      phaseFileSlash hostFn uts enc base s.url s.errors (cs.drop s.ptr) := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      cases base with
      | none =>
          let s' : URLMachineState := { s with state := .path }
          have hstep : urlStepClean hostFn uts enc cs none s = .next s' := by
            simp [urlStepClean, hst, stepFileSlashClean, h0, s']
          rw [loop_next hstep hptr, loop_path hostFn uts enc cs none s' hptr rfl]
          simp [hdrop, phaseFileSlash, s', hbuf]
      | some b =>
          by_cases hbf : b.scheme.val = "file"
          · let uBase := { s.url with host := b.host }
            let u1 :=
              if startsWithWindowsDriveLetterList [] then uBase
              else
                match b.path with
                | .list (p0 :: _) =>
                    if isNormalizedWindowsDriveLetter p0.val then
                      { uBase with path := appendPathSegment uBase.path p0 }
                    else uBase
                | _ => uBase
            let s' : URLMachineState := { s with url := u1, state := .path }
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
              by_cases hwd : startsWithWindowsDriveLetterList []
              · simp [urlStepClean, hst, stepFileSlashClean, h0, hdrop, hbf, hwd, s', u1, uBase]
              · cases hbpath : b.path
                · simp [urlStepClean, hst, stepFileSlashClean, h0, hdrop, hbf, hwd, hbpath, s', u1, uBase]
                · rename_i segs
                  cases segs with
                  | nil => simp [urlStepClean, hst, stepFileSlashClean, h0, hdrop, hbf, hwd, hbpath, s', u1, uBase]
                  | cons p0 _ =>
                      by_cases hnw : isNormalizedWindowsDriveLetter p0.val <;>
                        simp [urlStepClean, hst, stepFileSlashClean, h0, hdrop, hbf, hwd, hbpath, hnw, s', u1, uBase]
            rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
            simp [hdrop, phaseFileSlash, hbf, s', u1, uBase, hbuf,
              show startsWithWindowsDriveLetterList [] = false from rfl]
            cases b.path with
            | «opaque» _ => rfl
            | list ps => cases ps <;> rfl
          · let s' : URLMachineState := { s with state := .path }
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
              simp [urlStepClean, hst, stepFileSlashClean, h0, hbf, s']
            rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
            simp [hdrop, phaseFileSlash, hbf, s', hbuf]
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        let s' : URLMachineState := { s with state := .fileHost, ptr := s.ptr + 1 }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepFileSlashClean, h0, s']
        rw [loop_next hstep (by omega), loop_fileHost hostFn uts enc cs base s' (by omega) rfl]
        simp [hdrop, phaseFileSlash, phaseFileHost_eq_split, s', hbuf]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          let errs' := s.errors ++ [.invalidReverseSolidus]
          let s' : URLMachineState := { s with state := .fileHost, ptr := s.ptr + 1, errors := errs' }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepFileSlashClean, h0, s', errs']
          rw [loop_next hstep (by omega), loop_fileHost hostFn uts enc cs base s' (by omega) rfl]
          simp [hdrop, phaseFileSlash, phaseFileHost_eq_split, s', errs', hbuf]
        · cases base with
          | none =>
              let s' : URLMachineState := { s with state := .path }
              have hstep : urlStepClean hostFn uts enc cs none s = .next s' := by
                simp [urlStepClean, hst, stepFileSlashClean, h0, s']; split <;> simp_all
              rw [loop_next hstep hptr, loop_path hostFn uts enc cs none s' hptr rfl]
              rw [hdrop]
              simp only [phaseFileSlash, s', hbuf]
              split <;> try simp_all
          | some b =>
              by_cases hbf : b.scheme.val = "file"
              · let uBase := { s.url with host := b.host }
                let u1 :=
                  if startsWithWindowsDriveLetterList (cs.drop s.ptr) then uBase
                  else
                    match b.path with
                    | .list (p0 :: _) =>
                        if isNormalizedWindowsDriveLetter p0.val then
                          { uBase with path := appendPathSegment uBase.path p0 }
                        else uBase
                    | _ => uBase
                let s' : URLMachineState := { s with url := u1, state := .path }
                have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                  simp only [urlStepClean, hst, stepFileSlashClean, h0, s', u1, uBase]
                  split
                  · simp_all
                  · simp_all
                  · by_cases hwd : startsWithWindowsDriveLetterList (cs.drop s.ptr)
                    · simp [hbf, hwd]
                    · cases hbpath : b.path
                      · simp_all
                      · rename_i segs
                        cases segs with
                        | nil => simp_all
                        | cons p0 _ =>
                            by_cases hnw : isNormalizedWindowsDriveLetter p0.val <;>
                              simp_all
                rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
                rw [hdrop]
                simp only [phaseFileSlash, s', hbuf]
                split
                · simp_all
                · simp_all
                · by_cases hwd : startsWithWindowsDriveLetterList (ch :: cs.drop (s.ptr + 1))
                  · have hwd' : startsWithWindowsDriveLetterList (cs.drop s.ptr) = true := by rw [hdrop]; exact hwd
                    simp [u1, uBase, hbf, hwd, hwd']
                  · have hwd' : startsWithWindowsDriveLetterList (cs.drop s.ptr) = false := by
                      rw [hdrop]; exact Bool.eq_false_iff.mpr hwd
                    cases hbpath : b.path
                    · simp_all [u1, uBase]
                    · rename_i segs
                      cases segs with
                      | nil => simp_all [u1, uBase]
                      | cons p0 _ =>
                          by_cases hnw : isNormalizedWindowsDriveLetter p0.val <;>
                            simp_all [u1, uBase]
              · let s' : URLMachineState := { s with state := .path }
                have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                  simp [urlStepClean, hst, stepFileSlashClean, h0, s']; split <;> simp_all
                rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
                rw [hdrop]
                simp only [phaseFileSlash, s', hbuf]
                split <;> try simp_all

private theorem loop_file (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .file)
    (hbuf : s.buffer = []) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      phaseFile hostFn uts enc base s.url s.errors (cs.drop s.ptr) := by
  let u1 := { s.url with scheme := asciiFile, host := some .empty }
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      cases base with
      | none =>
          let s' : URLMachineState := { s with url := u1, state := .path }
          have hstep : urlStepClean hostFn uts enc cs none s = .next s' := by
            simp [urlStepClean, hst, stepFileClean, h0, s', u1]
          rw [loop_next hstep hptr, loop_path hostFn uts enc cs none s' hptr rfl]
          simp [hdrop, phaseFile, s', u1, hbuf]
      | some b =>
          by_cases hbf : b.scheme.val = "file"
          · let u2 := { u1 with host := b.host, path := b.path, query := b.query }
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .done u2 s.errors := by
              simp [urlStepClean, hst, stepFileClean, h0, hbf, u1, u2]
            rw [loop_done hstep]
            simp [hdrop, phaseFile, hbf, u1, u2]
          · let s' : URLMachineState := { s with url := u1, state := .path }
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
              simp [urlStepClean, hst, stepFileClean, h0, hbf, s', u1]
            rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
            simp [hdrop, phaseFile, hbf, s', u1, hbuf]
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        let s' : URLMachineState := { s with url := u1, state := .fileSlash, ptr := s.ptr + 1 }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepFileClean, h0, s', u1]
        rw [loop_next hstep (by omega), loop_fileSlash hostFn uts enc cs base s' (by omega) rfl hbuf]
        simp [hdrop, phaseFile, s', u1]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          let errs' := s.errors ++ [.invalidReverseSolidus]
          let s' : URLMachineState := { s with url := u1, state := .fileSlash, ptr := s.ptr + 1, errors := errs' }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepFileClean, h0, s', u1, errs']
          rw [loop_next hstep (by omega), loop_fileSlash hostFn uts enc cs base s' (by omega) rfl hbuf]
          simp [hdrop, phaseFile, s', u1, errs']
        · cases base with
          | none =>
              let s' : URLMachineState := { s with url := u1, state := .path }
              have hstep : urlStepClean hostFn uts enc cs none s = .next s' := by
                simp [urlStepClean, hst, stepFileClean, h0, s', u1]; split <;> simp_all
              rw [loop_next hstep hptr, loop_path hostFn uts enc cs none s' hptr rfl]
              rw [hdrop]
              simp [phaseFile, hsl, hbsl, s', u1, hbuf]
          | some b =>
              by_cases hbf : b.scheme.val = "file"
              · let u2 := { u1 with host := b.host, path := b.path, query := b.query }
                by_cases hq : ch = '?'
                · subst hq
                  let uq := { u2 with query := some Infra.ASCIIString.empty }
                  let s' : URLMachineState := { s with url := uq, state := .query, ptr := s.ptr + 1 }
                  have hsptr : s'.ptr = s.ptr + 1 := rfl
                  have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                    simp [urlStepClean, hst, stepFileClean, h0, hbf, s', u1, u2, uq]
                  rw [loop_next hstep (by omega), loop_query hostFn uts enc cs (some b) s' (by omega) rfl]
                  simp [hdrop, phaseFile, phaseQuery, hbf, s', u1, u2, uq, hbuf]
                · by_cases hhash : ch = '#'
                  · subst hhash
                    let uf := { u2 with fragment := some Infra.ASCIIString.empty }
                    let s' : URLMachineState := { s with url := uf, state := .fragment, ptr := s.ptr + 1 }
                    have hsptr : s'.ptr = s.ptr + 1 := rfl
                    have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                      simp [urlStepClean, hst, stepFileClean, h0, hbf, s', u1, u2, uf]
                    rw [loop_next hstep (by omega),
                      loop_fragment hostFn uts enc cs (some b) s' (by omega) rfl ⟨Infra.ASCIIString.empty, rfl⟩]
                    simp [hdrop, phaseFile, hbf, s', u1, u2, uf]
                  · let u3 := { u2 with query := none }
                    by_cases hwdl : startsWithWindowsDriveLetterList (cs.drop s.ptr)
                    · let up := { u3 with path := .list [] }
                      let errs' := s.errors ++ [.fileInvalidWindowsDriveLetter]
                      let s' : URLMachineState := { s with url := up, state := .path, errors := errs' }
                      have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                        simp [urlStepClean, hst, stepFileClean, h0, hsl, hbsl, hbf, hwdl, s', u1, u2, u3, up, errs']
                      rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
                      have hwdl' : startsWithWindowsDriveLetterList (ch :: cs.drop (s.ptr + 1)) = true := by
                        rw [← hdrop]; exact hwdl
                      rw [hdrop]
                      simp [phaseFile, hsl, hbsl, hq, hhash, hbf, hwdl', s', u1, u2, u3, up, errs', hbuf]
                    · have hwdlf : startsWithWindowsDriveLetterList (cs.drop s.ptr) = false := Bool.eq_false_iff.mpr hwdl
                      let s' : URLMachineState := { s with url := shortenPathModel u3, state := .path }
                      have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                        simp [urlStepClean, hst, stepFileClean, h0, hsl, hbsl, hbf, hwdlf, s', u1, u2, u3]
                      rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
                      have hwdlf' : startsWithWindowsDriveLetterList (ch :: cs.drop (s.ptr + 1)) = false := by
                        rw [← hdrop]; exact hwdlf
                      rw [hdrop]
                      simp [phaseFile, hsl, hbsl, hq, hhash, hbf, hwdlf', s', u1, u2, u3, hbuf]
              · let s' : URLMachineState := { s with url := u1, state := .path }
                have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                  simp [urlStepClean, hst, stepFileClean, h0, hbf, s', u1]; split <;> simp_all
                rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
                rw [hdrop]
                simp [phaseFile, hsl, hbsl, hbf, s', u1, hbuf]

private theorem loop_relativeSlash (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (b : URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .relativeSlash)
    (hbr : s.insideBrackets = false) (hat : s.atSignSeen = false)
    (hpwd : s.passwordTokenSeen = false) (hbuf : s.buffer = []) :
    basicURLParserLoop hostFn uts enc cs (some b) s hptr =
      phaseRelativeSlash hostFn uts enc b s.url s.errors (cs.drop s.ptr) := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      let u1 := { s.url with username := b.username, password := b.password, host := b.host, port := b.port }
      let s' : URLMachineState := { s with url := u1, state := .path }
      have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
        simp [urlStepClean, hst, stepRelativeSlashClean, h0, s', u1]
      rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
      simp [hdrop, phaseRelativeSlash, s', u1, hbuf]
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        by_cases hsp : s.url.isSpecial
        · let s' : URLMachineState := { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 1 }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
            simp [urlStepClean, hst, stepRelativeSlashClean, h0, hsp, s']
          rw [loop_next hstep (by omega),
            loop_ignoreSlashesAuthority hostFn uts enc cs (some b) s' (by omega) rfl hbr hat hpwd hbuf]
          simp [hdrop, phaseRelativeSlash, hsp, s']
        · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
          let s' : URLMachineState := { s with state := .authority, ptr := s.ptr + 1 }
          have hsptr : s'.ptr = s.ptr + 1 := rfl
          have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
            simp [urlStepClean, hst, stepRelativeSlashClean, h0, hspf, s']
          rw [loop_next hstep (by omega),
            loop_authority hostFn uts enc cs (some b) s' (by omega) rfl hbr (by simp [s', hbuf])
              (by simp [s', hbuf]) (fun _ hmem => by simp [s', hbuf] at hmem)]
          simp [hdrop, phaseRelativeSlash, hspf, phaseAuthority_eq_withState, s', hat, hpwd, hbuf]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          by_cases hsp : s.url.isSpecial
          · let errs' := s.errors ++ [.invalidReverseSolidus]
            let s' : URLMachineState := { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 1, errors := errs' }
            have hsptr : s'.ptr = s.ptr + 1 := rfl
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
              simp [urlStepClean, hst, stepRelativeSlashClean, h0, hsp, s', errs']
            rw [loop_next hstep (by omega),
              loop_ignoreSlashesAuthority hostFn uts enc cs (some b) s' (by omega) rfl hbr hat hpwd hbuf]
            simp [hdrop, phaseRelativeSlash, hsp, s', errs']
          · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
            let u1 := { s.url with username := b.username, password := b.password, host := b.host, port := b.port }
            let s' : URLMachineState := { s with url := u1, state := .path }
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
              simp [urlStepClean, hst, stepRelativeSlashClean, h0, hspf, s', u1]
            rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
            rw [hdrop]
            simp [phaseRelativeSlash, hspf, s', u1, hbuf]
        · let u1 := { s.url with username := b.username, password := b.password, host := b.host, port := b.port }
          let s' : URLMachineState := { s with url := u1, state := .path }
          have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
            simp [urlStepClean, hst, stepRelativeSlashClean, h0, s', u1]; split <;> simp_all
          rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
          rw [hdrop]
          simp [phaseRelativeSlash, hsl, hbsl, s', u1, hbuf]

private theorem loop_relative (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (b : URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .relative)
    (hbr : s.insideBrackets = false) (hat : s.atSignSeen = false)
    (hpwd : s.passwordTokenSeen = false) (hbuf : s.buffer = []) :
    basicURLParserLoop hostFn uts enc cs (some b) s hptr =
      phaseRelative hostFn uts enc b s.url s.errors (cs.drop s.ptr) := by
  let u1 := { s.url with scheme := b.scheme }
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      let u2 := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := b.query }
      have hstep : urlStepClean hostFn uts enc cs (some b) s = .done u2 s.errors := by
        simp [urlStepClean, hst, stepRelativeClean, h0, u1, u2]
      rw [loop_done hstep]
      simp [hdrop, phaseRelative, u1, u2]
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        let s' : URLMachineState := { s with url := u1, state := .relativeSlash, ptr := s.ptr + 1 }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
          simp [urlStepClean, hst, stepRelativeClean, h0, s', u1]
        rw [loop_next hstep (by omega),
          loop_relativeSlash hostFn uts enc cs b s' (by omega) rfl hbr hat hpwd hbuf]
        simp [hdrop, phaseRelative, s', u1]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          by_cases hsp : u1.isSpecial
          · let errs' := s.errors ++ [.invalidReverseSolidus]
            let s' : URLMachineState := { s with url := u1, state := .relativeSlash, ptr := s.ptr + 1, errors := errs' }
            have hsptr : s'.ptr = s.ptr + 1 := rfl
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
              simp [urlStepClean, hst, stepRelativeClean, h0, hsp, s', u1, errs']
            rw [loop_next hstep (by omega),
              loop_relativeSlash hostFn uts enc cs b s' (by omega) rfl hbr hat hpwd hbuf]
            simp [hdrop, phaseRelative, hsp, s', u1, errs']
          · have hspf : u1.isSpecial = false := Bool.eq_false_iff.mpr hsp
            let u2 := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := none }
            let s' : URLMachineState := { s with url := shortenPathModel u2, state := .path }
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
              simp [urlStepClean, hst, stepRelativeClean, h0, hspf, s', u1, u2]
            rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
            rw [hdrop]
            simp [phaseRelative, hspf, s', u1, u2, hbuf]
        · by_cases hq : ch = '?'
          · subst hq
            let u2 := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := some Infra.ASCIIString.empty }
            let s' : URLMachineState := { s with url := u2, state := .query, ptr := s.ptr + 1 }
            have hsptr : s'.ptr = s.ptr + 1 := rfl
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
              simp [urlStepClean, hst, stepRelativeClean, h0, s', u1, u2]
            rw [loop_next hstep (by omega), loop_query hostFn uts enc cs (some b) s' (by omega) rfl]
            simp [hdrop, phaseRelative, phaseQuery, s', u1, u2, hbuf]
          · by_cases hhash : ch = '#'
            · subst hhash
              let u2 := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := b.query, fragment := some Infra.ASCIIString.empty }
              let s' : URLMachineState := { s with url := u2, state := .fragment, ptr := s.ptr + 1 }
              have hsptr : s'.ptr = s.ptr + 1 := rfl
              have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                simp [urlStepClean, hst, stepRelativeClean, h0, s', u1, u2]
              rw [loop_next hstep (by omega),
                loop_fragment hostFn uts enc cs (some b) s' (by omega) rfl ⟨Infra.ASCIIString.empty, rfl⟩]
              simp [hdrop, phaseRelative, s', u1, u2]
            · let u2 := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := none }
              let s' : URLMachineState := { s with url := shortenPathModel u2, state := .path }
              have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                simp [urlStepClean, hst, stepRelativeClean, h0, s', u1, u2]
              rw [loop_next hstep hptr, loop_path hostFn uts enc cs (some b) s' hptr rfl]
              rw [hdrop]
              simp [phaseRelative, s', u1, u2, hbuf]

private theorem loop_specialRelativeOrAuthority (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (b : URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .specialRelativeOrAuthority)
    (hbr : s.insideBrackets = false) (hat : s.atSignSeen = false)
    (hpwd : s.passwordTokenSeen = false) (hbuf : s.buffer = []) :
    basicURLParserLoop hostFn uts enc cs (some b) s hptr =
      match cs.drop s.ptr with
      | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority hostFn uts enc s.url s.errors rest
      | tail =>
          phaseRelative hostFn uts enc b s.url
            (s.errors ++ [.specialSchemeMissingFollowingSolidus]) tail := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      let errs' := s.errors ++ [.specialSchemeMissingFollowingSolidus]
      let s' : URLMachineState := { s with state := .relative, errors := errs' }
      have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
        simp [urlStepClean, hst, stepSpecialRelativeOrAuthorityClean, h0, s', errs']
      rw [loop_next hstep hptr, loop_relative hostFn uts enc cs b s' hptr rfl hbr hat hpwd hbuf]
      simp [hdrop, s', errs']
  | some c0 =>
      have hlt0 : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop0 := drop_succ_eq h0
      cases h1 : cs[s.ptr + 1]? with
      | none =>
          have hge1 : cs.length ≤ s.ptr + 1 := List.getElem?_eq_none_iff.mp h1
          have hdrop1 : cs.drop (s.ptr + 1) = [] := List.drop_of_length_le hge1
          let errs' := s.errors ++ [.specialSchemeMissingFollowingSolidus]
          let s' : URLMachineState := { s with state := .relative, errors := errs' }
          have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
            simp [urlStepClean, hst, stepSpecialRelativeOrAuthorityClean, h0, h1, s', errs']
          rw [loop_next hstep hptr, loop_relative hostFn uts enc cs b s' hptr rfl hbr hat hpwd hbuf]
          simp [hdrop0, hdrop1, s', errs']
      | some c1 =>
          have hlt1 : s.ptr + 1 < cs.length := (List.getElem?_eq_some_iff.mp h1).1
          have hdrop1 := drop_succ_eq h1
          by_cases hc : c0 = '/' ∧ c1 = '/'
          · rcases hc with ⟨rfl, rfl⟩
            let s' : URLMachineState := { s with state := .specialAuthorityIgnoreSlashes, ptr := s.ptr + 2 }
            have hsptr : s'.ptr = s.ptr + 2 := rfl
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
              simp [urlStepClean, hst, stepSpecialRelativeOrAuthorityClean, h0, h1, s']
            rw [loop_next hstep (by omega),
              loop_ignoreSlashesAuthority hostFn uts enc cs (some b) s' (by omega) rfl hbr hat hpwd hbuf]
            have hdrop01 : cs.drop s.ptr = '/' :: '/' :: cs.drop (s.ptr + 2) := by
              rw [hdrop0, hdrop1]
            simp [hdrop01, s']
          · have hneq : ¬(c0 = '/' ∧ c1 = '/') := hc
            let errs' := s.errors ++ [.specialSchemeMissingFollowingSolidus]
            let s' : URLMachineState := { s with state := .relative, errors := errs' }
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
              simp [urlStepClean, hst, stepSpecialRelativeOrAuthorityClean, h0, h1, s', errs']
              intro hc0 hc1; exact hc ⟨hc0, hc1⟩
            rw [loop_next hstep hptr, loop_relative hostFn uts enc cs b s' hptr rfl hbr hat hpwd hbuf]
            have hdrop01 : cs.drop s.ptr = c0 :: c1 :: cs.drop (s.ptr + 2) := by
              rw [hdrop0, hdrop1]
            rw [hdrop01]
            by_cases hc0 : c0 = '/'
            · subst hc0
              have hc1 : c1 ≠ '/' := fun h => hneq ⟨rfl, h⟩
              simp [hc1, s', errs']
            · simp [hc0, s', errs']

private theorem loop_pathOrAuthority (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .pathOrAuthority)
    (hbr : s.insideBrackets = false) (hat : s.atSignSeen = false)
    (hpwd : s.passwordTokenSeen = false) (hbuf : s.buffer = []) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      match cs.drop s.ptr with
      | '/' :: rest => phaseAuthority hostFn uts enc s.url s.errors rest
      | tail => phasePath enc s.url s.errors [] tail := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      let s' : URLMachineState := { s with state := .path }
      have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
        simp [urlStepClean, hst, stepPathOrAuthorityClean, h0, s']
      rw [loop_next hstep hptr, loop_path hostFn uts enc cs base s' hptr rfl]
      simp [hdrop, s', hbuf]
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        let s' : URLMachineState := { s with state := .authority, ptr := s.ptr + 1 }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepPathOrAuthorityClean, h0, s']
        rw [loop_next hstep (by omega),
          loop_authority hostFn uts enc cs base s' (by omega) rfl hbr (by simp [s', hbuf])
            (by simp [s', hbuf]) (fun _ hmem => by simp [s', hbuf] at hmem)]
        simp [hdrop, phaseAuthority_eq_withState, s', hat, hpwd, hbuf]
      · let s' : URLMachineState := { s with state := .path }
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepPathOrAuthorityClean, h0, hsl, s']
        rw [loop_next hstep hptr, loop_path hostFn uts enc cs base s' hptr rfl]
        rw [hdrop]
        simp [hsl, s', hbuf]

private theorem loop_noScheme (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .noScheme)
    (hurl : s.url = {}) (hbr : s.insideBrackets = false) (hat : s.atSignSeen = false)
    (hpwd : s.passwordTokenSeen = false) (hbuf : s.buffer = []) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      phaseNoScheme hostFn uts enc base s.errors (cs.drop s.ptr) := by
  cases base with
  | none =>
      have hstep : urlStepClean hostFn uts enc cs none s = .fail (s.errors ++ [.missingSchemeNonRelativeURL]) := by
        simp [urlStepClean, hst, stepNoSchemeClean]
      rw [loop_fail hstep]
      simp [phaseNoScheme]
  | some b =>
      by_cases hop : b.opaquePath
      · cases h0 : cs[s.ptr]? with
        | none =>
            have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
            have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
            have hstep : urlStepClean hostFn uts enc cs (some b) s = .fail (s.errors ++ [.missingSchemeNonRelativeURL]) := by
              simp [urlStepClean, hst, stepNoSchemeClean, hop, h0]
            rw [loop_fail hstep]
            simp [hdrop, phaseNoScheme, hop]
        | some ch =>
            have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
            have hdrop := drop_succ_eq h0
            by_cases hhash : ch = '#'
            · subst hhash
              let u' : URLRecord := { scheme := b.scheme, path := b.path, query := b.query, fragment := some Infra.ASCIIString.empty }
              let s' : URLMachineState := { s with url := u', state := .fragment, ptr := s.ptr + 1 }
              have hsptr : s'.ptr = s.ptr + 1 := rfl
              have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                simp [urlStepClean, hst, stepNoSchemeClean, hop, h0, hurl, s', u']
              rw [loop_next hstep (by omega),
                loop_fragment hostFn uts enc cs (some b) s' (by omega) rfl ⟨Infra.ASCIIString.empty, rfl⟩]
              simp [hdrop, phaseNoScheme, hop, s', u']
            · have hstep : urlStepClean hostFn uts enc cs (some b) s = .fail (s.errors ++ [.missingSchemeNonRelativeURL]) := by
                simp [urlStepClean, hst, stepNoSchemeClean, hop, h0]; split <;> simp_all
              rw [loop_fail hstep]
              rw [hdrop]
              simp [phaseNoScheme, hop, hhash]
      · by_cases hbf : b.scheme.val = "file"
        · let s' : URLMachineState := { s with state := .file }
          have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
            simp [urlStepClean, hst, stepNoSchemeClean, hop, hbf, s']
          rw [loop_next hstep hptr, loop_file hostFn uts enc cs (some b) s' hptr rfl hbuf]
          simp [phaseNoScheme, hop, hbf, s', hurl]
        · let s' : URLMachineState := { s with state := .relative }
          have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
            simp [urlStepClean, hst, stepNoSchemeClean, hop, hbf, s']
          rw [loop_next hstep hptr, loop_relative hostFn uts enc cs b s' hptr rfl hbr hat hpwd hbuf]
          simp [phaseNoScheme, hop, hbf, s', hurl]

private def phaseAfterScheme (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (base : Option URLRecord) (errs : List ValidationError)
    (schemeStr : String) (afterColon : List Char) : ParseOutcome URLRecord :=
  let schemeASCII := toASCIIStringOrEmpty schemeStr
  let u1 : URLRecord := { scheme := schemeASCII }
  if schemeASCII.val == "file" then
    let errs1 :=
      if afterColon.take 2 == ['/', '/'] then errs
      else errs ++ [.specialSchemeMissingFollowingSolidus]
    phaseFile hostFn uts enc base u1 errs1 afterColon
  else if u1.isSpecial then
    match base with
    | some b =>
        if b.scheme == schemeASCII then
          match afterColon with
          | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority hostFn uts enc u1 errs rest
          | _ =>
              phaseRelative hostFn uts enc b u1
                (errs ++ [.specialSchemeMissingFollowingSolidus]) afterColon
        else
          match afterColon with
          | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority hostFn uts enc u1 errs rest
          | _ =>
              phaseIgnoreSlashesAuthority hostFn uts enc u1
                (errs ++ [.specialSchemeMissingFollowingSolidus]) afterColon
    | none =>
        match afterColon with
        | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority hostFn uts enc u1 errs rest
        | _ =>
            phaseIgnoreSlashesAuthority hostFn uts enc u1
              (errs ++ [.specialSchemeMissingFollowingSolidus]) afterColon
  else
    match afterColon with
    | '/' :: '/' :: rest => phaseAuthority hostFn uts enc u1 errs rest
    | '/' :: rest => phasePath enc u1 errs [] rest
    | _ => phaseOpaquePath enc { u1 with path := .opaque Infra.ASCIIString.empty } errs afterColon

private theorem take2_eq_slashes_iff (cs : List Char) (k : Nat) :
    ((cs.drop k).take 2 == ['/', '/']) = (cs[k]? == some '/' && cs[k + 1]? == some '/') := by
  cases hk0 : cs[k]? with
  | none =>
      have hge : cs.length ≤ k := List.getElem?_eq_none_iff.mp hk0
      simp [List.drop_of_length_le hge]
  | some c0 =>
      have hdrop0 := drop_succ_eq hk0
      cases hk1 : cs[k + 1]? with
      | none =>
          have hge1 : cs.length ≤ k + 1 := List.getElem?_eq_none_iff.mp hk1
          have hdrop1 : cs.drop (k + 1) = [] := List.drop_of_length_le hge1
          simp [hdrop0, hdrop1]
      | some c1 =>
          have hdrop1 := drop_succ_eq hk1
          rw [hdrop0, hdrop1]
          simp only [List.take_succ_cons, List.take_zero]
          by_cases h0 : c0 = '/' <;> by_cases h1 : c1 = '/' <;> simp [h0, h1]

private theorem loop_scheme (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .scheme)
    (hurl : s.url = {}) (hbr : s.insideBrackets = false) (hat : s.atSignSeen = false)
    (hpwd : s.passwordTokenSeen = false) :
    basicURLParserLoop hostFn uts enc cs base s hptr =
      match splitFirstChar (fun c => !isSchemeContChar c) (cs.drop s.ptr) with
      | (tail, some (':', afterColon)) =>
          let schemeStr := String.ofList (s.buffer ++ tail.map asciiLowerChar)
          phaseAfterScheme hostFn uts enc base s.errors schemeStr afterColon
      | _ => phaseNoScheme hostFn uts enc base s.errors cs := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hge : cs.length ≤ s.ptr := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop s.ptr = [] := List.drop_of_length_le hge
      let s' : URLMachineState := { s with buffer := [], state := .noScheme, ptr := 0 }
      have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
        simp [urlStepClean, hst, stepSchemeClean, h0, s']
      rw [loop_next hstep (Nat.zero_le _),
        loop_noScheme hostFn uts enc cs base s' (Nat.zero_le _) rfl hurl hbr hat hpwd rfl]
      simp [hdrop, Bikeshed2Lean.splitFirst, s']
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      have hdrop := drop_succ_eq h0
      by_cases hcont : isSchemeContChar ch
      · have hcont_step : (isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.') = true := hcont
        let s' : URLMachineState := { s with buffer := s.buffer ++ [asciiLowerChar ch], ptr := s.ptr + 1 }
        have hsptr : s'.ptr = s.ptr + 1 := rfl
        have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
          simp [urlStepClean, hst, stepSchemeClean, h0, hcont_step, s']
        rw [loop_next hstep (by omega)]
        have ih := loop_scheme hostFn uts enc cs base s' (by omega) hst hurl hbr hat hpwd
        rw [ih, hdrop]
        simp only [splitFirstChar, Bikeshed2Lean.splitFirst, hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases Bikeshed2Lean.splitFirst (fun c => !isSchemeContChar c) (cs.drop (s.ptr + 1)) with
        | mk tail tail? =>
            cases tail? with
            | none => rfl
            | some p =>
                rcases p with ⟨d, rest⟩
                by_cases hcol : d = ':' <;> simp [hcol, s', List.append_assoc]
      · have hnc : isSchemeContChar ch = false := Bool.eq_false_iff.mpr hcont
        have hnc_step : (isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.') = false := hnc
        by_cases hcol : ch = ':'
        · subst hcol
          have hcol_alnum : isASCIIAlnum ':' = false := rfl
          rw [hdrop]
          simp only [Bikeshed2Lean.splitFirst, show isSchemeContChar ':' = false from rfl, Bool.not_false,
            ↓reduceIte, List.map_nil, List.append_nil, phaseAfterScheme]
          let schemeStr := toASCIIStringOrEmpty (String.ofList s.buffer)
          let u1 : URLRecord := { scheme := schemeStr }
          by_cases hfile : schemeStr.val = "file"
          · let hasSlashes := cs[s.ptr + 1]? == some '/' && cs[s.ptr + 2]? == some '/'
            let errs1 := if hasSlashes then s.errors else s.errors ++ [.specialSchemeMissingFollowingSolidus]
            let s' : URLMachineState := { s with url := u1, buffer := [], state := .file, ptr := s.ptr + 1, errors := errs1 }
            have hsptr : s'.ptr = s.ptr + 1 := rfl
            have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
              simp [urlStepClean, hst, stepSchemeClean, h0, hcol_alnum, hurl, hfile, s', u1, schemeStr, hasSlashes, errs1]
            rw [loop_next hstep (by omega), loop_file hostFn uts enc cs base s' (by omega) rfl rfl]
            have htk := take2_eq_slashes_iff cs (s.ptr + 1)
            have hadd : s.ptr + 1 + 1 = s.ptr + 2 := by omega
            rw [hadd] at htk
            simp [hfile, htk, s', u1, schemeStr, hasSlashes, errs1]
          · by_cases hsp : u1.isSpecial
            · cases base with
              | none =>
                  let s' : URLMachineState := { s with url := u1, buffer := [], state := .specialAuthoritySlashes, ptr := s.ptr + 1 }
                  have hsptr : s'.ptr = s.ptr + 1 := rfl
                  have hstep : urlStepClean hostFn uts enc cs none s = .next s' := by
                    simp [urlStepClean, hst, stepSchemeClean, h0, hcol_alnum, hurl, hfile, hsp, s', u1, schemeStr]
                  rw [loop_next hstep (by omega),
                    loop_specialAuthoritySlashes hostFn uts enc cs none s' (by omega) rfl hbr hat hpwd rfl]
                  simp [hfile, hsp, s', u1, schemeStr]
                  cases cs.drop (s.ptr + 1) with
                  | nil => rfl
                  | cons a l =>
                      cases l with
                      | nil => simp
                      | cons b l2 =>
                          by_cases ha : a = '/'
                          · subst ha; by_cases hb : b = '/' <;> simp [hb]
                          · simp [ha]
              | some b =>
                  by_cases hbs : b.scheme = schemeStr
                  · let s' : URLMachineState := { s with url := u1, buffer := [], state := .specialRelativeOrAuthority, ptr := s.ptr + 1 }
                    have hsptr : s'.ptr = s.ptr + 1 := rfl
                    have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                      simp [urlStepClean, hst, stepSchemeClean, h0, hcol_alnum, hurl, hfile, hsp, hbs, s', u1, schemeStr]
                    rw [loop_next hstep (by omega),
                      loop_specialRelativeOrAuthority hostFn uts enc cs b s' (by omega) rfl hbr hat hpwd rfl]
                    simp [hfile, hsp, hbs, s', u1, schemeStr]
                    cases cs.drop (s.ptr + 1) with
                    | nil => rfl
                    | cons a l =>
                        cases l with
                        | nil => simp
                        | cons c l2 =>
                            by_cases ha : a = '/'
                            · subst ha; by_cases hc : c = '/' <;> simp [hc]
                            · simp [ha]
                  · let s' : URLMachineState := { s with url := u1, buffer := [], state := .specialAuthoritySlashes, ptr := s.ptr + 1 }
                    have hsptr : s'.ptr = s.ptr + 1 := rfl
                    have hstep : urlStepClean hostFn uts enc cs (some b) s = .next s' := by
                      simp [urlStepClean, hst, stepSchemeClean, h0, hcol_alnum, hurl, hfile, hsp, hbs, s', u1, schemeStr]
                    rw [loop_next hstep (by omega),
                      loop_specialAuthoritySlashes hostFn uts enc cs (some b) s' (by omega) rfl hbr hat hpwd rfl]
                    simp [hfile, hsp, hbs, s', u1, schemeStr]
                    cases cs.drop (s.ptr + 1) with
                    | nil => rfl
                    | cons a l =>
                        cases l with
                        | nil => simp
                        | cons c l2 =>
                            by_cases ha : a = '/'
                            · subst ha; by_cases hc : c = '/' <;> simp [hc]
                            · simp [ha]
            · have hspf : u1.isSpecial = false := Bool.eq_false_iff.mpr hsp
              cases h1 : cs[s.ptr + 1]? with
              | none =>
                  have hge1 : cs.length ≤ s.ptr + 1 := List.getElem?_eq_none_iff.mp h1
                  have hdrop1 : cs.drop (s.ptr + 1) = [] := List.drop_of_length_le hge1
                  let uo : URLRecord := { u1 with path := .opaque Infra.ASCIIString.empty }
                  let s' : URLMachineState := { s with url := uo, buffer := [], state := .opaquePath, ptr := s.ptr + 1 }
                  have hsptr : s'.ptr = s.ptr + 1 := rfl
                  have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
                    simp [urlStepClean, hst, stepSchemeClean, h0, hcol_alnum, h1, hurl, hfile, hspf, s', uo, u1, schemeStr]
                  rw [loop_next hstep (by omega),
                    loop_opaquePath hostFn uts enc cs base s' (by omega) rfl rfl ⟨Infra.ASCIIString.empty, rfl⟩]
                  simp [hdrop1, hfile, hspf, s', uo, u1, schemeStr]
              | some c1 =>
                  have hlt1 : s.ptr + 1 < cs.length := (List.getElem?_eq_some_iff.mp h1).1
                  have hdrop1 := drop_succ_eq h1
                  by_cases hc1 : c1 = '/'
                  · subst hc1
                    let s' : URLMachineState := { s with url := u1, buffer := [], state := .pathOrAuthority, ptr := s.ptr + 2 }
                    have hsptr : s'.ptr = s.ptr + 2 := rfl
                    have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
                      simp [urlStepClean, hst, stepSchemeClean, h0, hcol_alnum, h1, hurl, hfile, hspf, s', u1, schemeStr]
                    rw [loop_next hstep (by omega),
                      loop_pathOrAuthority hostFn uts enc cs base s' (by omega) rfl hbr hat hpwd rfl]
                    rw [hdrop1]
                    simp [hfile, hspf, s', u1, schemeStr]
                    cases cs.drop (s.ptr + 2) with
                    | nil => rfl
                    | cons a l => by_cases ha : a = '/' <;> simp [ha]
                  · let uo : URLRecord := { u1 with path := .opaque Infra.ASCIIString.empty }
                    let s' : URLMachineState := { s with url := uo, buffer := [], state := .opaquePath, ptr := s.ptr + 1 }
                    have hsptr : s'.ptr = s.ptr + 1 := rfl
                    have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
                      simp [urlStepClean, hst, stepSchemeClean, h0, hcol_alnum, h1, hc1, hurl, hfile, hspf, s', uo, u1, schemeStr]
                    rw [loop_next hstep (by omega),
                      loop_opaquePath hostFn uts enc cs base s' (by omega) rfl rfl ⟨Infra.ASCIIString.empty, rfl⟩]
                    rw [hdrop1]
                    simp [hfile, hspf, hc1, s', uo, u1, schemeStr]
        · let s' : URLMachineState := { s with buffer := [], state := .noScheme, ptr := 0 }
          have hstep : urlStepClean hostFn uts enc cs base s = .next s' := by
            simp [urlStepClean, hst, stepSchemeClean, h0, hnc_step, hcol, s']
          rw [loop_next hstep (Nat.zero_le _),
            loop_noScheme hostFn uts enc cs base s' (Nat.zero_le _) rfl hurl hbr hat hpwd rfl]
          rw [hdrop]
          simp [Bikeshed2Lean.splitFirst, hnc, hcol, s']
termination_by cs.length - s.ptr

private theorem phasedParserWith_eq_afterScheme (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (input : String) (base : Option URLRecord) :
    phasedParserWith hostFn uts enc input base =
      let (cs, preErrs) := preprocessInputList input.toList
      match scanSchemePrefixList cs with
      | none => phaseNoScheme hostFn uts enc base preErrs cs
      | some (schemeStr, afterColon) =>
          phaseAfterScheme hostFn uts enc base preErrs schemeStr afterColon := by
  rfl

/-- Exact behavioral equivalence (URL record + validation errors) between the 20-state
    `basicURLParserWith` machine and the 5-phase `phasedParserWith`. -/
theorem basicURLParserWith_eq_phasedParserWith (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host)
    (uts : UTS46Oracle) (enc : QueryEncoder) (input : String) (base : Option URLRecord := none) :
    basicURLParserWith hostFn uts enc input base = phasedParserWith hostFn uts enc input base := by
  unfold basicURLParserWith
  rw [phasedParserWith_eq_afterScheme]
  cases hpre : preprocessInputList input.toList with
  | mk cs preErrs =>
      dsimp only
      let init : URLMachineState := {
        url := {}, state := .schemeStart, buffer := [],
        atSignSeen := false, insideBrackets := false, passwordTokenSeen := false,
        ptr := 0, errors := preErrs
      }
      cases hcs : cs with
      | nil =>
          let s' : URLMachineState := { init with state := .noScheme }
          have hstep : urlStepClean hostFn uts enc [] base init = .next s' := by
            simp [urlStepClean, init, stepSchemeStartClean, s']
          rw [loop_next hstep (Nat.zero_le _),
            loop_noScheme hostFn uts enc [] base s' (Nat.zero_le _) rfl rfl rfl rfl rfl rfl]
          simp [scanSchemePrefixList, s', init]
      | cons c0 rest =>
          have hdrop1 : (c0 :: rest).drop 1 = rest := rfl
          by_cases ha : isASCIIAlpha c0
          · let s' : URLMachineState := { init with buffer := [asciiLowerChar c0], state := .scheme, ptr := 1 }
            have hsptr : s'.ptr = 1 := rfl
            have hptr' : s'.ptr ≤ (c0 :: rest).length := by simp [hsptr]
            have hstep : urlStepClean hostFn uts enc (c0 :: rest) base init = .next s' := by
              simp [urlStepClean, init, stepSchemeStartClean, ha, s']
            rw [loop_next hstep hptr',
              loop_scheme hostFn uts enc (c0 :: rest) base s' hptr' rfl rfl rfl rfl rfl]
            simp only [scanSchemePrefixList, ha, ↓reduceIte, s', hdrop1]
            cases splitFirstChar (fun c => !isSchemeContChar c) rest with
            | mk tail tail? =>
                cases tail? with
                | none => simp [init]
                | some p =>
                    rcases p with ⟨d, afterColon⟩
                    by_cases hcol : d = ':' <;> simp [hcol, List.map_cons, init]
          · let s' : URLMachineState := { init with state := .noScheme }
            have hstep : urlStepClean hostFn uts enc (c0 :: rest) base init = .next s' := by
              simp [urlStepClean, init, stepSchemeStartClean, ha, s']
            rw [loop_next hstep (Nat.zero_le _),
              loop_noScheme hostFn uts enc (c0 :: rest) base s' (Nat.zero_le _) rfl rfl rfl rfl rfl rfl]
            simp [scanSchemePrefixList, ha, s', init]

theorem basicURLParser_patched_eq_phasedParser (uts : UTS46Oracle) (enc : QueryEncoder)
    (input : String) (base : Option URLRecord := none) :
    basicURLParser_patched uts enc input base = phasedParser_patched uts enc input base :=
  basicURLParserWith_eq_phasedParserWith hostParser_patched uts enc input base

/-! ## Preprocessing Characterizations -/

private theorem dropWhileChar_of_head_false (p : Char → Bool) (cs : List Char)
    (hhead : ∀ h, cs.head? = some h → p h = false) :
    Bikeshed2Lean.dropWhile p cs = cs := by
  cases cs with
  | nil => rfl
  | cons x xs =>
      simp [Bikeshed2Lean.dropWhile, hhead x rfl]

private theorem dropWhileEndChar_of_getLast_false (p : Char → Bool) (cs : List Char)
    (hlast : ∀ t, cs.getLast? = some t → p t = false) :
    Bikeshed2Lean.dropWhileEnd p cs = cs := by
  unfold Bikeshed2Lean.dropWhileEnd
  have hr := dropWhileChar_of_head_false p cs.reverse (fun t ht => by
    rw [List.head?_reverse] at ht
    exact hlast t ht)
  rw [hr, List.reverse_reverse]

private theorem stripTabNLList_of_no_tabnl (cs : List Char)
    (h : ∀ c ∈ cs, isASCIITabOrNewline c = false) :
    stripTabNLList cs = cs := by
  unfold stripTabNLList
  induction cs with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x (by simp)
      have hxs : ∀ c ∈ xs, isASCIITabOrNewline c = false := fun c hc => h c (by simp [hc])
      simp [hx, ih hxs]

theorem preprocessInputList_errors_nil_iff (cs : List Char) :
    (preprocessInputList cs).2 = [] ↔
      (∀ h t, cs.head? = some h → cs.getLast? = some t → isC0OrSpace h = false ∧ isC0OrSpace t = false) ∧
      (∀ c ∈ cs, isASCIITabOrNewline c = false) := by
  unfold preprocessInputList hasLeadingOrTrailing Bikeshed2Lean.hasLeadingOrTrailing
  dsimp only
  cases hh : cs.head? with
  | none =>
      have hnil : cs = [] := List.head?_eq_none_iff.mp hh
      subst hnil
      simp [trimC0SpaceList, Bikeshed2Lean.trimList, Bikeshed2Lean.dropWhileEnd, Bikeshed2Lean.dropWhile]
  | some h =>
      cases ht : cs.getLast? with
      | none =>
          have hnil : cs = [] := List.getLast?_eq_none_iff.mp ht
          subst hnil
          simp at hh
      | some t =>
          dsimp only
          have htrim_sub : ∀ c ∈ trimC0SpaceList cs, c ∈ cs := by
            intro c hc
            unfold trimC0SpaceList trimList Bikeshed2Lean.trimList Bikeshed2Lean.dropWhileEnd at hc
            have h1 := List.mem_reverse.mp hc
            have hdrop_mem : ∀ (p : Char → Bool) (xs : List Char) (x : Char), x ∈ dropWhileChar p xs → x ∈ xs := by
              intro p xs x hx
              induction xs with
              | nil => simp [Bikeshed2Lean.dropWhile] at hx
              | cons y ys ih =>
                  simp only [Bikeshed2Lean.dropWhile] at hx
                  split at hx
                  · simp [ih hx]
                  · exact hx
            exact hdrop_mem isC0OrSpace cs c (List.mem_reverse.mp (hdrop_mem isC0OrSpace _ c h1))
          constructor
          · intro herr
            by_cases hedge_b : isC0OrSpace h || isC0OrSpace t
            · by_cases htab_b : (trimC0SpaceList cs).any isASCIITabOrNewline <;> simp [hedge_b, htab_b] at herr
            · by_cases htab_b : (trimC0SpaceList cs).any isASCIITabOrNewline
              · simp [hedge_b, htab_b] at herr
              · have hedge_f : (isC0OrSpace h || isC0OrSpace t) = false := Bool.eq_false_iff.mpr hedge_b
                have htab_f : (trimC0SpaceList cs).any isASCIITabOrNewline = false := Bool.eq_false_iff.mpr htab_b
                have hh_f : isC0OrSpace h = false := by cases hc : isC0OrSpace h <;> simp_all
                have ht_f : isC0OrSpace t = false := by cases hc : isC0OrSpace t <;> simp_all
                have htrim_eq : trimC0SpaceList cs = cs := by
                  unfold trimC0SpaceList trimList Bikeshed2Lean.trimList
                  rw [dropWhileChar_of_head_false _ _ (fun h' he => by simp_all),
                    dropWhileEndChar_of_getLast_false _ _ (fun t' te => by simp_all)]
                rw [htrim_eq] at htab_f
                refine ⟨fun _ _ _ _ => ⟨by simp_all, by simp_all⟩, fun c hc => ?_⟩
                cases htv : isASCIITabOrNewline c with
                | false => rfl
                | true =>
                    have hmem_true := List.any_eq_true.mpr ⟨c, hc, htv⟩
                    rw [hmem_true] at htab_f
                    cases htab_f
          · rintro ⟨hedge, hnotab⟩
            have ⟨hh_f, ht_f⟩ := hedge h t rfl rfl
            have h_or : (isC0OrSpace h || isC0OrSpace t) = false := by simp [hh_f, ht_f]
            have hany_f : (trimC0SpaceList cs).any isASCIITabOrNewline = false := by
              cases hany : (trimC0SpaceList cs).any isASCIITabOrNewline with
              | false => rfl
              | true =>
                  rcases List.any_eq_true.mp hany with ⟨c, hcm, hct⟩
                  have hcm' := htrim_sub c hcm
                  simp [hnotab c hcm'] at hct
            simp [h_or, hany_f]

theorem preprocessInputList_eq_of_errors_nil (cs : List Char)
    (h : (preprocessInputList cs).2 = []) :
    (preprocessInputList cs).1 = cs := by
  rcases (preprocessInputList_errors_nil_iff cs).mp h with ⟨hedge, hnotab⟩
  unfold preprocessInputList
  change stripTabNLList (trimC0SpaceList cs) = cs
  have htrim : trimC0SpaceList cs = cs := by
    cases hh : cs.head? with
    | none =>
        have hnil : cs = [] := List.head?_eq_none_iff.mp hh
        subst hnil; rfl
    | some h0 =>
        cases ht : cs.getLast? with
        | none =>
            have hnil : cs = [] := List.getLast?_eq_none_iff.mp ht
            subst hnil; rfl
        | some t0 =>
            have ⟨hhf, htf⟩ := hedge h0 t0 hh ht
            unfold trimC0SpaceList trimList Bikeshed2Lean.trimList
            rw [dropWhileChar_of_head_false _ _ (fun x hx => by simp_all),
              dropWhileEndChar_of_getLast_false _ _ (fun y hy => by simp_all)]
  rw [htrim]
  exact stripTabNLList_of_no_tabnl cs hnotab

end

end URL.Proofs
