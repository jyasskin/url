import URL.Types
import URL.Infra
import URL.Spec.Generated
import URL.UTS46
import URL.Proofs.InfraLemmas

/-!
# Big-Step Phased Decomposition of `basicURLParserFull` (`urlOverride = none`, `stateOverride = none`)

Decomposes `URL.Spec.Generated.basicURLParserFull` (with `urlOverride = none`, `stateOverride = none`,
and `encodingIsUTF8 = true`) into five algebraic slice-and-parse phases:
1. `preprocessInputList` (trimming C0/space & stripping tabs/newlines)
2. `scanSchemePrefixList` / `phaseAfterScheme` (scheme extraction vs relative / `#frag` / `file`)
3. `phaseAuthority` / `phaseHostPort` / `phaseFileHost` (authority userinfo `@`, host, `:port`)
4. `phasePathStart` / `phasePath` / `phaseOpaquePath` (path segment folding & dot/drive rules)
5. `phaseQuery` / `phaseFragment` (query & fragment slicing and UTF-8 percent-encoding)

Main theorem `basicURLParserFull_eq_phasedParser` proves exact equality of both the parsed
`URLRecord` and the full `ValidationError` list for every input, base, `UTS46`, and `QueryEncodeFn`.
-/

namespace URL

/-! ## Helper String/List Lemmas -/

private theorem string_ofList_append (a b : List Char) :
    String.ofList a ++ String.ofList b = String.ofList (a ++ b) :=
  string_ext_list (by simp [String.toList_append])

private theorem string_ofList_push (cs : List Char) (c : Char) :
    (String.ofList cs).push c = String.ofList (cs ++ [c]) :=
  string_ext_list (by simp)

private theorem string_push_toList (s : String) (c : Char) :
    (s.push c).toList = s.toList ++ [c] := by
  simp

private theorem string_length_eq_toList (s : String) :
    s.length = s.toList.length :=
  String.length_toList.symm

private theorem string_eq_empty_iff_toList (s : String) :
    (s == "") = s.toList.isEmpty := by
  cases h : s.toList with
  | nil =>
      have he : s = "" := string_ext_list (by simp [h])
      simp [he]
  | cons c cs =>
      have hne : s ≠ "" := fun he => by
        have := congrArg String.toList he
        simp [h] at this
      simp [beq_false_of_ne hne]

private theorem finishStep_done_of_le {cs : List Char} {st : URLMachineState}
    {p : Nat} (hge : cs.length ≤ p) :
    finishStep cs st (p : Int) = .done st.url st.errors := by
  unfold finishStep
  have hge' : (p : Int) ≥ (cs.length : Int) := Int.ofNat_le.mpr hge
  simp [hge']

private theorem finishStep_succ {cs : List Char} {st : URLMachineState}
    {p : Nat} (hlt : p < cs.length) :
    finishStep cs st (p : Int) = .continue { st with pointer := p + 1 } := by
  unfold finishStep
  have hnot : ¬ ((p : Int) ≥ (cs.length : Int)) := by omega
  have hto : ((p : Int) + 1).toNat = p + 1 := by omega
  simp [hnot, hto]

private theorem finishStep_back {cs : List Char} {st : URLMachineState}
    (p : Nat) (hptr : p ≤ cs.length := by omega) :
    finishStep cs st ((p : Int) + (-1 : Int)) = .continue { st with pointer := p } := by
  unfold finishStep
  have hnot : ¬ ((p : Int) + (-1 : Int) ≥ (cs.length : Int)) := by omega
  have hto : ((p : Int) + (-1 : Int) + 1).toNat = p := by omega
  simp [hnot, hto]

private theorem finishStep_backN {cs : List Char} {st : URLMachineState}
    {p n : Nat} (hle : n ≤ p) (hptr : p ≤ cs.length := by omega) :
    finishStep cs st ((p : Int) + (-((n : Int) + 1))) = .continue { st with pointer := p - n } := by
  unfold finishStep
  have hnot : ¬ ((p : Int) + (-((n : Int) + 1)) ≥ (cs.length : Int)) := by omega
  have hto : ((p : Int) + (-((n : Int) + 1)) + 1).toNat = p - n := by omega
  simp [hnot, hto]

private theorem finishStep_plus1 {cs : List Char} {st : URLMachineState}
    {p : Nat} (hlt : p + 1 < cs.length) :
    finishStep cs st ((p : Int) + (1 : Int)) = .continue { st with pointer := p + 2 } := by
  unfold finishStep
  have hnot : ¬ ((p : Int) + (1 : Int) ≥ (cs.length : Int)) := by omega
  have hto : ((p : Int) + (1 : Int) + 1).toNat = p + 2 := by omega
  simp [hnot, hto]

private theorem utf8PercentEncodeByte_eq (inSet : Char → Bool) (c : Char) :
    utf8PercentEncodeByte inSet c = String.ofList (utf8PercentEncodeCharList inSet [c]) := by
  simp [utf8PercentEncodeByte, utf8PercentEncodeCharList, utf8PercentEncodeBytes, utf8EncodeList]

/-! ## Slice-Level Validation, Path, & Authority Helpers -/

/-- Single-character URL-unit validation using the remaining tail of the current slice. -/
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

/-- Equivalent point-wise URL-unit validator used by `stepPathFull`/`stepOpaquePathFull`/
    `stepQueryFull`/`stepFragmentFull`. -/
def validateURLUnitAt (cs : List Char) (ptr : Nat) (ch : Char) : List ValidationError :=
  if (!isURLCodePoint ch && ch != '%') || (ch == '%' && !hasTwoHexAfter cs ptr) then
    [.invalidURLUnit]
  else
    []

def hasTwoHexList : List Char → Bool
  | h1 :: h2 :: _ => isASCIIHexDigit h1 && isASCIIHexDigit h2
  | _ => false

private theorem hasTwoHexAfter_eq_list (cs : List Char) (ptr : Nat) :
    hasTwoHexAfter cs ptr = hasTwoHexList (cs.drop (ptr + 1)) := by
  unfold hasTwoHexAfter
  cases cs.drop (ptr + 1) with
  | nil => rfl
  | cons h1 t1 => cases t1 <;> rfl

private theorem validateURLUnitAt_eq_head (cs : List Char) (ptr : Nat) (ch : Char)
    (_h : cs[ptr]? = some ch) :
    validateURLUnitAt cs ptr ch = validateURLUnitHead ch (cs.drop (ptr + 1)) := by
  have hmatch :
      (match cs.drop (ptr + 1) with
       | h1 :: h2 :: _ => isASCIIHexDigit h1 && isASCIIHexDigit h2
       | _ => false) = hasTwoHexList (cs.drop (ptr + 1)) := by
    cases cs.drop (ptr + 1) with
    | nil => rfl
    | cons h1 t1 => cases t1 <;> rfl
  unfold validateURLUnitAt validateURLUnitHead
  dsimp only
  rw [hasTwoHexAfter_eq_list, hmatch]

private theorem validateURLUnitHead_append_nonhex (x : Char) (pre : List Char) (d : Char)
    (post : List Char) (hnd : isASCIIHexDigit d = false) :
    validateURLUnitHead x (pre ++ d :: post) = validateURLUnitHead x pre := by
  unfold validateURLUnitHead
  cases pre with
  | nil =>
      cases post with
      | nil => simp
      | cons b _ => simp [hnd]
  | cons a rest =>
      cases rest with
      | nil => simp [hnd]
      | cons b _ => simp

private theorem validateURLUnitsList_append_nonhex (pre : List Char) (d : Char) (post : List Char)
    (hnd : isASCIIHexDigit d = false) :
    validateURLUnitsList (pre ++ d :: post) =
      validateURLUnitsList pre ++ validateURLUnitHead d post ++ validateURLUnitsList post := by
  induction pre with
  | nil => simp [validateURLUnitsList]
  | cons x xs ih =>
      simp only [List.cons_append, validateURLUnitsList,
        validateURLUnitHead_append_nonhex x xs d post hnd, ih, List.append_assoc]

private theorem drop_succ_eq {cs : List Char} {ptr : Nat} {ch : Char}
    (h : cs[ptr]? = some ch) : cs.drop ptr = ch :: cs.drop (ptr + 1) := by
  have hlt : ptr < cs.length := URL.Spec.getElem?_some_lt h
  have hch : cs[ptr] = ch := (List.getElem?_eq_some_iff.mp h).2
  simpa [hch] using List.drop_eq_getElem_cons hlt

/-- Encodes an opaque-path slice (`#opaque-path-state`).
    `followedByDelim` records whether `?` or `#` immediately follows the slice so a trailing
    space encodes as `"%20"` while interior/EOF spaces stay `" "`. -/
def encodeOpaquePathChars (followedByDelim : Bool) : List Char → String
  | [] => ""
  | [' '] => if followedByDelim then "%20" else " "
  | [c] => String.ofList (utf8PercentEncodeCharList inC0EncodeSet [c])
  | ' ' :: rest => " " ++ encodeOpaquePathChars followedByDelim rest
  | c :: rest =>
      String.ofList (utf8PercentEncodeCharList inC0EncodeSet [c]) ++
        encodeOpaquePathChars followedByDelim rest

/-- Authority/host/port termination predicate. -/
def isAuthDelim (isSpecial : Bool) (c : Char) : Bool :=
  c == '/' || c == '?' || c == '#' || (isSpecial && c == '\\')

/-- File-host termination predicate. -/
def isFileHostDelim (c : Char) : Bool :=
  c == '/' || c == '\\' || c == '?' || c == '#'

/-- Splits a host+port authority suffix at the first `:` outside `[` `]`. -/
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

/-- Folds `@`-separated userinfo segments matching `stepAuthorityFull`. -/
def foldUserinfoSegments : Bool → Bool → String → String → List (List Char) → String × String × Bool
  | _, pwdSeen, u, p, [] => (u, p, pwdSeen)
  | atSeen, pwdSeen, u, p, seg :: rest =>
      let raw := if atSeen then ['%', '4', '0'] ++ seg else seg
      let (u', p', pwd') := foldUserinfoBuffer raw u p pwdSeen
      foldUserinfoSegments true pwd' u' p' rest

/-- Strips leading `/` and `\` characters in `special authority ignore slashes state`. -/
def stripLeadingIgnoreSlashes : List Char → List Char × List ValidationError
  | '/' :: rest =>
      let (tail, errs) := stripLeadingIgnoreSlashes rest
      (tail, .specialSchemeMissingFollowingSolidus :: errs)
  | '\\' :: rest =>
      let (tail, errs) := stripLeadingIgnoreSlashes rest
      (tail, .specialSchemeMissingFollowingSolidus :: errs)
  | cs => (cs, [])

/-- Valid characters in `scheme state` after the leading ASCII alpha. -/
def isSchemeContChar (c : Char) : Bool :=
  isASCIIAlnum c || c == '+' || c == '-' || c == '.'

/-- Scans a `scheme:` prefix (`scheme start` + `scheme`). -/
def scanSchemePrefixList : List Char → Option (String × List Char)
  | [] => none
  | c0 :: rest =>
      if isASCIIAlpha c0 then
        match splitFirstChar (fun c => !isSchemeContChar c) rest with
        | (tail, some (':', afterColon)) =>
            some (String.ofList (asciiLowerChar c0 :: tail.map asciiLowerChar), afterColon)
        | _ => none
      else
        none

/-- Parses a decimal port buffer in `port state`. -/
def parsePortBuffer (scheme : String) (buf : List Char) : Except ValidationError (Option UInt16) :=
  let parsedPort := parseDecNatList buf
  if !(parsedPort ≤ 65535) then
    .error .portOutOfRange
  else
    if (defaultPort scheme).map UInt16.toNat == some parsedPort then
      .ok none
    else
      .ok (some (UInt16.ofNat parsedPort))

/-- Applies `path state` segment finalization for delimiter `c`. -/
def applyPhasePathSegment (url : URLRecord) (buf : List Char) (c : Option Char) :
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

/-! ## Algebraic 5-Phase Parser Definitions -/

/-- Phase 5b: fragment parsing. -/
def phaseFragment (url : URLRecord) (errs : List ValidationError) (cs : List Char) :
    ParseOutcome URLRecord :=
  let fragEnc := utf8PercentEncodeString inFragmentEncodeSet (String.ofList cs)
  { value := some { url with fragment := some (url.fragment.getD "" ++ fragEnc) },
    errors := errs ++ validateURLUnitsList cs }

/-- Phase 5a: UTF-8 query parsing followed by fragment. -/
def phaseQuery (url : URLRecord) (errs : List ValidationError) (cs : List Char) :
    ParseOutcome URLRecord :=
  match splitFirstChar (· == '#') cs with
  | (qChars, none) =>
      let encoded := utf8QueryEncoder url.isSpecial (String.ofList qChars)
      { value := some { url with query := some (url.query.getD "" ++ encoded) },
        errors := errs ++ validateURLUnitsList qChars }
  | (qChars, some (_, fChars)) =>
      let encoded := utf8QueryEncoder url.isSpecial (String.ofList qChars)
      let u1 := { url with query := some (url.query.getD "" ++ encoded), fragment := some "" }
      phaseFragment u1 (errs ++ validateURLUnitsList qChars) fChars

/-- Phase 4b: opaque path parsing. -/
def phaseOpaquePath (url : URLRecord) (errs : List ValidationError) (cs : List Char) :
    ParseOutcome URLRecord :=
  match splitFirstChar (fun c => c == '?' || c == '#') cs with
  | (opChars, none) =>
      let body := encodeOpaquePathChars false opChars
      { value := some { url with path := appendOpaquePath url.path body },
        errors := errs ++ validateURLUnitsList opChars }
  | (opChars, some (d, tail)) =>
      let body := encodeOpaquePathChars true opChars
      let errs1 := errs ++ validateURLUnitsList opChars
      if d == '?' then
        phaseQuery { url with path := appendOpaquePath url.path body, query := some "" } errs1 tail
      else
        phaseFragment { url with path := appendOpaquePath url.path body, fragment := some "" } errs1 tail

/-- Phase 4a helper: processes path characters before `?` or `#`, ending on `endDelim`. -/
def phasePathBody (url : URLRecord) (errs : List ValidationError) (buf : List Char)
    (endDelim : Option Char) : List Char → URLRecord × List ValidationError
  | [] =>
      let (u1, segErrs) := applyPhasePathSegment url buf endDelim
      (u1, errs ++ segErrs)
  | ch :: rest =>
      if ch == '/' || (url.isSpecial && ch == '\\') then
        let (u1, segErrs) := applyPhasePathSegment url buf (some ch)
        phasePathBody u1 (errs ++ segErrs) [] endDelim rest
      else
        let uErrs := validateURLUnitHead ch rest
        let buf' := buf ++ utf8PercentEncodeCharList inPathEncodeSet [ch]
        phasePathBody url (errs ++ uErrs) buf' endDelim rest

/-- Phase 4a: hierarchical path parsing. -/
def phasePath (url : URLRecord) (errs : List ValidationError)
    (initBuf : List Char) (cs : List Char) : ParseOutcome URLRecord :=
  let (pChars, tail?) := splitFirstChar (fun c => c == '?' || c == '#') cs
  let endDelim := tail?.map (·.1)
  let (u1, errs1) := phasePathBody url errs initBuf endDelim pChars
  match tail? with
  | none => { value := some u1, errors := errs1 }
  | some (d, rest) =>
      if d == '?' then
        phaseQuery { u1 with query := some "" } errs1 rest
      else
        phaseFragment { u1 with fragment := some "" } errs1 rest

/-- Phase 4 entry: `path start state`. -/
def phasePathStart (url : URLRecord) (errs : List ValidationError) (cs : List Char) :
    ParseOutcome URLRecord :=
  if url.isSpecial then
    match cs with
    | '/' :: rest => phasePath url errs [] rest
    | '\\' :: rest => phasePath url (errs ++ [.invalidReverseSolidus]) [] rest
    | _ => phasePath url errs [] cs
  else
    match cs with
    | '?' :: rest => phaseQuery { url with query := some "" } errs rest
    | '#' :: rest => phaseFragment { url with fragment := some "" } errs rest
    | '/' :: rest => phasePath url errs [] rest
    | [] => { value := some url, errors := errs }
    | ch :: rest => phasePath url errs [] (ch :: rest)

/-- Phase 3c: `port state` over a delimiter-free port slice. -/
def phasePort (url : URLRecord) (errs : List ValidationError)
    (pChars afterAuth : List Char) : ParseOutcome URLRecord :=
  if pChars.all isASCIIDigit then
    if pChars.isEmpty then
      phasePathStart url errs afterAuth
    else
      match parsePortBuffer url.scheme pChars with
      | .error e => { value := none, errors := errs ++ [e] }
      | .ok portVal => phasePathStart { url with port := portVal } errs afterAuth
  else
    { value := none, errors := errs ++ [.portInvalid] }

/-- Phase 3b: `host state` + optional `port state`. -/
def phaseHostPort (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (hostPort afterAuth : List Char) : ParseOutcome URLRecord :=
  match splitHostPort false hostPort with
  | (hChars, some pChars) =>
      if hChars.isEmpty then
        { value := none, errors := errs ++ [.hostMissing] }
      else
        let hRes := hostFn toASCII (String.ofList hChars) (!url.isSpecial)
        let errs1 := errs ++ hRes.errors
        match hRes.value with
        | none => { value := none, errors := errs1 }
        | some h => phasePort { url with host := some h } errs1 pChars afterAuth
  | (hChars, none) =>
      if url.isSpecial && hChars.isEmpty then
        { value := none, errors := errs ++ [.hostMissing] }
      else
        let hRes := hostFn toASCII (String.ofList hChars) (!url.isSpecial)
        let errs1 := errs ++ hRes.errors
        match hRes.value with
        | none => { value := none, errors := errs1 }
        | some h => phasePathStart { url with host := some h } errs1 afterAuth

/-- Phase 3a: `authority state`. -/
def phaseAuthority (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) : ParseOutcome URLRecord :=
  let (authChars, tail?) := splitFirstChar (isAuthDelim url.isSpecial) cs
  let afterAuth :=
    match tail? with
    | none => []
    | some (d, rest) => d :: rest
  match splitLastChar (· == '@') authChars with
  | none => phaseHostPort hostFn toASCII url errs authChars afterAuth
  | some (pre, _, hostPort) =>
      let segs := splitOnChar '@' pre
      let (u', p', _) := foldUserinfoSegments false false url.username url.password segs
      let errs1 := errs ++ List.replicate segs.length .invalidCredentials
      if hostPort.isEmpty then
        { value := none, errors := errs1 ++ [.hostMissing] }
      else
        phaseHostPort hostFn toASCII { url with username := u', password := p' }
          errs1 hostPort afterAuth

/-- Phase 3 helper: `special authority ignore slashes state` followed by `authority`. -/
def phaseIgnoreSlashesAuthority (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) : ParseOutcome URLRecord :=
  let (rest, slashErrs) := stripLeadingIgnoreSlashes cs
  phaseAuthority hostFn toASCII url (errs ++ slashErrs) rest

def fileLocalhost : Host → Host
  | .domain "localhost" => .empty
  | h => h

/-- Phase 3d: `file host state`. -/
def phaseFileHost (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) : ParseOutcome URLRecord :=
  let (fhChars, tail?) := splitFirstChar isFileHostDelim cs
  let afterFH :=
    match tail? with
    | none => []
    | some (d, rest) => d :: rest
  if isWindowsDriveLetter (String.ofList fhChars) then
    phasePath url (errs ++ [.fileInvalidWindowsDriveLetterHost]) fhChars afterFH
  else if fhChars.isEmpty then
    phasePathStart { url with host := some .empty } errs afterFH
  else
    let hRes := hostFn toASCII (String.ofList fhChars) false
    let errs1 := errs ++ hRes.errors
    match hRes.value with
    | none => { value := none, errors := errs1 }
    | some h =>
        phasePathStart { url with host := some (fileLocalhost h) } errs1 afterFH

/-- Phase 2: `file slash state`. -/
def phaseFileSlash (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (base : Option URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) : ParseOutcome URLRecord :=
  match cs with
  | '/' :: rest => phaseFileHost hostFn toASCII url errs rest
  | '\\' :: rest => phaseFileHost hostFn toASCII url (errs ++ [.invalidReverseSolidus]) rest
  | _ =>
      let u1 :=
        match base with
        | some b =>
            if b.scheme == "file" then
              let uBase := { url with host := b.host }
              if !(startsWithWindowsDriveLetterList cs) then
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
              url
        | none => url
      phasePath u1 errs [] cs

/-- Phase 2: `file state`. -/
def phaseFile (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (base : Option URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) : ParseOutcome URLRecord :=
  let u1 := { url with scheme := "file", host := some .empty }
  match cs with
  | '/' :: rest => phaseFileSlash hostFn toASCII base u1 errs rest
  | '\\' :: rest => phaseFileSlash hostFn toASCII base u1 (errs ++ [.invalidReverseSolidus]) rest
  | _ =>
      match base with
      | some b =>
          if b.scheme == "file" then
            let u2 := { u1 with host := b.host, path := b.path, query := b.query }
            match cs with
            | [] => { value := some u2, errors := errs }
            | '?' :: rest => phaseQuery { u2 with query := some "" } errs rest
            | '#' :: rest => phaseFragment { u2 with fragment := some "" } errs rest
            | _ =>
                let u3 := { u2 with query := none }
                if !(startsWithWindowsDriveLetterList cs) then
                  phasePath u3.shortenPath errs [] cs
                else
                  phasePath { u3 with path := .list [] }
                    (errs ++ [.fileInvalidWindowsDriveLetter]) [] cs
          else
            phasePath u1 errs [] cs
      | none =>
          phasePath u1 errs [] cs

/-- Phase 2: `relative slash state`. -/
def phaseRelativeSlash (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (b : URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) : ParseOutcome URLRecord :=
  match cs with
  | '/' :: rest =>
      if url.isSpecial then
        phaseIgnoreSlashesAuthority hostFn toASCII url errs rest
      else
        phaseAuthority hostFn toASCII url errs rest
  | '\\' :: rest =>
      if url.isSpecial then
        phaseIgnoreSlashesAuthority hostFn toASCII url (errs ++ [.invalidReverseSolidus]) rest
      else
        phasePath
          { url with username := b.username, password := b.password, host := b.host, port := b.port }
          errs [] ('\\' :: rest)
  | _ =>
      phasePath
        { url with username := b.username, password := b.password, host := b.host, port := b.port }
        errs [] cs

/-- Phase 2: `relative state`. -/
def phaseRelative (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (b : URLRecord)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char) : ParseOutcome URLRecord :=
  let u1 := { url with scheme := b.scheme }
  match cs with
  | '/' :: rest => phaseRelativeSlash hostFn toASCII b u1 errs rest
  | '\\' :: rest =>
      if u1.isSpecial then
        phaseRelativeSlash hostFn toASCII b u1 (errs ++ [.invalidReverseSolidus]) rest
      else
        let u2 := { u1 with
          username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path, query := none }
        phasePath u2.shortenPath errs [] ('\\' :: rest)
  | '?' :: rest =>
      let u2 := { u1 with
        username := b.username, password := b.password,
        host := b.host, port := b.port, path := b.path, query := some "" }
      phaseQuery u2 errs rest
  | '#' :: rest =>
      let u2 := { u1 with
        username := b.username, password := b.password,
        host := b.host, port := b.port, path := b.path, query := b.query, fragment := some "" }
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
      phasePath u2.shortenPath errs [] (ch :: rest)

/-- Phase 2: `no scheme state`. -/
def phaseNoScheme (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (base : Option URLRecord)
    (errs : List ValidationError) (cs : List Char) : ParseOutcome URLRecord :=
  match base with
  | none => { value := none, errors := errs ++ [.missingSchemeNonRelativeURL] }
  | some b =>
      if b.opaquePath then
        match cs with
        | '#' :: rest =>
            phaseFragment
              { scheme := b.scheme, path := b.path, query := b.query, fragment := some "" }
              errs rest
        | _ => { value := none, errors := errs ++ [.missingSchemeNonRelativeURL] }
      else if b.scheme != "file" then
        phaseRelative hostFn toASCII b {} errs cs
      else
        phaseFile hostFn toASCII base {} errs cs

def phaseAfterScheme (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (base : Option URLRecord) (errs : List ValidationError)
    (schemeStr : String) (afterColon : List Char) : ParseOutcome URLRecord :=
  let u1 : URLRecord := { scheme := schemeStr }
  if schemeStr == "file" then
    let errs1 :=
      if afterColon.take 2 == ['/', '/'] then errs
      else errs ++ [.specialSchemeMissingFollowingSolidus]
    phaseFile hostFn toASCII base u1 errs1 afterColon
  else if u1.isSpecial then
    match base with
    | some b =>
        if b.scheme == schemeStr then
          match afterColon with
          | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority hostFn toASCII u1 errs rest
          | _ =>
              phaseRelative hostFn toASCII b u1
                (errs ++ [.specialSchemeMissingFollowingSolidus]) afterColon
        else
          match afterColon with
          | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority hostFn toASCII u1 errs rest
          | _ =>
              phaseIgnoreSlashesAuthority hostFn toASCII u1
                (errs ++ [.specialSchemeMissingFollowingSolidus]) afterColon
    | none =>
        match afterColon with
        | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority hostFn toASCII u1 errs rest
        | _ =>
            phaseIgnoreSlashesAuthority hostFn toASCII u1
              (errs ++ [.specialSchemeMissingFollowingSolidus]) afterColon
  else
    match afterColon with
    | '/' :: '/' :: rest => phaseAuthority hostFn toASCII u1 errs rest
    | '/' :: rest => phasePath u1 errs [] rest
    | _ => phaseOpaquePath { u1 with path := .opaque "" } errs afterColon

/-- Big-step 5-phase URL parser parameterized by `hostFn`. -/
def phasedParserWith (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (input : String) (base : Option URLRecord := none) :
    ParseOutcome URLRecord :=
  let (cs, preErrs) := preprocessInputList input true
  match scanSchemePrefixList cs with
  | none => phaseNoScheme hostFn toASCII base preErrs cs
  | some (schemeStr, afterColon) =>
      phaseAfterScheme hostFn toASCII base preErrs schemeStr afterColon

/-- Big-step 5-phase parser matching `basicURLParserFull toASCII encodeQuery input base none none true`. -/
def phasedParser (toASCII : ToASCIIFn) (input : String) (base : Option URLRecord := none) :
    ParseOutcome URLRecord :=
  phasedParserWith @hostParser toASCII input base

/-! ## Step Reductions for Generated Machine Steps (`stateOverride = none`, `encodingIsUTF8 = true`) -/

private theorem loop_step_next {toASCII : ToASCIIFn} {encodeQuery : QueryEncodeFn}
    {cs : List Char} {base : Option URLRecord} {st st' : URLMachineState}
    (hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st') :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      basicURLParserFullLoop toASCII encodeQuery cs base none st' := by
  rw [basicURLParserFullLoop.eq_1]
  split <;> simp_all

private theorem loop_step_done {toASCII : ToASCIIFn} {encodeQuery : QueryEncodeFn}
    {cs : List Char} {base : Option URLRecord} {st : URLMachineState}
    {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStepFull toASCII encodeQuery cs base none st = .done u errs) :
    basicURLParserFullLoop toASCII encodeQuery cs base none st = { value := some u, errors := errs } := by
  rw [basicURLParserFullLoop.eq_1]
  split <;> simp_all

private theorem loop_step_fail {toASCII : ToASCIIFn} {encodeQuery : QueryEncodeFn}
    {cs : List Char} {base : Option URLRecord} {st : URLMachineState}
    {errs : List ValidationError} {lu : URLRecord}
    (hstep : urlStepFull toASCII encodeQuery cs base none st = .fail errs lu) :
    basicURLParserFullLoop toASCII encodeQuery cs base none st = { value := none, errors := errs } := by
  rw [basicURLParserFullLoop.eq_1]
  split <;> simp_all

private theorem stepFragmentFull_char (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord) (st : URLMachineState)
    {ch : Char} (h0 : cs[st.pointer]? = some ch) :
    stepFragmentFull toASCII encodeQuery cs base none st =
      finishStep cs { st with
        url := { st.url with fragment := some (st.url.fragment.getD "" ++ utf8PercentEncodeByte inFragmentEncodeSet ch) },
        errors := st.errors ++ validateURLUnitAt cs st.pointer ch } (st.pointer : Int) := by
  unfold stepFragmentFull validateURLUnitAt
  simp only [h0, Option.isNone_some, Option.getD_some, Option.any_some]
  by_cases hurl : isURLCodePoint ch <;> by_cases hpc : ch = '%'
  · subst hpc; by_cases hhex : hasTwoHexAfter cs st.pointer <;> simp [hurl, hhex]
  · simp [hurl, hpc]
  · subst hpc; by_cases hhex : hasTwoHexAfter cs st.pointer <;> simp [hurl, hhex]
  · simp [hurl, hpc]

private theorem stepQueryFull_end (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord) (st : URLMachineState)
    (he8 : st.encodingIsUTF8 = true)
    (hend : cs[st.pointer]? = none ∨ cs[st.pointer]? = some '#') :
    stepQueryFull toASCII encodeQuery cs base none st =
      let enc := utf8QueryEncoder st.url.isSpecial st.buffer
      let u1 := { st.url with query := some (st.url.query.getD "" ++ enc) }
      if cs[st.pointer]? == some '#' then
        finishStep cs { st with url := { u1 with fragment := some "" }, buffer := "", state := .fragment, encodingIsUTF8 := true } (st.pointer : Int)
      else
        finishStep cs { st with url := u1, buffer := "", encodingIsUTF8 := true } (st.pointer : Int) := by
  unfold stepQueryFull utf8QueryEncoder
  rcases hend with h0 | h0
  · simp only [h0, Option.isNone_none, ↓reduceIte, he8]
    split <;> simp
  · simp only [h0, Option.isNone_some, beq_self_eq_true,
      Bool.or_false, ↓reduceIte, he8]
    split <;> simp

private theorem stepQueryFull_char (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord) (st : URLMachineState)
    (he8 : st.encodingIsUTF8 = true) {ch : Char} (h0 : cs[st.pointer]? = some ch)
    (hnh : ch ≠ '#') :
    stepQueryFull toASCII encodeQuery cs base none st =
      finishStep cs { st with
        buffer := st.buffer.push ch,
        encodingIsUTF8 := true,
        errors := st.errors ++ validateURLUnitAt cs st.pointer ch } (st.pointer : Int) := by
  unfold stepQueryFull validateURLUnitAt
  simp only [h0, Option.isNone_some, Option.getD_some, Option.any_some]
  split
  · by_cases hurl : isURLCodePoint ch <;> by_cases hpc : ch = '%'
    · subst hpc; by_cases hhex : hasTwoHexAfter cs st.pointer <;> simp [hurl, hhex]
    · simp [hnh, hurl, hpc]
    · subst hpc; by_cases hhex : hasTwoHexAfter cs st.pointer <;> simp [hurl, hhex]
    · simp [hnh, hurl, hpc]
  · by_cases hurl : isURLCodePoint ch <;> by_cases hpc : ch = '%'
    · subst hpc; by_cases hhex : hasTwoHexAfter cs st.pointer <;> simp [hurl, hhex, he8]
    · simp [hnh, hurl, hpc, he8]
    · subst hpc; by_cases hhex : hasTwoHexAfter cs st.pointer <;> simp [hurl, hhex, he8]
    · simp [hnh, hurl, hpc, he8]

private theorem stepOpaquePathFull_char (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord) (st : URLMachineState)
    {ch : Char} (h0 : cs[st.pointer]? = some ch) (hnq : ch ≠ '?') (hnh : ch ≠ '#') (hns : ch ≠ ' ') :
    stepOpaquePathFull toASCII encodeQuery cs base none st =
      finishStep cs { st with
        url := { st.url with path := appendOpaquePath st.url.path (utf8PercentEncodeByte inC0EncodeSet ch) },
        errors := st.errors ++ validateURLUnitAt cs st.pointer ch } (st.pointer : Int) := by
  unfold stepOpaquePathFull validateURLUnitAt
  simp only [h0, Option.isNone_some, Option.getD_some, Option.any_some]
  by_cases hurl : isURLCodePoint ch <;> by_cases hpc : ch = '%'
  · subst hpc; by_cases hhex : hasTwoHexAfter cs st.pointer <;> simp [hurl, hhex]
  · simp [hnq, hnh, hns, hurl, hpc]
  · subst hpc; by_cases hhex : hasTwoHexAfter cs st.pointer <;> simp [hurl, hhex]
  · simp [hnq, hnh, hns, hurl, hpc]

private theorem shortenPath_scheme (u : URLRecord) : u.shortenPath.scheme = u.scheme := by
  unfold URLRecord.shortenPath
  cases u.path with
  | «opaque» _ => rfl
  | list segs =>
      dsimp only
      split <;> split <;> rfl

private theorem shortenPath_isSpecial (u : URLRecord) : u.shortenPath.isSpecial = u.isSpecial := by
  simp [URLRecord.isSpecial, shortenPath_scheme]

private theorem applyPhasePathSegment_scheme (u : URLRecord) (buf : List Char) (c : Option Char) :
    (applyPhasePathSegment u buf c).1.scheme = u.scheme := by
  unfold applyPhasePathSegment
  dsimp only
  split
  · split <;> simp [shortenPath_scheme]
  · split
    · simp
    · split <;> simp

private theorem applyPhasePathSegment_isSpecial (u : URLRecord) (buf : List Char) (c : Option Char) :
    (applyPhasePathSegment u buf c).1.isSpecial = u.isSpecial := by
  simp [URLRecord.isSpecial, applyPhasePathSegment_scheme]

private theorem hostDelim_step {cs : List Char} {ptr : Nat} {ch : Char} {isSpecial : Bool}
    (h0 : cs[ptr]? = some ch) :
    ((cs[ptr]?.isNone || cs[ptr]? == some '/' || cs[ptr]? == some '?' || cs[ptr]? == some '#') ||
      (isSpecial && cs[ptr]? == some '\\')) = isAuthDelim isSpecial ch := by
  simp only [h0, isAuthDelim, Option.isNone_some, Bool.false_or]
  cases isSpecial <;> simp [Bool.or_assoc]

private theorem stepPathFull_delim (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord) (st : URLMachineState)
    (hdelim : (cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
      (st.url.isSpecial && cs[st.pointer]? == some '\\') ||
      (cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#')) = true) :
    stepPathFull toASCII encodeQuery cs base none st =
      let cOpt := cs[st.pointer]?
      let ap := applyPhasePathSegment st.url st.buffer.toList cOpt
      let st' : URLMachineState :=
        if cOpt == some '?' then
          { st with url := { ap.1 with query := some "" }, buffer := "", state := .query, errors := st.errors ++ ap.2 }
        else if cOpt == some '#' then
          { st with url := { ap.1 with fragment := some "" }, buffer := "", state := .fragment, errors := st.errors ++ ap.2 }
        else
          { st with url := ap.1, buffer := "", errors := st.errors ++ ap.2 }
      finishStep cs st' (st.pointer : Int) := by
  have hdelim' : ((cs[st.pointer]?.isNone || (cs[st.pointer]? == some '/')) ||
      (st.url.isSpecial && (cs[st.pointer]? == some '\\')) ||
      (Option.isNone (none : Option ParserState) &&
        ((cs[st.pointer]? == some '?') || (cs[st.pointer]? == some '#')))) = true := by
    simpa [Bool.true_and] using hdelim
  unfold stepPathFull
  simp only [hdelim', ↓reduceIte]
  unfold applyPhasePathSegment
  simp only [String.ofList_toList]
  have hsh : st.url.shortenPath.isSpecial = st.url.isSpecial := shortenPath_isSpecial st.url
  by_cases hbsl : st.url.isSpecial && (cs[st.pointer]? == some '\\')
  · have hbsl' : (({ st with errors := st.errors ++ [ValidationError.invalidReverseSolidus] }).url.isSpecial &&
        (cs[st.pointer]? == some '\\')) = true := hbsl
    have hc_not_qh : cs[st.pointer]? ≠ some '?' ∧ cs[st.pointer]? ≠ some '#' := by
      have hc : cs[st.pointer]? = some '\\' := eq_of_beq (Bool.and_eq_true_iff.mp hbsl).2
      constructor <;> (intro heq; rw [hc] at heq; cases heq)
    have hq_f : (cs[st.pointer]? == some '?') = false := beq_false_of_ne hc_not_qh.1
    have hh_f : (cs[st.pointer]? == some '#') = false := beq_false_of_ne hc_not_qh.2
    simp only [hbsl, ↓reduceIte, hq_f, hh_f, Bool.false_eq_true]
    by_cases hdd : isDoubleDotSegment st.buffer
    · simp only [hdd, ↓reduceIte, hsh, hbsl, Bool.or_true, Bool.not_true, Bool.false_eq_true]
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte, Bool.or_true, Bool.not_true,
        Bool.and_false]
      by_cases hsd : isSingleDotSegment st.buffer
      · simp [hsd]
      · by_cases hwd : (st.url.scheme == "file") && (st.url.path == .list []) && isWindowsDriveLetter st.buffer <;>
          simp [hsd, hwd]
  · have hbslf : (st.url.isSpecial && (cs[st.pointer]? == some '\\')) = false := Bool.eq_false_iff.mpr hbsl
    simp only [hbslf, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
    by_cases hdd : isDoubleDotSegment st.buffer
    · simp only [hdd, ↓reduceIte, hsh, hbslf, Bool.or_false]
      by_cases hsl : cs[st.pointer]? == some '/'
      · have hne_q : cs[st.pointer]? ≠ some '?' := fun h => by
          have hs : cs[st.pointer]? = some '/' := eq_of_beq hsl
          rw [hs] at h; cases h
        have hne_h : cs[st.pointer]? ≠ some '#' := fun h => by
          have hs : cs[st.pointer]? = some '/' := eq_of_beq hsl
          rw [hs] at h; cases h
        simp [hsl, beq_false_of_ne hne_q, beq_false_of_ne hne_h]
      · simp only [hsl, ↓reduceIte, Bool.not_false]
        by_cases hq : cs[st.pointer]? == some '?'
        · have hne_h : cs[st.pointer]? ≠ some '#' := fun h => by
            have hs : cs[st.pointer]? = some '?' := eq_of_beq hq
            rw [hs] at h; cases h
          simp [hq, beq_false_of_ne hne_h]
        · by_cases hh : cs[st.pointer]? == some '#' <;> simp [hq, hh]
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
      by_cases hsd : isSingleDotSegment st.buffer
      · by_cases hsl : cs[st.pointer]? == some '/'
        · have hne_q : cs[st.pointer]? ≠ some '?' := fun h => by
            have hs : cs[st.pointer]? = some '/' := eq_of_beq hsl
            rw [hs] at h; cases h
          have hne_h : cs[st.pointer]? ≠ some '#' := fun h => by
            have hs : cs[st.pointer]? = some '/' := eq_of_beq hsl
            rw [hs] at h; cases h
          simp [hsd, hsl, beq_false_of_ne hne_q, beq_false_of_ne hne_h]
        · simp only [hsd, hsl, ↓reduceIte, Bool.not_false, Bool.and_true]
          by_cases hq : cs[st.pointer]? == some '?'
          · have hne_h : cs[st.pointer]? ≠ some '#' := fun h => by
              have hs : cs[st.pointer]? = some '?' := eq_of_beq hq
              rw [hs] at h; cases h
            simp [hq, beq_false_of_ne hne_h]
          · by_cases hh : cs[st.pointer]? == some '#' <;> simp [hq, hh]
      · simp only [hsd, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false]
        by_cases hwd : (st.url.scheme == "file") && (st.url.path == .list []) && isWindowsDriveLetter st.buffer
        · simp only [hwd, ↓reduceIte]
          by_cases hq : cs[st.pointer]? == some '?'
          · have hne_h : cs[st.pointer]? ≠ some '#' := fun h => by
              have hs : cs[st.pointer]? = some '?' := eq_of_beq hq
              rw [hs] at h; cases h
            simp [hq, beq_false_of_ne hne_h]
          · by_cases hh : cs[st.pointer]? == some '#' <;> simp [hq, hh]
        · simp only [hwd, Bool.false_eq_true, ↓reduceIte]
          by_cases hq : cs[st.pointer]? == some '?'
          · have hne_h : cs[st.pointer]? ≠ some '#' := fun h => by
              have hs : cs[st.pointer]? = some '?' := eq_of_beq hq
              rw [hs] at h; cases h
            simp [hq, beq_false_of_ne hne_h]
          · by_cases hh : cs[st.pointer]? == some '#' <;> simp [hq, hh]

private theorem stepPathFull_char (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord) (st : URLMachineState)
    {ch : Char} (h0 : cs[st.pointer]? = some ch)
    (hnd : (ch == '/' || ch == '?' || ch == '#' || (st.url.isSpecial && ch == '\\')) = false) :
    stepPathFull toASCII encodeQuery cs base none st =
      finishStep cs { st with
        buffer := st.buffer ++ utf8PercentEncodeByte inPathEncodeSet ch,
        errors := st.errors ++ validateURLUnitAt cs st.pointer ch } (st.pointer : Int) := by
  unfold stepPathFull validateURLUnitAt
  have hnd' : ((cs[st.pointer]?.isNone || (cs[st.pointer]? == some '/')) ||
      (st.url.isSpecial && (cs[st.pointer]? == some '\\')) ||
      (Option.isNone (none : Option ParserState) &&
        ((cs[st.pointer]? == some '?') || (cs[st.pointer]? == some '#')))) = false := by
    simp only [h0, Option.isNone_some, Option.isNone_none, Bool.true_and, Bool.false_or]
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hnd
    have h1 : (some ch == some '/') = false := by simp [hnd.1.1.1]
    have h2 : (some ch == some '?') = false := by simp [hnd.1.1.2]
    have h3 : (some ch == some '#') = false := by simp [hnd.1.2]
    have h4 : (st.url.isSpecial && (some ch == some '\\')) = false := by
      rcases hnd.2 with hs | hw
      · simp [hs]
      · simp_all
    simp only [h1, h2, h3, h4, Bool.or_false]
  dsimp only
  rw [hnd']
  simp only [Bool.false_eq_true, ↓reduceIte, h0, Option.getD_some, Option.any_some]
  by_cases hurl : isURLCodePoint ch <;> by_cases hpc : ch = '%'
  · subst hpc; by_cases hhex : hasTwoHexAfter cs st.pointer <;> simp [hurl, hhex]
  · simp [hurl, hpc]
  · subst hpc; by_cases hhex : hasTwoHexAfter cs st.pointer <;> simp [hurl, hhex]
  · simp [hurl, hpc]

/-! ## Algebraic Equivalence: State Machine ↔ Phased Parser -/

private theorem splitFirstChar_snd_none {p : Char → Bool} {cs pre : List Char}
    (h : splitFirstChar p cs = (pre, none)) : pre = cs ∧ ∀ x ∈ cs, p x = false := by
  induction cs generalizing pre with
  | nil => simp [splitFirstChar] at h; exact ⟨h, fun _ hm => nomatch hm⟩
  | cons x xs ih =>
      simp only [splitFirstChar] at h
      cases hx : p x <;> simp [hx] at h
      cases hxs : splitFirstChar p xs with
      | mk pre' tail' =>
          simp only [hxs] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih hxs with ⟨rfl, hall⟩
          refine ⟨rfl, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hx
          · exact hall z hz'

private theorem loop_fragment (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (_hptr : st.pointer ≤ cs.length) (hst : st.state = .fragment)
    (hfrag : ∃ f, st.url.fragment = some f) :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      phaseFragment st.url st.errors (cs.drop st.pointer) := by
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      have hstep : urlStepFull toASCII encodeQuery cs base none st = .done st.url st.errors := by
        simp [urlStepFull, hst, stepFragmentFull, h0, finishStep_done_of_le hge]
      rw [loop_step_done hstep]
      rcases hfrag with ⟨f, hf⟩
      have hu_eq : { st.url with fragment := some f } = st.url := by
        rcases hu : st.url with ⟨sc, un, pw, ho, po, pa, qu, fr⟩
        rw [hu] at hf
        simp at hf
        subst hf
        rfl
      simp [hdrop, phaseFragment, hf, hu_eq, validateURLUnitsList, utf8PercentEncodeString,
        utf8PercentEncodeList, utf8PercentEncodeCharList, utf8EncodeList, utf8PercentEncodeBytes]
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      let piece := utf8PercentEncodeByte inFragmentEncodeSet ch
      let st' : URLMachineState :=
        { st with
          url := { st.url with fragment := some (st.url.fragment.getD "" ++ piece) },
          pointer := st.pointer + 1,
          errors := st.errors ++ validateURLUnitAt cs st.pointer ch }
      have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
        simp [urlStepFull, hst, stepFragmentFull_char toASCII encodeQuery cs base st h0,
          finishStep_succ hlt, st', piece]
      rw [loop_step_next hstep]
      have ih := loop_fragment toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst ⟨_, rfl⟩
      rw [ih]
      simp only [st', hdrop, phaseFragment, validateURLUnitsList, validateURLUnitAt_eq_head _ _ _ h0,
        List.append_assoc]
      have henc : piece ++ utf8PercentEncodeString inFragmentEncodeSet (String.ofList (cs.drop (st.pointer + 1))) =
          utf8PercentEncodeString inFragmentEncodeSet (String.ofList (ch :: cs.drop (st.pointer + 1))) := by
        simp only [piece, utf8PercentEncodeByte_eq, utf8PercentEncodeString, utf8PercentEncodeList,
          String.toList_ofList, string_ofList_append]
        rw [utf8PercentEncodeList_cons inFragmentEncodeSet ch (cs.drop (st.pointer + 1))]
      rw [← henc]
      simp [String.append_assoc]
termination_by cs.length - st.pointer

private theorem loop_query (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (_hptr : st.pointer ≤ cs.length) (hst : st.state = .query)
    (he8 : st.encodingIsUTF8 = true) :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      match splitFirstChar (· == '#') (cs.drop st.pointer) with
      | (qChars, none) =>
          let encoded := utf8QueryEncoder st.url.isSpecial (String.ofList (st.buffer.toList ++ qChars))
          { value := some { st.url with query := some (st.url.query.getD "" ++ encoded) },
            errors := st.errors ++ validateURLUnitsList qChars }
      | (qChars, some (_, fChars)) =>
          let encoded := utf8QueryEncoder st.url.isSpecial (String.ofList (st.buffer.toList ++ qChars))
          let u1 := { st.url with query := some (st.url.query.getD "" ++ encoded), fragment := some "" }
          phaseFragment u1 (st.errors ++ validateURLUnitsList qChars) fChars := by
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      let encoded := utf8QueryEncoder st.url.isSpecial st.buffer
      let u1 := { st.url with query := some (st.url.query.getD "" ++ encoded) }
      have hstep : urlStepFull toASCII encodeQuery cs base none st = .done u1 st.errors := by
        simp [urlStepFull, hst, stepQueryFull_end toASCII encodeQuery cs base st he8 (Or.inl h0),
          h0, finishStep_done_of_le hge, encoded, u1]
      rw [loop_step_done hstep]
      simp [hdrop, splitFirstChar, validateURLUnitsList, u1, encoded, String.ofList_toList]
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hhash : ch = '#'
      · subst hhash
        let encoded := utf8QueryEncoder st.url.isSpecial st.buffer
        let u1 := { st.url with query := some (st.url.query.getD "" ++ encoded), fragment := some "" }
        let st' : URLMachineState :=
          { st with url := u1, buffer := "", state := .fragment, pointer := st.pointer + 1, encodingIsUTF8 := true }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepQueryFull_end toASCII encodeQuery cs base st he8 (Or.inr h0),
            h0, finishStep_succ hlt, encoded, u1, st']
        rw [loop_step_next hstep, loop_fragment toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl ⟨"", rfl⟩]
        simp [hdrop, splitFirstChar, validateURLUnitsList, st', u1, encoded, String.ofList_toList]
      · let st' : URLMachineState :=
          { st with
            buffer := st.buffer.push ch,
            pointer := st.pointer + 1,
            encodingIsUTF8 := true,
            errors := st.errors ++ validateURLUnitAt cs st.pointer ch }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepQueryFull_char toASCII encodeQuery cs base st he8 h0 hhash,
            finishStep_succ hlt, st']
        rw [loop_step_next hstep]
        have ih := loop_query toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst rfl
        rw [ih, hdrop]
        have hbeq : (ch == '#') = false := beq_false_of_ne hhash
        simp only [splitFirstChar, hbeq, Bool.false_eq_true, ↓reduceIte]
        cases hsp : splitFirstChar (· == '#') (cs.drop (st.pointer + 1)) with
        | mk qTail tail? =>
            cases tail? with
            | none =>
                have hnone := splitFirstChar_snd_none hsp
                have hqeq : qTail = cs.drop (st.pointer + 1) := hnone.1
                simp only [st', string_push_toList, validateURLUnitsList,
                  validateURLUnitAt_eq_head _ _ _ h0, ← hqeq, List.singleton_append,
                  List.append_assoc]
            | some p =>
                rcases p with ⟨d, fTail⟩
                have hsome := (splitFirstChar_eq_some_iff (· == '#') (cs.drop (st.pointer + 1)) qTail d fTail).mp
                  hsp
                have hd : d = '#' := eq_of_beq hsome.2.1
                subst hd
                have hnh : isASCIIHexDigit '#' = false := by decide
                have hrest_eq : cs.drop (st.pointer + 1) = qTail ++ '#' :: fTail := hsome.1
                simp only [st', string_push_toList, validateURLUnitsList,
                  validateURLUnitAt_eq_head _ _ _ h0, hrest_eq,
                  validateURLUnitHead_append_nonhex _ _ '#' _ hnh, List.singleton_append,
                  List.append_assoc]
termination_by cs.length - st.pointer

private theorem loop_opaquePath (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (_hptr : st.pointer ≤ cs.length) (hst : st.state = .opaquePath)
    (he8 : st.encodingIsUTF8 = true) (hbuf : st.buffer = "") (hpath : ∃ p, st.url.path = .opaque p) :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      phaseOpaquePath st.url st.errors (cs.drop st.pointer) := by
  rcases hpath with ⟨pstr, hpstr⟩
  have hnil : appendOpaquePath st.url.path "" = st.url.path := by
    simp [hpstr, appendOpaquePath]
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      have hstep : urlStepFull toASCII encodeQuery cs base none st = .done st.url st.errors := by
        simp [urlStepFull, hst, stepOpaquePathFull, h0, finishStep_done_of_le hge]
      rw [loop_step_done hstep]
      simp [hdrop, phaseOpaquePath, splitFirstChar, encodeOpaquePathChars, hnil, validateURLUnitsList]
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hq : ch = '?'
      · subst hq
        let st' : URLMachineState :=
          { st with url := { st.url with query := some "" }, state := .query, pointer := st.pointer + 1 }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepOpaquePathFull, h0, finishStep_succ hlt, st']
        rw [loop_step_next hstep, loop_query toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8]
        simp [hdrop, phaseOpaquePath, splitFirstChar, encodeOpaquePathChars, validateURLUnitsList,
          phaseQuery, st', hbuf, hnil]
      · by_cases hhash : ch = '#'
        · subst hhash
          let st' : URLMachineState :=
            { st with url := { st.url with fragment := some "" }, state := .fragment, pointer := st.pointer + 1 }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            simp [urlStepFull, hst, stepOpaquePathFull, h0, finishStep_succ hlt, st']
          rw [loop_step_next hstep, loop_fragment toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl ⟨"", rfl⟩]
          simp [hdrop, phaseOpaquePath, splitFirstChar, encodeOpaquePathChars, validateURLUnitsList,
            st', hnil]
        · have append_assoc_opaque : ∀ p a b, appendOpaquePath (appendOpaquePath p a) b = appendOpaquePath p (a ++ b) := by
            intro p a b; cases p <;> simp [appendOpaquePath, String.append_assoc]
          have hucp : isURLCodePoint ' ' = false := by decide
          by_cases hsp : ch = ' '
          · subst hsp
            let nextDelim := (cs.drop (st.pointer + 1)).head? == some '?' ||
              (cs.drop (st.pointer + 1)).head? == some '#'
            let piece := if nextDelim then "%20" else " "
            let st' : URLMachineState :=
              { st with
                url := { st.url with path := appendOpaquePath st.url.path piece },
                pointer := st.pointer + 1,
                errors := st.errors ++ [.invalidURLUnit] }
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              by_cases hndel : ((cs.drop (st.pointer + 1)).head? == some '?' ||
                  (cs.drop (st.pointer + 1)).head? == some '#') = true
              · have hndel' : cs[st.pointer + 1]? = some '?' ∨ cs[st.pointer + 1]? = some '#' := by
                  simpa using hndel
                simp [urlStepFull, hst, stepOpaquePathFull, h0, finishStep_succ hlt, st', piece,
                  nextDelim, hndel, hndel']
              · have hndel' : ¬(cs[st.pointer + 1]? = some '?' ∨ cs[st.pointer + 1]? = some '#') := by
                  simpa using hndel
                simp [urlStepFull, hst, stepOpaquePathFull, h0, finishStep_succ hlt, st', piece,
                  nextDelim, hndel, hndel']
            rw [loop_step_next hstep]
            have ih := loop_opaquePath toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst he8 hbuf
              ⟨pstr ++ piece, by simp [st', hpstr, appendOpaquePath]⟩
            rw [ih, hdrop]
            simp only [phaseOpaquePath, splitFirstChar,
              show ((' ' == '?' || ' ' == '#') : Bool) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            cases hrest : cs.drop (st.pointer + 1) with
            | nil =>
                have hnd : nextDelim = false := by simp [nextDelim, hrest]
                simp [st', piece, hnd, splitFirstChar, encodeOpaquePathChars, validateURLUnitsList,
                  validateURLUnitHead, hucp, append_assoc_opaque]
            | cons c2 rest2 =>
                by_cases hc2 : c2 == '?' || c2 == '#'
                · have hnd : nextDelim = true := by simp [nextDelim, hrest, hc2]
                  simp only [splitFirstChar, hc2, ↓reduceIte, st', piece, hnd]
                  rcases Bool.or_eq_true_iff.mp hc2 with hq2 | hh2
                  · have := eq_of_beq hq2; subst this
                    simp [encodeOpaquePathChars, validateURLUnitsList, validateURLUnitHead, hucp,
                      append_assoc_opaque]
                  · have := eq_of_beq hh2; subst this
                    simp [encodeOpaquePathChars, validateURLUnitsList, validateURLUnitHead, hucp,
                      append_assoc_opaque]
                · have hc2f : (c2 == '?' || c2 == '#') = false := Bool.eq_false_iff.mpr hc2
                  have hnd : nextDelim = false := by simp [nextDelim, hrest, hc2f]
                  simp only [splitFirstChar, hc2f, Bool.false_eq_true, ↓reduceIte]
                  cases hsp2 : splitFirstChar (fun c => c == '?' || c == '#') rest2 with
                  | mk op2 tail2? =>
                      have henc_space : ∀ b, encodeOpaquePathChars b (' ' :: c2 :: op2) =
                          " " ++ encodeOpaquePathChars b (c2 :: op2) := by
                        intro b; cases op2 <;> simp [encodeOpaquePathChars]
                      cases tail2? with
                      | none =>
                          have hnone := splitFirstChar_snd_none hsp2
                          have hrest_eq : op2 = rest2 := hnone.1
                          simp [st', piece, hnd, append_assoc_opaque, validateURLUnitsList,
                            validateURLUnitHead, hucp]
                          rw [henc_space false]
                      | some p2 =>
                          rcases p2 with ⟨d2, tail3⟩
                          have hsome := (splitFirstChar_eq_some_iff (fun c => c == '?' || c == '#') rest2 op2 d2 tail3).mp
                            hsp2
                          have hrest_eq : rest2 = op2 ++ d2 :: tail3 := hsome.1
                          have hd2_nh : isASCIIHexDigit d2 = false := by
                            rcases Bool.or_eq_true_iff.mp hsome.2.1 with hq2 | hh2
                            · rw [eq_of_beq hq2]; decide
                            · rw [eq_of_beq hh2]; decide
                          simp only [st', piece, hnd, Bool.false_eq_true, ↓reduceIte, henc_space,
                            append_assoc_opaque, validateURLUnitsList, validateURLUnitHead, hucp,
                            List.append_assoc]
                          split <;> simp
          · have hnd_ch : (ch == '?' || ch == '#') = false := by simp [hq, hhash]
            let piece := utf8PercentEncodeByte inC0EncodeSet ch
            let st' : URLMachineState :=
              { st with
                url := { st.url with path := appendOpaquePath st.url.path piece },
                pointer := st.pointer + 1,
                errors := st.errors ++ validateURLUnitAt cs st.pointer ch }
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              simp [urlStepFull, hst, stepOpaquePathFull_char toASCII encodeQuery cs base st h0 hq hhash hsp,
                finishStep_succ hlt, st', piece]
            rw [loop_step_next hstep]
            have ih := loop_opaquePath toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst he8 hbuf
              ⟨pstr ++ piece, by simp [st', hpstr, appendOpaquePath]⟩
            rw [ih, hdrop]
            simp only [phaseOpaquePath, splitFirstChar, hnd_ch, Bool.false_eq_true, ↓reduceIte]
            cases hsp2 : splitFirstChar (fun c => c == '?' || c == '#') (cs.drop (st.pointer + 1)) with
            | mk opTail tail? =>
                have henc_ch : ∀ b, encodeOpaquePathChars b (ch :: opTail) =
                    piece ++ encodeOpaquePathChars b opTail := by
                  intro b
                  cases opTail with
                  | nil => simp [piece, encodeOpaquePathChars, utf8PercentEncodeByte_eq]
                  | cons x xs => simp [piece, encodeOpaquePathChars, utf8PercentEncodeByte_eq]
                cases tail? with
                | none =>
                    have hnone := splitFirstChar_snd_none hsp2
                    have hrest_eq : opTail = cs.drop (st.pointer + 1) := hnone.1
                    simp [st', append_assoc_opaque, validateURLUnitsList,
                      validateURLUnitAt_eq_head _ _ _ h0, List.append_assoc]
                    exact ⟨by rw [henc_ch false], by rw [hrest_eq]⟩
                | some p2 =>
                    rcases p2 with ⟨d2, tail3⟩
                    have hsome := (splitFirstChar_eq_some_iff (fun c => c == '?' || c == '#') (cs.drop (st.pointer + 1)) opTail d2 tail3).mp
                      hsp2
                    have hd2_nh : isASCIIHexDigit d2 = false := by
                      rcases Bool.or_eq_true_iff.mp hsome.2.1 with hq2 | hh2
                      · rw [eq_of_beq hq2]; decide
                      · rw [eq_of_beq hh2]; decide
                    have hrest_eq : cs.drop (st.pointer + 1) = opTail ++ d2 :: tail3 := hsome.1
                    simp only [st', henc_ch, append_assoc_opaque, validateURLUnitsList,
                      validateURLUnitAt_eq_head _ _ _ h0, hrest_eq,
                      validateURLUnitHead_append_nonhex _ _ d2 _ hd2_nh, List.append_assoc]
termination_by cs.length - st.pointer

private theorem splitFirstChar_append_none (p : Char → Bool) (pre post : List Char)
    (hpre : ∀ c ∈ pre, p c = false) (hpost : (splitFirstChar p post).2 = none) :
    splitFirstChar p (pre ++ post) = (pre ++ post, none) := by
  induction pre with
  | nil =>
      cases hsp : splitFirstChar p post with
      | mk pre' tail' =>
          simp only [hsp] at hpost
          subst hpost
          have heq := (splitFirstChar_snd_none hsp).1
          subst heq
          exact hsp
  | cons x xs ih =>
      simp [splitFirstChar, hpre x (by simp), ih (fun c hc => hpre c (by simp [hc]))]

private theorem splitFirstChar_append_some (p : Char → Bool) (pre post p1 : List Char)
    (d : Char) (p2 : List Char) (hpre : ∀ c ∈ pre, p c = false)
    (hpost : splitFirstChar p post = (p1, some (d, p2))) :
    splitFirstChar p (pre ++ post) = (pre ++ p1, some (d, p2)) := by
  have hs := (splitFirstChar_eq_some_iff p post p1 d p2).mp hpost
  refine (splitFirstChar_eq_some_iff p (pre ++ post) (pre ++ p1) d p2).mpr ?_
  refine ⟨by rw [hs.1, List.append_assoc], hs.2.1, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hpre x h
  · exact hs.2.2 x h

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

private theorem loop_path (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .path)
    (he8 : st.encodingIsUTF8 = true) :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      phasePath st.url st.errors st.buffer.toList (cs.drop st.pointer) := by
  induction hdec : cs.length - st.pointer using Nat.strongRecOn generalizing st with
  | _ k ih_rec =>
    cases h0 : cs[st.pointer]? with
    | none =>
        have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
        have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
        have hdel : (cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
            (st.url.isSpecial && cs[st.pointer]? == some '\\') ||
            (cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#')) = true := by
          simp [h0]
        cases hap : applyPhasePathSegment st.url st.buffer.toList none with
        | mk ap1 ap2 =>
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .done ap1 (st.errors ++ ap2) := by
              simp [urlStepFull, hst, stepPathFull_delim toASCII encodeQuery cs base st hdel,
                h0, hap, finishStep_done_of_le hge]
            rw [loop_step_done hstep]
            simp [hdrop, phasePath, splitFirstChar, phasePathBody, hap]
    | some ch =>
        have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
        have hdrop := drop_succ_eq h0
        by_cases hq : ch = '?'
        · subst hq
          have hdel : (cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
              (st.url.isSpecial && cs[st.pointer]? == some '\\') ||
              (cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#')) = true := by
            simp [h0]
          cases hap : applyPhasePathSegment st.url st.buffer.toList (some '?') with
          | mk ap1 ap2 =>
              let st' : URLMachineState :=
                { st with
                  url := { ap1 with query := some "" },
                  buffer := "",
                  state := .query,
                  pointer := st.pointer + 1,
                  errors := st.errors ++ ap2 }
              have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                simp [urlStepFull, hst, stepPathFull_delim toASCII encodeQuery cs base st hdel,
                  h0, hap, finishStep_succ hlt, st']
              rw [loop_step_next hstep, loop_query toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8]
              simp [hdrop, phasePath, splitFirstChar, phasePathBody, hap, phaseQuery, st']
        · by_cases hhash : ch = '#'
          · subst hhash
            have hdel : (cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
                (st.url.isSpecial && cs[st.pointer]? == some '\\') ||
                (cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#')) = true := by
              simp [h0]
            cases hap : applyPhasePathSegment st.url st.buffer.toList (some '#') with
            | mk ap1 ap2 =>
                let st' : URLMachineState :=
                  { st with
                    url := { ap1 with fragment := some "" },
                    buffer := "",
                    state := .fragment,
                    pointer := st.pointer + 1,
                    errors := st.errors ++ ap2 }
                have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                  simp [urlStepFull, hst, stepPathFull_delim toASCII encodeQuery cs base st hdel,
                    h0, hap, finishStep_succ hlt, st']
                rw [loop_step_next hstep, loop_fragment toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl ⟨"", rfl⟩]
                simp [hdrop, phasePath, splitFirstChar, phasePathBody, hap, st']
          · have hqh : (ch == '?' || ch == '#') = false := by simp [hq, hhash]
            by_cases hseg : ch == '/' || (st.url.isSpecial && ch == '\\')
            · have hdel : (cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
                  (st.url.isSpecial && cs[st.pointer]? == some '\\') ||
                  (cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#')) = true := by
                rcases Bool.or_eq_true_iff.mp hseg with h1 | h2
                · simp [h0, h1]
                · simp [h0, h2]
              cases hap : applyPhasePathSegment st.url st.buffer.toList (some ch) with
              | mk ap1 ap2 =>
                  let st' : URLMachineState :=
                    { st with
                      url := ap1,
                      buffer := "",
                      pointer := st.pointer + 1,
                      errors := st.errors ++ ap2 }
                  have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                    simp [urlStepFull, hst, stepPathFull_delim toASCII encodeQuery cs base st hdel,
                      h0, hq, hhash, hap, finishStep_succ hlt, st']
                  rw [loop_step_next hstep]
                  have ih := ih_rec (cs.length - st'.pointer) (by dsimp [st']; omega) st' (by dsimp [st']; omega) hst he8 rfl
                  rw [ih, hdrop]
                  simp only [phasePath, splitFirstChar, hqh, Bool.false_eq_true, ↓reduceIte]
                  cases splitFirstChar (fun c => c == '?' || c == '#') (cs.drop (st.pointer + 1)) with
                  | mk pTail tail? =>
                      cases tail? with
                      | none => simp only [st', phasePathBody, hseg, ↓reduceIte, hap, String.toList_empty]
                      | some p => simp only [st', phasePathBody, hseg, ↓reduceIte, hap, String.toList_empty]
            · have hsegf : (ch == '/' || (st.url.isSpecial && ch == '\\')) = false := Bool.eq_false_iff.mpr hseg
              have hnd : (ch == '/' || ch == '?' || ch == '#' || (st.url.isSpecial && ch == '\\')) = false := by
                rcases Bool.or_eq_false_iff.mp hsegf with ⟨h1, h2⟩
                simp [h1, h2, hq, hhash]
              let st' : URLMachineState :=
                { st with
                  buffer := st.buffer ++ utf8PercentEncodeByte inPathEncodeSet ch,
                  pointer := st.pointer + 1,
                  errors := st.errors ++ validateURLUnitAt cs st.pointer ch }
              have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                simp [urlStepFull, hst, stepPathFull_char toASCII encodeQuery cs base st h0 hnd,
                  finishStep_succ hlt, st']
              rw [loop_step_next hstep]
              have ih := ih_rec (cs.length - st'.pointer) (by dsimp [st']; omega) st' (by dsimp [st']; omega) hst he8 rfl
              rw [ih, hdrop]
              simp only [phasePath, splitFirstChar, hqh, Bool.false_eq_true, ↓reduceIte]
              have hbuf_eq : st'.buffer.toList = st.buffer.toList ++ utf8PercentEncodeCharList inPathEncodeSet [ch] := by
                simp [st', String.toList_append, utf8PercentEncodeByte_eq]
              cases hsp2 : splitFirstChar (fun c => c == '?' || c == '#') (cs.drop (st.pointer + 1)) with
              | mk pTail tail? =>
                  cases tail? with
                  | none =>
                      have hnone := splitFirstChar_snd_none hsp2
                      simp only [st', phasePathBody, hsegf, Bool.false_eq_true, ↓reduceIte,
                        validateURLUnitAt_eq_head _ _ _ h0, ← hnone.1, hbuf_eq]
                  | some p2 =>
                      rcases p2 with ⟨d2, tail3⟩
                      have hsome := (splitFirstChar_eq_some_iff (fun c => c == '?' || c == '#')
                        (cs.drop (st.pointer + 1)) pTail d2 tail3).mp hsp2
                      have hd2_nh : isASCIIHexDigit d2 = false := by
                        rcases Bool.or_eq_true_iff.mp hsome.2.1 with hq2 | hh2
                        · rw [eq_of_beq hq2]; decide
                        · rw [eq_of_beq hh2]; decide
                      simp only [st', phasePathBody, hsegf, Bool.false_eq_true, ↓reduceIte,
                        validateURLUnitAt_eq_head _ _ _ h0, hsome.1,
                        validateURLUnitHead_append_nonhex _ _ d2 _ hd2_nh, hbuf_eq]

private theorem loop_pathStart (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .pathStart)
    (he8 : st.encodingIsUTF8 = true) (hbuf : st.buffer = "") :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      phasePathStart st.url st.errors (cs.drop st.pointer) := by
  cases hspec : st.url.isSpecial
  · cases h0 : cs[st.pointer]? with
    | none =>
        have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
        have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .done st.url st.errors := by
          simp [urlStepFull, hst, stepPathStartFull, hspec, h0, finishStep_done_of_le hge]
        rw [loop_step_done hstep]
        simp [hdrop, phasePathStart, hspec]
    | some ch =>
        have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
        have hdrop := drop_succ_eq h0
        by_cases hq : ch = '?'
        · subst hq
          let st' : URLMachineState :=
            { st with url := { st.url with query := some "" }, state := .query, pointer := st.pointer + 1 }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            simp [urlStepFull, hst, stepPathStartFull, hspec, h0, finishStep_succ hlt, st']
          rw [loop_step_next hstep, loop_query toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8]
          simp [hdrop, phasePathStart, phaseQuery, hspec, st', hbuf]
        · by_cases hhash : ch = '#'
          · subst hhash
            let st' : URLMachineState :=
              { st with url := { st.url with fragment := some "" }, state := .fragment, pointer := st.pointer + 1 }
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              simp [urlStepFull, hst, stepPathStartFull, hspec, h0, finishStep_succ hlt, st']
            rw [loop_step_next hstep, loop_fragment toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl ⟨"", rfl⟩]
            simp [hdrop, phasePathStart, hspec, st']
          · by_cases hsl : ch = '/'
            · subst hsl
              let st' : URLMachineState := { st with state := .path, pointer := st.pointer + 1 }
              have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                simp [urlStepFull, hst, stepPathStartFull, hspec, h0, finishStep_succ hlt, st']
              rw [loop_step_next hstep, loop_path toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8]
              simp [hdrop, phasePathStart, hspec, st', hbuf]
            · let st' : URLMachineState := { st with state := .path }
              have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                simp only [urlStepFull, hst, stepPathStartFull, hspec, h0]
                simp [hq, hhash, hsl, finishStep_back st.pointer, st']
              rw [loop_step_next hstep, loop_path toASCII encodeQuery cs base st' hptr rfl he8]
              simp [hdrop, phasePathStart, hspec, st', hbuf]
  · cases h0 : cs[st.pointer]? with
    | none =>
        have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
        have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
        let st' : URLMachineState := { st with state := .path }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepPathStartFull, hspec, h0, finishStep_back st.pointer, st']
        rw [loop_step_next hstep, loop_path toASCII encodeQuery cs base st' hptr rfl he8]
        simp [hdrop, phasePathStart, hspec, st', hbuf]
    | some ch =>
        have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
        have hdrop := drop_succ_eq h0
        by_cases hsl : ch = '/'
        · subst hsl
          let st' : URLMachineState := { st with state := .path, pointer := st.pointer + 1 }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            simp [urlStepFull, hst, stepPathStartFull, hspec, h0, finishStep_succ hlt, st']
          rw [loop_step_next hstep, loop_path toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8]
          simp [hdrop, phasePathStart, hspec, st', hbuf]
        · by_cases hbsl : ch = '\\'
          · subst hbsl
            let st' : URLMachineState :=
              { st with state := .path, pointer := st.pointer + 1, errors := st.errors ++ [.invalidReverseSolidus] }
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              simp [urlStepFull, hst, stepPathStartFull, hspec, h0, finishStep_succ hlt, st']
            rw [loop_step_next hstep, loop_path toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8]
            simp [hdrop, phasePathStart, hspec, st', hbuf]
          · let st' : URLMachineState := { st with state := .path }
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              simp [urlStepFull, hst, stepPathStartFull, hspec, h0, hsl, hbsl, finishStep_back st.pointer, st']
            rw [loop_step_next hstep, loop_path toASCII encodeQuery cs base st' hptr rfl he8]
            simp [hdrop, phasePathStart, hspec, hsl, hbsl, st', hbuf]

private theorem loop_port (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .port)
    (he8 : st.encodingIsUTF8 = true)
    (hbuf : ∀ c ∈ st.buffer.toList, isASCIIDigit c = true) :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      let (pTail, tail?) := splitFirstChar (isAuthDelim st.url.isSpecial) (cs.drop st.pointer)
      let afterAuth := match tail? with | none => [] | some (d, rest) => d :: rest
      phasePort st.url st.errors (st.buffer.toList ++ pTail) afterAuth := by
  have hall_buf : st.buffer.toList.all isASCIIDigit = true := List.all_eq_true.mpr hbuf
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      simp only [hdrop, splitFirstChar, List.append_nil, phasePort, hall_buf, ↓reduceIte]
      by_cases hemp : st.buffer == ""
      · have hemp_l : st.buffer.toList.isEmpty = true := by simpa [string_eq_empty_iff_toList] using hemp
        have hbnil : st.buffer = "" := eq_of_beq hemp
        let st' : URLMachineState := { st with state := .pathStart }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepPortFull, h0, hemp, finishStep_back st.pointer, st']
        rw [loop_step_next hstep, loop_pathStart toASCII encodeQuery cs base st' hptr rfl he8 hbnil]
        simp [hdrop, hemp_l, st']
      · have hemp_f : (st.buffer == "") = false := Bool.eq_false_iff.mpr hemp
        have hemp_l : st.buffer.toList.isEmpty = false := by simpa [string_eq_empty_iff_toList] using hemp_f
        cases hp : parsePortBuffer st.url.scheme st.buffer.toList with
        | error e =>
            have he_eq : e = .portOutOfRange ∧ ¬ (parseDecNatList st.buffer.toList ≤ 65535) := by
              by_cases hle : parseDecNatList st.buffer.toList ≤ 65535
              · by_cases hdef : (defaultPort st.url.scheme).map UInt16.toNat == some (parseDecNatList st.buffer.toList) <;>
                  simp [parsePortBuffer, hle, hdef] at hp
              · simp [parsePortBuffer, hle] at hp
                exact ⟨hp.symm, hle⟩
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ [e]) st.url := by
              simp [urlStepFull, hst, stepPortFull, h0, hemp_f, he_eq.1, he_eq.2]
            rw [loop_step_fail hstep]
            simp [hemp_l]
        | ok pv =>
            have hok : parseDecNatList st.buffer.toList ≤ 65535 ∧
                pv = (if (defaultPort st.url.scheme).map UInt16.toNat == some (parseDecNatList st.buffer.toList)
                      then none else some (UInt16.ofNat (parseDecNatList st.buffer.toList))) := by
              by_cases hle : parseDecNatList st.buffer.toList ≤ 65535
              · refine ⟨hle, ?_⟩
                by_cases hdef : (defaultPort st.url.scheme).map UInt16.toNat == some (parseDecNatList st.buffer.toList)
                · simp [parsePortBuffer, hle, hdef] at hp
                  simp [← hp, hdef]
                · simp [parsePortBuffer, hle, hdef] at hp
                  simp [← hp, hdef]
              · simp [parsePortBuffer, hle] at hp
            let st' : URLMachineState :=
              { st with url := { st.url with port := pv }, buffer := "", state := .pathStart }
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              simp only [urlStepFull, hst, stepPortFull, h0, Option.isNone_none, Option.any_none,
                Bool.false_eq_true, ↓reduceIte, Bool.true_or, hemp_f, hok.1]
              by_cases hdef : (defaultPort st.url.scheme).map UInt16.toNat == some (parseDecNatList st.buffer.toList)
              · have hpv : pv = none := by rw [hok.2]; simp [hdef]
                simp [hdef, finishStep_back st.pointer, st', hpv]
              · have hpv : pv = some (UInt16.ofNat (parseDecNatList st.buffer.toList)) := by rw [hok.2]; simp [hdef]
                simp [hdef, finishStep_back st.pointer, st', hpv]
            rw [loop_step_next hstep, loop_pathStart toASCII encodeQuery cs base st' hptr rfl he8 rfl]
            simp [hdrop, hemp_l, st']
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hdig : isASCIIDigit ch
      · have hnd : isAuthDelim st.url.isSpecial ch = false := by
          unfold isAuthDelim
          have h1 : ch ≠ '/' := fun h => by subst h; cases hdig
          have h2 : ch ≠ '?' := fun h => by subst h; cases hdig
          have h3 : ch ≠ '#' := fun h => by subst h; cases hdig
          have h4 : ch ≠ '\\' := fun h => by subst h; cases hdig
          simp [h1, h2, h3, h4]
        let st' : URLMachineState := { st with buffer := st.buffer.push ch, pointer := st.pointer + 1 }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepPortFull, h0, hdig, finishStep_succ hlt, st']
        have hbuf' : ∀ c ∈ st'.buffer.toList, isASCIIDigit c = true := by
          intro c hc
          simp only [st', string_push_toList, List.mem_append, List.mem_singleton] at hc
          rcases hc with h | rfl
          · exact hbuf c h
          · exact hdig
        rw [loop_step_next hstep]
        have ih := loop_port toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst he8 hbuf'
        rw [ih, hdrop]
        simp only [splitFirstChar, hnd, Bool.false_eq_true, ↓reduceIte, st', string_push_toList,
          List.append_assoc, List.singleton_append]
      · by_cases hdelim : isAuthDelim st.url.isSpecial ch
        · rw [hdrop]
          simp only [splitFirstChar, hdelim, ↓reduceIte, phasePort, List.append_nil, hall_buf]
          have hd_port : ((cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
              cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#') ||
              (st.url.isSpecial && cs[st.pointer]? == some '\\') || (none : Option ParserState).isSome) = true := by
            simp [hostDelim_step h0, hdelim]
          by_cases hemp : st.buffer == ""
          · have hemp_l : st.buffer.toList.isEmpty = true := by simpa [string_eq_empty_iff_toList] using hemp
            have hbnil : st.buffer = "" := eq_of_beq hemp
            let st' : URLMachineState := { st with state := .pathStart }
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              unfold urlStepFull stepPortFull
              rw [hst]; dsimp only; rw [hd_port]
              simp [h0, hdig, hemp, finishStep_back st.pointer, st']
            rw [loop_step_next hstep, loop_pathStart toASCII encodeQuery cs base st' hptr rfl he8 hbnil]
            simp [hdrop, hemp_l, st']
          · have hemp_f : (st.buffer == "") = false := Bool.eq_false_iff.mpr hemp
            have hemp_l : st.buffer.toList.isEmpty = false := by simpa [string_eq_empty_iff_toList] using hemp_f
            cases hp : parsePortBuffer st.url.scheme st.buffer.toList with
            | error e =>
                have he_eq : e = .portOutOfRange ∧ ¬ (parseDecNatList st.buffer.toList ≤ 65535) := by
                  by_cases hle : parseDecNatList st.buffer.toList ≤ 65535
                  · by_cases hdef : (defaultPort st.url.scheme).map UInt16.toNat == some (parseDecNatList st.buffer.toList) <;>
                      simp [parsePortBuffer, hle, hdef] at hp
                  · simp [parsePortBuffer, hle] at hp
                    exact ⟨hp.symm, hle⟩
                have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ [e]) st.url := by
                  unfold urlStepFull stepPortFull
                  rw [hst]; dsimp only; rw [hd_port]
                  simp [h0, hdig, hemp_f, he_eq.1, he_eq.2]
                rw [loop_step_fail hstep]
                simp [hemp_l]
            | ok pv =>
                have hok : parseDecNatList st.buffer.toList ≤ 65535 ∧
                    pv = (if (defaultPort st.url.scheme).map UInt16.toNat == some (parseDecNatList st.buffer.toList)
                          then none else some (UInt16.ofNat (parseDecNatList st.buffer.toList))) := by
                  by_cases hle : parseDecNatList st.buffer.toList ≤ 65535
                  · refine ⟨hle, ?_⟩
                    by_cases hdef : (defaultPort st.url.scheme).map UInt16.toNat == some (parseDecNatList st.buffer.toList)
                    · simp [parsePortBuffer, hle, hdef] at hp
                      simp [← hp, hdef]
                    · simp [parsePortBuffer, hle, hdef] at hp
                      simp [← hp, hdef]
                  · simp [parsePortBuffer, hle] at hp
                let st' : URLMachineState :=
                  { st with url := { st.url with port := pv }, buffer := "", state := .pathStart }
                have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                  unfold urlStepFull stepPortFull
                  rw [hst]; dsimp only; rw [hd_port]
                  simp only [h0, hdig, Option.any_some, Bool.false_eq_true, ↓reduceIte, hemp_f,
                    hok.1]
                  by_cases hdef : (defaultPort st.url.scheme).map UInt16.toNat == some (parseDecNatList st.buffer.toList)
                  · have hpv : pv = none := by rw [hok.2]; simp [hdef]
                    simp [hdef, finishStep_back st.pointer, st', hpv]
                  · have hpv : pv = some (UInt16.ofNat (parseDecNatList st.buffer.toList)) := by rw [hok.2]; simp [hdef]
                    simp [hdef, finishStep_back st.pointer, st', hpv]
                rw [loop_step_next hstep, loop_pathStart toASCII encodeQuery cs base st' hptr rfl he8 rfl]
                simp [hdrop, hemp_l, st']
        · have hdelimf : isAuthDelim st.url.isSpecial ch = false := Bool.eq_false_iff.mpr hdelim
          have hd_port : ((cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
              cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#') ||
              (st.url.isSpecial && cs[st.pointer]? == some '\\') || (none : Option ParserState).isSome) = false := by
            simp [hostDelim_step h0, hdelimf]
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ [.portInvalid]) st.url := by
            unfold urlStepFull stepPortFull
            rw [hst]; dsimp only; rw [hd_port]
            simp [h0, hdig]
          rw [loop_step_fail hstep, hdrop]
          simp only [splitFirstChar, hdelimf, Bool.false_eq_true, ↓reduceIte,
            phasePort]
          have hnot_all : (st.buffer.toList ++ ch :: (splitFirstChar (isAuthDelim st.url.isSpecial) (cs.drop (st.pointer + 1))).1).all isASCIIDigit = false := by
            simp [List.all_append, hdig]
          simp [hnot_all]
termination_by cs.length - st.pointer

private def phaseHostPortSplit (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (hChars : List Char) (p? : Option (List Char)) (afterAuth : List Char) : ParseOutcome URLRecord :=
  match p? with
  | some pChars =>
      if hChars.isEmpty then
        { value := none, errors := errs ++ [.hostMissing] }
      else
        let hRes := hostFn toASCII (String.ofList hChars) (!url.isSpecial)
        let errs1 := errs ++ hRes.errors
        match hRes.value with
        | none => { value := none, errors := errs1 }
        | some h => phasePort { url with host := some h } errs1 pChars afterAuth
  | none =>
      if url.isSpecial && hChars.isEmpty then
        { value := none, errors := errs ++ [.hostMissing] }
      else
        let hRes := hostFn toASCII (String.ofList hChars) (!url.isSpecial)
        let errs1 := errs ++ hRes.errors
        match hRes.value with
        | none => { value := none, errors := errs1 }
        | some h => phasePathStart { url with host := some h } errs1 afterAuth

private theorem phaseHostPort_eq_split (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (hostPort afterAuth : List Char) :
    phaseHostPort hostFn toASCII url errs hostPort afterAuth =
      let (hChars, p?) := splitHostPort false hostPort
      phaseHostPortSplit hostFn toASCII url errs hChars p? afterAuth := by
  unfold phaseHostPort phaseHostPortSplit
  cases splitHostPort false hostPort
  rename_i p
  cases p <;> rfl

private theorem loop_host (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .host)
    (he8 : st.encodingIsUTF8 = true) :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      let (hpTail, tail?) := splitFirstChar (isAuthDelim st.url.isSpecial) (cs.drop st.pointer)
      let afterAuth := match tail? with | none => [] | some (d, rest) => d :: rest
      let (hTail, p?) := splitHostPort st.insideBrackets hpTail
      phaseHostPortSplit @@hostParser toASCII st.url st.errors (st.buffer.toList ++ hTail) p? afterAuth := by
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      simp only [hdrop, splitFirstChar, splitHostPort, List.append_nil, phaseHostPortSplit]
      have hemp_eq : (st.buffer == "") = st.buffer.toList.isEmpty := string_eq_empty_iff_toList st.buffer
      by_cases hsp_emp : st.url.isSpecial && (st.buffer == "")
      · have hsp_emp_l : (st.url.isSpecial && st.buffer.toList.isEmpty) = true := by simpa [hemp_eq] using hsp_emp
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ [.hostMissing]) st.url := by
          simp [urlStepFull, hst, stepHostFull, h0, hsp_emp]
        rw [loop_step_fail hstep]
        simp [hsp_emp_l]
      · have hsp_emp_l : (st.url.isSpecial && st.buffer.toList.isEmpty) = false := by
          simpa [hemp_eq] using Bool.eq_false_iff.mpr hsp_emp
        simp only [hsp_emp_l, Bool.false_eq_true, ↓reduceIte]
        cases hres : hostParser toASCII (String.ofList st.buffer.toList) (!st.url.isSpecial) with
        | mk h? herrs =>
            have hres' : hostParser toASCII st.buffer (!st.url.isSpecial) = ⟨h?, herrs⟩ := by
              simpa [String.ofList_toList] using hres
            cases h? with
            | none =>
                have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ herrs) st.url := by
                  simp [urlStepFull, hst, stepHostFull, h0, hsp_emp, hres']
                rw [loop_step_fail hstep]
            | some h =>
                let u' := { st.url with host := some h }
                let st' : URLMachineState :=
                  { st with url := u', buffer := "", state := .pathStart, errors := st.errors ++ herrs }
                have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                  simp [urlStepFull, hst, stepHostFull, h0, hsp_emp, hres', finishStep_back st.pointer, st', u']
                rw [loop_step_next hstep, loop_pathStart toASCII encodeQuery cs base st' hptr rfl he8 rfl]
                simp [hdrop, st', u']
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hcol : ch = ':'
      · subst hcol
        have hnd : isAuthDelim st.url.isSpecial ':' = false := by
          unfold isAuthDelim; cases st.url.isSpecial <;> decide
        rw [hdrop]
        simp only [splitFirstChar, hnd, Bool.false_eq_true, ↓reduceIte]
        by_cases hin : st.insideBrackets
        · let st' : URLMachineState := { st with buffer := st.buffer.push ':', pointer := st.pointer + 1 }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            simp [urlStepFull, hst, stepHostFull, h0, hin, finishStep_succ hlt, st']
          rw [loop_step_next hstep]
          have ih := loop_host toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst he8
          rw [ih]
          simp [hin, splitHostPort, st', List.append_assoc]
        · have hinf : st.insideBrackets = false := Bool.eq_false_iff.mpr hin
          simp only [hinf, splitHostPort, List.append_nil, phaseHostPortSplit]
          have hemp_eq : (st.buffer == "") = st.buffer.toList.isEmpty := string_eq_empty_iff_toList st.buffer
          by_cases hemp : st.buffer == ""
          · have hemp_l : st.buffer.toList.isEmpty = true := by simpa [hemp_eq] using hemp
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ [.hostMissing]) st.url := by
              simp [urlStepFull, hst, stepHostFull, h0, hinf, hemp]
            rw [loop_step_fail hstep]
            simp [hemp_l]
          · have hemp_l : st.buffer.toList.isEmpty = false := by simpa [hemp_eq] using Bool.eq_false_iff.mpr hemp
            simp only [hemp_l, Bool.false_eq_true, ↓reduceIte]
            cases hres : hostParser toASCII (String.ofList st.buffer.toList) (!st.url.isSpecial) with
            | mk h? herrs =>
                have hres' : hostParser toASCII st.buffer (!st.url.isSpecial) = ⟨h?, herrs⟩ := by
                  simpa [String.ofList_toList] using hres
                cases h? with
                | none =>
                    have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ herrs) st.url := by
                      simp [urlStepFull, hst, stepHostFull, h0, hinf, hemp, hres']
                    rw [loop_step_fail hstep]
                | some h =>
                    let u' := { st.url with host := some h }
                    let st' : URLMachineState :=
                      { st with url := u', buffer := "", state := .port, pointer := st.pointer + 1, errors := st.errors ++ herrs }
                    have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                      simp [urlStepFull, hst, stepHostFull, h0, hinf, hemp, hres', finishStep_succ hlt, st', u']
                    rw [loop_step_next hstep,
                      loop_port toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8 (fun _ hmem => by simp [st'] at hmem)]
                    simp [st', u', URLRecord.isSpecial]
      · by_cases hdelim : isAuthDelim st.url.isSpecial ch
        · have hd_step : ((cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
              cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#') ||
              (st.url.isSpecial && cs[st.pointer]? == some '\\')) = true := by
            rw [hostDelim_step h0]; exact hdelim
          rw [hdrop]
          simp only [splitFirstChar, hdelim, ↓reduceIte, splitHostPort, List.append_nil, phaseHostPortSplit]
          have hemp_eq : (st.buffer == "") = st.buffer.toList.isEmpty := string_eq_empty_iff_toList st.buffer
          by_cases hsp_emp : st.url.isSpecial && (st.buffer == "")
          · have hsp_emp_l : (st.url.isSpecial && st.buffer.toList.isEmpty) = true := by simpa [hemp_eq] using hsp_emp
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ [.hostMissing]) st.url := by
              unfold urlStepFull stepHostFull
              rw [hst]; dsimp only
              simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              rw [hd_step]
              simp [h0, hcol, hsp_emp]
            rw [loop_step_fail hstep]
            simp [hsp_emp_l]
          · have hsp_emp_l : (st.url.isSpecial && st.buffer.toList.isEmpty) = false := by
              simpa [hemp_eq] using Bool.eq_false_iff.mpr hsp_emp
            simp only [hsp_emp_l, Bool.false_eq_true, ↓reduceIte]
            cases hres : hostParser toASCII (String.ofList st.buffer.toList) (!st.url.isSpecial) with
            | mk h? herrs =>
                have hres' : hostParser toASCII st.buffer (!st.url.isSpecial) = ⟨h?, herrs⟩ := by
                  simpa [String.ofList_toList] using hres
                cases h? with
                | none =>
                    have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ herrs) st.url := by
                      unfold urlStepFull stepHostFull
                      rw [hst]; dsimp only
                      simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      rw [hd_step]
                      simp [h0, hcol, hsp_emp, hres']
                    rw [loop_step_fail hstep]
                | some h =>
                    let u' := { st.url with host := some h }
                    let st' : URLMachineState :=
                      { st with url := u', buffer := "", state := .pathStart, errors := st.errors ++ herrs }
                    have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                      unfold urlStepFull stepHostFull
                      rw [hst]; dsimp only
                      simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      rw [hd_step]
                      simp [h0, hcol, hsp_emp, hres', finishStep_back st.pointer, st', u']
                    rw [loop_step_next hstep, loop_pathStart toASCII encodeQuery cs base st' hptr rfl he8 rfl]
                    simp [hdrop, st', u']
        · have hnd : isAuthDelim st.url.isSpecial ch = false := Bool.eq_false_iff.mpr hdelim
          have hd_step : ((cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
              cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#') ||
              (st.url.isSpecial && cs[st.pointer]? == some '\\')) = false := by
            rw [hostDelim_step h0]; exact hnd
          let inside' := if ch == '[' then true else if ch == ']' then false else st.insideBrackets
          let st' : URLMachineState :=
            { st with buffer := st.buffer.push ch, insideBrackets := inside', pointer := st.pointer + 1 }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            unfold urlStepFull stepHostFull
            rw [hst]; dsimp only
            simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hd_step]
            by_cases hcbr : ch = '['
            · subst hcbr; simp [hst, h0, finishStep_succ hlt, st', inside']
            · by_cases hrb : ch = ']'
              · subst hrb; simp [hst, h0, finishStep_succ hlt, st', inside']
              · simp [hst, h0, hcol, hcbr, hrb, finishStep_succ hlt, st', inside']
          rw [loop_step_next hstep]
          have ih := loop_host toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst he8
          rw [ih, hdrop]
          simp only [splitFirstChar, hnd, Bool.false_eq_true, ↓reduceIte, st', inside', string_push_toList]
          cases hin : st.insideBrackets
          · by_cases hcbr : ch = '['
            · subst hcbr; simp [splitHostPort, List.append_assoc]
            · by_cases hrb : ch = ']'
              · subst hrb; simp [splitHostPort, List.append_assoc]
              · simp [splitHostPort, hcol, hcbr, hrb, List.append_assoc]
          · simp [splitHostPort, List.append_assoc]
termination_by cs.length - st.pointer

private def phaseAuthorityWithState (atSeen pwdSeen : Bool)
    (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (restAuth afterAuth : List Char) : ParseOutcome URLRecord :=
  match splitLastChar (· == '@') restAuth with
  | none =>
      if atSeen && restAuth.isEmpty then
        { value := none, errors := errs ++ [.hostMissing] }
      else
        phaseHostPort hostFn toASCII url errs restAuth afterAuth
  | some (pre, _, hostPort) =>
      let segs := splitOnChar '@' pre
      let (u', p', _) := foldUserinfoSegments atSeen pwdSeen url.username url.password segs
      let errs1 := errs ++ List.replicate segs.length .invalidCredentials
      if hostPort.isEmpty then
        { value := none, errors := errs1 ++ [.hostMissing] }
      else
        phaseHostPort hostFn toASCII { url with username := u', password := p' }
          errs1 hostPort afterAuth

private theorem phaseAuthority_eq_withState (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    phaseAuthority hostFn toASCII url errs cs =
      let (authChars, tail?) := splitFirstChar (isAuthDelim url.isSpecial) cs
      let afterAuth := match tail? with | none => [] | some (d, rest) => d :: rest
      phaseAuthorityWithState false false hostFn toASCII url errs authChars afterAuth := by
  unfold phaseAuthority phaseAuthorityWithState
  dsimp only
  cases splitLastChar (· == '@') (splitFirstChar (isAuthDelim url.isSpecial) cs).1 with
  | none => simp
  | some _ => rfl

private theorem loop_authority (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .authority)
    (he8 : st.encodingIsUTF8 = true) (hbr : st.insideBrackets = false)
    (hlen : st.buffer.toList.length ≤ st.pointer)
    (hdrop_buf : cs.drop (st.pointer - st.buffer.toList.length) = st.buffer.toList ++ cs.drop st.pointer)
    (hnodelim : ∀ c ∈ st.buffer.toList, isAuthDelim st.url.isSpecial c = false ∧ c ≠ '@') :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      let (restTail, tail?) := splitFirstChar (isAuthDelim st.url.isSpecial) (cs.drop st.pointer)
      let afterAuth := match tail? with | none => [] | some (d, rest) => d :: rest
      phaseAuthorityWithState st.atSignSeen st.passwordTokenSeen @hostParser toASCII st.url st.errors
        (st.buffer.toList ++ restTail) afterAuth := by
  have hno_at_buf : ∀ c ∈ st.buffer.toList, (c == '@') = false := fun c hc => beq_false_of_ne (hnodelim c hc).2
  have hno_delim_buf : ∀ c ∈ st.buffer.toList, isAuthDelim st.url.isSpecial c = false := fun c hc => (hnodelim c hc).1
  have hemp_eq : (st.buffer == "") = st.buffer.toList.isEmpty := string_eq_empty_iff_toList st.buffer
  have hlen_eq : st.buffer.length = st.buffer.toList.length := string_length_eq_toList st.buffer
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      have hlast_none : splitLastChar (· == '@') st.buffer.toList = none :=
        (splitLastChar_eq_none_iff (· == '@') st.buffer.toList).mpr hno_at_buf
      simp only [hdrop, splitFirstChar, List.append_nil, phaseAuthorityWithState, hlast_none]
      by_cases hat_emp : st.atSignSeen && (st.buffer == "")
      · have hat_emp_l : (st.atSignSeen && st.buffer.toList.isEmpty) = true := by simpa [hemp_eq] using hat_emp
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ [.hostMissing]) st.url := by
          simp [urlStepFull, hst, stepAuthorityFull, h0, hat_emp]
        rw [loop_step_fail hstep]
        simp [hat_emp_l]
      · have hat_emp_l : (st.atSignSeen && st.buffer.toList.isEmpty) = false := by
          simpa [hemp_eq] using Bool.eq_false_iff.mpr hat_emp
        let st' : URLMachineState :=
          { st with buffer := "", state := .host, pointer := st.pointer - st.buffer.toList.length }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepAuthorityFull, h0, hat_emp, hlen_eq]
          rw [finishStep_backN hlen]
        have hptr' : st'.pointer ≤ cs.length := by dsimp [st']; omega
        rw [loop_step_next hstep, loop_host toASCII encodeQuery cs base st' hptr' rfl he8]
        have hdrop' : cs.drop st'.pointer = st.buffer.toList := by simpa [st', hdrop] using hdrop_buf
        have hsp_buf : splitFirstChar (isAuthDelim st.url.isSpecial) st.buffer.toList = (st.buffer.toList, none) := by
          simpa using splitFirstChar_append_none (isAuthDelim st.url.isSpecial) st.buffer.toList [] hno_delim_buf (by simp [splitFirstChar])
        simp [hat_emp_l, hdrop', hsp_buf, st', hbr, phaseHostPort_eq_split]
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hat : ch = '@'
      · subst hat
        have hnd : isAuthDelim st.url.isSpecial '@' = false := by
          unfold isAuthDelim; cases st.url.isSpecial <;> decide
        let raw := if st.atSignSeen then ['%', '4', '0'] ++ st.buffer.toList else st.buffer.toList
        let f := foldUserinfoBuffer raw st.url.username st.url.password st.passwordTokenSeen
        let st' : URLMachineState :=
          { st with
            url := { st.url with username := f.1, password := f.2.1 },
            buffer := "",
            atSignSeen := true,
            passwordTokenSeen := f.2.2,
            pointer := st.pointer + 1,
            errors := st.errors ++ [.invalidCredentials] }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          by_cases hatseen : st.atSignSeen
          · simp [urlStepFull, hst, stepAuthorityFull, h0, hatseen, String.toList_append,
              finishStep_succ hlt, st', f, raw]
          · simp [urlStepFull, hst, stepAuthorityFull, h0, hatseen, finishStep_succ hlt, st', f, raw]
        rw [loop_step_next hstep]
        have ih := loop_authority toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst he8 hbr
          (by simp [st']) (by simp [st']) (fun _ hmem => by simp [st'] at hmem)
        have hspec_eq : ({ st.url with username := f.1, password := f.2.1 } : URLRecord).isSpecial = st.url.isSpecial := rfl
        simp only [st', phaseAuthorityWithState, String.toList_empty, List.nil_append] at ih
        rw [hspec_eq] at ih
        cases hsp2 : splitFirstChar (isAuthDelim st.url.isSpecial) (cs.drop (st.pointer + 1)) with
        | mk restTail2 tail? =>
            rw [hsp2] at ih
            rw [ih, hdrop]
            simp only [splitFirstChar, hnd, Bool.false_eq_true, ↓reduceIte, hsp2, phaseAuthorityWithState]
            cases hlast2 : splitLastChar (· == '@') restTail2 with
            | none =>
                have hlast_full : splitLastChar (· == '@') (st.buffer.toList ++ '@' :: restTail2) =
                    some (st.buffer.toList, '@', restTail2) := by
                  have hright : splitLastChar (· == '@') ('@' :: restTail2) = some ([], '@', restTail2) := by
                    simp [splitLastChar, hlast2]
                  simpa using splitLastChar_append_some (· == '@') st.buffer.toList ('@' :: restTail2) [] '@' restTail2 hright
                have hsegs : splitOnChar '@' st.buffer.toList = [st.buffer.toList] :=
                  splitOnChar_none '@' st.buffer.toList (fun c hc => (hnodelim c hc).2)
                simp [hlast_full, hsegs, foldUserinfoSegments, f, raw]
            | some p =>
                rcases p with ⟨pre2, d2, hostPort⟩
                have hd2 : d2 = '@' := eq_of_beq ((splitLastChar_eq_some_iff (· == '@') restTail2 pre2 d2 hostPort).mp hlast2).2.1
                subst hd2
                have hlast_full : splitLastChar (· == '@') (st.buffer.toList ++ '@' :: restTail2) =
                    some (st.buffer.toList ++ '@' :: pre2, '@', hostPort) := by
                  have hright : splitLastChar (· == '@') ('@' :: restTail2) = some ('@' :: pre2, '@', hostPort) := by
                    simp [splitLastChar, hlast2]
                  exact splitLastChar_append_some (· == '@') st.buffer.toList ('@' :: restTail2) ('@' :: pre2) '@' hostPort hright
                have hsegs : splitOnChar '@' (st.buffer.toList ++ '@' :: pre2) = st.buffer.toList :: splitOnChar '@' pre2 :=
                  splitOnChar_append_no_left '@' st.buffer.toList pre2 (fun c hc => (hnodelim c hc).2)
                rw [hlast_full]
                dsimp only
                rw [hsegs]
                simp [foldUserinfoSegments, List.length_cons, List.replicate_succ,
                  List.append_assoc, f, raw]
      · by_cases hdelim : isAuthDelim st.url.isSpecial ch
        · have hd_step : ((cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
              cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#') ||
              (st.url.isSpecial && cs[st.pointer]? == some '\\')) = true := by
            rw [hostDelim_step h0]; exact hdelim
          have hlast_none : splitLastChar (· == '@') st.buffer.toList = none :=
            (splitLastChar_eq_none_iff (· == '@') st.buffer.toList).mpr hno_at_buf
          rw [hdrop]
          simp only [splitFirstChar, hdelim, ↓reduceIte, List.append_nil, phaseAuthorityWithState, hlast_none]
          by_cases hat_emp : st.atSignSeen && (st.buffer == "")
          · have hat_emp_l : (st.atSignSeen && st.buffer.toList.isEmpty) = true := by simpa [hemp_eq] using hat_emp
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ [.hostMissing]) st.url := by
              unfold urlStepFull stepAuthorityFull
              rw [hst]; dsimp only; rw [hd_step]
              simp [h0, hat, hat_emp]
            rw [loop_step_fail hstep]
            simp [hat_emp_l]
          · have hat_emp_l : (st.atSignSeen && st.buffer.toList.isEmpty) = false := by
              simpa [hemp_eq] using Bool.eq_false_iff.mpr hat_emp
            let st' : URLMachineState :=
              { st with buffer := "", state := .host, pointer := st.pointer - st.buffer.toList.length }
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              unfold urlStepFull stepAuthorityFull
              rw [hst]; dsimp only; rw [hd_step]
              simp [h0, hat, hat_emp, hlen_eq]
              rw [finishStep_backN hlen]
            have hptr' : st'.pointer ≤ cs.length := by dsimp [st']; omega
            rw [loop_step_next hstep, loop_host toASCII encodeQuery cs base st' hptr' rfl he8]
            have hdrop' : cs.drop st'.pointer = st.buffer.toList ++ ch :: cs.drop (st.pointer + 1) := by
              simpa [st', hdrop] using hdrop_buf
            have hsp_buf : splitFirstChar (isAuthDelim st.url.isSpecial) (st.buffer.toList ++ ch :: cs.drop (st.pointer + 1)) =
                (st.buffer.toList, some (ch, cs.drop (st.pointer + 1))) := by
              simpa using splitFirstChar_append_some (isAuthDelim st.url.isSpecial) st.buffer.toList (ch :: cs.drop (st.pointer + 1))
                [] ch (cs.drop (st.pointer + 1)) hno_delim_buf (by simp [splitFirstChar, hdelim])
            simp [hat_emp_l, hdrop', hsp_buf, st', hbr, phaseHostPort_eq_split]
        · have hnd : isAuthDelim st.url.isSpecial ch = false := Bool.eq_false_iff.mpr hdelim
          have hd_step : ((cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
              cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#') ||
              (st.url.isSpecial && cs[st.pointer]? == some '\\')) = false := by
            rw [hostDelim_step h0]; exact hnd
          let st' : URLMachineState := { st with buffer := st.buffer.push ch, pointer := st.pointer + 1 }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            unfold urlStepFull stepAuthorityFull
            rw [hst]; dsimp only; rw [hd_step]
            simp [hst, h0, hat, finishStep_succ hlt, st']
          have hlen' : st'.buffer.toList.length ≤ st'.pointer := by simp [st']; omega
          have hdrop' : cs.drop (st'.pointer - st'.buffer.toList.length) = st'.buffer.toList ++ cs.drop st'.pointer := by
            have hsub : st'.pointer - st'.buffer.toList.length = st.pointer - st.buffer.toList.length := by
              simp [st']
            rw [hsub, hdrop_buf, hdrop]
            simp [st', List.append_assoc]
          have hnodelim' : ∀ c ∈ st'.buffer.toList, isAuthDelim st'.url.isSpecial c = false ∧ c ≠ '@' := by
            intro c hc
            simp only [st', string_push_toList, List.mem_append, List.mem_singleton] at hc
            rcases hc with h | rfl
            · exact hnodelim c h
            · exact ⟨hnd, hat⟩
          rw [loop_step_next hstep]
          have ih := loop_authority toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst he8 hbr hlen' hdrop' hnodelim'
          rw [ih, hdrop]
          simp only [splitFirstChar, hnd, Bool.false_eq_true, ↓reduceIte, st', string_push_toList,
            List.append_assoc, List.singleton_append]
termination_by cs.length - st.pointer

private def phaseFileHostSplit (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (fhChars afterFH : List Char) : ParseOutcome URLRecord :=
  if isWindowsDriveLetter (String.ofList fhChars) then
    phasePath url (errs ++ [.fileInvalidWindowsDriveLetterHost]) fhChars afterFH
  else if fhChars.isEmpty then
    phasePathStart { url with host := some .empty } errs afterFH
  else
    let hRes := hostFn toASCII (String.ofList fhChars) false
    let errs1 := errs ++ hRes.errors
    match hRes.value with
    | none => { value := none, errors := errs1 }
    | some h => phasePathStart { url with host := some (fileLocalhost h) } errs1 afterFH

private theorem phaseFileHost_eq_split (hostFn : ToASCIIFn → String → Bool → ParseOutcome Host)
    (toASCII : ToASCIIFn) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) :
    phaseFileHost hostFn toASCII url errs cs =
      let (fhChars, tail?) := splitFirstChar isFileHostDelim cs
      let afterFH := match tail? with | none => [] | some (d, rest) => d :: rest
      phaseFileHostSplit hostFn toASCII url errs fhChars afterFH :=
  rfl

private theorem host_beq_domain (h : Host) (s : String) :
    (h == .domain s) = match h with | .domain d => d == s | _ => false := by
  cases h <;> rfl

private theorem loop_fileHost (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .fileHost)
    (he8 : st.encodingIsUTF8 = true) (hfile : st.url.scheme = "file") :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      let (fhTail, tail?) := splitFirstChar isFileHostDelim (cs.drop st.pointer)
      let afterFH := match tail? with | none => [] | some (d, rest) => d :: rest
      phaseFileHostSplit @hostParser toASCII st.url st.errors (st.buffer.toList ++ fhTail) afterFH := by
  have hsp_file : st.url.isSpecial = true := by simp [URLRecord.isSpecial, hfile, isSpecialScheme]
  have hemp_eq : (st.buffer == "") = st.buffer.toList.isEmpty := string_eq_empty_iff_toList st.buffer
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      simp only [hdrop, splitFirstChar, List.append_nil, phaseFileHostSplit]
      by_cases hwd : isWindowsDriveLetter (String.ofList st.buffer.toList)
      · have hwd' : isWindowsDriveLetter st.buffer = true := by simpa [String.ofList_toList] using hwd
        let st' : URLMachineState :=
          { st with state := .path, errors := st.errors ++ [.fileInvalidWindowsDriveLetterHost] }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepFileHostFull, h0, hwd', finishStep_back st.pointer, st']
        rw [loop_step_next hstep, loop_path toASCII encodeQuery cs base st' hptr rfl he8]
        simp [hdrop, hwd', st']
      · have hwd' : isWindowsDriveLetter st.buffer = false := by simpa [String.ofList_toList] using hwd
        by_cases hemp : st.buffer == ""
        · have hemp_l : st.buffer.toList.isEmpty = true := by simpa [hemp_eq] using hemp
          have hbnil : st.buffer = "" := eq_of_beq hemp
          let st' : URLMachineState := { st with url := { st.url with host := some .empty }, state := .pathStart }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            simp [urlStepFull, hst, stepFileHostFull, h0, hwd', hemp, finishStep_back st.pointer, st']
          rw [loop_step_next hstep, loop_pathStart toASCII encodeQuery cs base st' hptr rfl he8 hbnil]
          simp [hdrop, hwd', hemp_l, st']
        · have hemp_l : st.buffer.toList.isEmpty = false := by simpa [hemp_eq] using Bool.eq_false_iff.mpr hemp
          simp only [hwd, hemp_l, Bool.false_eq_true, ↓reduceIte]
          cases hres : hostParser toASCII (String.ofList st.buffer.toList) false with
          | mk h? herrs =>
              have hres' : hostParser toASCII st.buffer (!st.url.isSpecial) = ⟨h?, herrs⟩ := by
                simpa [hsp_file, String.ofList_toList] using hres
              cases h? with
              | none =>
                  have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ herrs) st.url := by
                    simp [urlStepFull, hst, stepFileHostFull, h0, hwd', hemp, hres']
                  rw [loop_step_fail hstep]
              | some h =>
                  let st' : URLMachineState :=
                    { st with
                      url := { st.url with host := some (fileLocalhost h) },
                      buffer := "",
                      state := .pathStart,
                      errors := st.errors ++ herrs }
                  have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                    cases h
                    · rename_i d; by_cases hd : d = "localhost" <;>
                        simp [urlStepFull, hst, stepFileHostFull, h0, hwd', hemp,
                          hres', finishStep_back st.pointer, st', host_beq_domain, fileLocalhost, hd]
                    all_goals simp [urlStepFull, hst, stepFileHostFull, h0, hwd', hemp,
                      hres', finishStep_back st.pointer, st', host_beq_domain, fileLocalhost]
                  rw [loop_step_next hstep, loop_pathStart toASCII encodeQuery cs base st' hptr rfl he8 rfl]
                  simp [hdrop, st']
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hdelim : isFileHostDelim ch
      · have hd_step : (cs[st.pointer]?.isNone || cs[st.pointer]? == some '/' ||
            cs[st.pointer]? == some '\\' || cs[st.pointer]? == some '?' || cs[st.pointer]? == some '#') = true := by
          simp only [isFileHostDelim, Bool.or_eq_true] at hdelim
          rcases hdelim with (((h1 | h2) | h3) | h4) <;> simp_all
        rw [hdrop]
        simp only [splitFirstChar, hdelim, ↓reduceIte, List.append_nil, phaseFileHostSplit]
        by_cases hwd : isWindowsDriveLetter (String.ofList st.buffer.toList)
        · have hwd' : isWindowsDriveLetter st.buffer = true := by simpa [String.ofList_toList] using hwd
          let st' : URLMachineState :=
            { st with state := .path, errors := st.errors ++ [.fileInvalidWindowsDriveLetterHost] }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            unfold urlStepFull stepFileHostFull
            rw [hst]; dsimp only; rw [hd_step]
            simp [hwd', finishStep_back st.pointer, st']
          rw [loop_step_next hstep, loop_path toASCII encodeQuery cs base st' hptr rfl he8]
          simp [hdrop, hwd', st']
        · have hwd' : isWindowsDriveLetter st.buffer = false := by simpa [String.ofList_toList] using hwd
          by_cases hemp : st.buffer == ""
          · have hemp_l : st.buffer.toList.isEmpty = true := by simpa [hemp_eq] using hemp
            have hbnil : st.buffer = "" := eq_of_beq hemp
            let st' : URLMachineState := { st with url := { st.url with host := some .empty }, state := .pathStart }
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              unfold urlStepFull stepFileHostFull
              rw [hst]; dsimp only; rw [hd_step]
              simp [hwd', hemp, finishStep_back st.pointer, st']
            rw [loop_step_next hstep, loop_pathStart toASCII encodeQuery cs base st' hptr rfl he8 hbnil]
            simp [hdrop, hwd', hemp_l, st']
          · have hemp_l : st.buffer.toList.isEmpty = false := by simpa [hemp_eq] using Bool.eq_false_iff.mpr hemp
            simp only [hwd, hemp_l, Bool.false_eq_true, ↓reduceIte]
            cases hres : hostParser toASCII (String.ofList st.buffer.toList) false with
            | mk h? herrs =>
                have hres' : hostParser toASCII st.buffer (!st.url.isSpecial) = ⟨h?, herrs⟩ := by
                  simpa [hsp_file, String.ofList_toList] using hres
                cases h? with
                | none =>
                    have hstep : urlStepFull toASCII encodeQuery cs base none st = .fail (st.errors ++ herrs) st.url := by
                      unfold urlStepFull stepFileHostFull
                      rw [hst]; dsimp only; rw [hd_step]
                      simp [hwd', hemp, hres']
                    rw [loop_step_fail hstep]
                | some h =>
                    let st' : URLMachineState :=
                      { st with
                        url := { st.url with host := some (fileLocalhost h) },
                        buffer := "",
                        state := .pathStart,
                        errors := st.errors ++ herrs }
                    have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                      unfold urlStepFull stepFileHostFull
                      rw [hst]; dsimp only; rw [hd_step]
                      cases h
                      · rename_i d; by_cases hd : d = "localhost" <;>
                          simp [hwd', hemp, hres', finishStep_back st.pointer, st', host_beq_domain, fileLocalhost, hd]
                      all_goals simp [hwd', hemp, hres', finishStep_back st.pointer, st', host_beq_domain, fileLocalhost]
                    rw [loop_step_next hstep, loop_pathStart toASCII encodeQuery cs base st' hptr rfl he8 rfl]
                    simp [hdrop, st']
      · have hnd : isFileHostDelim ch = false := Bool.eq_false_iff.mpr hdelim
        let st' : URLMachineState := { st with buffer := st.buffer.push ch, pointer := st.pointer + 1 }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp only [urlStepFull, hst, stepFileHostFull, h0, Option.isNone_some,
            Bool.false_or, Option.getD_some]
          simp only [isFileHostDelim] at hdelim
          have hdn : (ch = '/' ∨ ch = '\\' ∨ ch = '?' ∨ ch = '#') → False := by
            rintro (rfl | rfl | rfl | rfl) <;> simp_all
          split
          · next h => exact False.elim (hdn (by simp_all))
          · simp [hst, finishStep_succ hlt, st']
        rw [loop_step_next hstep]
        have ih := loop_fileHost toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst he8 hfile
        rw [ih, hdrop]
        simp only [splitFirstChar, hnd, Bool.false_eq_true, ↓reduceIte, st', string_push_toList,
          List.append_assoc, List.singleton_append]
termination_by cs.length - st.pointer

private theorem loop_ignoreSlashesAuthority (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .specialAuthorityIgnoreSlashes)
    (he8 : st.encodingIsUTF8 = true) (hbr : st.insideBrackets = false)
    (hat : st.atSignSeen = false) (hpwd : st.passwordTokenSeen = false) (hbuf : st.buffer = "") :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      phaseIgnoreSlashesAuthority @hostParser toASCII st.url st.errors (cs.drop st.pointer) := by
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      let st' : URLMachineState := { st with state := .authority }
      have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
        simp [urlStepFull, hst, stepSpecialAuthorityIgnoreSlashesFull, h0, finishStep_back st.pointer, st']
      rw [loop_step_next hstep,
        loop_authority toASCII encodeQuery cs base st' hptr rfl he8 hbr (by simp [st', hbuf])
          (by simp [st', hbuf]) (fun _ hmem => by simp [st', hbuf] at hmem)]
      simp [hdrop, phaseIgnoreSlashesAuthority, stripLeadingIgnoreSlashes, phaseAuthority_eq_withState,
        st', hat, hpwd, hbuf]
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        let st' : URLMachineState :=
          { st with pointer := st.pointer + 1, errors := st.errors ++ [.specialSchemeMissingFollowingSolidus] }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepSpecialAuthorityIgnoreSlashesFull, h0, finishStep_succ hlt, st']
        rw [loop_step_next hstep]
        have ih := loop_ignoreSlashesAuthority toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst he8 hbr hat hpwd hbuf
        rw [ih, hdrop]
        simp [phaseIgnoreSlashesAuthority, stripLeadingIgnoreSlashes, st', List.append_assoc]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          let st' : URLMachineState :=
            { st with pointer := st.pointer + 1, errors := st.errors ++ [.specialSchemeMissingFollowingSolidus] }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            simp [urlStepFull, hst, stepSpecialAuthorityIgnoreSlashesFull, h0, finishStep_succ hlt, st']
          rw [loop_step_next hstep]
          have ih := loop_ignoreSlashesAuthority toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst he8 hbr hat hpwd hbuf
          rw [ih, hdrop]
          simp [phaseIgnoreSlashesAuthority, stripLeadingIgnoreSlashes, st', List.append_assoc]
        · let st' : URLMachineState := { st with state := .authority }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            simp [urlStepFull, hst, stepSpecialAuthorityIgnoreSlashesFull, h0, hsl, hbsl,
              finishStep_back st.pointer, st']
          rw [loop_step_next hstep,
            loop_authority toASCII encodeQuery cs base st' hptr rfl he8 hbr (by simp [st', hbuf])
              (by simp [st', hbuf]) (fun _ hmem => by simp [st', hbuf] at hmem)]
          rw [hdrop]
          simp [phaseIgnoreSlashesAuthority, stripLeadingIgnoreSlashes, hsl, hbsl,
            phaseAuthority_eq_withState, st', hat, hpwd, hbuf]
termination_by cs.length - st.pointer

private theorem loop_specialAuthoritySlashes (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .specialAuthoritySlashes)
    (he8 : st.encodingIsUTF8 = true) (hbr : st.insideBrackets = false)
    (hat : st.atSignSeen = false) (hpwd : st.passwordTokenSeen = false) (hbuf : st.buffer = "") :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      match cs.drop st.pointer with
      | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority @hostParser toASCII st.url st.errors rest
      | tail =>
          phaseIgnoreSlashesAuthority @hostParser toASCII st.url
            (st.errors ++ [.specialSchemeMissingFollowingSolidus]) tail := by
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      let errs' := st.errors ++ [.specialSchemeMissingFollowingSolidus]
      let st' : URLMachineState := { st with state := .specialAuthorityIgnoreSlashes, errors := errs' }
      have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
        simp [urlStepFull, hst, stepSpecialAuthoritySlashesFull, h0, finishStep_back st.pointer, st', errs']
      rw [loop_step_next hstep,
        loop_ignoreSlashesAuthority toASCII encodeQuery cs base st' hptr rfl he8 hbr hat hpwd hbuf]
      simp [hdrop, st', errs']
  | some c0 =>
      have hlt0 : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop0 := drop_succ_eq h0
      cases h1 : cs[st.pointer + 1]? with
      | none =>
          have hge1 : cs.length ≤ st.pointer + 1 := List.getElem?_eq_none_iff.mp h1
          have hdrop1 : cs.drop (st.pointer + 1) = [] := List.drop_of_length_le hge1
          let errs' := st.errors ++ [.specialSchemeMissingFollowingSolidus]
          let st' : URLMachineState := { st with state := .specialAuthorityIgnoreSlashes, errors := errs' }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            simp [urlStepFull, hst, stepSpecialAuthoritySlashesFull, h0, hdrop1, finishStep_back st.pointer, st', errs']
          rw [loop_step_next hstep,
            loop_ignoreSlashesAuthority toASCII encodeQuery cs base st' hptr rfl he8 hbr hat hpwd hbuf]
          simp [hdrop0, hdrop1, st', errs']
      | some c1 =>
          have hlt1 : st.pointer + 1 < cs.length := URL.Spec.getElem?_some_lt h1
          have hdrop1 := drop_succ_eq h1
          by_cases hc : c0 = '/' ∧ c1 = '/'
          · rcases hc with ⟨rfl, rfl⟩
            let st' : URLMachineState := { st with state := .specialAuthorityIgnoreSlashes, pointer := st.pointer + 2 }
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              simp [urlStepFull, hst, stepSpecialAuthoritySlashesFull, h0, hdrop1, finishStep_plus1 hlt1, st']
            rw [loop_step_next hstep,
              loop_ignoreSlashesAuthority toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8 hbr hat hpwd hbuf]
            have hdrop01 : cs.drop st.pointer = '/' :: '/' :: cs.drop (st.pointer + 2) := by rw [hdrop0, hdrop1]
            simp [hdrop01, st']
          · have hneq : ¬(c0 = '/' ∧ c1 = '/') := hc
            let errs' := st.errors ++ [.specialSchemeMissingFollowingSolidus]
            let st' : URLMachineState := { st with state := .specialAuthorityIgnoreSlashes, errors := errs' }
            have hnot_sl : ((c0 == '/') && (c1 == '/')) = false := by
              by_cases h0s : c0 = '/'
              · subst h0s; have hc1 : c1 ≠ '/' := fun h => hneq ⟨rfl, h⟩; simp [hc1]
              · simp [h0s]
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              simp [urlStepFull, hst, stepSpecialAuthoritySlashesFull, h0, hdrop1, hnot_sl,
                finishStep_back st.pointer, st', errs']
            rw [loop_step_next hstep,
              loop_ignoreSlashesAuthority toASCII encodeQuery cs base st' hptr rfl he8 hbr hat hpwd hbuf]
            have hdrop01 : cs.drop st.pointer = c0 :: c1 :: cs.drop (st.pointer + 2) := by rw [hdrop0, hdrop1]
            rw [hdrop01]
            by_cases hc0 : c0 = '/'
            · subst hc0; have hc1 : c1 ≠ '/' := fun h => hneq ⟨rfl, h⟩; simp [hc1, st', errs']
            · simp [hc0, st', errs']

private theorem loop_fileSlash (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .fileSlash)
    (he8 : st.encodingIsUTF8 = true) (hbuf : st.buffer = "") (hfile : st.url.scheme = "file") :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      phaseFileSlash @hostParser toASCII base st.url st.errors (cs.drop st.pointer) := by
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      cases base with
      | none =>
          let st' : URLMachineState := { st with state := .path }
          have hstep : urlStepFull toASCII encodeQuery cs none none st = .continue st' := by
            simp [urlStepFull, hst, stepFileSlashFull, h0, finishStep_back st.pointer, st']
          rw [loop_step_next hstep, loop_path toASCII encodeQuery cs none st' hptr rfl he8]
          simp [hdrop, phaseFileSlash, st', hbuf]
      | some b =>
          by_cases hbf : b.scheme = "file"
          · let uBase := { st.url with host := b.host }
            let u1 :=
              if startsWithWindowsDriveLetterList [] then uBase
              else
                match b.path with
                | .list (p0 :: _) =>
                    if isNormalizedWindowsDriveLetter p0 then
                      { uBase with path := appendPathSegment uBase.path p0 }
                    else uBase
                | _ => uBase
            let st' : URLMachineState := { st with url := u1, state := .path }
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
              by_cases hwd : startsWithWindowsDriveLetterList []
              · simp [urlStepFull, hst, stepFileSlashFull, h0, hdrop, hbf, hwd, finishStep_back st.pointer, st', u1, uBase]
              · cases hbpath : b.path
                · simp [urlStepFull, hst, stepFileSlashFull, h0, hdrop, hbf, hwd, hbpath, finishStep_back st.pointer, st', u1, uBase]
                · rename_i segs
                  cases segs with
                  | nil => simp [urlStepFull, hst, stepFileSlashFull, h0, hdrop, hbf, hwd, hbpath, finishStep_back st.pointer, st', u1, uBase]
                  | cons p0 _ =>
                      by_cases hnw : isNormalizedWindowsDriveLetter p0 <;>
                        simp [urlStepFull, hst, stepFileSlashFull, h0, hdrop, hbf, hwd, hbpath, hnw, finishStep_back st.pointer, st', u1, uBase]
            rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
            simp [hdrop, phaseFileSlash, hbf, st', u1, uBase, hbuf,
              show startsWithWindowsDriveLetterList [] = false from rfl]
          · let st' : URLMachineState := { st with state := .path }
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
              simp [urlStepFull, hst, stepFileSlashFull, h0, hbf, finishStep_back st.pointer, st']
            rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
            simp [hdrop, phaseFileSlash, hbf, st', hbuf]
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        let st' : URLMachineState := { st with state := .fileHost, pointer := st.pointer + 1 }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepFileSlashFull, h0, finishStep_succ hlt, st']
        rw [loop_step_next hstep, loop_fileHost toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8 hfile]
        simp [hdrop, phaseFileSlash, phaseFileHost_eq_split, st', hbuf]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          let errs' := st.errors ++ [.invalidReverseSolidus]
          let st' : URLMachineState := { st with state := .fileHost, pointer := st.pointer + 1, errors := errs' }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            simp [urlStepFull, hst, stepFileSlashFull, h0, finishStep_succ hlt, st', errs']
          rw [loop_step_next hstep, loop_fileHost toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8 hfile]
          simp [hdrop, phaseFileSlash, phaseFileHost_eq_split, st', errs', hbuf]
        · cases base with
          | none =>
              let st' : URLMachineState := { st with state := .path }
              have hstep : urlStepFull toASCII encodeQuery cs none none st = .continue st' := by
                simp [urlStepFull, hst, stepFileSlashFull, h0, hsl, hbsl, finishStep_back st.pointer, st']
              rw [loop_step_next hstep, loop_path toASCII encodeQuery cs none st' hptr rfl he8]
              rw [hdrop]
              simp [phaseFileSlash, hsl, hbsl, st', hbuf]
          | some b =>
              by_cases hbf : b.scheme = "file"
              · let uBase := { st.url with host := b.host }
                let u1 :=
                  if startsWithWindowsDriveLetterList (cs.drop st.pointer) then uBase
                  else
                    match b.path with
                    | .list (p0 :: _) =>
                        if isNormalizedWindowsDriveLetter p0 then
                          { uBase with path := appendPathSegment uBase.path p0 }
                        else uBase
                    | _ => uBase
                let st' : URLMachineState := { st with url := u1, state := .path }
                have hnsl : ((cs[st.pointer]? == some '/') || (cs[st.pointer]? == some '\\')) = false := by
                  simp [h0, hsl, hbsl]
                have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                  unfold urlStepFull stepFileSlashFull
                  rw [hst]; dsimp only; rw [hnsl]
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Option.getD_some,
                    hbf, beq_self_eq_true, Bool.true_and, st', u1, uBase]
                  by_cases hwd : startsWithWindowsDriveLetterList (cs.drop st.pointer)
                  · simp [hwd, finishStep_back st.pointer]
                  · cases hbpath : b.path
                    · simp [hwd, finishStep_back st.pointer]
                    · rename_i segs
                      cases segs with
                      | nil => simp [hwd, finishStep_back st.pointer]
                      | cons p0 _ =>
                          by_cases hnw : isNormalizedWindowsDriveLetter p0 <;>
                            simp [hwd, hnw, finishStep_back st.pointer]
                rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
                rw [hdrop]
                simp only [phaseFileSlash, st', hbuf]
                by_cases hwd : startsWithWindowsDriveLetterList (ch :: cs.drop (st.pointer + 1))
                · have hwd' : startsWithWindowsDriveLetterList (cs.drop st.pointer) = true := by rw [hdrop]; exact hwd
                  simp [u1, uBase, hbf, hsl, hbsl, hwd, hwd']
                · have hwd' : startsWithWindowsDriveLetterList (cs.drop st.pointer) = false := by
                    rw [hdrop]; exact Bool.eq_false_iff.mpr hwd
                  cases hbpath : b.path
                  · simp [u1, uBase, hbf, hsl, hbsl, hwd, hwd', hbpath]
                  · rename_i segs
                    cases segs with
                    | nil => simp [u1, uBase, hbf, hsl, hbsl, hwd, hwd', hbpath]
                    | cons p0 _ =>
                        by_cases hnw : isNormalizedWindowsDriveLetter p0 <;>
                          simp [u1, uBase, hbf, hsl, hbsl, hwd, hwd', hbpath, hnw]
              · let st' : URLMachineState := { st with state := .path }
                have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                  simp [urlStepFull, hst, stepFileSlashFull, h0, hsl, hbsl, hbf, finishStep_back st.pointer, st']
                rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
                rw [hdrop]
                simp [phaseFileSlash, hsl, hbsl, hbf, st', hbuf]

private theorem loop_file (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .file)
    (he8 : st.encodingIsUTF8 = true) (hbuf : st.buffer = "") :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      phaseFile @hostParser toASCII base st.url st.errors (cs.drop st.pointer) := by
  let u1 := { st.url with scheme := "file", host := some .empty }
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      cases base with
      | none =>
          let st' : URLMachineState := { st with url := u1, state := .path }
          have hstep : urlStepFull toASCII encodeQuery cs none none st = .continue st' := by
            simp [urlStepFull, hst, stepFileFull, h0, finishStep_back st.pointer, st', u1]
          rw [loop_step_next hstep, loop_path toASCII encodeQuery cs none st' hptr rfl he8]
          simp [hdrop, phaseFile, st', u1, hbuf]
      | some b =>
          by_cases hbf : b.scheme = "file"
          · let u2 := { u1 with host := b.host, path := b.path, query := b.query }
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .done u2 st.errors := by
              simp [urlStepFull, hst, stepFileFull, h0, hbf, finishStep_done_of_le hge, u1, u2]
            rw [loop_step_done hstep]
            simp [hdrop, phaseFile, hbf, u1, u2]
          · let st' : URLMachineState := { st with url := u1, state := .path }
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
              simp [urlStepFull, hst, stepFileFull, h0, hbf, finishStep_back st.pointer, st', u1]
            rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
            simp [hdrop, phaseFile, hbf, st', u1, hbuf]
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        let st' : URLMachineState := { st with url := u1, state := .fileSlash, pointer := st.pointer + 1 }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepFileFull, h0, finishStep_succ hlt, st', u1]
        rw [loop_step_next hstep, loop_fileSlash toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8 hbuf rfl]
        simp [hdrop, phaseFile, st', u1]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          let errs' := st.errors ++ [.invalidReverseSolidus]
          let st' : URLMachineState := { st with url := u1, state := .fileSlash, pointer := st.pointer + 1, errors := errs' }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            simp [urlStepFull, hst, stepFileFull, h0, finishStep_succ hlt, st', u1, errs']
          rw [loop_step_next hstep, loop_fileSlash toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8 hbuf rfl]
          simp [hdrop, phaseFile, st', u1, errs']
        · cases base with
          | none =>
              let st' : URLMachineState := { st with url := u1, state := .path }
              have hstep : urlStepFull toASCII encodeQuery cs none none st = .continue st' := by
                simp [urlStepFull, hst, stepFileFull, h0, hsl, hbsl, finishStep_back st.pointer, st', u1]
              rw [loop_step_next hstep, loop_path toASCII encodeQuery cs none st' hptr rfl he8]
              rw [hdrop]
              simp [phaseFile, hsl, hbsl, st', u1, hbuf]
          | some b =>
              by_cases hbf : b.scheme = "file"
              · let u2 := { u1 with host := b.host, path := b.path, query := b.query }
                by_cases hq : ch = '?'
                · subst hq
                  let uq := { u2 with query := some "" }
                  let st' : URLMachineState := { st with url := uq, state := .query, pointer := st.pointer + 1 }
                  have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                    simp [urlStepFull, hst, stepFileFull, h0, hbf, finishStep_succ hlt, st', u1, u2, uq]
                  rw [loop_step_next hstep, loop_query toASCII encodeQuery cs (some b) st' (by dsimp [st']; omega) rfl he8]
                  simp [hdrop, phaseFile, phaseQuery, hbf, st', u1, u2, uq, hbuf]
                · by_cases hhash : ch = '#'
                  · subst hhash
                    let uf := { u2 with fragment := some "" }
                    let st' : URLMachineState := { st with url := uf, state := .fragment, pointer := st.pointer + 1 }
                    have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                      simp [urlStepFull, hst, stepFileFull, h0, hbf, finishStep_succ hlt, st', u1, u2, uf]
                    rw [loop_step_next hstep,
                      loop_fragment toASCII encodeQuery cs (some b) st' (by dsimp [st']; omega) rfl ⟨"", rfl⟩]
                    simp [hdrop, phaseFile, hbf, st', u1, u2, uf]
                  · let u3 := { u2 with query := none }
                    by_cases hwdl : startsWithWindowsDriveLetterList (cs.drop st.pointer)
                    · let up := { u3 with path := .list [] }
                      let errs' := st.errors ++ [.fileInvalidWindowsDriveLetter]
                      let st' : URLMachineState := { st with url := up, state := .path, errors := errs' }
                      have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                        simp [urlStepFull, hst, stepFileFull, h0, hsl, hbsl, hbf, hq, hhash, hwdl,
                          finishStep_back st.pointer, st', u1, u2, u3, up, errs']
                      rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
                      have hwdl' : startsWithWindowsDriveLetterList (ch :: cs.drop (st.pointer + 1)) = true := by
                        rw [← hdrop]; exact hwdl
                      rw [hdrop]
                      simp [phaseFile, hsl, hbsl, hq, hhash, hbf, hwdl', st', u1, u2, u3, up, errs', hbuf]
                    · have hwdlf : startsWithWindowsDriveLetterList (cs.drop st.pointer) = false :=
                        Bool.eq_false_iff.mpr hwdl
                      let st' : URLMachineState := { st with url := u3.shortenPath, state := .path }
                      have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                        simp [urlStepFull, hst, stepFileFull, h0, hsl, hbsl, hbf, hq, hhash, hwdlf,
                          finishStep_back st.pointer, st', u1, u2, u3]
                      rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
                      have hwdlf' : startsWithWindowsDriveLetterList (ch :: cs.drop (st.pointer + 1)) = false := by
                        rw [← hdrop]; exact hwdlf
                      rw [hdrop]
                      simp [phaseFile, hsl, hbsl, hq, hhash, hbf, hwdlf', st', u1, u2, u3, hbuf]
              · let st' : URLMachineState := { st with url := u1, state := .path }
                have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                  simp [urlStepFull, hst, stepFileFull, h0, hsl, hbsl, hbf, finishStep_back st.pointer, st', u1]
                rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
                rw [hdrop]
                simp [phaseFile, hsl, hbsl, hbf, st', u1, hbuf]

private theorem loop_relativeSlash (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (b : URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .relativeSlash)
    (he8 : st.encodingIsUTF8 = true) (hbr : st.insideBrackets = false)
    (hat : st.atSignSeen = false) (hpwd : st.passwordTokenSeen = false) (hbuf : st.buffer = "") :
    basicURLParserFullLoop toASCII encodeQuery cs (some b) none st =
      phaseRelativeSlash @hostParser toASCII b st.url st.errors (cs.drop st.pointer) := by
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      let u1 := { st.url with username := b.username, password := b.password, host := b.host, port := b.port }
      let st' : URLMachineState := { st with url := u1, state := .path }
      have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
        simp [urlStepFull, hst, stepRelativeSlashFull, h0, finishStep_back st.pointer, st', u1]
      rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
      simp [hdrop, phaseRelativeSlash, st', u1, hbuf]
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        by_cases hsp : st.url.isSpecial
        · let st' : URLMachineState := { st with state := .specialAuthorityIgnoreSlashes, pointer := st.pointer + 1 }
          have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
            simp [urlStepFull, hst, stepRelativeSlashFull, h0, hsp, finishStep_succ hlt, st']
          rw [loop_step_next hstep,
            loop_ignoreSlashesAuthority toASCII encodeQuery cs (some b) st' (by dsimp [st']; omega) rfl he8 hbr hat hpwd hbuf]
          simp [hdrop, phaseRelativeSlash, hsp, st']
        · have hspf : st.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
          let st' : URLMachineState := { st with state := .authority, pointer := st.pointer + 1 }
          have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
            simp [urlStepFull, hst, stepRelativeSlashFull, h0, hspf, finishStep_succ hlt, st']
          rw [loop_step_next hstep,
            loop_authority toASCII encodeQuery cs (some b) st' (by dsimp [st']; omega) rfl he8 hbr (by simp [st', hbuf])
              (by simp [st', hbuf]) (fun _ hmem => by simp [st', hbuf] at hmem)]
          simp [hdrop, phaseRelativeSlash, hspf, phaseAuthority_eq_withState, st', hat, hpwd, hbuf]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          by_cases hsp : st.url.isSpecial
          · let errs' := st.errors ++ [.invalidReverseSolidus]
            let st' : URLMachineState := { st with state := .specialAuthorityIgnoreSlashes, pointer := st.pointer + 1, errors := errs' }
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
              simp [urlStepFull, hst, stepRelativeSlashFull, h0, hsp, finishStep_succ hlt, st', errs']
            rw [loop_step_next hstep,
              loop_ignoreSlashesAuthority toASCII encodeQuery cs (some b) st' (by dsimp [st']; omega) rfl he8 hbr hat hpwd hbuf]
            simp [hdrop, phaseRelativeSlash, hsp, st', errs']
          · have hspf : st.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
            let u1 := { st.url with username := b.username, password := b.password, host := b.host, port := b.port }
            let st' : URLMachineState := { st with url := u1, state := .path }
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
              simp [urlStepFull, hst, stepRelativeSlashFull, h0, hspf, finishStep_back st.pointer, st', u1]
            rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
            rw [hdrop]
            simp [phaseRelativeSlash, hspf, st', u1, hbuf]
        · let u1 := { st.url with username := b.username, password := b.password, host := b.host, port := b.port }
          let st' : URLMachineState := { st with url := u1, state := .path }
          have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
            simp [urlStepFull, hst, stepRelativeSlashFull, h0, hsl, hbsl, finishStep_back st.pointer, st', u1]
          rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
          rw [hdrop]
          simp [phaseRelativeSlash, hsl, hbsl, st', u1, hbuf]

private theorem loop_relative (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (b : URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .relative)
    (he8 : st.encodingIsUTF8 = true) (hbr : st.insideBrackets = false)
    (hat : st.atSignSeen = false) (hpwd : st.passwordTokenSeen = false) (hbuf : st.buffer = "") :
    basicURLParserFullLoop toASCII encodeQuery cs (some b) none st =
      phaseRelative @hostParser toASCII b st.url st.errors (cs.drop st.pointer) := by
  let u1 := { st.url with scheme := b.scheme }
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      let u2 := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := b.query }
      have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .done u2 st.errors := by
        simp [urlStepFull, hst, stepRelativeFull, h0, finishStep_done_of_le hge, u1, u2]
      rw [loop_step_done hstep]
      simp [hdrop, phaseRelative, u1, u2]
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        let st' : URLMachineState := { st with url := u1, state := .relativeSlash, pointer := st.pointer + 1 }
        have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
          simp [urlStepFull, hst, stepRelativeFull, h0, finishStep_succ hlt, st', u1]
        rw [loop_step_next hstep,
          loop_relativeSlash toASCII encodeQuery cs b st' (by dsimp [st']; omega) rfl he8 hbr hat hpwd hbuf]
        simp [hdrop, phaseRelative, st', u1]
      · by_cases hbsl : ch = '\\'
        · subst hbsl
          by_cases hsp : u1.isSpecial
          · let errs' := st.errors ++ [.invalidReverseSolidus]
            let st' : URLMachineState := { st with url := u1, state := .relativeSlash, pointer := st.pointer + 1, errors := errs' }
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
              simp [urlStepFull, hst, stepRelativeFull, h0, hsp, finishStep_succ hlt, st', u1, errs']
            rw [loop_step_next hstep,
              loop_relativeSlash toASCII encodeQuery cs b st' (by dsimp [st']; omega) rfl he8 hbr hat hpwd hbuf]
            simp [hdrop, phaseRelative, hsp, st', u1, errs']
          · have hspf : u1.isSpecial = false := Bool.eq_false_iff.mpr hsp
            let u2 := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := none }
            let st' : URLMachineState := { st with url := u2.shortenPath, state := .path }
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
              simp [urlStepFull, hst, stepRelativeFull, h0, hspf, finishStep_back st.pointer, st', u1, u2]
            rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
            rw [hdrop]
            simp [phaseRelative, hspf, st', u1, u2, hbuf]
        · by_cases hq : ch = '?'
          · subst hq
            let u2 := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := some "" }
            let st' : URLMachineState := { st with url := u2, state := .query, pointer := st.pointer + 1 }
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
              simp [urlStepFull, hst, stepRelativeFull, h0, finishStep_succ hlt, st', u1, u2]
            rw [loop_step_next hstep, loop_query toASCII encodeQuery cs (some b) st' (by dsimp [st']; omega) rfl he8]
            simp [hdrop, phaseRelative, phaseQuery, st', u1, u2, hbuf]
          · by_cases hhash : ch = '#'
            · subst hhash
              let u2 := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := b.query, fragment := some "" }
              let st' : URLMachineState := { st with url := u2, state := .fragment, pointer := st.pointer + 1 }
              have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                simp [urlStepFull, hst, stepRelativeFull, h0, finishStep_succ hlt, st', u1, u2]
              rw [loop_step_next hstep,
                loop_fragment toASCII encodeQuery cs (some b) st' (by dsimp [st']; omega) rfl ⟨"", rfl⟩]
              simp [hdrop, phaseRelative, st', u1, u2]
            · let u2 := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := none }
              let st' : URLMachineState := { st with url := u2.shortenPath, state := .path }
              have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                simp [urlStepFull, hst, stepRelativeFull, h0, hsl, hbsl, hq, hhash,
                  finishStep_back st.pointer, st', u1, u2]
              rw [loop_step_next hstep, loop_path toASCII encodeQuery cs (some b) st' hptr rfl he8]
              rw [hdrop]
              simp [phaseRelative, st', u1, u2, hbuf]

private theorem loop_specialRelativeOrAuthority (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (b : URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .specialRelativeOrAuthority)
    (he8 : st.encodingIsUTF8 = true) (hbr : st.insideBrackets = false)
    (hat : st.atSignSeen = false) (hpwd : st.passwordTokenSeen = false) (hbuf : st.buffer = "") :
    basicURLParserFullLoop toASCII encodeQuery cs (some b) none st =
      match cs.drop st.pointer with
      | '/' :: '/' :: rest => phaseIgnoreSlashesAuthority @hostParser toASCII st.url st.errors rest
      | tail =>
          phaseRelative @hostParser toASCII b st.url
            (st.errors ++ [.specialSchemeMissingFollowingSolidus]) tail := by
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      let errs' := st.errors ++ [.specialSchemeMissingFollowingSolidus]
      let st' : URLMachineState := { st with state := .relative, errors := errs' }
      have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
        simp [urlStepFull, hst, stepSpecialRelativeOrAuthorityFull, h0, finishStep_back st.pointer, st', errs']
      rw [loop_step_next hstep, loop_relative toASCII encodeQuery cs b st' hptr rfl he8 hbr hat hpwd hbuf]
      simp [hdrop, st', errs']
  | some c0 =>
      have hlt0 : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop0 := drop_succ_eq h0
      cases h1 : cs[st.pointer + 1]? with
      | none =>
          have hge1 : cs.length ≤ st.pointer + 1 := List.getElem?_eq_none_iff.mp h1
          have hdrop1 : cs.drop (st.pointer + 1) = [] := List.drop_of_length_le hge1
          let errs' := st.errors ++ [.specialSchemeMissingFollowingSolidus]
          let st' : URLMachineState := { st with state := .relative, errors := errs' }
          have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
            simp [urlStepFull, hst, stepSpecialRelativeOrAuthorityFull, h0, hdrop1, finishStep_back st.pointer, st', errs']
          rw [loop_step_next hstep, loop_relative toASCII encodeQuery cs b st' hptr rfl he8 hbr hat hpwd hbuf]
          simp [hdrop0, hdrop1, st', errs']
      | some c1 =>
          have hlt1 : st.pointer + 1 < cs.length := URL.Spec.getElem?_some_lt h1
          have hdrop1 := drop_succ_eq h1
          by_cases hc : c0 = '/' ∧ c1 = '/'
          · rcases hc with ⟨rfl, rfl⟩
            let st' : URLMachineState := { st with state := .specialAuthorityIgnoreSlashes, pointer := st.pointer + 2 }
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
              simp [urlStepFull, hst, stepSpecialRelativeOrAuthorityFull, h0, hdrop1, finishStep_plus1 hlt1, st']
            rw [loop_step_next hstep,
              loop_ignoreSlashesAuthority toASCII encodeQuery cs (some b) st' (by dsimp [st']; omega) rfl he8 hbr hat hpwd hbuf]
            have hdrop01 : cs.drop st.pointer = '/' :: '/' :: cs.drop (st.pointer + 2) := by rw [hdrop0, hdrop1]
            simp [hdrop01, st']
          · have hneq : ¬(c0 = '/' ∧ c1 = '/') := hc
            let errs' := st.errors ++ [.specialSchemeMissingFollowingSolidus]
            let st' : URLMachineState := { st with state := .relative, errors := errs' }
            have hnot_sl : ((c0 == '/') && (c1 == '/')) = false := by
              by_cases h0s : c0 = '/'
              · subst h0s; have hc1 : c1 ≠ '/' := fun h => hneq ⟨rfl, h⟩; simp [hc1]
              · simp [h0s]
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
              simp [urlStepFull, hst, stepSpecialRelativeOrAuthorityFull, h0, hdrop1, hnot_sl,
                finishStep_back st.pointer, st', errs']
            rw [loop_step_next hstep, loop_relative toASCII encodeQuery cs b st' hptr rfl he8 hbr hat hpwd hbuf]
            have hdrop01 : cs.drop st.pointer = c0 :: c1 :: cs.drop (st.pointer + 2) := by rw [hdrop0, hdrop1]
            rw [hdrop01]
            by_cases hc0 : c0 = '/'
            · subst hc0; have hc1 : c1 ≠ '/' := fun h => hneq ⟨rfl, h⟩; simp [hc1, st', errs']
            · simp [hc0, st', errs']

private theorem loop_pathOrAuthority (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .pathOrAuthority)
    (he8 : st.encodingIsUTF8 = true) (hbr : st.insideBrackets = false)
    (hat : st.atSignSeen = false) (hpwd : st.passwordTokenSeen = false) (hbuf : st.buffer = "") :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      match cs.drop st.pointer with
      | '/' :: rest => phaseAuthority @hostParser toASCII st.url st.errors rest
      | tail => phasePath st.url st.errors [] tail := by
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      let st' : URLMachineState := { st with state := .path }
      have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
        simp [urlStepFull, hst, stepPathOrAuthorityFull, h0, finishStep_back st.pointer, st']
      rw [loop_step_next hstep, loop_path toASCII encodeQuery cs base st' hptr rfl he8]
      simp [hdrop, st', hbuf]
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hsl : ch = '/'
      · subst hsl
        let st' : URLMachineState := { st with state := .authority, pointer := st.pointer + 1 }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepPathOrAuthorityFull, h0, finishStep_succ hlt, st']
        rw [loop_step_next hstep,
          loop_authority toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8 hbr (by simp [st', hbuf])
            (by simp [st', hbuf]) (fun _ hmem => by simp [st', hbuf] at hmem)]
        simp [hdrop, phaseAuthority_eq_withState, st', hat, hpwd, hbuf]
      · let st' : URLMachineState := { st with state := .path }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepPathOrAuthorityFull, h0, hsl, finishStep_back st.pointer, st']
        rw [loop_step_next hstep, loop_path toASCII encodeQuery cs base st' hptr rfl he8]
        rw [hdrop]
        simp [hsl, st', hbuf]

private theorem loop_noScheme (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (hptr : st.pointer ≤ cs.length) (hst : st.state = .noScheme)
    (he8 : st.encodingIsUTF8 = true) (hurl : st.url = {})
    (hbr : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hpwd : st.passwordTokenSeen = false) (hbuf : st.buffer = "") :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      phaseNoScheme @hostParser toASCII base st.errors (cs.drop st.pointer) := by
  cases base with
  | none =>
      have hstep : urlStepFull toASCII encodeQuery cs none none st =
          .fail (st.errors ++ [.missingSchemeNonRelativeURL]) st.url := by
        simp [urlStepFull, hst, stepNoSchemeFull]
      rw [loop_step_fail hstep]
      simp [phaseNoScheme]
  | some b =>
      by_cases hop : b.opaquePath
      · cases h0 : cs[st.pointer]? with
        | none =>
            have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
            have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
            have hstep : urlStepFull toASCII encodeQuery cs (some b) none st =
                .fail (st.errors ++ [.missingSchemeNonRelativeURL]) st.url := by
              simp [urlStepFull, hst, stepNoSchemeFull, hop, h0]
            rw [loop_step_fail hstep]
            simp [hdrop, phaseNoScheme, hop]
        | some ch =>
            have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
            have hdrop := drop_succ_eq h0
            by_cases hhash : ch = '#'
            · subst hhash
              let u' : URLRecord := { scheme := b.scheme, path := b.path, query := b.query, fragment := some "" }
              let st' : URLMachineState := { st with url := u', state := .fragment, pointer := st.pointer + 1 }
              have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                simp [urlStepFull, hst, stepNoSchemeFull, hop, h0, finishStep_succ hlt, st', u', hurl]
              rw [loop_step_next hstep,
                loop_fragment toASCII encodeQuery cs (some b) st' (by dsimp [st']; omega) rfl ⟨"", rfl⟩]
              simp [hdrop, phaseNoScheme, hop, st', u']
            · have hstep : urlStepFull toASCII encodeQuery cs (some b) none st =
                  .fail (st.errors ++ [.missingSchemeNonRelativeURL]) st.url := by
                simp [urlStepFull, hst, stepNoSchemeFull, hop, h0, hhash]
              rw [loop_step_fail hstep]
              rw [hdrop]
              simp [phaseNoScheme, hop, hhash]
      · have hopf : b.opaquePath = false := Bool.eq_false_iff.mpr hop
        by_cases hbf : b.scheme = "file"
        · let st' : URLMachineState := { st with state := .file }
          have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
            simp [urlStepFull, hst, stepNoSchemeFull, hopf, hbf, finishStep_back st.pointer, st']
          rw [loop_step_next hstep, loop_file toASCII encodeQuery cs (some b) st' hptr rfl he8 hbuf]
          simp [phaseNoScheme, hopf, hbf, st', hurl]
        · let st' : URLMachineState := { st with state := .relative }
          have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
            simp [urlStepFull, hst, stepNoSchemeFull, hopf, hbf, finishStep_back st.pointer, st']
          rw [loop_step_next hstep, loop_relative toASCII encodeQuery cs b st' hptr rfl he8 hbr hat hpwd hbuf]
          simp [phaseNoScheme, hopf, hbf, st', hurl]

private theorem finishStep_minus1 {cs : List Char} {st : URLMachineState} :
    finishStep cs st (-1 : Int) = .continue { st with pointer := 0 } := by
  simpa using finishStep_back 0 (Nat.zero_le _)

private theorem loop_scheme (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (cs : List Char) (base : Option URLRecord)
    (st : URLMachineState) (_hptr : st.pointer ≤ cs.length) (hst : st.state = .scheme)
    (he8 : st.encodingIsUTF8 = true) (hurl : st.url = {})
    (hbr : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hpwd : st.passwordTokenSeen = false) :
    basicURLParserFullLoop toASCII encodeQuery cs base none st =
      match splitFirstChar (fun c => !isSchemeContChar c) (cs.drop st.pointer) with
      | (tail, some (':', afterColon)) =>
          let schemeStr := String.ofList (st.buffer.toList ++ tail.map asciiLowerChar)
          phaseAfterScheme @hostParser toASCII base st.errors schemeStr afterColon
      | _ => phaseNoScheme @hostParser toASCII base st.errors cs := by
  cases h0 : cs[st.pointer]? with
  | none =>
      have hge : cs.length ≤ st.pointer := List.getElem?_eq_none_iff.mp h0
      have hdrop : cs.drop st.pointer = [] := List.drop_of_length_le hge
      let st' : URLMachineState := { st with buffer := "", state := .noScheme, pointer := 0 }
      have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
        simp [urlStepFull, hst, stepSchemeFull, h0, finishStep_minus1, st']
      rw [loop_step_next hstep,
        loop_noScheme toASCII encodeQuery cs base st' (Nat.zero_le _) rfl he8 hurl hbr hat hpwd rfl]
      simp [hdrop, splitFirstChar, st']
  | some ch =>
      have hlt : st.pointer < cs.length := URL.Spec.getElem?_some_lt h0
      have hdrop := drop_succ_eq h0
      by_cases hcont : isSchemeContChar ch
      · have hcont_step : (isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.') = true := hcont
        let st' : URLMachineState := { st with buffer := st.buffer.push (asciiLowerChar ch), pointer := st.pointer + 1 }
        have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
          simp [urlStepFull, hst, stepSchemeFull, h0, hcont_step, finishStep_succ hlt, st']
        rw [loop_step_next hstep]
        have ih := loop_scheme toASCII encodeQuery cs base st' (by dsimp [st']; omega) hst he8 hurl hbr hat hpwd
        rw [ih, hdrop]
        simp only [splitFirstChar, hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases splitFirstChar (fun c => !isSchemeContChar c) (cs.drop (st.pointer + 1)) with
        | mk tail tail? =>
            cases tail? with
            | none => rfl
            | some p =>
                rcases p with ⟨d, rest⟩
                by_cases hcol : d = ':' <;> simp [hcol, st', List.append_assoc]
      · have hnc : isSchemeContChar ch = false := Bool.eq_false_iff.mpr hcont
        have hnc_step : (isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.') = false := hnc
        by_cases hcol : ch = ':'
        · subst hcol
          have hcol_alnum : isASCIIAlnum ':' = false := rfl
          rw [hdrop]
          simp only [splitFirstChar, show isSchemeContChar ':' = false from rfl, Bool.not_false,
            ↓reduceIte, List.map_nil, List.append_nil, phaseAfterScheme, String.ofList_toList]
          let schemeStr := st.buffer
          let u1 : URLRecord := { st.url with scheme := schemeStr }
          have hu1_eq : u1 = { scheme := schemeStr } := by simp [u1, hurl]
          by_cases hfile : schemeStr = "file"
          · let hasSlashes := (cs.drop (st.pointer + 1)).take 2 == ['/', '/']
            let errs1 := if hasSlashes then st.errors else st.errors ++ [.specialSchemeMissingFollowingSolidus]
            let st' : URLMachineState := { st with url := u1, buffer := "", state := .file, pointer := st.pointer + 1, errors := errs1 }
            have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
              by_cases hsl : hasSlashes <;>
                simp [urlStepFull, hst, stepSchemeFull, h0, hcol_alnum, hfile, finishStep_succ hlt,
                  st', u1, schemeStr, hasSlashes, hsl, errs1]
            rw [loop_step_next hstep, loop_file toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8 rfl]
            simp [hfile, hu1_eq, schemeStr, hasSlashes, errs1, st']
          · have hfile_buf : st.buffer ≠ "file" := hfile
            by_cases hsp : u1.isSpecial
            · have hsp_buf : ({ scheme := st.buffer } : URLRecord).isSpecial = true := by
                simpa [hu1_eq, schemeStr] using hsp
              cases base with
              | none =>
                  let st' : URLMachineState := { st with url := u1, buffer := "", state := .specialAuthoritySlashes, pointer := st.pointer + 1 }
                  have hstep : urlStepFull toASCII encodeQuery cs none none st = .continue st' := by
                    simp [urlStepFull, hst, stepSchemeFull, h0, hcol_alnum, hfile, hsp, finishStep_succ hlt, st', u1, schemeStr]
                  rw [loop_step_next hstep,
                    loop_specialAuthoritySlashes toASCII encodeQuery cs none st' (by dsimp [st']; omega) rfl he8 hbr hat hpwd rfl]
                  simp [hfile_buf, hsp_buf, st', u1, hu1_eq, schemeStr]
                  cases cs.drop (st.pointer + 1) with
                  | nil => rfl
                  | cons a l =>
                      cases l with
                      | nil => simp
                      | cons c l2 => by_cases ha : a = '/' <;> by_cases hc : c = '/' <;> simp [ha, hc]
              | some b =>
                  by_cases hbs : b.scheme = schemeStr
                  · have hbs_buf : b.scheme = st.buffer := hbs
                    let st' : URLMachineState := { st with url := u1, buffer := "", state := .specialRelativeOrAuthority, pointer := st.pointer + 1 }
                    have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                      simp [urlStepFull, hst, stepSchemeFull, h0, hcol_alnum, hfile, hsp, hbs, finishStep_succ hlt, st', u1, schemeStr]
                    rw [loop_step_next hstep,
                      loop_specialRelativeOrAuthority toASCII encodeQuery cs b st' (by dsimp [st']; omega) rfl he8 hbr hat hpwd rfl]
                    simp [hfile_buf, hsp_buf, hbs_buf, st', u1, hu1_eq, schemeStr]
                    cases cs.drop (st.pointer + 1) with
                    | nil => rfl
                    | cons a l =>
                        cases l with
                        | nil => simp
                        | cons c l2 => by_cases ha : a = '/' <;> by_cases hc : c = '/' <;> simp [ha, hc]
                  · have hbs_buf : b.scheme ≠ st.buffer := hbs
                    let st' : URLMachineState := { st with url := u1, buffer := "", state := .specialAuthoritySlashes, pointer := st.pointer + 1 }
                    have hstep : urlStepFull toASCII encodeQuery cs (some b) none st = .continue st' := by
                      simp [urlStepFull, hst, stepSchemeFull, h0, hcol_alnum, hfile, hsp, hbs, finishStep_succ hlt, st', u1, schemeStr]
                    rw [loop_step_next hstep,
                      loop_specialAuthoritySlashes toASCII encodeQuery cs (some b) st' (by dsimp [st']; omega) rfl he8 hbr hat hpwd rfl]
                    simp [hfile_buf, hsp_buf, hbs_buf, st', u1, hu1_eq, schemeStr]
                    cases cs.drop (st.pointer + 1) with
                    | nil => rfl
                    | cons a l =>
                        cases l with
                        | nil => simp
                        | cons c l2 => by_cases ha : a = '/' <;> by_cases hc : c = '/' <;> simp [ha, hc]
            · have hspf : u1.isSpecial = false := Bool.eq_false_iff.mpr hsp
              have hspf_buf : ({ scheme := st.buffer } : URLRecord).isSpecial = false := by
                simpa [hu1_eq, schemeStr] using hspf
              cases h1 : cs[st.pointer + 1]? with
              | none =>
                  have hge1 : cs.length ≤ st.pointer + 1 := List.getElem?_eq_none_iff.mp h1
                  have hdrop1 : cs.drop (st.pointer + 1) = [] := List.drop_of_length_le hge1
                  let uo : URLRecord := { u1 with path := .opaque "" }
                  let st' : URLMachineState := { st with url := uo, buffer := "", state := .opaquePath, pointer := st.pointer + 1 }
                  have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                    simp [urlStepFull, hst, stepSchemeFull, h0, hcol_alnum, hdrop1, hfile, hspf,
                      finishStep_succ hlt, st', uo, u1, schemeStr]
                  rw [loop_step_next hstep,
                    loop_opaquePath toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8 rfl ⟨"", rfl⟩]
                  simp [hdrop1, hfile_buf, hspf_buf, st', uo, hu1_eq, schemeStr]
              | some c1 =>
                  have hlt1 : st.pointer + 1 < cs.length := URL.Spec.getElem?_some_lt h1
                  have hdrop1 := drop_succ_eq h1
                  by_cases hc1 : c1 = '/'
                  · subst hc1
                    let st' : URLMachineState := { st with url := u1, buffer := "", state := .pathOrAuthority, pointer := st.pointer + 2 }
                    have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                      simp [urlStepFull, hst, stepSchemeFull, h0, hcol_alnum, hdrop1, hfile, hspf,
                        finishStep_plus1 hlt1, st', u1, schemeStr]
                    rw [loop_step_next hstep,
                      loop_pathOrAuthority toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8 hbr hat hpwd rfl]
                    rw [hdrop1]
                    simp [hfile_buf, hspf_buf, st', u1, hu1_eq, schemeStr]
                    cases cs.drop (st.pointer + 2) with
                    | nil => rfl
                    | cons a l => by_cases ha : a = '/' <;> simp [ha]
                  · let uo : URLRecord := { u1 with path := .opaque "" }
                    let st' : URLMachineState := { st with url := uo, buffer := "", state := .opaquePath, pointer := st.pointer + 1 }
                    have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
                      simp [urlStepFull, hst, stepSchemeFull, h0, hcol_alnum, hdrop1, hc1, hfile, hspf,
                        finishStep_succ hlt, st', uo, u1, schemeStr]
                    rw [loop_step_next hstep,
                      loop_opaquePath toASCII encodeQuery cs base st' (by dsimp [st']; omega) rfl he8 rfl ⟨"", rfl⟩]
                    rw [hdrop1]
                    simp [hfile_buf, hspf_buf, hc1, st', uo, hu1_eq, schemeStr]
        · let st' : URLMachineState := { st with buffer := "", state := .noScheme, pointer := 0 }
          have hstep : urlStepFull toASCII encodeQuery cs base none st = .continue st' := by
            simp [urlStepFull, hst, stepSchemeFull, h0, hnc_step, hcol, finishStep_minus1, st']
          rw [loop_step_next hstep,
            loop_noScheme toASCII encodeQuery cs base st' (Nat.zero_le _) rfl he8 hurl hbr hat hpwd rfl]
          rw [hdrop]
          simp [splitFirstChar, hnc, hcol, st']
termination_by cs.length - st.pointer

private theorem phasedParser_eq_afterScheme (toASCII : ToASCIIFn) (input : String) (base : Option URLRecord) :
    phasedParser toASCII input base =
      let (cs, preErrs) := preprocessInputList input true
      match scanSchemePrefixList cs with
      | none => phaseNoScheme @hostParser toASCII base preErrs cs
      | some (schemeStr, afterColon) =>
          phaseAfterScheme @hostParser toASCII base preErrs schemeStr afterColon := by
  rfl

/-- Exact behavioral equivalence (URL record + validation errors) between `basicURLParserFull`
    (`urlOverride = none`, `stateOverride = none`, `encodingIsUTF8 = true`) and `phasedParser`. -/
theorem basicURLParserFull_eq_phasedParser (toASCII : ToASCIIFn) (encodeQuery : QueryEncodeFn)
    (input : String) (base : Option URLRecord := none) :
    basicURLParserFull toASCII encodeQuery input base none none true = phasedParser toASCII input base := by
  unfold basicURLParserFull
  simp only [Option.isNone_none, Option.getD_none]
  rw [phasedParser_eq_afterScheme]
  cases hpre : preprocessInputList input true with
  | mk cs preErrs =>
      dsimp only
      let init : URLMachineState := { state := .schemeStart, pointer := 0, url := {}, errors := preErrs, encodingIsUTF8 := true }
      cases hcs : cs with
      | nil =>
          let st' : URLMachineState := { init with state := .noScheme }
          have hstep : urlStepFull toASCII encodeQuery [] base none init = .continue st' := by
            simp [urlStepFull, init, stepSchemeStartFull, finishStep_minus1, st']
          rw [loop_step_next hstep,
            loop_noScheme toASCII encodeQuery [] base st' (Nat.zero_le _) rfl rfl rfl rfl rfl rfl rfl]
          simp [scanSchemePrefixList, st', init]
      | cons c0 rest =>
          have hdrop1 : (c0 :: rest).drop 1 = rest := rfl
          by_cases ha : isASCIIAlpha c0
          · let st' : URLMachineState :=
              { init with buffer := "".push (asciiLowerChar c0), state := .scheme, pointer := 1 }
            have hptr' : st'.pointer ≤ (c0 :: rest).length := by simp [st']
            have hstep : urlStepFull toASCII encodeQuery (c0 :: rest) base none init = .continue st' := by
              have hf0 : finishStep (c0 :: rest)
                  { state := .scheme, buffer := String.singleton (asciiLowerChar c0), errors := preErrs } (0 : Int) =
                  .continue st' := by
                simpa [st', init] using finishStep_succ (cs := c0 :: rest)
                  (st := { state := .scheme, buffer := String.singleton (asciiLowerChar c0), errors := preErrs })
                  (p := 0) (Nat.zero_lt_succ _)
              simp [urlStepFull, init, stepSchemeStartFull, ha, hf0]
            rw [loop_step_next hstep,
              loop_scheme toASCII encodeQuery (c0 :: rest) base st' hptr' rfl rfl rfl rfl rfl rfl]
            simp only [scanSchemePrefixList, ha, ↓reduceIte, st', hdrop1, String.toList_push,
              String.toList_empty, List.nil_append]
            cases splitFirstChar (fun c => !isSchemeContChar c) rest with
            | mk tail tail? =>
                cases tail? with
                | none => simp [init]
                | some p =>
                    rcases p with ⟨d, afterColon⟩
                    by_cases hcol : d = ':' <;> simp [hcol, init]
          · let st' : URLMachineState := { init with state := .noScheme }
            have hstep : urlStepFull toASCII encodeQuery (c0 :: rest) base none init = .continue st' := by
              simp [urlStepFull, init, stepSchemeStartFull, ha, finishStep_minus1, st']
            rw [loop_step_next hstep,
              loop_noScheme toASCII encodeQuery (c0 :: rest) base st' (Nat.zero_le _) rfl rfl rfl rfl rfl rfl rfl]
            simp [scanSchemePrefixList, ha, st', init]

/-- Variant phrased in terms of `basicURLParserFull_uts` (`urlOverride = none`, `stateOverride = none`,
    `encodingIsUTF8 = true`). -/
theorem basicURLParserFull_uts_eq_phasedParser (uts : UTS46) (encodeQuery : QueryEncodeFn)
    (input : String) (base : Option URLRecord := none) :
    basicURLParserFull_uts uts encodeQuery input base none none true = phasedParser uts.toASCII input base :=
  basicURLParserFull_eq_phasedParser uts.toASCII encodeQuery input base

/-! ## Preprocessing Characterizations -/

private theorem dropWhileChar_of_head_false (p : Char → Bool) (cs : List Char)
    (hhead : ∀ h, cs.head? = some h → p h = false) :
    dropWhileChar p cs = cs := by
  cases cs with
  | nil => rfl
  | cons x xs => simp [dropWhileChar, hhead x rfl]

private theorem dropWhileEndChar_of_getLast_false (p : Char → Bool) (cs : List Char)
    (hlast : ∀ t, cs.getLast? = some t → p t = false) :
    dropWhileEndChar p cs = cs := by
  unfold dropWhileEndChar
  cases hr : cs.reverse with
  | nil =>
      have := List.reverse_eq_nil_iff.mp hr
      subst this; rfl
  | cons t ts =>
      have hgl : cs.getLast? = some t := by
        rw [List.getLast?_eq_head?_reverse, hr]; rfl
      simp only [dropWhileChar, hlast t hgl]
      rw [← List.reverse_reverse cs, hr]
      simp

private theorem takeWhile_eq_nil_iff (p : Char → Bool) (cs : List Char) :
    cs.takeWhile p = [] ↔ ∀ h, cs.head? = some h → p h = false := by
  cases cs with
  | nil => simp
  | cons x xs =>
      cases hx : p x <;> simp [List.takeWhile, hx]

private theorem countP_eq_zero_iff (p : Char → Bool) (cs : List Char) :
    cs.countP p = 0 ↔ ∀ c ∈ cs, p c = false := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
      cases hx : p x <;> simp [hx, ih]

private theorem filter_not_of_all_false (p : Char → Bool) (cs : List Char)
    (h : ∀ c ∈ cs, p c = false) :
    cs.filter (!p ·) = cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
      simp [h x (by simp), ih (fun c hc => h c (by simp [hc]))]

theorem preprocessInputList_errors_nil_iff (input : String) :
    (preprocessInputList input true).2 = [] ↔
      (∀ h t, input.toList.head? = some h → input.toList.getLast? = some t →
        isC0OrSpace h = false ∧ isC0OrSpace t = false) ∧
      (∀ c ∈ input.toList, isASCIITabOrNewline c = false) := by
  unfold preprocessInputList trimC0SpaceList stripTabNLList
  dsimp only
  simp only [↓reduceIte]
  cases hh : input.toList.head? with
  | none =>
      have hnil : input.toList = [] := List.head?_eq_none_iff.mp hh
      simp [hnil, dropWhileChar, dropWhileEndChar]
  | some h =>
      cases ht : input.toList.getLast? with
      | none =>
          have hnil : input.toList = [] := List.getLast?_eq_none_iff.mp ht
          simp [hnil] at hh
      | some t =>
          have htrim_sub : ∀ c ∈ dropWhileEndChar isC0OrSpace (dropWhileChar isC0OrSpace input.toList), c ∈ input.toList := by
            intro c hc
            unfold dropWhileEndChar at hc
            have h1 := List.mem_reverse.mp hc
            have hdrop_mem : ∀ (p : Char → Bool) (xs : List Char) (x : Char), x ∈ dropWhileChar p xs → x ∈ xs := by
              intro p xs x hx
              induction xs with
              | nil => simp [dropWhileChar] at hx
              | cons y ys ih =>
                  simp only [dropWhileChar] at hx
                  split at hx
                  · simp [ih hx]
                  · exact hx
            exact hdrop_mem isC0OrSpace input.toList c (List.mem_reverse.mp (hdrop_mem isC0OrSpace _ c h1))
          have hrev_len : ∀ xs : List Char, xs.reverse.length = 0 ↔ xs = [] := by
            intro xs; simp [List.length_eq_zero_iff]
          constructor
          · intro herr
            have herr1 : ¬ (0 < (input.toList.takeWhile isC0OrSpace).length ∨
                0 < ((dropWhileChar isC0OrSpace input.toList).reverse.takeWhile isC0OrSpace).reverse.length) ∧
                ((dropWhileEndChar isC0OrSpace (dropWhileChar isC0OrSpace input.toList)).countP isASCIITabOrNewline = 0) := by
              by_cases h1 : (input.toList.takeWhile isC0OrSpace).length > 0 ||
                  ((dropWhileChar isC0OrSpace input.toList).reverse.takeWhile isC0OrSpace).reverse.length > 0
              · by_cases h2 : (dropWhileEndChar isC0OrSpace (dropWhileChar isC0OrSpace input.toList)).countP isASCIITabOrNewline > 0
                · simp [h2] at herr
                · simp [h2] at herr
                  rcases herr with ⟨hl, hr⟩
                  simp [hl, hr] at h1
              · by_cases h2 : (dropWhileEndChar isC0OrSpace (dropWhileChar isC0OrSpace input.toList)).countP isASCIITabOrNewline > 0
                · simp [h2] at herr
                · simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
                  exact ⟨h1, by omega⟩
            rcases herr1 with ⟨hzero, hcnt⟩
            have hlead0 : input.toList.takeWhile isC0OrSpace = [] :=
              List.length_eq_zero_iff.mp (by omega)
            have htrail0 : ((dropWhileChar isC0OrSpace input.toList).reverse.takeWhile isC0OrSpace) = [] := by
              have h1 : ((dropWhileChar isC0OrSpace input.toList).reverse.takeWhile isC0OrSpace).reverse.length = 0 := by omega
              exact List.reverse_eq_nil_iff.mp (List.length_eq_zero_iff.mp h1)
            have hhh : isC0OrSpace h = false := (takeWhile_eq_nil_iff isC0OrSpace input.toList).mp hlead0 h hh
            have hdrop_eq : dropWhileChar isC0OrSpace input.toList = input.toList :=
              dropWhileChar_of_head_false isC0OrSpace input.toList (fun h' he => by rw [hh] at he; cases he; exact hhh)
            rw [hdrop_eq] at htrail0
            have htt : isC0OrSpace t = false := by
              have hr : input.toList.reverse.head? = some t := by rw [← List.getLast?_eq_head?_reverse]; exact ht
              exact (takeWhile_eq_nil_iff isC0OrSpace input.toList.reverse).mp htrail0 t hr
            have htrim_eq : dropWhileEndChar isC0OrSpace (dropWhileChar isC0OrSpace input.toList) = input.toList := by
              rw [hdrop_eq]
              exact dropWhileEndChar_of_getLast_false isC0OrSpace input.toList (fun t' te => by rw [ht] at te; cases te; exact htt)
            rw [htrim_eq] at hcnt
            exact ⟨fun h' t' hh' ht' => ⟨by cases hh'; exact hhh, by cases ht'; exact htt⟩,
              (countP_eq_zero_iff isASCIITabOrNewline input.toList).mp hcnt⟩
          · rintro ⟨hedge, hnotab⟩
            have ⟨hh_f, ht_f⟩ := hedge h t rfl rfl
            have hlead0 : input.toList.takeWhile isC0OrSpace = [] :=
              (takeWhile_eq_nil_iff isC0OrSpace input.toList).mpr (fun h' hh' => by rw [hh] at hh'; cases hh'; exact hh_f)
            have hdrop_eq : dropWhileChar isC0OrSpace input.toList = input.toList :=
              dropWhileChar_of_head_false isC0OrSpace input.toList (fun h' hh' => by rw [hh] at hh'; cases hh'; exact hh_f)
            have htrail0 : input.toList.reverse.takeWhile isC0OrSpace = [] :=
              (takeWhile_eq_nil_iff isC0OrSpace input.toList.reverse).mpr (fun t' ht' => by
                rw [← List.getLast?_eq_head?_reverse, ht] at ht'; cases ht'; exact ht_f)
            have htrim_eq : dropWhileEndChar isC0OrSpace (dropWhileChar isC0OrSpace input.toList) = input.toList := by
              rw [hdrop_eq]
              exact dropWhileEndChar_of_getLast_false isC0OrSpace input.toList (fun t' ht' => by rw [ht] at ht'; cases ht'; exact ht_f)
            have hcnt0 : input.toList.countP isASCIITabOrNewline = 0 :=
              (countP_eq_zero_iff isASCIITabOrNewline input.toList).mpr hnotab
            rw [htrim_eq]
            simp [hlead0, hdrop_eq, htrail0, hcnt0]

theorem preprocessInputList_eq_of_errors_nil (input : String)
    (h : (preprocessInputList input true).2 = []) :
    (preprocessInputList input true).1 = input.toList := by
  rcases (preprocessInputList_errors_nil_iff input).mp h with ⟨hedge, hnotab⟩
  unfold preprocessInputList trimC0SpaceList stripTabNLList
  dsimp only
  have htrim : dropWhileEndChar isC0OrSpace (dropWhileChar isC0OrSpace input.toList) = input.toList := by
    cases hh : input.toList.head? with
    | none =>
        have hnil : input.toList = [] := List.head?_eq_none_iff.mp hh
        simp [hnil, dropWhileChar, dropWhileEndChar]
    | some h0 =>
        cases ht : input.toList.getLast? with
        | none =>
            have hnil : input.toList = [] := List.getLast?_eq_none_iff.mp ht
            simp [hnil] at hh
        | some t0 =>
            have ⟨hhf, htf⟩ := hedge h0 t0 hh ht
            rw [dropWhileChar_of_head_false isC0OrSpace input.toList (fun x hx => by rw [hh] at hx; cases hx; exact hhf)]
            exact dropWhileEndChar_of_getLast_false isC0OrSpace input.toList (fun y hy => by rw [ht] at hy; cases hy; exact htf)
  simp only [↓reduceIte, htrim]
  exact filter_not_of_all_false isASCIITabOrNewline input.toList hnotab

end URL
