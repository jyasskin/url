import URL.Spec.HostGrammar
import URL.Spec.ParserStates

/-!
# URL Writing Grammar (`URL/Spec/Grammar.lean`)

Pure normative definitions for WHATWG `#url-writing` (`url.bs` lines 2078-2256):
every grammar nonterminal as a `Type`-valued inductive derivation tree together with
compositional evaluation (`evalURLGrammar`). Unambiguity and structural lemmas live in
`URL/Proofs/Grammar.lean`.
-/

namespace URL

/-! ## Prefix Scanner for `path-relative-scheme-less-URL` (`url.bs` lines 2177-2180) -/

/-- Check remaining chars after the initial ASCII alpha for a scheme + `':'`. -/
def startsWithSchemeColonLoop : List Char → Bool
  | [] => false
  | c :: rest =>
    if c == ':' then true
    else isSchemeContChar c && startsWithSchemeColonLoop rest

/-- Whether `cs` begins with a `URL-scheme string` followed by `':'`. -/
def startsWithSchemeColon : List Char → Bool
  | c :: rest => isAsciiAlpha c && startsWithSchemeColonLoop rest
  | [] => false

/-! ## Leaf URL-Unit Segments & Ports (`url.bs` lines 2144-2199) -/

/-- Valid `URL units` string excluding `excl`, storing canonical `URLUnit` tokenization. -/
inductive ValidURLUnitsSeg (excl : Char → Bool) : String → Type
  | mk {s : String} (units : List URLUnit) (hs : s = URLUnit.toString units)
      (hvalid : ValidURLUnits excl units = true) : ValidURLUnitsSeg excl s

-- #region url-path-segment-string
/-- `URL-path-segment string` (`url.bs` lines 2185-2193): URL units excluding `/` and `?`. -/
abbrev ValidPathSeg :=
  ValidURLUnitsSeg (fun c => c == '/' || c == '?')

/-- Explicit 3-way syntactic partition in `url.bs` lines 2188-2193 (non-dot | single-dot | double-dot). -/
inductive ThreeWayPathSeg : String → Type
  | regular {s : String} (seg : ValidPathSeg s)
      (hnd : isSingleDotSegment s = false ∧ isDoubleDotSegment s = false) : ThreeWayPathSeg s
  | singleDot {s : String} (seg : ValidPathSeg s) (hsd : isSingleDotSegment s = true) :
      ThreeWayPathSeg s
  | doubleDot {s : String} (seg : ValidPathSeg s) (hdd : isDoubleDotSegment s = true) :
      ThreeWayPathSeg s
-- #endregion url-path-segment-string

-- #region url-query-string
/-- `URL-query string` (`url.bs` line 2195). -/
abbrev ValidQuery :=
  ValidURLUnitsSeg (fun _ => false)
-- #endregion url-query-string

-- #region url-fragment-string
/-- `URL-fragment string` (`url.bs` lines 2197-2198). -/
abbrev ValidFragment :=
  ValidURLUnitsSeg (fun _ => false)
-- #endregion url-fragment-string

-- #region opaque-path-url-string
/-- `opaque-path-URL string` (`url.bs` lines 2182-2183). -/
inductive ValidOpaquePathURL : String → Type
  | mk {s : String} (units : ValidURLUnitsSeg (fun c => c == '?') s)
      (hns : !startsWithSlash s.toList = true) : ValidOpaquePathURL s
-- #endregion opaque-path-url-string

-- #region url-port-string
/-- `URL-port string` (`url.bs` lines 2144-2150): empty or digits representing `< 65536`. -/
inductive ValidPort : String → Type
  | empty : ValidPort ""
  | digits {s : String} (hne : s ≠ "") (hdig : s.toList.all isAsciiDigit = true)
      (hlt : parseDecimalDigits s.toList < 65536) : ValidPort s

/-- Evaluate `ValidPort` with default port elision for `scheme`. -/
def evalPort {s : String} (scheme : String) : ValidPort s → Option Nat
  | .empty => none
  | .digits _ _ _ =>
    let p := parseDecimalDigits s.toList
    if defaultPort scheme == some p then none else some p
-- #endregion url-port-string

/-! ## Path Productions (`url.bs` lines 2167-2180) -/

/-- One or more `'/'`-separated `URL-path-segment`s. -/
inductive ValidNonEmptySegs : String → Type
  | single {s : String} (seg : ValidPathSeg s) : ValidNonEmptySegs s
  | cons {s : String} (p rest : String) (hs : s = p ++ "/" ++ rest)
      (hseg : ValidPathSeg p) (hrest : ValidNonEmptySegs rest) : ValidNonEmptySegs s

/-- Compositional path evaluation of `ValidNonEmptySegs` starting from `initPath` under `scheme`. -/
def evalPathSegs (scheme : String) (initPath : List String) : {s : String} → ValidNonEmptySegs s → List String
  | s, .single _ =>
    let enc := utf8PercentEncode s inPathEncodeSet
    if isDoubleDotSegment enc then
      URLRecord.shortenPathList scheme initPath ++ [""]
    else if isSingleDotSegment enc then
      initPath ++ [""]
    else
      let seg' :=
        if scheme == "file" && initPath.isEmpty && isWindowsDriveLetter enc then
          normalizeWindowsDriveLetter enc
        else enc
      initPath ++ [seg']
  | _, .cons p _ _ _ hrest =>
    let enc := utf8PercentEncode p inPathEncodeSet
    let nextPath :=
      if isDoubleDotSegment enc then
        URLRecord.shortenPathList scheme initPath
      else if isSingleDotSegment enc then
        initPath
      else
        let seg' :=
          if scheme == "file" && initPath.isEmpty && isWindowsDriveLetter enc then
            normalizeWindowsDriveLetter enc
          else enc
        initPath ++ [seg']
    evalPathSegs scheme nextPath hrest

-- #region path-absolute-url-string
/-- `path-absolute-URL string` (`url.bs` lines 2167-2168). -/
inductive ValidPathAbsolute : String → Type
  | mk {s : String} (body : String) (hs : s = "/" ++ body) (hsegs : ValidNonEmptySegs body) :
      ValidPathAbsolute s

def evalPathAbsolute (scheme : String) (initPath : List String) {s : String} :
    ValidPathAbsolute s → List String
  | .mk _ _ hsegs => evalPathSegs scheme initPath hsegs
-- #endregion path-absolute-url-string

-- #region path-absolute-non-authority-url-string
/-- `path-absolute-non-authority-URL string` (`url.bs` lines 2170-2171). -/
inductive ValidPathAbsoluteNonAuth : String → Type
  | mk {s : String} (abs : ValidPathAbsolute s) (hnot2 : !startsWithDoubleSlash s.toList = true) :
      ValidPathAbsoluteNonAuth s

def evalPathAbsoluteNonAuth (scheme : String) (initPath : List String) {s : String} :
    ValidPathAbsoluteNonAuth s → List String
  | .mk abs _ => evalPathAbsolute scheme initPath abs
-- #endregion path-absolute-non-authority-url-string

-- #region path-relative-url-string
/-- `path-relative-URL string` (`url.bs` lines 2173-2175). -/
inductive ValidPathRelative : String → Type
  | mk {s : String} (segs : ValidNonEmptySegs s) (hns : !startsWithSlash s.toList = true) :
      ValidPathRelative s
-- #endregion path-relative-url-string

-- #region path-relative-scheme-less-url-string
/-- `path-relative-scheme-less-URL string` (`url.bs` lines 2177-2180). -/
inductive ValidPathRelativeSchemeless : String → Type
  | mk {s : String} (rel : ValidPathRelative s) (hnosch : startsWithSchemeColon s.toList = false) :
      ValidPathRelativeSchemeless s
-- #endregion path-relative-scheme-less-url-string

/-! ## Host+Port & Opaque-Host Productions (`url.bs` lines 2140-2165) -/

/-- `valid host string`, optionally followed by `:` and `URL-port string`. -/
inductive ValidHostAndPort (u : UTS46) : String → Type
  | hostOnly {h : String} (hd : ValidHostDerivation u h) : ValidHostAndPort u h
  | hostPort {s : String} (h p : String) (hs : s = h ++ ":" ++ p)
      (hd : ValidHostDerivation u h) (hp : ValidPort p) : ValidHostAndPort u s

def evalHostAndPort {u : UTS46} (scheme : String) : {s : String} →
    ValidHostAndPort u s → Host × Option Nat
  | _, .hostOnly hd => (evalHostGrammar hd, none)
  | _, .hostPort _ _ _ hd hp => (evalHostGrammar hd, evalPort scheme hp)

/-- `valid opaque-host string` (URL-units excluding forbidden host code points OR bracketed IPv6). -/
inductive ValidOpaqueHostOrIPv6 : String → Type
  | «opaque» {s : String} (d : ValidOpaqueHostDerivation s) : ValidOpaqueHostOrIPv6 s
  | ipv6 {s : String} (inner : String) (hs : s = "[" ++ inner ++ "]")
      (hv6 : ValidIPv6 inner) : ValidOpaqueHostOrIPv6 s

def evalOpaqueHostOrIPv6 : {s : String} → ValidOpaqueHostOrIPv6 s → Host
  | _, .opaque d => evalOpaqueHostGrammar d
  | _, .ipv6 _ _ hv6 => .ipv6 (evalIPv6 hv6)

-- #region opaque-host-and-port-string
/-- `opaque-host-and-port string` (`url.bs` lines 2156-2157). -/
inductive ValidOpaqueHostAndPort : String → Type
  | empty : ValidOpaqueHostAndPort ""
  | hostOnly {h : String} (hd : ValidOpaqueHostOrIPv6 h) : ValidOpaqueHostAndPort h
  | hostPort {s : String} (h p : String) (hs : s = h ++ ":" ++ p)
      (hd : ValidOpaqueHostOrIPv6 h) (hp : ValidPort p) : ValidOpaqueHostAndPort s

def evalOpaqueHostAndPort (scheme : String) : {s : String} →
    ValidOpaqueHostAndPort s → Host × Option Nat
  | _, .empty => (.empty, none)
  | _, .hostOnly hd => (evalOpaqueHostOrIPv6 hd, none)
  | _, .hostPort _ _ _ hd hp => (evalOpaqueHostOrIPv6 hd, evalPort scheme hp)
-- #endregion opaque-host-and-port-string

/-! ## Scheme-Relative Productions (`url.bs` lines 2140-2165) -/

-- #region scheme-relative-special-url-string
/-- `scheme-relative-special-URL string` (`url.bs` lines 2140-2142). -/
inductive ValidSchemeRelativeSpecial (u : UTS46) : String → Type
  | noPath {s : String} (hpStr : String) (hs : s = "//" ++ hpStr)
      (hhp : ValidHostAndPort u hpStr) : ValidSchemeRelativeSpecial u s
  | withPath {s : String} (hpStr pathStr : String) (hs : s = "//" ++ hpStr ++ pathStr)
      (hhp : ValidHostAndPort u hpStr) (hpa : ValidPathAbsolute pathStr) :
      ValidSchemeRelativeSpecial u s

def evalSchemeRelativeSpecial {u : UTS46} (scheme : String) : {s : String} →
    ValidSchemeRelativeSpecial u s → Host × Option Nat × List String
  | _, .noPath _ _ hhp =>
    let (h, p) := evalHostAndPort scheme hhp
    (h, p, [""])
  | _, .withPath _ _ _ hhp hpa =>
    let (h, p) := evalHostAndPort scheme hhp
    (h, p, evalPathAbsolute scheme [] hpa)
-- #endregion scheme-relative-special-url-string

-- #region scheme-relative-url-string
/-- `scheme-relative-URL string` (`url.bs` lines 2152-2154). -/
inductive ValidSchemeRelative : String → Type
  | noPath {s : String} (hpStr : String) (hs : s = "//" ++ hpStr)
      (hhp : ValidOpaqueHostAndPort hpStr) : ValidSchemeRelative s
  | withPath {s : String} (hpStr pathStr : String) (hs : s = "//" ++ hpStr ++ pathStr)
      (hhp : ValidOpaqueHostAndPort hpStr) (hpa : ValidPathAbsolute pathStr) :
      ValidSchemeRelative s

def evalSchemeRelative (scheme : String) : {s : String} →
    ValidSchemeRelative s → Host × Option Nat × List String
  | _, .noPath _ _ hhp =>
    let (h, p) := evalOpaqueHostAndPort scheme hhp
    (h, p, [])
  | _, .withPath _ _ _ hhp hpa =>
    let (h, p) := evalOpaqueHostAndPort scheme hhp
    (h, p, evalPathAbsolute scheme [] hpa)
-- #endregion scheme-relative-url-string

-- #region scheme-relative-file-url-string
/-- `scheme-relative-file-URL string` (`url.bs` lines 2159-2165). -/
inductive ValidSchemeRelativeFile (u : UTS46) : String → Type
  | empty : ValidSchemeRelativeFile u "//"
  | hostOnly {s : String} (h : String) (hs : s = "//" ++ h)
      (hd : ValidHostDerivation u h) : ValidSchemeRelativeFile u s
  | hostAndPath {s : String} (h pathStr : String) (hs : s = "//" ++ h ++ pathStr)
      (hd : ValidHostDerivation u h) (hpa : ValidPathAbsolute pathStr) :
      ValidSchemeRelativeFile u s
  | pathOnly {s : String} (pathStr : String) (hs : s = "//" ++ pathStr)
      (hpa : ValidPathAbsolute pathStr) : ValidSchemeRelativeFile u s

/-- `"localhost"` domain normalizes to empty host in `file host state`. -/
def normalizeFileHost : Host → Host
  | .domain "localhost" => .empty
  | h => h

def evalSchemeRelativeFile {u : UTS46} : {s : String} →
    ValidSchemeRelativeFile u s → Host × List String
  | _, .empty => (.empty, [""])
  | _, .hostOnly _ _ hd => (normalizeFileHost (evalHostGrammar hd), [""])
  | _, .hostAndPath _ _ _ hd hpa => (normalizeFileHost (evalHostGrammar hd), evalPathAbsolute "file" [] hpa)
  | _, .pathOnly _ _ hpa => (.empty, evalPathAbsolute "file" [] hpa)
-- #endregion scheme-relative-file-url-string

/-! ## Optional Query & Fragment Suffixes -/

def optQuerySuffix : Option String → String
  | none => ""
  | some q => "?" ++ q

def optFragSuffix : Option String → String
  | none => ""
  | some f => "#" ++ f

/-- Optional `'?'` + `URL-query string`. -/
inductive ValidOptQuery : Option String → Type
  | none : ValidOptQuery none
  | some {q : String} (hq : ValidQuery q) : ValidOptQuery (some q)

/-- Optional `'#'` + `URL-fragment string`. -/
inductive ValidOptFrag : Option String → Type
  | none : ValidOptFrag none
  | some {f : String} (hf : ValidFragment f) : ValidOptFrag (some f)

def evalOptQuery (q : QueryEncoder) (isSpec : Bool) : {oq : Option String} →
    ValidOptQuery oq → Option String
  | _, .none => none
  | some qStr, .some _ => some (q.encodeQuery isSpec qStr)

/-! ## Top-Level URL Productions (`url.bs` lines 2082-2135) -/

-- #region absolute-url-string
/-- Body after `scheme ":"` in `absolute-URL string` (`url.bs` lines 2090-2103). -/
inductive ValidAbsoluteBody (u : UTS46) (lowerScheme : String) : String → Type
  | specialNonFile {s : String}
      (hspec : isSpecialScheme lowerScheme = true) (hnefile : lowerScheme ≠ "file")
      (d : ValidSchemeRelativeSpecial u s) : ValidAbsoluteBody u lowerScheme s
  | file {s : String}
      (hfile : lowerScheme = "file")
      (d : ValidSchemeRelativeFile u s) : ValidAbsoluteBody u lowerScheme s
  | nonSpecSchemeRel {s : String}
      (hnonspec : isSpecialScheme lowerScheme = false)
      (d : ValidSchemeRelative s) : ValidAbsoluteBody u lowerScheme s
  | nonSpecPathAbs {s : String}
      (hnonspec : isSpecialScheme lowerScheme = false)
      (d : ValidPathAbsoluteNonAuth s) : ValidAbsoluteBody u lowerScheme s
  | nonSpecOpaque {s : String}
      (hnonspec : isSpecialScheme lowerScheme = false)
      (d : ValidOpaquePathURL s) : ValidAbsoluteBody u lowerScheme s

def evalAbsoluteBody {u : UTS46} (lowerScheme : String) : {s : String} →
    ValidAbsoluteBody u lowerScheme s → Option Host × Option Nat × URLPath
  | _, .specialNonFile _ _ d =>
    let (h, p, segs) := evalSchemeRelativeSpecial lowerScheme d
    (some h, p, .segments segs)
  | _, .file _ d =>
    let (h, segs) := evalSchemeRelativeFile d
    (some h, none, .segments segs)
  | _, .nonSpecSchemeRel _ d =>
    let (h, p, segs) := evalSchemeRelative lowerScheme d
    (some h, p, .segments segs)
  | _, .nonSpecPathAbs _ d =>
    (none, none, .segments (evalPathAbsoluteNonAuth lowerScheme [] d))
  | opStr, .nonSpecOpaque _ _ =>
    (none, none, .opaque (utf8PercentEncode opStr inC0ControlEncodeSet))

/-- `absolute-URL string` (`url.bs` lines 2090-2103). -/
inductive ValidAbsoluteURL (u : UTS46) : String → Type
  | mk {s : String} (sch body : String) (oq : Option String)
      (hq : ValidOptQuery oq)
      (hs : s = sch ++ ":" ++ body ++ optQuerySuffix oq)
      (hsch : isURLSchemeString sch = true)
      (hbody : ValidAbsoluteBody u (asciiLowercase sch) body) :
      ValidAbsoluteURL u s

def evalAbsoluteURL {u : UTS46} (q : QueryEncoder) : {s : String} →
    ValidAbsoluteURL u s → URLRecord
  | _, .mk sch _ _ hq _ _ hbody =>
    let ls := asciiLowercase sch
    let (h, p, path) := evalAbsoluteBody ls hbody
    { scheme := ls
      host := h
      port := p
      path := path
      query := evalOptQuery q (isSpecialScheme ls) hq }
-- #endregion absolute-url-string

-- #region absolute-url-with-fragment-string
/-- `absolute-URL-with-fragment string` (`url.bs` lines 2086-2088). -/
inductive ValidAbsoluteURLWithFragment (u : UTS46) : String → Type
  | mk {s : String} (abs : String) (of : Option String) (hf : ValidOptFrag of)
      (hs : s = abs ++ optFragSuffix of) (habs : ValidAbsoluteURL u abs) :
      ValidAbsoluteURLWithFragment u s

def evalAbsoluteURLWithFragment {u : UTS46} (q : QueryEncoder) : {s : String} →
    ValidAbsoluteURLWithFragment u s → URLRecord
  | _, .mk _ _ hf _ habs =>
    let r := evalAbsoluteURL q habs
    match hf with
    | .none => r
    | @ValidOptFrag.some f _ => { r with fragment := some (utf8PercentEncode f inFragmentEncodeSet) }
-- #endregion absolute-url-with-fragment-string

-- #region relative-url-string
/-- Body of `relative-URL string` (`url.bs` lines 2117-2135). -/
inductive ValidRelativeBody (u : UTS46) (b : URLRecord) : String → Type
  | pathAbs {s : String} (d : ValidPathAbsoluteNonAuth s) : ValidRelativeBody u b s
  | pathRel {s : String} (d : ValidPathRelativeSchemeless s) : ValidRelativeBody u b s
  | schemeRelSpecial {s : String}
      (hspec : isSpecialScheme b.scheme = true) (hnefile : b.scheme ≠ "file")
      (d : ValidSchemeRelativeSpecial u s) : ValidRelativeBody u b s
  | schemeRelFile {s : String}
      (hfile : b.scheme = "file")
      (d : ValidSchemeRelativeFile u s) : ValidRelativeBody u b s
  | schemeRelOther {s : String}
      (hnonspec : isSpecialScheme b.scheme = false)
      (d : ValidSchemeRelative s) : ValidRelativeBody u b s

/-- `relative-URL string` (`url.bs` lines 2117-2135). -/
inductive ValidRelativeURL (u : UTS46) (b : URLRecord) : String → Type
  | mk {s : String} (body : String) (oq : Option String) (hq : ValidOptQuery oq)
      (hs : s = body ++ optQuerySuffix oq) (hbody : ValidRelativeBody u b body) :
      ValidRelativeURL u b s

/-- Evaluate `ValidRelativeURL` against non-opaque base `b`. -/
def evalRelativeURL {u : UTS46} (q : QueryEncoder) {b : URLRecord} : {s : String} →
    ValidRelativeURL u b s → URLRecord
  | _, .mk relStr _ hq _ hbody =>
    let isSpec := isSpecialScheme b.scheme
    let qVal := evalOptQuery q isSpec hq
    match hbody with
    | .schemeRelSpecial _ _ srs =>
      let (h, p, segs) := evalSchemeRelativeSpecial b.scheme srs
      { scheme := b.scheme, host := some h, port := p, path := .segments segs, query := qVal }
    | .schemeRelFile _ srf =>
      let (h, segs) := evalSchemeRelativeFile srf
      { scheme := "file", host := some h, port := none, path := .segments segs, query := qVal }
    | .schemeRelOther _ sr =>
      let (h, p, segs) := evalSchemeRelative b.scheme sr
      { scheme := b.scheme, host := some h, port := p, path := .segments segs, query := qVal }
    | .pathAbs (.mk (.mk body _ segs) _) =>
      if b.scheme == "file" then
        let initPath :=
          if !startsWithWindowsDriveLetter body then
            match b.pathList with
            | h0 :: _ => if isNormalizedWindowsDriveLetter h0 then [h0] else []
            | [] => []
          else []
        { scheme := "file", host := b.host, path := .segments (evalPathSegs "file" initPath segs),
          query := evalOptQuery q true hq }
      else
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := .segments (evalPathSegs b.scheme [] segs),
          query := qVal }
    | .pathRel (.mk (.mk segs _) _) =>
      if relStr == "" then
        let qOut := match hq with | .none => b.query | _ => qVal
        if b.scheme == "file" then
          { scheme := "file", host := b.host, path := b.path, query := qOut }
        else
          { scheme := b.scheme, username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path, query := qOut }
      else
        let segs' := evalPathSegs b.scheme (URLRecord.shortenPathList b.scheme b.pathList) segs
        if b.scheme == "file" then
          { scheme := "file", host := b.host, path := .segments segs',
            query := evalOptQuery q true hq }
        else
          { scheme := b.scheme, username := b.username, password := b.password,
            host := b.host, port := b.port, path := .segments segs', query := qVal }
-- #endregion relative-url-string

-- #region relative-url-with-fragment-string
/-- `relative-URL-with-fragment string` (`url.bs` lines 2112-2115). -/
inductive ValidRelativeURLWithFragment (u : UTS46) (b : URLRecord) : String → Type
  | opaqueBase {s : String} (hopaque : b.hasOpaquePath = true)
      (frag : String) (hs : s = "#" ++ frag) (hfrag : ValidFragment frag) :
      ValidRelativeURLWithFragment u b s
  | nonOpaqueBase {s : String} (hnonopaque : b.hasOpaquePath = false)
      (relStr : String) (of : Option String) (hf : ValidOptFrag of)
      (hs : s = relStr ++ optFragSuffix of) (hrel : ValidRelativeURL u b relStr) :
      ValidRelativeURLWithFragment u b s

def evalRelativeURLWithFragment {u : UTS46} (q : QueryEncoder) {b : URLRecord} : {s : String} →
    ValidRelativeURLWithFragment u b s → URLRecord
  | _, .opaqueBase _ frag _ _ =>
    { scheme := b.scheme
      path := b.path
      query := b.query
      fragment := some (utf8PercentEncode frag inFragmentEncodeSet) }
  | _, .nonOpaqueBase _ _ _ hf _ hrel =>
    let r := evalRelativeURL q hrel
    match hf with
    | .none => r
    | @ValidOptFrag.some f _ => { r with fragment := some (utf8PercentEncode f inFragmentEncodeSet) }
-- #endregion relative-url-with-fragment-string

-- #region valid-url-string
/-- `valid URL string` (`url.bs` lines 2082-2084):
    `relative-URL-with-fragment` requires `base = some b`. -/
inductive ValidURLDerivation (u : UTS46) : String → Option URLRecord → Type
  | abs {s : String} {base : Option URLRecord}
      (d : ValidAbsoluteURLWithFragment u s) : ValidURLDerivation u s base
  | rel {s : String} {b : URLRecord}
      (d : ValidRelativeURLWithFragment u b s) : ValidURLDerivation u s (some b)

def evalURLGrammar {u : UTS46} (q : QueryEncoder) {s : String} {base : Option URLRecord} :
    ValidURLDerivation u s base → URLRecord
  | .abs d => evalAbsoluteURLWithFragment q d
  | .rel d => evalRelativeURLWithFragment q d
-- #endregion valid-url-string

/-- Legacy/unmodified `#url-writing` proposition omitting `base ≠ none` (for counterexamples). -/
def ValidURLUnmodifiedProp (u : UTS46) (s : String) (base : Option URLRecord) : Prop :=
  Nonempty (ValidURLDerivation u s base) ∨
  (base = none ∧
    (Nonempty (ValidPathAbsoluteNonAuth s) ∨
     Nonempty (ValidPathRelativeSchemeless s) ∨
     (∃ (relStr : String) (of : Option String),
       Nonempty (ValidOptFrag of) ∧ Nonempty (ValidPathRelativeSchemeless relStr) ∧
       s = relStr ++ optFragSuffix of)))

end URL
