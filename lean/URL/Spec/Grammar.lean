import URL.Spec.HostGrammar
import URL.Spec.Parser

/-!
Single Source of Truth for `#url-writing` (`url/url.bs` lines 2078–2256):
1. `urlGrammarSpec` / `urlWritingRules` (the inspectable grammar AST rendered to Bikeshed
   prose by `GenProse.lean` AND denoted by `URLSpecTree` in `URL/Proofs/Equiv.lean`).
2. Component-aligned algebraic derivation types (`ValidURLScheme`, `ValidURLPort`,
   `ValidURLUnits`, `ValidPathAbsolute`, `ValidURLDerivation`, `ValidURLDerivation_unmodified`, ...)
   reading directly from `urlGrammarSpec`.
3. Canonical rendering (`renderURLGrammar`) and component-aligned evaluator (`evalURLGrammar`).
-/

namespace URL

/-! ## Single-Source `#url-writing` Parameters & Grammar AST -/

structure URLGrammarSpec where
  requireBaseForRelative : Bool := true
  portAllowEmpty : Bool := true
  portMax : Nat := 65535
  pathAbsoluteMinSegs : Nat := 1
  pathRelativeMinSegs : Nat := 1
  opaquePathExcluded : List Char := ['?']
  opaquePathForbidLeadingSlash : Bool := true
  pathSegExcluded : List Char := ['/', '?']
  pathSep : Char := '/'
  schemeSep : Char := ':'
  authorityPrefix : String := "//"
  queryPrefix : Char := '?'
  fragPrefix : Char := '#'
  deriving Repr

abbrev urlGrammarSpec : URLGrammarSpec := {}

/-- Nonterminals in `#url-writing` (`url/url.bs` lines 2082–2252). -/
inductive URLNT where
  | validURLString
  | absoluteURLWithFragmentString
  | absoluteURLString
  | urlSchemeString
  | relativeURLWithFragmentString
  | relativeURLString
  | schemeRelativeSpecialURLString
  | urlPortString
  | schemeRelativeURLString
  | opaqueHostAndPortString
  | schemeRelativeFileURLString
  | pathAbsoluteURLString
  | pathAbsoluteNonAuthorityURLString
  | pathRelativeURLString
  | pathRelativeSchemeLessURLString
  | opaquePathURLString
  | urlPathSegmentString
  | urlQueryString
  | urlFragmentString
  | urlUnits
  deriving DecidableEq, Repr

/-- Inspectable grammar expression AST for `#url-writing`. -/
inductive URLGExpr where
  | nt (target : URLNT)
  | hostNT (target : HostNT)
  | charLit (c : Char) (desc : String)
  | lit (s : String)
  | seq (items : List URLGExpr)
  | alt (alts : List URLGExpr)
  | opt (inner : URLGExpr)
  | optPrefixPair (sep : Char) (sepDesc : String) (tail : URLNT)
  | whenNonNullBase (inner : URLGExpr)
  | ifBaseOpaquePath (thenExpr elseExpr : URLGExpr)
  | switchOnBaseScheme (specialCase fileCase otherCase : URLGExpr)
  | urlSchemeDef
  | urlPortDef (allowEmpty : Bool) (maxPort : Nat)
  | sepByCount (minCount : Nat) (item : URLNT) (sep : Char) (sepDesc : String)
  | urlUnitsExcluding (minCount : Nat) (excluded : List Char)
  | notStartingWithDoubleSlash (base : URLNT)
  | notStartingWithSlash (inner : URLGExpr)
  | notStartingWithSchemeColon (base : URLNT)
  | headNotSlash (inner : URLGExpr)
  | urlPathSegCases
  | urlUnitsDef
  deriving Repr

/-- Declarative definition of one `#url-writing` rule. -/
structure URLRuleDef where
  nt : URLNT
  dfnAttrs : String
  dfnText : String
  verb : String
  briefList : Bool := false
  bulletList : Bool := false
  sharedTrailingOpt : Option (Char × String × URLNT) := none
  rhs : URLGExpr
  deriving Repr

/-- All `#url-writing` grammar rules (`url/url.bs` lines 2082–2251) driven by `urlGrammarSpec`. -/
@[reducible] def urlWritingRules : List URLRuleDef :=
  [ { nt := .validURLString
      dfnAttrs := "export oldids=syntax-url"
      dfnText := "valid URL string"
      verb := "must be"
      rhs := .alt
        [ .nt .absoluteURLWithFragmentString
        , if urlGrammarSpec.requireBaseForRelative then
            .whenNonNullBase (.nt .relativeURLWithFragmentString)
          else
            .nt .relativeURLWithFragmentString ] }
  , { nt := .absoluteURLWithFragmentString
      dfnAttrs := "export oldids=syntax-url-absolute-with-fragment"
      dfnText := "absolute-URL-with-fragment string"
      verb := "must be"
      rhs := .seq
        [ .nt .absoluteURLString
        , .optPrefixPair urlGrammarSpec.fragPrefix "U+0023 (#)" .urlFragmentString ] }
  , { nt := .absoluteURLString
      dfnAttrs := "export oldids=syntax-url-absolute"
      dfnText := "absolute-URL string"
      verb := "must be one of the following:"
      briefList := true
      sharedTrailingOpt := some (urlGrammarSpec.queryPrefix, "U+003F (?)", .urlQueryString)
      rhs := .alt
        [ .seq
            [ .lit "special-not-file-scheme"
            , .charLit urlGrammarSpec.schemeSep "U+003A (:)"
            , .nt .schemeRelativeSpecialURLString ]
        , .seq
            [ .lit "non-special-scheme"
            , .charLit urlGrammarSpec.schemeSep "U+003A (:)"
            , .alt
                [ .nt .schemeRelativeURLString
                , .nt .pathAbsoluteNonAuthorityURLString
                , .nt .opaquePathURLString ] ]
        , .seq
            [ .lit "file-scheme"
            , .charLit urlGrammarSpec.schemeSep "U+003A (:)"
            , .nt .schemeRelativeFileURLString ] ] }
  , { nt := .urlSchemeString
      dfnAttrs := "export oldids=syntax-url-scheme"
      dfnText := "URL-scheme string"
      verb := "must be"
      rhs := .urlSchemeDef }
  , { nt := .relativeURLWithFragmentString
      dfnAttrs := "export oldids=syntax-url-relative-with-fragment"
      dfnText := "relative-URL-with-fragment string"
      verb :=
        if urlGrammarSpec.requireBaseForRelative then
          "requires a non-null <a>base URL</a>. It must be"
        else
          "must be"
      rhs := .ifBaseOpaquePath
        (.seq [ .charLit urlGrammarSpec.fragPrefix "U+0023 (#)", .nt .urlFragmentString ])
        (.seq [ .nt .relativeURLString, .optPrefixPair urlGrammarSpec.fragPrefix "U+0023 (#)" .urlFragmentString ]) }
  , { nt := .relativeURLString
      dfnAttrs := "export oldids=syntax-url-relative"
      dfnText := "relative-URL string"
      verb := "must be:"
      bulletList := true
      sharedTrailingOpt := some (urlGrammarSpec.queryPrefix, "U+003F (?)", .urlQueryString)
      rhs := .alt
        [ .nt .pathAbsoluteNonAuthorityURLString
        , .nt .pathRelativeSchemeLessURLString
        , .switchOnBaseScheme
            (.nt .schemeRelativeSpecialURLString)
            (.nt .schemeRelativeFileURLString)
            (.nt .schemeRelativeURLString) ] }
  , { nt := .schemeRelativeSpecialURLString
      dfnAttrs := "export"
      dfnText := "scheme-relative-special-URL string"
      verb := "must be"
      rhs := .seq
        [ .lit urlGrammarSpec.authorityPrefix
        , .hostNT .validHostString
        , .optPrefixPair ':' "U+003A (:)" .urlPortString
        , .opt (.nt .pathAbsoluteURLString) ] }
  , { nt := .urlPortString
      dfnAttrs := "export oldids=syntax-url-port"
      dfnText := "URL-port string"
      verb := "must be one of the following:"
      briefList := true
      rhs := .urlPortDef urlGrammarSpec.portAllowEmpty urlGrammarSpec.portMax }
  , { nt := .schemeRelativeURLString
      dfnAttrs := "export oldids=syntax-url-scheme-relative"
      dfnText := "scheme-relative-URL string"
      verb := "must be"
      rhs := .seq
        [ .lit urlGrammarSpec.authorityPrefix
        , .nt .opaqueHostAndPortString
        , .opt (.nt .pathAbsoluteURLString) ] }
  , { nt := .opaqueHostAndPortString
      dfnAttrs := "export"
      dfnText := "opaque-host-and-port string"
      verb := "must be"
      rhs := .alt
        [ .lit ""
        , .seq [ .hostNT .validOpaqueHostString, .optPrefixPair ':' "U+003A (:)" .urlPortString ] ] }
  , { nt := .schemeRelativeFileURLString
      dfnAttrs := "export oldids=syntax-url-file-scheme-relative"
      dfnText := "scheme-relative-file-URL string"
      verb := "must be"
      briefList := true
      rhs := .seq
        [ .lit urlGrammarSpec.authorityPrefix
        , .opt (.alt
            [ .seq [ .hostNT .validHostString, .opt (.nt .pathAbsoluteURLString) ]
            , .nt .pathAbsoluteURLString ]) ] }
  , { nt := .pathAbsoluteURLString
      dfnAttrs := "export oldids=syntax-url-path-absolute"
      dfnText := "path-absolute-URL string"
      verb := "must be"
      rhs := .seq
        [ .charLit urlGrammarSpec.pathSep "U+002F (/)"
        , .sepByCount urlGrammarSpec.pathAbsoluteMinSegs .urlPathSegmentString
            urlGrammarSpec.pathSep "U+002F (/)" ] }
  , { nt := .pathAbsoluteNonAuthorityURLString
      dfnAttrs := ""
      dfnText := "path-absolute-non-authority-URL string"
      verb := "must be"
      rhs := .notStartingWithDoubleSlash .pathAbsoluteURLString }
  , { nt := .pathRelativeURLString
      dfnAttrs := "export oldids=syntax-url-path-relative"
      dfnText := "path-relative-URL string"
      verb := "must be"
      rhs := .notStartingWithSlash
        (.sepByCount urlGrammarSpec.pathRelativeMinSegs .urlPathSegmentString
          urlGrammarSpec.pathSep "U+002F (/)") }
  , { nt := .pathRelativeSchemeLessURLString
      dfnAttrs := "export oldids=syntax-url-path-relative-scheme-less"
      dfnText := "path-relative-scheme-less-URL string"
      verb := "must be"
      rhs := .notStartingWithSchemeColon .pathRelativeURLString }
  , { nt := .opaquePathURLString
      dfnAttrs := "export"
      dfnText := "opaque-path-URL string"
      verb := "must be"
      rhs := .headNotSlash (.urlUnitsExcluding 0 urlGrammarSpec.opaquePathExcluded) }
  , { nt := .urlPathSegmentString
      dfnAttrs := "export oldids=syntax-url-path-segment"
      dfnText := "URL-path-segment string"
      verb := "must be one of the following:"
      briefList := true
      rhs := .urlPathSegCases }
  , { nt := .urlQueryString
      dfnAttrs := "export oldids=syntax-url-query"
      dfnText := "URL-query string"
      verb := "must be"
      rhs := .urlUnitsExcluding 0 [] }
  , { nt := .urlFragmentString
      dfnAttrs := "export oldids=syntax-url-fragment"
      dfnText := "URL-fragment string"
      verb := "must be"
      rhs := .urlUnitsExcluding 0 [] }
  , { nt := .urlUnits
      dfnAttrs := ""
      dfnText := "URL units"
      verb := "are"
      rhs := .urlUnitsDef }
  ]

/-! ## Atomic URL Grammar Components -/

/-- A `URL-scheme string` (`url/url.bs:2105–2106`). -/
structure ValidURLScheme where
  raw : String
  valid : isURLSchemeString raw = true
  deriving DecidableEq, Repr

def ValidURLScheme.lower (s : ValidURLScheme) : String :=
  asciiLowercase s.raw

/-- Three-way scheme classification used by `#url-writing` (`url/url.bs:2092–2101`). -/
inductive URLSchemeKind where
  | special
  | file
  | nonSpecial
  deriving DecidableEq, Repr

def ValidURLScheme.kind (s : ValidURLScheme) : URLSchemeKind :=
  let low := s.lower
  if low == "file" then .file
  else if isSpecialScheme low then .special
  else .nonSpecial

/-- A `URL-port string` (`url/url.bs:2144–2150`). -/
structure ValidURLPort where
  raw : String
  valid :
    (if urlGrammarSpec.portAllowEmpty then raw == "" else false) ||
    (raw.toList.all isASCIIDigit && parseDecNatList raw.toList ≤ urlGrammarSpec.portMax) = true
  deriving DecidableEq, Repr

def ValidURLPort.eval (scheme : String) (p : ValidURLPort) : Option UInt16 :=
  if p.raw == "" then none
  else
    let p16 := UInt16.ofNat (parseDecNatList p.raw.toList)
    if defaultPort scheme == some p16 then none else some p16

/-- A sequence of `URL units` excluding characters matching `excluded` (`url/url.bs:2248`). -/
structure ValidURLUnits (excluded : Char → Bool) where
  units : List URLUnit
  valid : ∀ u ∈ units, u.valid excluded = true
  deriving DecidableEq, Repr

def ValidURLUnits.renderList {excluded : Char → Bool} (u : ValidURLUnits excluded) : List Char :=
  renderURLUnitsList u.units

def ValidURLUnits.render {excluded : Char → Bool} (u : ValidURLUnits excluded) : String :=
  renderURLUnits u.units

abbrev ValidURLQuery := ValidURLUnits (fun _ => false)
abbrev ValidURLFragment := ValidURLUnits (fun _ => false)
abbrev ValidURLPathSegment :=
  ValidURLUnits (fun c => urlGrammarSpec.pathSegExcluded.contains c)

/-- Three-way classification matching `URL-path-segment string` (`url/url.bs:2185–2193`). -/
inductive URLPathSegmentClass where
  | regular
  | singleDot
  | doubleDot
  deriving DecidableEq, Repr

def classifyPathSegment (s : ValidURLPathSegment) : URLPathSegmentClass :=
  if isSingleDotSegment s.render then .singleDot
  else if isDoubleDotSegment s.render then .doubleDot
  else .regular

/-- An `opaque-path-URL string` (`url/url.bs:2182–2183`). -/
structure ValidOpaquePath where
  body : ValidURLUnits (fun c => urlGrammarSpec.opaquePathExcluded.contains c)
  headNotSlash :
    if urlGrammarSpec.opaquePathForbidLeadingSlash then
      body.units.head? ≠ some (.cp urlGrammarSpec.pathSep)
    else True
  deriving DecidableEq, Repr

def ValidOpaquePath.render (p : ValidOpaquePath) : String :=
  p.body.render

/-- A `path-absolute-URL string` (`url/url.bs:2167–2168`):
    `'/'` followed by `urlGrammarSpec.pathAbsoluteMinSegs` (1) or more segments separated by `'/'`. -/
structure ValidPathAbsolute where
  segs : List ValidURLPathSegment
  nonEmpty : segs.length ≥ urlGrammarSpec.pathAbsoluteMinSegs
  deriving DecidableEq, Repr

theorem ValidPathAbsolute.segs_ne_nil (p : ValidPathAbsolute) : p.segs ≠ [] :=
  List.ne_nil_of_length_pos p.nonEmpty

def ValidPathAbsolute.renderList (p : ValidPathAbsolute) : List Char :=
  urlGrammarSpec.pathSep :: List.intercalate [urlGrammarSpec.pathSep] (p.segs.map (·.renderList))

def ValidPathAbsolute.render (p : ValidPathAbsolute) : String :=
  String.ofList p.renderList

/-- A `path-absolute-non-authority-URL string` (`url/url.bs:2170–2171`). -/
structure ValidPathAbsoluteNonAuthority where
  path : ValidPathAbsolute
  notDoubleSlash :
    match path.segs with
    | s0 :: _ :: _ => s0.units ≠ []
    | _ => True
  deriving DecidableEq, Repr

def ValidPathAbsoluteNonAuthority.render (p : ValidPathAbsoluteNonAuthority) : String :=
  p.path.render

/-- A `path-relative-URL string` (`url/url.bs:2173–2175`). -/
structure ValidPathRelative where
  segs : List ValidURLPathSegment
  nonEmpty : segs.length ≥ urlGrammarSpec.pathRelativeMinSegs
  headNotSlash :
    match segs with
    | s0 :: _ :: _ => s0.units ≠ []
    | _ => True
  deriving DecidableEq, Repr

theorem ValidPathRelative.segs_ne_nil (p : ValidPathRelative) : p.segs ≠ [] :=
  List.ne_nil_of_length_pos p.nonEmpty

def ValidPathRelative.renderList (p : ValidPathRelative) : List Char :=
  List.intercalate [urlGrammarSpec.pathSep] (p.segs.map (·.renderList))

def ValidPathRelative.render (p : ValidPathRelative) : String :=
  String.ofList p.renderList

/-- A `path-relative-scheme-less-URL string` (`url/url.bs:2177–2180`). -/
structure ValidPathRelativeSchemeLess where
  path : ValidPathRelative
  noSchemePrefix : scanSchemePrefixList path.renderList = none
  deriving DecidableEq, Repr

def ValidPathRelativeSchemeLess.render (p : ValidPathRelativeSchemeLess) : String :=
  p.path.render

/-! ## Authority and Scheme-Relative Nonterminals -/

/-- An `opaque-host-and-port string` (`url/url.bs:2156–2157`). -/
inductive ValidOpaqueHostAndPort where
  | empty
  | hostPort (host : ValidOpaqueHostDerivation) (port? : Option ValidURLPort)
  deriving DecidableEq, Repr

def ValidOpaqueHostAndPort.render : ValidOpaqueHostAndPort → String
  | .empty => ""
  | .hostPort h p? => renderOpaqueHost h ++ (p?.map (fun p => ":" ++ p.raw) |>.getD "")

/-- A `scheme-relative-special-URL string` (`url/url.bs:2140–2142`). -/
structure ValidSchemeRelativeSpecial (uts : UTS46) where
  host : ValidHostDerivation uts
  port? : Option ValidURLPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr

def ValidSchemeRelativeSpecial.render {uts : UTS46} (d : ValidSchemeRelativeSpecial uts) : String :=
  urlGrammarSpec.authorityPrefix ++ renderHost d.host ++
    (d.port?.map (fun p => ":" ++ p.raw) |>.getD "") ++
    (d.path?.map (·.render) |>.getD "")

/-- A `scheme-relative-URL string` (`url/url.bs:2152–2154`). -/
structure ValidSchemeRelative where
  auth : ValidOpaqueHostAndPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr

def ValidSchemeRelative.render (d : ValidSchemeRelative) : String :=
  urlGrammarSpec.authorityPrefix ++ d.auth.render ++ (d.path?.map (·.render) |>.getD "")

/-- Options after `"//"` in a `scheme-relative-file-URL string` (`url/url.bs:2159–2165`). -/
inductive ValidFileRelativeBody (uts : UTS46) where
  | empty
  | hostAndPath (host : ValidHostDerivation uts) (path? : Option ValidPathAbsolute)
  | pathOnly (path : ValidPathAbsolute)
  deriving DecidableEq, Repr

/-- A `scheme-relative-file-URL string` (`url/url.bs:2159–2165`). -/
structure ValidSchemeRelativeFile (uts : UTS46) where
  body : ValidFileRelativeBody uts
  deriving DecidableEq, Repr

def ValidSchemeRelativeFile.render {uts : UTS46} (d : ValidSchemeRelativeFile uts) : String :=
  urlGrammarSpec.authorityPrefix ++
    match d.body with
    | .empty => ""
    | .hostAndPath h p? => renderHost h ++ (p?.map (·.render) |>.getD "")
    | .pathOnly p => p.render

/-! ## Top-Level URL Grammar Productions -/

/-- Non-special body after `scheme:` in `absolute-URL string` (`url/url.bs:2096–2098`). -/
inductive ValidNonSpecialBody where
  | schemeRelative (sr : ValidSchemeRelative)
  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)
  | opaquePath (op : ValidOpaquePath)
  deriving DecidableEq, Repr

def ValidNonSpecialBody.render : ValidNonSpecialBody → String
  | .schemeRelative sr => sr.render
  | .pathAbsoluteNonAuth pa => pa.render
  | .opaquePath op => op.render

/-- An `absolute-URL string` (`url/url.bs:2090–2103`). -/
inductive ValidAbsoluteURL (uts : UTS46) where
  | special (scheme : ValidURLScheme) (hsp : scheme.kind = .special)
      (body : ValidSchemeRelativeSpecial uts) (query? : Option ValidURLQuery)
  | file (scheme : ValidURLScheme) (hf : scheme.kind = .file)
      (body : ValidSchemeRelativeFile uts) (query? : Option ValidURLQuery)
  | nonSpecial (scheme : ValidURLScheme) (hnsp : scheme.kind = .nonSpecial)
      (body : ValidNonSpecialBody) (query? : Option ValidURLQuery)
  deriving DecidableEq, Repr

def ValidAbsoluteURL.render {uts : UTS46} : ValidAbsoluteURL uts → String
  | .special s _ body q? =>
      s.raw ++ String.singleton urlGrammarSpec.schemeSep ++ body.render ++
        (q?.map (fun q => String.singleton urlGrammarSpec.queryPrefix ++ q.render) |>.getD "")
  | .file s _ body q? =>
      s.raw ++ String.singleton urlGrammarSpec.schemeSep ++ body.render ++
        (q?.map (fun q => String.singleton urlGrammarSpec.queryPrefix ++ q.render) |>.getD "")
  | .nonSpecial s _ body q? =>
      s.raw ++ String.singleton urlGrammarSpec.schemeSep ++ body.render ++
        (q?.map (fun q => String.singleton urlGrammarSpec.queryPrefix ++ q.render) |>.getD "")

/-- Relative URL choices (`url/url.bs:2117–2135`), switching on `base`'s scheme when scheme-relative. -/
inductive ValidRelativeBody (uts : UTS46) (base : Option URLRecord) where
  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)
  | pathRelativeSchemeLess (pr : ValidPathRelativeSchemeLess)
  | schemeRelativeSpecial (b : URLRecord) (hb : base = some b)
      (hsp : isSpecialScheme b.scheme = true ∧ b.scheme ≠ "file")
      (body : ValidSchemeRelativeSpecial uts)
  | schemeRelativeFile (b : URLRecord) (hb : base = some b) (hf : b.scheme = "file")
      (body : ValidSchemeRelativeFile uts)
  | schemeRelative (b : URLRecord) (hb : base = some b) (hnsp : isSpecialScheme b.scheme = false)
      (body : ValidSchemeRelative)
  deriving DecidableEq, Repr

def ValidRelativeBody.render {uts : UTS46} {base : Option URLRecord} : ValidRelativeBody uts base → String
  | .pathAbsoluteNonAuth pa => pa.render
  | .pathRelativeSchemeLess pr => pr.render
  | .schemeRelativeSpecial _ _ _ body => body.render
  | .schemeRelativeFile _ _ _ body => body.render
  | .schemeRelative _ _ _ body => body.render

/-- A `relative-URL-with-fragment string` (`url/url.bs:2112–2115`). -/
inductive ValidRelativeURLWithFragment (requireBase : Bool) (uts : UTS46) (base : Option URLRecord) where
  | opaqueBaseFrag (b : URLRecord) (hb : base = some b) (hop : b.opaquePath = true)
      (frag : ValidURLFragment)
  | nonOpaque
      (hbase : if requireBase then base.isSome = true ∧ ∀ b, base = some b → ¬ b.opaquePath
               else ∀ b, base = some b → ¬ b.opaquePath)
      (body : ValidRelativeBody uts base) (query? : Option ValidURLQuery) (frag? : Option ValidURLFragment)
  deriving DecidableEq, Repr

def ValidRelativeURLWithFragment.render {req : Bool} {uts : UTS46} {base : Option URLRecord} :
    ValidRelativeURLWithFragment req uts base → String
  | .opaqueBaseFrag _ _ _ frag => String.singleton urlGrammarSpec.fragPrefix ++ frag.render
  | .nonOpaque _ body q? f? =>
      body.render ++
        (q?.map (fun q => String.singleton urlGrammarSpec.queryPrefix ++ q.render) |>.getD "") ++
        (f?.map (fun f => String.singleton urlGrammarSpec.fragPrefix ++ f.render) |>.getD "")

/-- Patched `valid URL string` derivation (`url/url.bs:2082–2138`), reading `urlGrammarSpec.requireBaseForRelative`. -/
inductive ValidURLDerivation (uts : UTS46) (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL uts) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment urlGrammarSpec.requireBaseForRelative uts base)
  deriving DecidableEq, Repr

/-- Unmodified `#url-writing` derivation omitting `base ≠ none` for relative URLs. -/
inductive ValidURLDerivation_unmodified (uts : UTS46) (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL uts) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment false uts base)
  deriving DecidableEq, Repr

def renderURLGrammar {uts : UTS46} {base : Option URLRecord} : ValidURLDerivation uts base → String
  | .absolute abs f? =>
      abs.render ++ (f?.map (fun f => String.singleton urlGrammarSpec.fragPrefix ++ f.render) |>.getD "")
  | .relative rel => rel.render

def renderURLGrammar_unmodified {uts : UTS46} {base : Option URLRecord} :
    ValidURLDerivation_unmodified uts base → String
  | .absolute abs f? =>
      abs.render ++ (f?.map (fun f => String.singleton urlGrammarSpec.fragPrefix ++ f.render) |>.getD "")
  | .relative rel => rel.render

/-! ## Component-Aligned Evaluation Semantics -/

def evalSegmentList (seg : ValidURLPathSegment) : List Char :=
  utf8PercentEncodeList inPathEncodeSet seg.renderList

def evalSegmentsAux (url : URLRecord) : List ValidURLPathSegment → URLRecord
  | [] => url
  | [last] => (applyPathSegment url (evalSegmentList last) none).1
  | s :: rest => evalSegmentsAux (applyPathSegment url (evalSegmentList s) (some '/')).1 rest

def evalSchemeRelativeSpecial {uts : UTS46} (scheme : String)
    (d : ValidSchemeRelativeSpecial uts) : URLRecord :=
  let port := d.port?.bind (·.eval scheme)
  let baseUrl : URLRecord := { scheme := scheme, host := some (evalHostGrammar d.host), port := port }
  match d.path? with
  | none => (applyPathSegment baseUrl [] none).1
  | some p => evalSegmentsAux baseUrl p.segs

def evalSchemeRelative (scheme : String) (d : ValidSchemeRelative) : URLRecord :=
  let (h, port) :=
    match d.auth with
    | .empty => (Host.empty, none)
    | .hostPort oh p? => (evalOpaqueHostGrammar oh, p?.bind (·.eval scheme))
  let baseUrl : URLRecord := { scheme := scheme, host := some h, port := port }
  match d.path? with
  | none => baseUrl
  | some p => evalSegmentsAux baseUrl p.segs

def evalSchemeRelativeFile {uts : UTS46} (d : ValidSchemeRelativeFile uts) : URLRecord :=
  match d.body with
  | .empty =>
      let u1 : URLRecord := { scheme := "file", host := some .empty }
      (applyPathSegment u1 [] none).1
  | .hostAndPath h p? =>
      let h' :=
        match evalHostGrammar h with
        | .domain "localhost" => .empty
        | hv => hv
      let u1 : URLRecord := { scheme := "file", host := some h' }
      match p? with
      | none => (applyPathSegment u1 [] none).1
      | some p => evalSegmentsAux u1 p.segs
  | .pathOnly p =>
      let u1 : URLRecord := { scheme := "file", host := some .empty }
      evalSegmentsAux u1 p.segs

def attachQueryFragment (enc : QueryEncoder) (u : URLRecord)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) : URLRecord :=
  let uq :=
    match q? with
    | none => u
    | some q => { u with query := some (u.query.getD "" ++ encodeQueryForScheme enc u.scheme q.render) }
  match f? with
  | none => uq
  | some f => { uq with fragment := some (uq.fragment.getD "" ++ utf8PercentEncodeString f.render inFragmentEncodeSet) }

def evalAbsoluteURL {uts : UTS46} (enc : QueryEncoder) (hasFrag : Bool := false) :
    ValidAbsoluteURL uts → URLRecord
  | .special s _ body q? =>
      attachQueryFragment enc (evalSchemeRelativeSpecial s.lower body) q? none
  | .file _ _ body q? =>
      attachQueryFragment enc (evalSchemeRelativeFile body) q? none
  | .nonSpecial s _ body q? =>
      let baseUrl :=
        match body with
        | .schemeRelative sr => evalSchemeRelative s.lower sr
        | .pathAbsoluteNonAuth pa => evalSegmentsAux { scheme := s.lower } pa.path.segs
        | .opaquePath op =>
            let bodyEnc := encodeOpaquePathChars (q?.isSome || hasFrag) op.render.toList
            { scheme := s.lower, path := .opaque bodyEnc }
      attachQueryFragment enc baseUrl q? none

def evalPathRelative (b : URLRecord) (pr : ValidPathRelativeSchemeLess) (hasQuery : Bool) : URLRecord :=
  match pr.path.segs, hasQuery with
  | [s0], false =>
      if s0.units.isEmpty then
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path, query := b.query }
      else
        let u2 : URLRecord :=
          { scheme := b.scheme, username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path }
        evalSegmentsAux u2.shortenPath [s0]
  | [s0], true =>
      if s0.units.isEmpty then
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path, query := some "" }
      else
        let u2 : URLRecord :=
          { scheme := b.scheme, username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path }
        { evalSegmentsAux u2.shortenPath [s0] with query := some "" }
  | segs, false =>
      let u2 : URLRecord :=
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path }
      evalSegmentsAux u2.shortenPath segs
  | segs, true =>
      let u2 : URLRecord :=
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path }
      { evalSegmentsAux u2.shortenPath segs with query := some "" }

def evalPathAbsoluteNonAuth (b : URLRecord) (pa : ValidPathAbsoluteNonAuthority) : URLRecord :=
  if b.scheme == "file" then
    let uBase : URLRecord := { scheme := "file", host := b.host }
    let u1 :=
      if !(startsWithWindowsDriveLetterList (List.intercalate ['/'] (pa.path.segs.map (·.renderList)))) then
        match b.path with
        | .list (p0 :: _) =>
            if isNormalizedWindowsDriveLetter p0 then
              { uBase with path := appendPathSegment uBase.path p0 }
            else uBase
        | _ => uBase
      else uBase
    evalSegmentsAux u1 pa.path.segs
  else
    let u1 : URLRecord :=
      { scheme := b.scheme, username := b.username, password := b.password, host := b.host, port := b.port }
    evalSegmentsAux u1 pa.path.segs

def evalURLGrammar {uts : UTS46} {base : Option URLRecord}
    (d : ValidURLDerivation uts base) (enc : QueryEncoder) : URLRecord :=
  match d with
  | .absolute abs f? => attachQueryFragment enc (evalAbsoluteURL enc f?.isSome abs) none f?
  | .relative (.opaqueBaseFrag b _ _ frag) =>
      { scheme := b.scheme, path := b.path, query := b.query,
        fragment := some (utf8PercentEncodeString frag.render inFragmentEncodeSet) }
  | .relative (.nonOpaque hbase body q? f?) =>
      match base with
      | none => False.elim (by cases hbase.1)
      | some b =>
          let uRel :=
            match body with
            | .schemeRelativeSpecial _ _ _ sr => evalSchemeRelativeSpecial b.scheme sr
            | .schemeRelativeFile _ _ _ sr => evalSchemeRelativeFile sr
            | .schemeRelative _ _ _ sr => evalSchemeRelative b.scheme sr
            | .pathAbsoluteNonAuth pa => evalPathAbsoluteNonAuth b pa
            | .pathRelativeSchemeLess pr => evalPathRelative b pr q?.isSome
          attachQueryFragment enc uRel q? f?

/-! ## Direct AST Denotation of `urlWritingRules` (Verifying Zero Spec/Proof Drift) -/

mutual
/-- Exact grammar derivation tree directly interpreting `urlWritingRules` and `URLGExpr`.
    Any edit to any rule or constant in `urlWritingRules` immediately changes `URLSpecTree`. -/
inductive URLSpecTree (uts : UTS46) (base : Option URLRecord) : URLNT → String → Type
  | rule (r : URLRuleDef) (hmem : r ∈ urlWritingRules) {sBody s : String}
      (hbody : URLSpecExprTree uts base r.rhs sBody)
      (htail : URLTrailingSpec uts base r.sharedTrailingOpt sBody s) :
      URLSpecTree uts base r.nt s

inductive URLTrailingSpec (uts : UTS46) (base : Option URLRecord) :
    Option (Char × String × URLNT) → String → String → Type
  | noneCase (s : String) : URLTrailingSpec uts base none s s
  | skipTrailing (sep : Char) (sepDesc : String) (tailNT : URLNT) (s : String) :
      URLTrailingSpec uts base (some (sep, sepDesc, tailNT)) s s
  | withTrailing (sep : Char) (sepDesc : String) (tailNT : URLNT) (sBody sTail : String)
      (dt : URLSpecTree uts base tailNT sTail) :
      URLTrailingSpec uts base (some (sep, sepDesc, tailNT)) sBody (sBody ++ String.singleton sep ++ sTail)

inductive URLSpecExprTree (uts : UTS46) (base : Option URLRecord) : URLGExpr → String → Type
  | nt {target : URLNT} {s : String} (d : URLSpecTree uts base target s) :
      URLSpecExprTree uts base (.nt target) s
  | hostNT {target : HostNT} {s : String} (d : HostSpecTree uts target s) :
      URLSpecExprTree uts base (.hostNT target) s
  | charLit (c : Char) (desc : String) :
      URLSpecExprTree uts base (.charLit c desc) (String.singleton c)
  | litScheme (str : String) (sch : ValidURLScheme)
      (hkind :
        (str = "special-not-file-scheme" ∧ sch.kind = .special) ∨
        (str = "file-scheme" ∧ sch.kind = .file) ∨
        (str = "non-special-scheme" ∧ sch.kind = .nonSpecial)) :
      URLSpecExprTree uts base (.lit str) sch.raw
  | litExact (str : String)
      (hne : str ≠ "special-not-file-scheme" ∧ str ≠ "file-scheme" ∧ str ≠ "non-special-scheme") :
      URLSpecExprTree uts base (.lit str) str
  | seq {items : List URLGExpr} {s : String} (d : URLSpecSeqTree uts base items s) :
      URLSpecExprTree uts base (.seq items) s
  | alt {alts : List URLGExpr} {e : URLGExpr} (he : e ∈ alts) {s : String}
      (d : URLSpecExprTree uts base e s) :
      URLSpecExprTree uts base (.alt alts) s
  | optNone (inner : URLGExpr) :
      URLSpecExprTree uts base (.opt inner) ""
  | optSome {inner : URLGExpr} {s : String} (d : URLSpecExprTree uts base inner s) :
      URLSpecExprTree uts base (.opt inner) s
  | optPrefixNone (sep : Char) (sepDesc : String) (tail : URLNT) :
      URLSpecExprTree uts base (.optPrefixPair sep sepDesc tail) ""
  | optPrefixSome (sep : Char) (sepDesc : String) {tail : URLNT} {sTail : String}
      (d : URLSpecTree uts base tail sTail) :
      URLSpecExprTree uts base (.optPrefixPair sep sepDesc tail) (String.singleton sep ++ sTail)
  | whenNonNullBase {inner : URLGExpr} {s : String} (hb : base.isSome = true)
      (d : URLSpecExprTree uts base inner s) :
      URLSpecExprTree uts base (.whenNonNullBase inner) s
  | ifBaseOpaqueTrue {t e : URLGExpr} {s : String}
      (hb : ∃ b, base = some b ∧ b.opaquePath = true)
      (d : URLSpecExprTree uts base t s) :
      URLSpecExprTree uts base (.ifBaseOpaquePath t e) s
  | ifBaseOpaqueFalse {t e : URLGExpr} {s : String}
      (hb : ∀ b, base = some b → b.opaquePath = false)
      (d : URLSpecExprTree uts base e s) :
      URLSpecExprTree uts base (.ifBaseOpaquePath t e) s
  | switchSpecial {sp f o : URLGExpr} {s : String}
      (hb : ∃ b, base = some b ∧ isSpecialScheme b.scheme = true ∧ b.scheme ≠ "file")
      (d : URLSpecExprTree uts base sp s) :
      URLSpecExprTree uts base (.switchOnBaseScheme sp f o) s
  | switchFile {sp f o : URLGExpr} {s : String}
      (hb : ∃ b, base = some b ∧ b.scheme = "file")
      (d : URLSpecExprTree uts base f s) :
      URLSpecExprTree uts base (.switchOnBaseScheme sp f o) s
  | switchOther {sp f o : URLGExpr} {s : String}
      (hb : ∃ b, base = some b ∧ isSpecialScheme b.scheme = false)
      (d : URLSpecExprTree uts base o s) :
      URLSpecExprTree uts base (.switchOnBaseScheme sp f o) s
  | urlScheme (sch : ValidURLScheme) :
      URLSpecExprTree uts base .urlSchemeDef sch.raw
  | urlPortEmpty (allowEmpty : Bool) (maxPort : Nat) (hallow : allowEmpty = true) :
      URLSpecExprTree uts base (.urlPortDef allowEmpty maxPort) ""
  | urlPortNum (allowEmpty : Bool) (maxPort : Nat) (raw : String)
      (hne : raw ≠ "") (hdig : raw.toList.all isASCIIDigit = true) (hle : parseDecNatList raw.toList ≤ maxPort) :
      URLSpecExprTree uts base (.urlPortDef allowEmpty maxPort) raw
  | sepByCount (minCount : Nat) (item : URLNT) (sep : Char) (sepDesc : String)
      (parts : List String) (hlen : parts.length ≥ minCount)
      (d : URLSpecSepTree uts base item parts) :
      URLSpecExprTree uts base (.sepByCount minCount item sep sepDesc)
        (String.intercalate (String.singleton sep) parts)
  | urlUnitsExcl (minCount : Nat) (excluded : List Char) (us : List URLUnit)
      (hlen : us.length ≥ minCount)
      (hvalid : ∀ u ∈ us, u.valid (fun c => excluded.contains c) = true) :
      URLSpecExprTree uts base (.urlUnitsExcluding minCount excluded) (renderURLUnits us)
  | notDoubleSlash {baseNT : URLNT} {s : String}
      (d : URLSpecTree uts base baseNT s) (hn : !(s.startsWith "//")) :
      URLSpecExprTree uts base (.notStartingWithDoubleSlash baseNT) s
  | notSlash {inner : URLGExpr} {s : String}
      (d : URLSpecExprTree uts base inner s) (hn : !(s.startsWith "/")) :
      URLSpecExprTree uts base (.notStartingWithSlash inner) s
  | notSchemeColon {baseNT : URLNT} {s : String}
      (d : URLSpecTree uts base baseNT s) (hn : scanSchemePrefixList s.toList = none) :
      URLSpecExprTree uts base (.notStartingWithSchemeColon baseNT) s
  | headNotSlash {inner : URLGExpr} {s : String}
      (d : URLSpecExprTree uts base inner s) (hn : !(s.startsWith "/")) :
      URLSpecExprTree uts base (.headNotSlash inner) s
  | urlPathSeg (seg : ValidURLPathSegment) :
      URLSpecExprTree uts base .urlPathSegCases seg.render
  | urlUnits (u : ValidURLUnits (fun _ => false)) :
      URLSpecExprTree uts base .urlUnitsDef u.render

inductive URLSpecSeqTree (uts : UTS46) (base : Option URLRecord) : List URLGExpr → String → Type
  | nil : URLSpecSeqTree uts base [] ""
  | cons {e : URLGExpr} {rest : List URLGExpr} {s1 s2 : String}
      (d1 : URLSpecExprTree uts base e s1) (d2 : URLSpecSeqTree uts base rest s2) :
      URLSpecSeqTree uts base (e :: rest) (s1 ++ s2)

inductive URLSpecSepTree (uts : UTS46) (base : Option URLRecord) : URLNT → List String → Type
  | nil (item : URLNT) : URLSpecSepTree uts base item []
  | cons {item : URLNT} {s : String} {rest : List String}
      (d : URLSpecTree uts base item s) (drest : URLSpecSepTree uts base item rest) :
      URLSpecSepTree uts base item (s :: rest)
end

end URL
