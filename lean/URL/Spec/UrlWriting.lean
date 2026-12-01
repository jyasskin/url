import URL.Spec.HostParsing

/-!
# Single-Source-of-Truth Specification for `#url-writing`

Defines:
1. Inspectable grammar AST (`UrlGrammarExpr`, `UrlRuleSpec`) for every production in `#url-writing`
   (`url/url.bs` lines 2088–2283), rendered mechanically to uniform Bikeshed prose by `GenProse.lean`.
2. Direct AST-interpreted acceptance predicate `AcceptsUrlSpec` (`matchesUrlExprAt`), strictly
   evaluating `urlGrammarRule`.
3. Arch B's structured derivation types (`ValidURLScheme`, `ValidURLPort`, `ValidURLUnits`,
   `ValidPathAbsolute`, `ValidURLDerivation`, etc.) and `evalURLGrammar`, proved equivalent to
   `AcceptsUrlSpec` in `URL/Proofs/SpecBridge.lean`.
-/

namespace URL

/-! ## Inspectable `#url-writing` Grammar DSL & AST -/

inductive UrlNonterminal where
  | validURL
  | absWithFrag
  | absURL
  | scheme
  | relWithFrag
  | relURL
  | schemeRelSpecial
  | port
  | schemeRel
  | opaqueHostAndPort
  | schemeRelFile
  | pathAbs
  | pathAbsNonAuth
  | pathRel
  | pathRelSchemeless
  | opaquePath
  | pathSeg
  | query
  | fragment
  | urlCodePoints
  | urlUnits
  deriving DecidableEq, Repr, Inhabited

def UrlNonterminal.toSpecName : UrlNonterminal → String
  | .validURL => "valid URL string"
  | .absWithFrag => "absolute-URL-with-fragment string"
  | .absURL => "absolute-URL string"
  | .scheme => "URL-scheme string"
  | .relWithFrag => "relative-URL-with-fragment string"
  | .relURL => "relative-URL string"
  | .schemeRelSpecial => "scheme-relative-special-URL string"
  | .port => "URL-port string"
  | .schemeRel => "scheme-relative-URL string"
  | .opaqueHostAndPort => "opaque-host-and-port string"
  | .schemeRelFile => "scheme-relative-file-URL string"
  | .pathAbs => "path-absolute-URL string"
  | .pathAbsNonAuth => "path-absolute-non-authority-URL string"
  | .pathRel => "path-relative-URL string"
  | .pathRelSchemeless => "path-relative-scheme-less-URL string"
  | .opaquePath => "opaque-path-URL string"
  | .pathSeg => "URL-path-segment string"
  | .query => "URL-query string"
  | .fragment => "URL-fragment string"
  | .urlCodePoints => "URL code points"
  | .urlUnits => "URL units"

def UrlNonterminal.rank : UrlNonterminal → Nat
  | .urlCodePoints => 0
  | .urlUnits => 1
  | .scheme => 2
  | .port => 2
  | .query => 2
  | .fragment => 2
  | .pathSeg => 2
  | .opaquePath => 3
  | .pathAbs => 3
  | .pathRel => 3
  | .pathAbsNonAuth => 4
  | .pathRelSchemeless => 4
  | .opaqueHostAndPort => 4
  | .schemeRelSpecial => 5
  | .schemeRel => 5
  | .schemeRelFile => 5
  | .absURL => 6
  | .relURL => 6
  | .absWithFrag => 7
  | .relWithFrag => 7
  | .validURL => 8

inductive UrlParamKind where
  | none
  | optBaseDefaultNull
  | nonNullBase
  | nonNullNonOpaqueBase
  deriving DecidableEq, Repr

inductive UrlGrammarCond where
  | baseNonNull
  | baseHasOpaquePath
  | notStartsWithStr (pfx : String)
  | notStartsWithSchemeColon
  | headNotChar (ch : Char)
  deriving DecidableEq, Repr

inductive UrlSwitchTarget where
  | schemeValue
  | baseHasOpaquePath
  | baseScheme
  deriving DecidableEq, Repr

inductive UrlSwitchCase where
  | specialNotFile
  | fileScheme
  | opaquePathTrue
  | otherwise
  deriving DecidableEq, Repr

inductive UrlGrammarExpr where
  | ref (nt : UrlNonterminal)
  | refWithBase (nt : UrlNonterminal)
  | hostRef
  | opaqueHostRef
  | charLit (c : Char)
  | strLit (s : String)
  | seq (items : List UrlGrammarExpr)
  | opt (e : UrlGrammarExpr)
  | alt (opts : List UrlGrammarExpr)
  | guard (cond : UrlGrammarCond) (e : UrlGrammarExpr)
  | refine (base : UrlGrammarExpr) (cond : UrlGrammarCond)
  | switchOn (target : UrlSwitchTarget) (cases : List (UrlSwitchCase × UrlGrammarExpr))
  | sepByAtLeast (item : UrlNonterminal) (minCount : Nat) (sep : Char)
  | unitsStarExcl (excluded : List Char)
  | schemeRule
  | portMax (maxPort : Nat)
  | codePointDef
  | urlUnitsDef
  deriving Repr

structure UrlRuleSpec where
  nt : UrlNonterminal
  isExport : Bool := false
  dfnId : Option String := none
  oldids : Option String := none
  ltAttr : Option String := none
  paramKind : UrlParamKind := .none
  rhs : UrlGrammarExpr
  deriving Repr

/-- Inspectable single source of truth for `#url-writing` (`url/url.bs` lines 2088–2283).
    `requireBase := true` is the patched spec fixing Gap 2 (`base` non-null precondition). -/
def urlGrammarRule (requireBase : Bool := true) : UrlNonterminal → UrlRuleSpec
  | .validURL =>
      { nt := .validURL
      , isExport := true
      , oldids := some "syntax-url"
      , paramKind := .optBaseDefaultNull
      , rhs := .alt
          [ .ref .absWithFrag
          , if requireBase then .guard .baseNonNull (.refWithBase .relWithFrag)
            else .refWithBase .relWithFrag ] }
  | .absWithFrag =>
      { nt := .absWithFrag
      , isExport := true
      , oldids := some "syntax-url-absolute-with-fragment"
      , rhs := .seq [.ref .absURL, .opt (.seq [.charLit '#', .ref .fragment])] }
  | .absURL =>
      { nt := .absURL
      , isExport := true
      , oldids := some "syntax-url-absolute"
      , rhs := .seq
          [ .ref .scheme
          , .charLit ':'
          , .switchOn .schemeValue
              [ (.specialNotFile, .ref .schemeRelSpecial)
              , (.fileScheme, .ref .schemeRelFile)
              , (.otherwise, .alt [.ref .schemeRel, .ref .pathAbsNonAuth, .ref .opaquePath]) ]
          , .opt (.seq [.charLit '?', .ref .query]) ] }
  | .scheme =>
      { nt := .scheme
      , isExport := true
      , oldids := some "syntax-url-scheme"
      , rhs := .schemeRule }
  | .relWithFrag =>
      { nt := .relWithFrag
      , isExport := true
      , oldids := some "syntax-url-relative-with-fragment"
      , paramKind := .nonNullBase
      , rhs := .switchOn .baseHasOpaquePath
          [ (.opaquePathTrue, .seq [.charLit '#', .ref .fragment])
          , (.otherwise, .seq [.refWithBase .relURL, .opt (.seq [.charLit '#', .ref .fragment])]) ] }
  | .relURL =>
      { nt := .relURL
      , isExport := true
      , oldids := some "syntax-url-relative"
      , paramKind := .nonNullNonOpaqueBase
      , rhs := .seq
          [ .alt
              [ .ref .pathAbsNonAuth
              , .ref .pathRelSchemeless
              , .switchOn .baseScheme
                  [ (.specialNotFile, .ref .schemeRelSpecial)
                  , (.fileScheme, .ref .schemeRelFile)
                  , (.otherwise, .ref .schemeRel) ] ]
          , .opt (.seq [.charLit '?', .ref .query]) ] }
  | .schemeRelSpecial =>
      { nt := .schemeRelSpecial
      , isExport := true
      , rhs := .seq
          [ .strLit "//"
          , .hostRef
          , .opt (.seq [.charLit ':', .ref .port])
          , .opt (.ref .pathAbs) ] }
  | .port =>
      { nt := .port
      , isExport := true
      , oldids := some "syntax-url-port"
      , rhs := .alt [.strLit "", .portMax 65535] }
  | .schemeRel =>
      { nt := .schemeRel
      , isExport := true
      , oldids := some "syntax-url-scheme-relative"
      , rhs := .seq [.strLit "//", .ref .opaqueHostAndPort, .opt (.ref .pathAbs)] }
  | .opaqueHostAndPort =>
      { nt := .opaqueHostAndPort
      , isExport := true
      , rhs := .alt [.strLit "", .seq [.opaqueHostRef, .opt (.seq [.charLit ':', .ref .port])]] }
  | .schemeRelFile =>
      { nt := .schemeRelFile
      , isExport := true
      , oldids := some "syntax-url-file-scheme-relative"
      , rhs := .seq [.strLit "//", .opt .hostRef, .opt (.ref .pathAbs)] }
  | .pathAbs =>
      { nt := .pathAbs
      , isExport := true
      , oldids := some "syntax-url-path-absolute"
      , rhs := .seq [.charLit '/', .sepByAtLeast .pathSeg 1 '/'] }
  | .pathAbsNonAuth =>
      { nt := .pathAbsNonAuth
      , rhs := .refine (.ref .pathAbs) (.notStartsWithStr "//") }
  | .pathRel =>
      { nt := .pathRel
      , isExport := true
      , oldids := some "syntax-url-path-relative"
      , rhs := .refine (.sepByAtLeast .pathSeg 1 '/') (.headNotChar '/') }
  | .pathRelSchemeless =>
      { nt := .pathRelSchemeless
      , isExport := true
      , oldids := some "syntax-url-path-relative-scheme-less"
      , rhs := .refine (.ref .pathRel) .notStartsWithSchemeColon }
  | .opaquePath =>
      { nt := .opaquePath
      , isExport := true
      , rhs := .refine (.unitsStarExcl ['?']) (.headNotChar '/') }
  | .pathSeg =>
      { nt := .pathSeg
      , isExport := true
      , oldids := some "syntax-url-path-segment"
      , rhs := .unitsStarExcl ['/', '?'] }
  | .query =>
      { nt := .query
      , isExport := true
      , oldids := some "syntax-url-query"
      , rhs := .unitsStarExcl [] }
  | .fragment =>
      { nt := .fragment
      , isExport := true
      , oldids := some "syntax-url-fragment"
      , rhs := .unitsStarExcl [] }
  | .urlCodePoints =>
      { nt := .urlCodePoints
      , isExport := true
      , dfnId := some "url-code-points"
      , ltAttr := some "URL code point"
      , rhs := .codePointDef }
  | .urlUnits =>
      { nt := .urlUnits
      , rhs := .urlUnitsDef }

def allUrlRulesOrdered : List UrlNonterminal :=
  [ .validURL
  , .absWithFrag
  , .absURL
  , .scheme
  , .relWithFrag
  , .relURL
  , .schemeRelSpecial
  , .port
  , .schemeRel
  , .opaqueHostAndPort
  , .schemeRelFile
  , .pathAbs
  , .pathAbsNonAuth
  , .pathRel
  , .pathRelSchemeless
  , .opaquePath
  , .pathSeg
  , .query
  , .fragment
  , .urlCodePoints
  , .urlUnits ]

/-! ## Prefix Scanners & Direct AST Semantics of `#url-writing` -/

/-- Valid characters in `scheme state` after the leading ASCII alpha (`url/url.bs:2400`). -/
def isSchemeContChar (c : Char) : Bool :=
  isASCIIAlnum c || c == '+' || c == '-' || c == '.'

/-- Scans a `scheme:` prefix (`scheme start` + `scheme`, `url/url.bs:2382-2404`). -/
def scanSchemePrefixList : List Char → Option (String × List Char)
  | [] => none
  | c0 :: rest =>
      if isASCIIAlpha c0 then
        match splitFirstChar (fun c => !isSchemeContChar c) rest with
        | (tail, some (':', afterColon)) =>
            some (String.ofList ((c0 :: tail).map asciiLowerChar), afterColon)
        | _ => none
      else
        none

def evalUrlCond (base : Option URLRecord) (s : String) : UrlGrammarCond → Prop
  | .baseNonNull => base.isSome = true
  | .baseHasOpaquePath => ∃ b, base = some b ∧ b.opaquePath = true
  | .notStartsWithStr pfx => ¬ s.startsWith pfx
  | .notStartsWithSchemeColon => scanSchemePrefixList s.toList = none
  | .headNotChar ch => s.toList.head? ≠ some ch

/-- Direct `Prop`-level acceptance predicate evaluated strictly from `urlGrammarRule`. -/
def matchesUrlExprAt (requireBase : Bool) (uts : UTS46) (base : Option URLRecord)
    (curRank : Nat) (schemeHint : String) (s : String) : UrlGrammarExpr → Prop
  | .ref nt =>
      if _h : nt.rank < curRank then
        matchesUrlExprAt requireBase uts base nt.rank "" s (urlGrammarRule requireBase nt).rhs
      else False
  | .refWithBase nt =>
      if _h : nt.rank < curRank then
        matchesUrlExprAt requireBase uts base nt.rank "" s (urlGrammarRule requireBase nt).rhs
      else False
  | .hostRef => AcceptsHostSpec uts s
  | .opaqueHostRef => AcceptsOpaqueHostSpec uts s
  | .charLit c => s = String.singleton c
  | .strLit lit => s = lit
  | .seq [] => s = ""
  | .seq [e] => matchesUrlExprAt requireBase uts base curRank schemeHint s e
  | .seq [.ref .scheme, .charLit ':', sw, tail] =>
      ∃ sch rest, s = sch ++ ":" ++ rest ∧
        (if _h : UrlNonterminal.scheme.rank < curRank then
          matchesUrlExprAt requireBase uts base UrlNonterminal.scheme.rank "" sch
            (urlGrammarRule requireBase .scheme).rhs
         else False) ∧
        ∃ swStr tailStr, rest = swStr ++ tailStr ∧
          matchesUrlExprAt requireBase uts base curRank (asciiLowercase sch) swStr sw ∧
          matchesUrlExprAt requireBase uts base curRank (asciiLowercase sch) tailStr tail
  | .seq (e :: es) =>
      ∃ s1 s2, s = s1 ++ s2 ∧
        matchesUrlExprAt requireBase uts base curRank schemeHint s1 e ∧
        matchesUrlExprAt requireBase uts base curRank schemeHint s2 (.seq es)
  | .opt e => s = "" ∨ matchesUrlExprAt requireBase uts base curRank schemeHint s e
  | .alt opts => ∃ e, ∃ (_ : e ∈ opts), matchesUrlExprAt requireBase uts base curRank schemeHint s e
  | .guard cond e =>
      evalUrlCond base s cond ∧ matchesUrlExprAt requireBase uts base curRank schemeHint s e
  | .refine baseExpr cond =>
      matchesUrlExprAt requireBase uts base curRank schemeHint s baseExpr ∧ evalUrlCond base s cond
  | .switchOn .schemeValue cases =>
      let caseKind : UrlSwitchCase :=
        if schemeHint == "file" then .fileScheme
        else if isSpecialScheme schemeHint then .specialNotFile
        else .otherwise
      match _hfind : cases.find? (fun p => p.1 == caseKind) with
      | some (_, body) => matchesUrlExprAt requireBase uts base curRank schemeHint s body
      | none => False
  | .switchOn .baseHasOpaquePath cases =>
      let hasOpaque := match base with | some b => b.opaquePath | none => false
      let caseKind : UrlSwitchCase := if hasOpaque then .opaquePathTrue else .otherwise
      match _hfind : cases.find? (fun p => p.1 == caseKind) with
      | some (_, body) => matchesUrlExprAt requireBase uts base curRank schemeHint s body
      | none => False
  | .switchOn .baseScheme cases =>
      match base with
      | none => False
      | some b =>
          let caseKind : UrlSwitchCase :=
            if b.scheme == "file" then .fileScheme
            else if isSpecialScheme b.scheme then .specialNotFile
            else .otherwise
          match _hfind : cases.find? (fun p => p.1 == caseKind) with
          | some (_, body) => matchesUrlExprAt requireBase uts base curRank schemeHint s body
          | none => False
  | .sepByAtLeast item minCount sep =>
      let segs := splitOnChar sep s.toList
      segs.length ≥ minCount ∧
        ∀ seg ∈ segs,
          if _h : item.rank < curRank then
            matchesUrlExprAt requireBase uts base item.rank "" (String.ofList seg)
              (urlGrammarRule requireBase item).rhs
          else False
  | .unitsStarExcl excluded =>
      isURLUnits (fun c => excluded.contains c) s = true
  | .schemeRule => isURLSchemeString s = true
  | .portMax maxPort => !s.isEmpty ∧ s.toList.all isASCIIDigit ∧ parseDecNatList s.toList ≤ maxPort
  | .codePointDef => s.toList.length = 1 ∧ (s.toList.head?.map isURLCodePoint |>.getD false) = true
  | .urlUnitsDef => isURLUnits (fun _ => false) s = true
termination_by e => (curRank, sizeOf e)
decreasing_by
  all_goals
    try (apply Prod.Lex.left; assumption)
  all_goals
    apply Prod.Lex.right
    simp_wf
    try omega
  · have : sizeOf e < sizeOf opts := List.sizeOf_lt_of_mem (by assumption)
    omega
  · have hmem := List.mem_of_find?_eq_some _hfind
    have h1 := List.sizeOf_lt_of_mem hmem
    simp_all; omega
  · have hmem := List.mem_of_find?_eq_some _hfind
    have h1 := List.sizeOf_lt_of_mem hmem
    simp_all; omega
  · have hmem := List.mem_of_find?_eq_some _hfind
    have h1 := List.sizeOf_lt_of_mem hmem
    simp_all; omega

/-- Top-level `#url-writing` acceptance predicate evaluated strictly from `urlGrammarRule`. -/
def AcceptsUrlSpec (requireBase : Bool) (uts : UTS46) (base : Option URLRecord)
    (input : String) : Prop :=
  matchesUrlExprAt requireBase uts base UrlNonterminal.validURL.rank "" input
    (urlGrammarRule requireBase .validURL).rhs

/-! ## Structured Derivation Trees & Compositional Evaluation (`url/url.bs` lines 2088–2283) -/

/-- A `URL-scheme string` (`url/url.bs:2131-2132`). -/
structure ValidURLScheme where
  raw : String
  valid : isURLSchemeString raw = true
  deriving DecidableEq, Repr

def ValidURLScheme.lower (s : ValidURLScheme) : String :=
  asciiLowercase s.raw

/-- Three-way scheme classification used by `#url-writing` (`url/url.bs:2118-2129`). -/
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

/-- A `URL-port string` (`url/url.bs:2176-2182`). -/
structure ValidURLPort where
  raw : String
  valid : isValidPortString raw = true
  deriving DecidableEq, Repr

def ValidURLPort.eval (scheme : String) (p : ValidURLPort) : Option UInt16 :=
  if p.raw == "" then none
  else
    let p16 := UInt16.ofNat (parseDecNatList p.raw.toList)
    if defaultPort scheme == some p16 then none else some p16

/-- A sequence of `URL units` excluding characters matching `excluded` (`url/url.bs:2278`). -/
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
abbrev ValidURLPathSegment := ValidURLUnits (fun c => c == '/' || c == '?')

/-- Three-way path segment classification for evaluation semantics. -/
inductive URLPathSegmentClass where
  | regular
  | singleDot
  | doubleDot
  deriving DecidableEq, Repr

def classifyPathSegment (s : ValidURLPathSegment) : URLPathSegmentClass :=
  if isSingleDotSegment s.render then .singleDot
  else if isDoubleDotSegment s.render then .doubleDot
  else .regular

/-- An `opaque-path-URL string` (`url/url.bs:2215-2216`). -/
structure ValidOpaquePath where
  body : ValidURLUnits (fun c => c == '?')
  headNotSlash : body.units.head? ≠ some (.cp '/')
  deriving DecidableEq, Repr

def ValidOpaquePath.render (p : ValidOpaquePath) : String :=
  p.body.render

/-- A `path-absolute-URL string` (`url/url.bs:2200-2201`). -/
structure ValidPathAbsolute where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  deriving DecidableEq, Repr

def ValidPathAbsolute.renderList (p : ValidPathAbsolute) : List Char :=
  '/' :: List.intercalate ['/'] (p.segs.map (·.renderList))

def ValidPathAbsolute.render (p : ValidPathAbsolute) : String :=
  String.ofList p.renderList

/-- A `path-absolute-non-authority-URL string` (`url/url.bs:2203-2204`). -/
structure ValidPathAbsoluteNonAuthority where
  path : ValidPathAbsolute
  notDoubleSlash :
    match path.segs with
    | s0 :: _ :: _ => s0.units ≠ []
    | _ => True
  deriving DecidableEq, Repr

def ValidPathAbsoluteNonAuthority.render (p : ValidPathAbsoluteNonAuthority) : String :=
  p.path.render

/-- A `path-relative-URL string` (`url/url.bs:2206-2208`). -/
structure ValidPathRelative where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  headNotSlash :
    match segs with
    | s0 :: _ :: _ => s0.units ≠ []
    | _ => True
  deriving DecidableEq, Repr

def ValidPathRelative.renderList (p : ValidPathRelative) : List Char :=
  List.intercalate ['/'] (p.segs.map (·.renderList))

def ValidPathRelative.render (p : ValidPathRelative) : String :=
  String.ofList p.renderList

/-- A `path-relative-scheme-less-URL string` (`url/url.bs:2210-2213`). -/
structure ValidPathRelativeSchemeLess where
  path : ValidPathRelative
  noSchemePrefix : scanSchemePrefixList path.renderList = none
  deriving DecidableEq, Repr

def ValidPathRelativeSchemeLess.render (p : ValidPathRelativeSchemeLess) : String :=
  p.path.render

/-- An `opaque-host-and-port string` (`url/url.bs:2188-2189`). -/
inductive ValidOpaqueHostAndPort where
  | empty
  | hostPort (host : ValidOpaqueHostDerivation) (port? : Option ValidURLPort)
  deriving DecidableEq, Repr

def ValidOpaqueHostAndPort.render : ValidOpaqueHostAndPort → String
  | .empty => ""
  | .hostPort h p? => renderOpaqueHost h ++ (p?.map (fun p => ":" ++ p.raw) |>.getD "")

/-- A `scheme-relative-special-URL string` (`url/url.bs:2172-2174`). -/
structure ValidSchemeRelativeSpecial (uts : UTS46) where
  host : ValidHostDerivation uts
  port? : Option ValidURLPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr

def ValidSchemeRelativeSpecial.render {uts : UTS46} (d : ValidSchemeRelativeSpecial uts) : String :=
  "//" ++ renderHost d.host ++ (d.port?.map (fun p => ":" ++ p.raw) |>.getD "") ++
    (d.path?.map (·.render) |>.getD "")

/-- A `scheme-relative-URL string` (`url/url.bs:2184-2186`). -/
structure ValidSchemeRelative where
  auth : ValidOpaqueHostAndPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr

def ValidSchemeRelative.render (d : ValidSchemeRelative) : String :=
  "//" ++ d.auth.render ++ (d.path?.map (·.render) |>.getD "")

/-- Options after `"//"` in a `scheme-relative-file-URL string` (`url/url.bs:2191-2193`). -/
inductive ValidFileRelativeBody (uts : UTS46) where
  | empty
  | hostAndPath (host : ValidHostDerivation uts) (path? : Option ValidPathAbsolute)
  | pathOnly (path : ValidPathAbsolute)
  deriving DecidableEq, Repr

/-- A `scheme-relative-file-URL string` (`url/url.bs:2191-2193`). -/
structure ValidSchemeRelativeFile (uts : UTS46) where
  body : ValidFileRelativeBody uts
  deriving DecidableEq, Repr

def ValidSchemeRelativeFile.render {uts : UTS46} (d : ValidSchemeRelativeFile uts) : String :=
  "//" ++
    match d.body with
    | .empty => ""
    | .hostAndPath h p? => renderHost h ++ (p?.map (·.render) |>.getD "")
    | .pathOnly p => p.render

/-- Non-special body after `scheme:` in `absolute-URL string` (`url/url.bs:2124-2129`). -/
inductive ValidNonSpecialBody where
  | schemeRelative (sr : ValidSchemeRelative)
  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)
  | opaquePath (op : ValidOpaquePath)
  deriving DecidableEq, Repr

def ValidNonSpecialBody.render : ValidNonSpecialBody → String
  | .schemeRelative sr => sr.render
  | .pathAbsoluteNonAuth pa => pa.render
  | .opaquePath op => op.render

/-- An `absolute-URL string` (`url/url.bs:2113-2129`). -/
inductive ValidAbsoluteURL (uts : UTS46) where
  | special (scheme : ValidURLScheme) (hsp : scheme.kind = .special)
      (body : ValidSchemeRelativeSpecial uts) (query? : Option ValidURLQuery)
  | file (scheme : ValidURLScheme) (hf : scheme.kind = .file)
      (body : ValidSchemeRelativeFile uts) (query? : Option ValidURLQuery)
  | nonSpecial (scheme : ValidURLScheme) (hnsp : scheme.kind = .nonSpecial)
      (body : ValidNonSpecialBody) (query? : Option ValidURLQuery)
  deriving DecidableEq, Repr

def ValidAbsoluteURL.render {uts : UTS46} : ValidAbsoluteURL uts → String
  | .special s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")
  | .file s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")
  | .nonSpecial s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")

/-- Relative URL choices (`url/url.bs:2149-2170`), switching on `base`'s scheme when scheme-relative. -/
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

/-- A `relative-URL-with-fragment string` (`url/url.bs:2138-2147`). -/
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
  | .opaqueBaseFrag _ _ _ frag => "#" ++ frag.render
  | .nonOpaque _ body q? f? =>
      body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
        (f?.map (fun f => "#" ++ f.render) |>.getD "")

/-- Patched `valid URL string` derivation (`base ≠ none` enforced for relative URLs). -/
inductive ValidURLDerivation (uts : UTS46) (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL uts) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment true uts base)
  deriving DecidableEq, Repr

/-- Unmodified `#url-writing` derivation omitting `base ≠ none` for relative URLs. -/
inductive ValidURLDerivation_unmodified (uts : UTS46) (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL uts) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment false uts base)
  deriving DecidableEq, Repr

def renderURLGrammar {uts : UTS46} {base : Option URLRecord} : ValidURLDerivation uts base → String
  | .absolute abs f? => abs.render ++ (f?.map (fun f => "#" ++ f.render) |>.getD "")
  | .relative rel => rel.render

def renderURLGrammar_unmodified {uts : UTS46} {base : Option URLRecord} :
    ValidURLDerivation_unmodified uts base → String
  | .absolute abs f? => abs.render ++ (f?.map (fun f => "#" ++ f.render) |>.getD "")
  | .relative rel => rel.render

end URL
