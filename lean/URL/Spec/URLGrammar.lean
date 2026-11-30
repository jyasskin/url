import URL.Spec.HostGrammar

/-!
Normative specification for `#url-writing`:
All URL writing grammar productions, canonical rendering (`renderURLGrammar`), and
component helpers. (Evaluation `evalURLGrammar` is defined in `URL.Proofs.URLGrammarEval`
or alongside `URL.Spec.URLGrammar`.)
-/

namespace URL.Spec

/-! ## Atomic URL Grammar Components -/

-- #region url-scheme-string
/-- Valid continuation code point after the initial ASCII alpha in a `URL-scheme string`. -/
def isSchemeContChar (c : Char) : Bool :=
  isASCIIAlnum c || c == '+' || c == '-' || c == '.'

def isURLSchemeString (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c0 :: rest => isASCIIAlpha c0 && rest.all isSchemeContChar

/-- A `URL-scheme string` (`#url-scheme-string`). -/
structure ValidURLScheme where
  raw : String
  valid : isURLSchemeString raw = true
  deriving DecidableEq, Repr
-- #endregion url-scheme-string

def ValidURLScheme.lower (s : ValidURLScheme) : String :=
  asciiLowercase s.raw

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

-- #region url-port-string
/-- A `URL-port string` is empty or ASCII digits forming a `UInt16`. -/
def isValidPortString (s : String) : Bool :=
  s == "" || (s.toList.all isASCIIDigit && parseDecNatList s.toList ≤ 65535)

structure ValidURLPort where
  raw : String
  valid : isValidPortString raw = true
  deriving DecidableEq, Repr
-- #endregion url-port-string

def ValidURLPort.eval (scheme : String) (p : ValidURLPort) : Option UInt16 :=
  if p.raw == "" then none
  else
    let p16 := UInt16.ofNat (parseDecNatList p.raw.toList)
    if defaultPort scheme == some p16 then none else some p16

/-- A sequence of `URL units` excluding characters matching `excluded`. -/
structure ValidURLUnits (excluded : Char → Bool) where
  units : List URLUnit
  valid : ∀ u ∈ units, u.valid excluded = true
  deriving DecidableEq, Repr

def ValidURLUnits.renderList {excluded : Char → Bool} (u : ValidURLUnits excluded) : List Char :=
  renderURLUnitsList u.units

def ValidURLUnits.render {excluded : Char → Bool} (u : ValidURLUnits excluded) : String :=
  renderURLUnits u.units

-- #region url-query-fragment
/-- A `URL-query string`: zero or more `URL units`. -/
abbrev ValidURLQuery := ValidURLUnits (fun _ => false)

/-- A `URL-fragment string`: zero or more `URL units`. -/
abbrev ValidURLFragment := ValidURLUnits (fun _ => false)
-- #endregion url-query-fragment

-- #region url-path-segment
/-- Three-way classification of `URL-path-segment string`. -/
inductive URLPathSegmentClass where
  | regular
  | singleDot
  | doubleDot
  deriving DecidableEq, Repr

/-- A `URL-path-segment string`: zero or more `URL units` excluding `'/'` and `'?'`. -/
abbrev ValidURLPathSegment := ValidURLUnits (fun c => c == '/' || c == '?')

def classifyPathSegment (s : ValidURLPathSegment) : URLPathSegmentClass :=
  if isSingleDotSegment s.render then .singleDot
  else if isDoubleDotSegment s.render then .doubleDot
  else .regular
-- #endregion url-path-segment

-- #region opaque-path-url
/-- An `opaque-path-URL string`: zero or more `URL units` excluding `'?'`, not starting with `'/'`. -/
structure ValidOpaquePath where
  body : ValidURLUnits (fun c => c == '?')
  headNotSlash : body.units.head? ≠ some (.cp '/')
  deriving DecidableEq, Repr
-- #endregion opaque-path-url

def ValidOpaquePath.render (p : ValidOpaquePath) : String :=
  p.body.render

-- #region path-absolute-url
/-- A `path-absolute-URL string`: `'/'` followed by ≥1 `URL-path-segment strings` separated by `'/'`. -/
structure ValidPathAbsolute where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  deriving DecidableEq, Repr
-- #endregion path-absolute-url

def ValidPathAbsolute.renderList (p : ValidPathAbsolute) : List Char :=
  '/' :: List.intercalate ['/'] (p.segs.map (·.renderList))

def ValidPathAbsolute.render (p : ValidPathAbsolute) : String :=
  String.ofList p.renderList

-- #region path-absolute-non-authority-url
/-- A `path-absolute-non-authority-URL string`: `path-absolute-URL` not starting with `"//"`. -/
structure ValidPathAbsoluteNonAuthority where
  path : ValidPathAbsolute
  notDoubleSlash :
    match path.segs with
    | s0 :: _ :: _ => s0.units ≠ []
    | _ => True
  deriving DecidableEq, Repr
-- #endregion path-absolute-non-authority-url

def ValidPathAbsoluteNonAuthority.render (p : ValidPathAbsoluteNonAuthority) : String :=
  p.path.render

-- #region path-relative-url
/-- A `path-relative-URL string`: ≥1 `URL-path-segment strings` separated by `'/'`, not starting with `'/'`. -/
structure ValidPathRelative where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  headNotSlash :
    match segs with
    | s0 :: _ :: _ => s0.units ≠ []
    | _ => True
  deriving DecidableEq, Repr
-- #endregion path-relative-url

def ValidPathRelative.renderList (p : ValidPathRelative) : List Char :=
  List.intercalate ['/'] (p.segs.map (·.renderList))

def ValidPathRelative.render (p : ValidPathRelative) : String :=
  String.ofList p.renderList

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

-- #region path-relative-scheme-less-url
/-- A `path-relative-scheme-less-URL string`: `path-relative-URL` not starting with `scheme:`. -/
structure ValidPathRelativeSchemeLess where
  path : ValidPathRelative
  noSchemePrefix : scanSchemePrefixList path.renderList = none
  deriving DecidableEq, Repr
-- #endregion path-relative-scheme-less-url

def ValidPathRelativeSchemeLess.render (p : ValidPathRelativeSchemeLess) : String :=
  p.path.render

/-! ## Authority and Scheme-Relative Nonterminals -/

-- #region opaque-host-and-port
/-- An `opaque-host-and-port string`: empty, or `valid opaque-host` optionally followed by `:port`. -/
inductive ValidOpaqueHostAndPort where
  | empty
  | hostPort (host : ValidOpaqueHostDerivation) (port? : Option ValidURLPort)
  deriving DecidableEq, Repr
-- #endregion opaque-host-and-port

def ValidOpaqueHostAndPort.render : ValidOpaqueHostAndPort → String
  | .empty => ""
  | .hostPort h p? => renderOpaqueHost h ++ (p?.map (fun p => ":" ++ p.raw) |>.getD "")

-- #region scheme-relative-special-url
/-- A `scheme-relative-special-URL string`: `"//" host (:port)? path?`. -/
structure ValidSchemeRelativeSpecial (oracle : DomainOracle) where
  host : ValidHostDerivation oracle
  port? : Option ValidURLPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr
-- #endregion scheme-relative-special-url

def ValidSchemeRelativeSpecial.render {oracle : DomainOracle}
    (d : ValidSchemeRelativeSpecial oracle) : String :=
  "//" ++ renderHost d.host ++ (d.port?.map (fun p => ":" ++ p.raw) |>.getD "") ++
    (d.path?.map (·.render) |>.getD "")

-- #region scheme-relative-url
/-- A `scheme-relative-URL string`: `"//" opaque-host-and-port path?`. -/
structure ValidSchemeRelative where
  auth : ValidOpaqueHostAndPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr
-- #endregion scheme-relative-url

def ValidSchemeRelative.render (d : ValidSchemeRelative) : String :=
  "//" ++ d.auth.render ++ (d.path?.map (·.render) |>.getD "")

-- #region scheme-relative-file-url
inductive ValidFileRelativeBody (oracle : DomainOracle) where
  | empty
  | hostAndPath (host : ValidHostDerivation oracle) (path? : Option ValidPathAbsolute)
  | pathOnly (path : ValidPathAbsolute)
  deriving DecidableEq, Repr

/-- A `scheme-relative-file-URL string`: `"//"` optionally followed by host/path or path. -/
structure ValidSchemeRelativeFile (oracle : DomainOracle) where
  body : ValidFileRelativeBody oracle
  deriving DecidableEq, Repr
-- #endregion scheme-relative-file-url

def ValidSchemeRelativeFile.render {oracle : DomainOracle}
    (d : ValidSchemeRelativeFile oracle) : String :=
  "//" ++
    match d.body with
    | .empty => ""
    | .hostAndPath h p? => renderHost h ++ (p?.map (·.render) |>.getD "")
    | .pathOnly p => p.render

/-! ## Top-Level URL Grammar Productions -/

-- #region absolute-url
inductive ValidNonSpecialBody where
  | schemeRelative (sr : ValidSchemeRelative)
  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)
  | opaquePath (op : ValidOpaquePath)
  deriving DecidableEq, Repr

/-- An `absolute-URL string` (`#absolute-url-string`). -/
inductive ValidAbsoluteURL (oracle : DomainOracle) where
  | special (scheme : ValidURLScheme) (hsp : scheme.kind = .special)
      (body : ValidSchemeRelativeSpecial oracle) (query? : Option ValidURLQuery)
  | file (scheme : ValidURLScheme) (hf : scheme.kind = .file)
      (body : ValidSchemeRelativeFile oracle) (query? : Option ValidURLQuery)
  | nonSpecial (scheme : ValidURLScheme) (hnsp : scheme.kind = .nonSpecial)
      (body : ValidNonSpecialBody) (query? : Option ValidURLQuery)
  deriving DecidableEq, Repr
-- #endregion absolute-url

def ValidNonSpecialBody.render : ValidNonSpecialBody → String
  | .schemeRelative sr => sr.render
  | .pathAbsoluteNonAuth pa => pa.render
  | .opaquePath op => op.render

def ValidAbsoluteURL.render {oracle : DomainOracle} : ValidAbsoluteURL oracle → String
  | .special s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")
  | .file s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")
  | .nonSpecial s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")

-- #region absolute-url-with-fragment
/-- An `absolute-URL-with-fragment string`: `absolute-URL` optionally followed by `#fragment`. -/
structure ValidAbsoluteURLWithFragment (oracle : DomainOracle) where
  abs : ValidAbsoluteURL oracle
  fragment? : Option ValidURLFragment
  deriving DecidableEq, Repr
-- #endregion absolute-url-with-fragment

-- #region relative-url
inductive ValidRelativeBody (oracle : DomainOracle) (base : Option URLRecord) where
  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)
  | pathRelativeSchemeLess (pr : ValidPathRelativeSchemeLess)
  | schemeRelativeSpecial (b : URLRecord) (hb : base = some b)
      (hsp : isSpecialScheme b.scheme = true ∧ b.scheme ≠ "file")
      (body : ValidSchemeRelativeSpecial oracle)
  | schemeRelativeFile (b : URLRecord) (hb : base = some b) (hf : b.scheme = "file")
      (body : ValidSchemeRelativeFile oracle)
  | schemeRelative (b : URLRecord) (hb : base = some b) (hnsp : isSpecialScheme b.scheme = false)
      (body : ValidSchemeRelative)
  deriving DecidableEq, Repr

/-- A `relative-URL string`: relative body optionally followed by `?query`. -/
structure ValidRelativeURL (oracle : DomainOracle) (base : Option URLRecord) where
  body : ValidRelativeBody oracle base
  query? : Option ValidURLQuery
  deriving DecidableEq, Repr
-- #endregion relative-url

def ValidRelativeBody.render {oracle : DomainOracle} {base : Option URLRecord} :
    ValidRelativeBody oracle base → String
  | .pathAbsoluteNonAuth pa => pa.render
  | .pathRelativeSchemeLess pr => pr.render
  | .schemeRelativeSpecial _ _ _ body => body.render
  | .schemeRelativeFile _ _ _ body => body.render
  | .schemeRelative _ _ _ body => body.render

-- #region relative-url-with-fragment
/-- A `relative-URL-with-fragment string` requiring a non-null `base URL`. -/
inductive ValidRelativeURLWithFragment (requireBase : Bool) (oracle : DomainOracle)
    (base : Option URLRecord) where
  | opaqueBaseFrag (b : URLRecord) (hb : base = some b) (hop : b.opaquePath = true)
      (frag : ValidURLFragment)
  | nonOpaque
      (hbase : if requireBase then base.isSome = true ∧ ∀ b, base = some b → ¬ b.opaquePath
               else ∀ b, base = some b → ¬ b.opaquePath)
      (body : ValidRelativeBody oracle base) (query? : Option ValidURLQuery)
      (frag? : Option ValidURLFragment)
  deriving DecidableEq, Repr
-- #endregion relative-url-with-fragment

def ValidRelativeURLWithFragment.render {req : Bool} {oracle : DomainOracle}
    {base : Option URLRecord} : ValidRelativeURLWithFragment req oracle base → String
  | .opaqueBaseFrag _ _ _ frag => "#" ++ frag.render
  | .nonOpaque _ body q? f? =>
      body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
        (f?.map (fun f => "#" ++ f.render) |>.getD "")

-- #region valid-url-string
/-- Patched `valid URL string` (`#valid-url-string`): either `absolute-URL-with-fragment`,
    or (when `base` is non-null) `relative-URL-with-fragment`. -/
inductive ValidURLDerivation (oracle : DomainOracle) (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL oracle) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment true oracle base)
  deriving DecidableEq, Repr
-- #endregion valid-url-string

def renderURLGrammar {oracle : DomainOracle} {base : Option URLRecord} :
    ValidURLDerivation oracle base → String
  | .absolute abs f? => abs.render ++ (f?.map (fun f => "#" ++ f.render) |>.getD "")
  | .relative rel => rel.render

end URL.Spec
