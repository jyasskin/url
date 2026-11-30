import URL.Spec.Parser

/-!
Single Source of Truth for WHATWG `URL` attribute setters and `set the username` /
`set the password` (`url/url.bs` lines 3160–3172, 3784–4025).

Every setter's steps are defined once in `urlSettersSpec`, which both lowers directly
to `applyURLSetter` and renders to Bikeshed `<div algorithm="... setter">` blocks via `GenProse.lean`.
-/

namespace URL

/-! ## `set the username` and `set the password` (`url/url.bs` lines 3160–3172) -/

def setUsername (u : URLRecord) (username : String) : URLRecord :=
  { u with username := utf8PercentEncodeString username inUserinfoEncodeSet }

def setPassword (u : URLRecord) (password : String) : URLRecord :=
  { u with password := utf8PercentEncodeString password inUserinfoEncodeSet }

/-! ## Declarative `URL` Attribute Setter AST (`url/url.bs` lines 3784–4025) -/

inductive SetterGuard where
  | cannotHaveUsernamePasswordPort
  | hasOpaquePath
  | givenValueIsEmpty
  deriving Repr

inductive SetterStep where
  | guardReturn (g : SetterGuard)
  | parseFullAndReplaceOrThrow
  | basicURLParseGivenPlusColon (st : ParserState)
  | basicURLParseGiven (st : ParserState)
  | basicURLParseInput (st : ParserState)
  | setUsername
  | setPassword
  | clearPortIfEmptyElseParse
  | emptyPath
  | clearQueryIfEmptyElseSetEmptyAndParse
  | clearFragmentIfEmptyElseSetEmptyAndParse
  | syncQueryObjectListFromParsed -- HTML/DOM `query object` side-effect
  | emptyQueryObjectList
  deriving Repr

structure URLSetterDef where
  attrName : String
  singleSentence : Bool := false
  steps : List SetterStep
  deriving Repr

/-- Single-source definitions for all 10 WHATWG `URL` attribute setters. -/
def urlSettersSpec : List URLSetterDef :=
  [ { attrName := "href"
      steps :=
        [ .parseFullAndReplaceOrThrow
        , .emptyQueryObjectList
        , .syncQueryObjectListFromParsed ] }
  , { attrName := "protocol"
      singleSentence := true
      steps := [.basicURLParseGivenPlusColon .schemeStart] }
  , { attrName := "username"
      steps :=
        [ .guardReturn .cannotHaveUsernamePasswordPort
        , .setUsername ] }
  , { attrName := "password"
      steps :=
        [ .guardReturn .cannotHaveUsernamePasswordPort
        , .setPassword ] }
  , { attrName := "host"
      steps :=
        [ .guardReturn .hasOpaquePath
        , .basicURLParseGiven .host ] }
  , { attrName := "hostname"
      steps :=
        [ .guardReturn .hasOpaquePath
        , .basicURLParseGiven .hostname ] }
  , { attrName := "port"
      steps :=
        [ .guardReturn .cannotHaveUsernamePasswordPort
        , .clearPortIfEmptyElseParse ] }
  , { attrName := "pathname"
      steps :=
        [ .guardReturn .hasOpaquePath
        , .emptyPath
        , .basicURLParseGiven .pathStart ] }
  , { attrName := "search"
      steps :=
        [ .clearQueryIfEmptyElseSetEmptyAndParse ] }
  , { attrName := "hash"
      steps :=
        [ .clearFragmentIfEmptyElseSetEmptyAndParse ] }
  ]

def stripLeadingChar (ch : Char) (s : String) : String :=
  match s.toList with
  | c :: rest => if c == ch then String.ofList rest else s
  | [] => s

def evalGuard (g : SetterGuard) (u : URLRecord) (newValue : String) : Bool :=
  match g with
  | .cannotHaveUsernamePasswordPort => cannotHaveUsernamePasswordPort u
  | .hasOpaquePath => u.opaquePath
  | .givenValueIsEmpty => newValue == ""

def evalSetterSteps (uts : UTS46) (enc : QueryEncoder) (newValue : String)
    (u0 : URLRecord) (errs0 : List ValidationError) :
    List SetterStep → Except (List ValidationError) (URLRecord × List ValidationError)
  | [] => .ok (u0, errs0)
  | s :: rest =>
      match s with
      | .guardReturn g =>
          if evalGuard g u0 newValue then .ok (u0, errs0)
          else evalSetterSteps uts enc newValue u0 errs0 rest
      | .parseFullAndReplaceOrThrow =>
          let res := basicURLParser_patched uts enc newValue none
          match res.value with
          | none => .error res.errors
          | some u => .ok (u, res.errors)
      | .basicURLParseGivenPlusColon st =>
          let (res, errs, _) := basicURLParserFull uts enc (newValue ++ ":") none (some u0) (some st)
          evalSetterSteps uts enc newValue res (errs0 ++ errs) rest
      | .basicURLParseGiven st =>
          let (res, errs, _) := basicURLParserFull uts enc newValue none (some u0) (some st)
          evalSetterSteps uts enc newValue res (errs0 ++ errs) rest
      | .basicURLParseInput st =>
          let (res, errs, _) := basicURLParserFull uts enc newValue none (some u0) (some st)
          evalSetterSteps uts enc newValue res (errs0 ++ errs) rest
      | .setUsername =>
          evalSetterSteps uts enc newValue (setUsername u0 newValue) errs0 rest
      | .setPassword =>
          evalSetterSteps uts enc newValue (setPassword u0 newValue) errs0 rest
      | .clearPortIfEmptyElseParse =>
          if newValue == "" then
            evalSetterSteps uts enc newValue { u0 with port := none } errs0 rest
          else
            let (res, errs, _) := basicURLParserFull uts enc newValue none (some u0) (some .port)
            evalSetterSteps uts enc newValue res (errs0 ++ errs) rest
      | .emptyPath =>
          evalSetterSteps uts enc newValue { u0 with path := .list [] } errs0 rest
      | .clearQueryIfEmptyElseSetEmptyAndParse =>
          if newValue == "" then
            .ok ({ u0 with query := none }, errs0)
          else
            let input := stripLeadingChar '?' newValue
            let u1 := { u0 with query := some "" }
            let (res, errs, _) := basicURLParserFull uts enc input none (some u1) (some .query)
            evalSetterSteps uts enc newValue res (errs0 ++ errs) rest
      | .clearFragmentIfEmptyElseSetEmptyAndParse =>
          if newValue == "" then
            .ok ({ u0 with fragment := none }, errs0)
          else
            let input := stripLeadingChar '#' newValue
            let u1 := { u0 with fragment := some "" }
            let (res, errs, _) := basicURLParserFull uts enc input none (some u1) (some .fragment)
            evalSetterSteps uts enc newValue res (errs0 ++ errs) rest
      | .syncQueryObjectListFromParsed | .emptyQueryObjectList =>
          evalSetterSteps uts enc newValue u0 errs0 rest

/-- Apply a `URL` interface attribute setter (`url/url.bs` lines 3784–4025),
    lowered directly from `urlSettersSpec`. -/
def applyURLSetter (uts : UTS46) (enc : QueryEncoder) (setter newValue : String)
    (u0 : URLRecord) : Except (List ValidationError) (URLRecord × List ValidationError) :=
  match urlSettersSpec.find? (fun d => d.attrName == setter) with
  | none => .error []
  | some defn => evalSetterSteps uts enc newValue u0 [] defn.steps

end URL
