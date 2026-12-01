import URL.Spec.UrlParser

/-!
# Single-Source-of-Truth Specification for `#url-class` Attribute Setters

Defines an inspectable AST (`SetterStmt`, `SetterCond`, `SetterSpec`) for all 10 WHATWG `URL`
attribute setters (`url/url.bs` lines 3784–4025):
`href`, `protocol`, `username`, `password`, `host`, `hostname`, `port`, `pathname`, `search`, `hash`.

Both `applyURLSetter` (used by `url_cli` for all 284 `setters_tests.json` WPT tests and verified
in `URL.Proofs.Invariants`) and `GenProse.lean` read directly from `urlSettersSpec`.
-/

namespace URL

/-! ## Inspectable Setter DSL / AST -/

inductive SetterCond where
  | parsedURLIsFailure
  | queryIsNonNull
  | cannotHaveUsernamePasswordPort
  | hasOpaquePath
  | givenValueIsEmpty
  deriving DecidableEq, Repr

inductive SetterStmt where
  | letUrlThisUrl
  | letParsedURLBasicParseGivenValue
  | ifThen (cond : SetterCond) (body : List SetterStmt)
  | ifElse (cond : SetterCond) (thenBody elseBody : List SetterStmt)
  | throwTypeError
  | setThisUrlToParsedURL
  | emptyQueryObjectList
  | letQueryThisUrlQuery
  | setQueryObjectListToParsedQuery
  | basicURLParse (inputKind : String) (stateOverride : ParserState)
  | setUsernameGivenValue
  | setPasswordGivenValue
  | setPortNull
  | emptyPath
  | setQueryNullAndEmptyQueryObjAndReturn
  | letInputStripLeading (ch : Char) (label : String)
  | setQueryEmptyString
  | setQueryObjListToParsedUrlQuery
  | setFragmentNullAndReturn
  | setFragmentEmptyString

structure SetterSpec where
  attr : String
  algoId : String
  steps : List SetterStmt

/-- Inspectable single source of truth for all 10 `URL` attribute setters (`url/url.bs:3784–4025`). -/
def urlSettersSpec : List SetterSpec :=
  [ { attr := "href"
    , algoId := "href setter"
    , steps :=
        [ .letParsedURLBasicParseGivenValue
        , .ifThen .parsedURLIsFailure [.throwTypeError]
        , .setThisUrlToParsedURL
        , .emptyQueryObjectList
        , .letQueryThisUrlQuery
        , .ifThen .queryIsNonNull [.setQueryObjectListToParsedQuery] ] }
  , { attr := "protocol"
    , algoId := "protocol setter"
    , steps := [.basicURLParse "givenValueColon" .schemeStart] }
  , { attr := "username"
    , algoId := "username setter"
    , steps :=
        [ .ifThen .cannotHaveUsernamePasswordPort [] -- return
        , .setUsernameGivenValue ] }
  , { attr := "password"
    , algoId := "password setter"
    , steps :=
        [ .ifThen .cannotHaveUsernamePasswordPort [] -- return
        , .setPasswordGivenValue ] }
  , { attr := "host"
    , algoId := "host setter"
    , steps :=
        [ .ifThen .hasOpaquePath [] -- return
        , .basicURLParse "givenValue" .host ] }
  , { attr := "hostname"
    , algoId := "hostname setter"
    , steps :=
        [ .ifThen .hasOpaquePath [] -- return
        , .basicURLParse "givenValue" .hostname ] }
  , { attr := "port"
    , algoId := "port setter"
    , steps :=
        [ .ifThen .cannotHaveUsernamePasswordPort [] -- return
        , .ifElse .givenValueIsEmpty [.setPortNull] [.basicURLParse "givenValue" .port] ] }
  , { attr := "pathname"
    , algoId := "pathname setter"
    , steps :=
        [ .ifThen .hasOpaquePath [] -- return
        , .emptyPath
        , .basicURLParse "givenValue" .pathStart ] }
  , { attr := "search"
    , algoId := "search setter"
    , steps :=
        [ .letUrlThisUrl
        , .ifThen .givenValueIsEmpty [.setQueryNullAndEmptyQueryObjAndReturn]
        , .letInputStripLeading '?' "?"
        , .setQueryEmptyString
        , .basicURLParse "inputVar" .query
        , .setQueryObjListToParsedUrlQuery ] }
  , { attr := "hash"
    , algoId := "hash setter"
    , steps :=
        [ .ifThen .givenValueIsEmpty [.setFragmentNullAndReturn]
        , .letInputStripLeading '#' "#"
        , .setFragmentEmptyString
        , .basicURLParse "inputVar" .fragment ] }
  ]

def findSetterSpec (attr : String) : Option SetterSpec :=
  urlSettersSpec.find? (fun sp => sp.attr == attr)

def isKnownURLSetter (attr : String) : Bool :=
  (findSetterSpec attr).isSome

/-! ## Direct AST Executor for `URL` Setters -/

def stripLeadingPrefixChar (ch : Char) (s : String) : String :=
  match s.toList with
  | c :: rest => if c == ch then String.ofList rest else s
  | [] => s

structure SetterExecState where
  url : URLRecord
  inputVar : String := ""
  parsed? : Option (URLRecord × List ValidationError) := none
  errs : List ValidationError := []
  failed : Bool := false
  returned : Bool := false

def evalSetterCond (newValue : String) (st : SetterExecState) : SetterCond → Bool
  | .parsedURLIsFailure => st.parsed?.isNone
  | .queryIsNonNull => st.url.query.isSome
  | .cannotHaveUsernamePasswordPort => cannotHaveUsernamePasswordPort st.url
  | .hasOpaquePath => st.url.opaquePath
  | .givenValueIsEmpty => newValue == ""

def execSetterStmts (uts : UTS46) (utf8Enc enc : QueryEncoder) (newValue : String) :
    List SetterStmt → SetterExecState → SetterExecState
  | [], st => st
  | stmt :: more, st =>
      if st.returned || st.failed then st
      else
        let st' :=
          match stmt with
          | .letUrlThisUrl => st
          | .letParsedURLBasicParseGivenValue =>
              let res := basicURLParserWithSpec hostParser_patched uts utf8Enc enc newValue none
              match res.value with
              | none => { st with parsed? := none, errs := res.errors }
              | some u => { st with parsed? := some (u, res.errors), errs := res.errors }
          | .ifThen cond body =>
              if evalSetterCond newValue st cond then
                if body.isEmpty then { st with returned := true }
                else execSetterStmts uts utf8Enc enc newValue body st
              else st
          | .ifElse cond thenBody elseBody =>
              if evalSetterCond newValue st cond then
                execSetterStmts uts utf8Enc enc newValue thenBody st
              else
                execSetterStmts uts utf8Enc enc newValue elseBody st
          | .throwTypeError => { st with failed := true }
          | .setThisUrlToParsedURL =>
              match st.parsed? with
              | some (u, errs) => { st with url := u, errs := errs }
              | none => { st with failed := true }
          | .emptyQueryObjectList => st
          | .letQueryThisUrlQuery => st
          | .setQueryObjectListToParsedQuery => st
          | .basicURLParse inputKind stateOverride =>
              let arg :=
                if inputKind == "givenValueColon" then newValue ++ ":"
                else if inputKind == "inputVar" then st.inputVar
                else newValue
              let (res, errs, _) :=
                basicURLParserFullWithSpec hostParser_patched uts utf8Enc enc arg none (some st.url)
                  (some stateOverride)
              { st with url := res, errs := errs }
          | .setUsernameGivenValue => { st with url := setUsername st.url newValue }
          | .setPasswordGivenValue => { st with url := setPassword st.url newValue }
          | .setPortNull => { st with url := { st.url with port := none } }
          | .emptyPath => { st with url := { st.url with path := .list [] } }
          | .setQueryNullAndEmptyQueryObjAndReturn =>
              { st with url := { st.url with query := none }, returned := true }
          | .letInputStripLeading ch _ =>
              { st with inputVar := stripLeadingPrefixChar ch newValue }
          | .setQueryEmptyString => { st with url := { st.url with query := some "" } }
          | .setQueryObjListToParsedUrlQuery => st
          | .setFragmentNullAndReturn =>
              { st with url := { st.url with fragment := none }, returned := true }
          | .setFragmentEmptyString => { st with url := { st.url with fragment := some "" } }
        execSetterStmts uts utf8Enc enc newValue more st'
termination_by stmts _ => sizeOf stmts

/-- Execute any of the 10 `URL` attribute setters directly from `urlSettersSpec`. -/
def applyURLSetterSpec (uts : UTS46) (utf8Enc enc : QueryEncoder) (setter newValue : String)
    (u0 : URLRecord) : Except (List ValidationError) (URLRecord × List ValidationError) :=
  match findSetterSpec setter with
  | none => .error []
  | some sp =>
      let final := execSetterStmts uts utf8Enc enc newValue sp.steps { url := u0 }
      if final.failed then .error final.errs
      else .ok (final.url, final.errs)

end URL
