import URL.Spec.UrlWriting

/-!
# Single-Source-of-Truth Specification for `#url-parsing` (`URL parser`, `basic URL parser`, `set the username`, `set the password`)

Defines an inspectable state-machine AST (`UrlStmt`, `UrlCond`, `UrlStateSpec`, `BasicUrlParserSpec`)
covering:
- `URL parser` (`url/url.bs` lines 2294–2320)
- `basic URL parser` preamble + all 20 state bodies (21 `<dt>` labels) + all `url` / `state override`
  branches (`url/url.bs` lines 2325–3155)
- `set the username` and `set the password` (`url/url.bs` lines 3161–3172)

Both the executable parser (`basicURLParserFullWith`, `basicURLParserWith`, `basicURLParser_patched`,
`basicURLParser_unmodified`) and the Bikeshed prose generator (`GenProse.lean`) read directly from
this AST.
-/

namespace URL

/-! ## Inspectable URL Parser State-Machine DSL / AST -/

inductive UrlFlag where
  | atSignSeen
  | insideBrackets
  | passwordTokenSeen
  deriving DecidableEq, Repr

inductive UrlFieldAssign where
  | schemeBuffer
  | schemeBase
  | schemeFile
  | hostEmpty
  | hostBase
  | hostVar
  | portDefaultOrNull
  | portBase
  | pathEmptyList
  | pathEmptyString
  | pathCloneBase
  | queryNull
  | queryEmptyString
  | queryBase
  | fragmentEmptyString
  | copyBaseCredsHostPortPathQuery
  | copyBaseCredsHostPort
  deriving DecidableEq, Repr

inductive UrlCond where
  | cIsEOF
  | cIsNotEOF
  | cIsChar (ch : Char) (label : String)
  | cNotChar (ch : Char) (label : String)
  | cIsChars (chs : List (Char × String))
  | cIsEOFOrChars (chs : List (Char × String))
  | cNeitherChars (c1 : Char × String) (c2 : Char × String)
  | cIsASCIIAlpha
  | cIsASCIIDigit
  | cIsSchemeContChar
  | cNotURLCodePointAndNotPct
  | cIsPctAndRemainingNotTwoHex
  | remainingStartsWith (lit : String)
  | remainingNotStartsWith (lit : String)
  | remainingStartsWithAny (chs : List (Char × String))
  | remainingFromPtrNotStartsWithWindowsDrive
  | stateOverrideGiven
  | stateOverrideNotGiven
  | stateOverrideIs (st : ParserState)
  | urlIsSpecial
  | urlIsNotSpecial
  | urlSchemeIs (s : String)
  | urlHostIsNull
  | urlHostIsEmpty
  | urlPathIsEmpty
  | urlIncludesCreds
  | urlPortIsNonNull
  | bufferIsSpecialScheme
  | bufferNotSpecialScheme
  | bufferIs (s : String)
  | bufferIsEmpty
  | bufferNotEmpty
  | bufferIsWindowsDrive
  | bufferIsSingleDot
  | bufferNotSingleDot
  | bufferIsDoubleDot
  | baseIsNonNull
  | baseIsNull
  | baseOpaquePath
  | baseSchemeIs (s : String)
  | baseSchemeNotIs (s : String)
  | baseSchemeIsUrlScheme
  | basePathNotEmpty
  | basePath0NormalizedWindowsDrive
  | atSignSeen
  | insideBracketsFalse
  | encodingNotUTF8
  | hostIsFailure
  | hostIsStr (s : String)
  | portOutOfRange
  | portIsDefaultForUrlScheme
  | andCond (a b : UrlCond)
  | orCond (a b : UrlCond)
  deriving Repr

inductive UrlStmt where
  | assertStmt (cond : UrlCond)
  | ifThen (cond : UrlCond) (body : List UrlStmt)
  | ifElseChain (branches : List (Option UrlCond × List UrlStmt))
  | setState (st : ParserState)
  | setBufferEmpty
  | appendCharToBuffer (lowercase : Bool)
  | appendLiteralToBuffer (s : String)
  | prependToBuffer (s : String)
  | setFlag (flag : UrlFlag) (val : Bool)
  | incrPtr (n : Nat)
  | decrPtr (n : Nat)
  | decrPtrByBufferLenPlus1
  | startOverFromFirstCP
  | emitError (err : ValidationError)
  | assignUrl (a : UrlFieldAssign)
  | shortenUrlPath
  | appendEmptyToUrlPath
  | appendBasePath0ToUrlPath
  | normalizeBufferDriveLetterIfFileEmptyPath
  | appendBufferToUrlPath
  | encodeCharToPathBuffer
  | appendLitToUrlPath (s : String)
  | appendCharToUrlPath
  | encodeCharToOpaquePathC0
  | encodeCharToFragment
  | encodeQueryBufferAndAppend
  | runHostParserFromBuffer
  | parsePortFromBuffer
  | forEachCodePointInBufferUserinfo
  | returnUnit
  | returnFailure
  deriving Repr

structure UrlStateSpec where
  states : List ParserState
  steps : List UrlStmt
  deriving Repr

/-! ## Inspectable AST Definitions for All 20 Parser State Bodies -/

def urlPathDelimCond : UrlCond :=
  .orCond
    (.cIsEOFOrChars [('/', "/"), ('?', "?"), ('#', "#")])
    (.andCond .urlIsSpecial (.cIsChar '\\' "\\"))

def urlPathDelimWithOverrideCond : UrlCond :=
  .orCond
    (.orCond
      (.orCond (.cIsEOF) (.cIsChar '/' "/"))
      (.andCond .urlIsSpecial (.cIsChar '\\' "\\")))
    (.andCond .stateOverrideNotGiven (.cIsChars [('?', "?"), ('#', "#")]))

def urlPortDelimCond : UrlCond :=
  .orCond
    (.orCond
      (.cIsEOFOrChars [('/', "/"), ('?', "?"), ('#', "#")])
      (.andCond .urlIsSpecial (.cIsChar '\\' "\\")))
    .stateOverrideGiven

def urlFileHostDelimCond : UrlCond :=
  .cIsEOFOrChars [('/', "/"), ('\\', "\\"), ('?', "?"), ('#', "#")]

def neitherSlashNorBackslashCond : UrlCond :=
  .cNeitherChars ('/', "/") ('\\', "\\")

def neitherSlashNorSpecialBackslashCond : UrlCond :=
  .andCond
    (.cNotChar '/' "/")
    (.orCond .urlIsNotSpecial (.cNotChar '\\' "\\"))

/-- Exact AST definitions of all 20 state bodies (`url/url.bs` lines 2379–3152). -/
def urlParserStatesSpec : List UrlStateSpec :=
  [ -- 1. scheme start state
    { states := [.schemeStart]
    , steps :=
        [ .ifElseChain
            [ (some .cIsASCIIAlpha,
                [ .appendCharToBuffer true
                , .setState .scheme ])
            , (some .stateOverrideNotGiven,
                [ .setState .noScheme
                , .decrPtr 1 ])
            , (none, [.returnFailure]) ] ] }
  , -- 2. scheme state
    { states := [.scheme]
    , steps :=
        [ .ifElseChain
            [ (some .cIsSchemeContChar,
                [.appendCharToBuffer true])
            , (some (.cIsChar ':' ":"),
                [ .ifThen .stateOverrideGiven
                    [ .ifThen (.andCond .urlIsSpecial .bufferNotSpecialScheme) [.returnUnit]
                    , .ifThen (.andCond .urlIsNotSpecial .bufferIsSpecialScheme) [.returnUnit]
                    , .ifThen (.andCond (.orCond .urlIncludesCreds .urlPortIsNonNull) (.bufferIs "file"))
                        [.returnUnit]
                    , .ifThen (.andCond (.urlSchemeIs "file") .urlHostIsEmpty) [.returnUnit] ]
                , .assignUrl .schemeBuffer
                , .ifThen .stateOverrideGiven
                    [ .ifThen .portIsDefaultForUrlScheme [.assignUrl .portDefaultOrNull]
                    , .returnUnit ]
                , .setBufferEmpty
                , .ifElseChain
                    [ (some (.urlSchemeIs "file"),
                        [ .ifThen (.remainingNotStartsWith "//")
                            [.emitError .specialSchemeMissingFollowingSolidus]
                        , .setState .file ])
                    , (some (.andCond .urlIsSpecial (.andCond .baseIsNonNull .baseSchemeIsUrlScheme)),
                        [ .assertStmt .urlIsSpecial -- base is special
                        , .setState .specialRelativeOrAuthority ])
                    , (some .urlIsSpecial,
                        [.setState .specialAuthoritySlashes])
                    , (some (.remainingStartsWith "/"),
                        [ .setState .pathOrAuthority
                        , .incrPtr 1 ])
                    , (none,
                        [ .assignUrl .pathEmptyString
                        , .setState .opaquePath ]) ] ])
            , (some .stateOverrideNotGiven,
                [ .setBufferEmpty
                , .setState .noScheme
                , .startOverFromFirstCP ])
            , (none, [.returnFailure]) ] ] }
  , -- 3. no scheme state
    { states := [.noScheme]
    , steps :=
        [ .ifElseChain
            [ (some (.orCond .baseIsNull (.andCond .baseOpaquePath (.cNotChar '#' "#"))),
                [ .emitError .missingSchemeNonRelativeURL
                , .returnFailure ])
            , (some (.andCond .baseOpaquePath (.cIsChar '#' "#")),
                [ .assignUrl .schemeBase
                , .assignUrl .pathCloneBase
                , .assignUrl .queryBase
                , .assignUrl .fragmentEmptyString
                , .setState .fragment ])
            , (some (.baseSchemeNotIs "file"),
                [ .setState .relative
                , .decrPtr 1 ])
            , (none,
                [ .setState .file
                , .decrPtr 1 ]) ] ] }
  , -- 4. special relative or authority state
    { states := [.specialRelativeOrAuthority]
    , steps :=
        [ .ifElseChain
            [ (some (.andCond (.cIsChar '/' "/") (.remainingStartsWith "/")),
                [ .setState .specialAuthorityIgnoreSlashes
                , .incrPtr 1 ])
            , (none,
                [ .emitError .specialSchemeMissingFollowingSolidus
                , .setState .relative
                , .decrPtr 1 ]) ] ] }
  , -- 5. path or authority state
    { states := [.pathOrAuthority]
    , steps :=
        [ .ifElseChain
            [ (some (.cIsChar '/' "/"), [.setState .authority])
            , (none, [.setState .path, .decrPtr 1]) ] ] }
  , -- 6. relative state
    { states := [.relative]
    , steps :=
        [ .assertStmt (.baseSchemeNotIs "file")
        , .assignUrl .schemeBase
        , .ifElseChain
            [ (some (.cIsChar '/' "/"), [.setState .relativeSlash])
            , (some (.andCond .urlIsSpecial (.cIsChar '\\' "\\")),
                [ .emitError .invalidReverseSolidus
                , .setState .relativeSlash ])
            , (none,
                [ .assignUrl .copyBaseCredsHostPortPathQuery
                , .ifElseChain
                    [ (some (.cIsChar '?' "?"),
                        [ .assignUrl .queryEmptyString
                        , .setState .query ])
                    , (some (.cIsChar '#' "#"),
                        [ .assignUrl .fragmentEmptyString
                        , .setState .fragment ])
                    , (some .cIsNotEOF,
                        [ .assignUrl .queryNull
                        , .shortenUrlPath
                        , .setState .path
                        , .decrPtr 1 ]) ] ]) ] ] }
  , -- 7. relative slash state
    { states := [.relativeSlash]
    , steps :=
        [ .ifElseChain
            [ (some (.andCond .urlIsSpecial (.cIsChars [('/', "/"), ('\\', "\\")])),
                [ .ifThen (.cIsChar '\\' "\\") [.emitError .invalidReverseSolidus]
                , .setState .specialAuthorityIgnoreSlashes ])
            , (some (.cIsChar '/' "/"), [.setState .authority])
            , (none,
                [ .assignUrl .copyBaseCredsHostPort
                , .setState .path
                , .decrPtr 1 ]) ] ] }
  , -- 8. special authority slashes state
    { states := [.specialAuthoritySlashes]
    , steps :=
        [ .ifElseChain
            [ (some (.andCond (.cIsChar '/' "/") (.remainingStartsWith "/")),
                [ .setState .specialAuthorityIgnoreSlashes
                , .incrPtr 1 ])
            , (none,
                [ .emitError .specialSchemeMissingFollowingSolidus
                , .setState .specialAuthorityIgnoreSlashes
                , .decrPtr 1 ]) ] ] }
  , -- 9. special authority ignore slashes state
    { states := [.specialAuthorityIgnoreSlashes]
    , steps :=
        [ .ifElseChain
            [ (some neitherSlashNorBackslashCond,
                [ .setState .authority
                , .decrPtr 1 ])
            , (none, [.emitError .specialSchemeMissingFollowingSolidus]) ] ] }
  , -- 10. authority state
    { states := [.authority]
    , steps :=
        [ .ifElseChain
            [ (some (.cIsChar '@' "@"),
                [ .emitError .invalidCredentials
                , .ifThen .atSignSeen [.prependToBuffer "%40"]
                , .setFlag .atSignSeen true
                , .forEachCodePointInBufferUserinfo
                , .setBufferEmpty ])
            , (some urlPathDelimCond,
                [ .ifThen (.andCond .atSignSeen .bufferIsEmpty)
                    [ .emitError .hostMissing
                    , .returnFailure ]
                , .decrPtrByBufferLenPlus1
                , .setBufferEmpty
                , .setState .host ])
            , (none, [.appendCharToBuffer false]) ] ] }
  , -- 11. host state / hostname state
    { states := [.host, .hostname]
    , steps :=
        [ .ifElseChain
            [ (some (.andCond .stateOverrideGiven (.urlSchemeIs "file")),
                [ .decrPtr 1
                , .setState .fileHost ])
            , (some (.andCond (.cIsChar ':' ":") .insideBracketsFalse),
                [ .ifThen .bufferIsEmpty [.emitError .hostMissing, .returnFailure]
                , .ifThen (.andCond .stateOverrideGiven (.stateOverrideIs .hostname)) [.returnFailure]
                , .runHostParserFromBuffer
                , .ifThen .hostIsFailure [.returnFailure]
                , .assignUrl .hostVar
                , .setBufferEmpty
                , .setState .port ])
            , (some urlPathDelimCond,
                [ .decrPtr 1
                , .ifThen (.andCond .urlIsSpecial .bufferIsEmpty)
                    [ .emitError .hostMissing
                    , .returnFailure ]
                , .ifThen (.andCond .stateOverrideGiven
                    (.andCond .bufferIsEmpty (.orCond .urlIncludesCreds .urlPortIsNonNull)))
                    [.returnFailure]
                , .runHostParserFromBuffer
                , .ifThen .hostIsFailure [.returnFailure]
                , .assignUrl .hostVar
                , .setBufferEmpty
                , .setState .pathStart
                , .ifThen .stateOverrideGiven [.returnUnit] ])
            , (none,
                [ .ifThen (.cIsChar '[' "[") [.setFlag .insideBrackets true]
                , .ifThen (.cIsChar ']' "]") [.setFlag .insideBrackets false]
                , .appendCharToBuffer false ]) ] ] }
  , -- 12. port state
    { states := [.port]
    , steps :=
        [ .ifElseChain
            [ (some .cIsASCIIDigit, [.appendCharToBuffer false])
            , (some urlPortDelimCond,
                [ .ifThen .bufferNotEmpty
                    [ .parsePortFromBuffer
                    , .ifThen .portOutOfRange [.emitError .portOutOfRange, .returnFailure]
                    , .assignUrl .portDefaultOrNull
                    , .setBufferEmpty
                    , .ifThen .stateOverrideGiven [.returnUnit] ]
                , .ifThen .stateOverrideGiven [.returnFailure]
                , .setState .pathStart
                , .decrPtr 1 ])
            , (none, [.emitError .portInvalid, .returnFailure]) ] ] }
  , -- 13. file state
    { states := [.file]
    , steps :=
        [ .assignUrl .schemeFile
        , .assignUrl .hostEmpty
        , .ifElseChain
            [ (some (.cIsChars [('/', "/"), ('\\', "\\")]),
                [ .ifThen (.cIsChar '\\' "\\") [.emitError .invalidReverseSolidus]
                , .setState .fileSlash ])
            , (some (.andCond .baseIsNonNull (.baseSchemeIs "file")),
                [ .assignUrl .hostBase
                , .assignUrl .pathCloneBase
                , .assignUrl .queryBase
                , .ifElseChain
                    [ (some (.cIsChar '?' "?"),
                        [ .assignUrl .queryEmptyString
                        , .setState .query ])
                    , (some (.cIsChar '#' "#"),
                        [ .assignUrl .fragmentEmptyString
                        , .setState .fragment ])
                    , (some .cIsNotEOF,
                        [ .assignUrl .queryNull
                        , .ifElseChain
                            [ (some .remainingFromPtrNotStartsWithWindowsDrive, [.shortenUrlPath])
                            , (none,
                                [ .emitError .fileInvalidWindowsDriveLetter
                                , .assignUrl .pathEmptyList ]) ]
                        , .setState .path
                        , .decrPtr 1 ]) ] ])
            , (none, [.setState .path, .decrPtr 1]) ] ] }
  , -- 14. file slash state
    { states := [.fileSlash]
    , steps :=
        [ .ifElseChain
            [ (some (.cIsChars [('/', "/"), ('\\', "\\")]),
                [ .ifThen (.cIsChar '\\' "\\") [.emitError .invalidReverseSolidus]
                , .setState .fileHost ])
            , (none,
                [ .ifThen (.andCond .baseIsNonNull (.baseSchemeIs "file"))
                    [ .assignUrl .hostBase
                    , .ifThen
                        (.andCond .remainingFromPtrNotStartsWithWindowsDrive
                          (.andCond .basePathNotEmpty .basePath0NormalizedWindowsDrive))
                        [.appendBasePath0ToUrlPath] ]
                , .setState .path
                , .decrPtr 1 ]) ] ] }
  , -- 15. file host state
    { states := [.fileHost]
    , steps :=
        [ .ifElseChain
            [ (some urlFileHostDelimCond,
                [ .decrPtr 1
                , .ifElseChain
                    [ (some (.andCond .stateOverrideNotGiven .bufferIsWindowsDrive),
                        [ .emitError .fileInvalidWindowsDriveLetterHost
                        , .setState .path ])
                    , (some .bufferIsEmpty,
                        [ .assignUrl .hostEmpty
                        , .ifThen .stateOverrideGiven [.returnUnit]
                        , .setState .pathStart ])
                    , (none,
                        [ .runHostParserFromBuffer
                        , .ifThen .hostIsFailure [.returnFailure]
                        , .ifThen (.hostIsStr "localhost") [.assignUrl .hostEmpty]
                        , .assignUrl .hostVar
                        , .ifThen .stateOverrideGiven [.returnUnit]
                        , .setBufferEmpty
                        , .setState .pathStart ]) ] ])
            , (none, [.appendCharToBuffer false]) ] ] }
  , -- 16. path start state
    { states := [.pathStart]
    , steps :=
        [ .ifElseChain
            [ (some .urlIsSpecial,
                [ .ifThen (.cIsChar '\\' "\\") [.emitError .invalidReverseSolidus]
                , .setState .path
                , .ifThen neitherSlashNorBackslashCond [.decrPtr 1] ])
            , (some (.andCond .stateOverrideNotGiven (.cIsChar '?' "?")),
                [ .assignUrl .queryEmptyString
                , .setState .query ])
            , (some (.andCond .stateOverrideNotGiven (.cIsChar '#' "#")),
                [ .assignUrl .fragmentEmptyString
                , .setState .fragment ])
            , (some .cIsNotEOF,
                [ .setState .path
                , .ifThen (.cNotChar '/' "/") [.decrPtr 1] ])
            , (some (.andCond .stateOverrideGiven .urlHostIsNull),
                [.appendEmptyToUrlPath]) ] ] }
  , -- 17. path state
    { states := [.path]
    , steps :=
        [ .ifElseChain
            [ (some urlPathDelimWithOverrideCond,
                [ .ifThen (.andCond .urlIsSpecial (.cIsChar '\\' "\\")) [.emitError .invalidReverseSolidus]
                , .ifElseChain
                    [ (some .bufferIsDoubleDot,
                        [ .shortenUrlPath
                        , .ifThen neitherSlashNorSpecialBackslashCond [.appendEmptyToUrlPath] ])
                    , (some (.andCond .bufferIsSingleDot neitherSlashNorSpecialBackslashCond),
                        [.appendEmptyToUrlPath])
                    , (some .bufferNotSingleDot,
                        [ .normalizeBufferDriveLetterIfFileEmptyPath
                        , .appendBufferToUrlPath ]) ]
                , .setBufferEmpty
                , .ifThen (.cIsChar '?' "?")
                    [ .assignUrl .queryEmptyString
                    , .setState .query ]
                , .ifThen (.cIsChar '#' "#")
                    [ .assignUrl .fragmentEmptyString
                    , .setState .fragment ] ])
            , (none,
                [ .ifThen .cNotURLCodePointAndNotPct [.emitError .invalidURLUnit]
                , .ifThen .cIsPctAndRemainingNotTwoHex [.emitError .invalidURLUnit]
                , .encodeCharToPathBuffer ]) ] ] }
  , -- 18. opaque path state
    { states := [.opaquePath]
    , steps :=
        [ .ifElseChain
            [ (some (.cIsChar '?' "?"),
                [ .assignUrl .queryEmptyString
                , .setState .query ])
            , (some (.cIsChar '#' "#"),
                [ .assignUrl .fragmentEmptyString
                , .setState .fragment ])
            , (some (.cIsChar ' ' "SPACE"),
                [ .emitError .invalidURLUnit
                , .ifElseChain
                    [ (some (.remainingStartsWithAny [('?', "?"), ('#', "#")]),
                        [.appendLitToUrlPath "%20"])
                    , (none, [.appendCharToUrlPath]) ] ])
            , (some .cIsNotEOF,
                [ .ifThen .cNotURLCodePointAndNotPct [.emitError .invalidURLUnit]
                , .ifThen .cIsPctAndRemainingNotTwoHex [.emitError .invalidURLUnit]
                , .encodeCharToOpaquePathC0 ]) ] ] }
  , -- 19. query state
    { states := [.query]
    , steps :=
        [ .ifThen (.andCond .encodingNotUTF8 (.orCond .urlIsNotSpecial (.orCond (.urlSchemeIs "ws") (.urlSchemeIs "wss"))))
            [] -- handled at encoding time via `encodeQueryForScheme`
        , .ifElseChain
            [ (some (.orCond (.andCond .stateOverrideNotGiven (.cIsChar '#' "#")) .cIsEOF),
                [ .encodeQueryBufferAndAppend
                , .setBufferEmpty
                , .ifThen (.cIsChar '#' "#")
                    [ .assignUrl .fragmentEmptyString
                    , .setState .fragment ] ])
            , (some .cIsNotEOF,
                [ .ifThen .cNotURLCodePointAndNotPct [.emitError .invalidURLUnit]
                , .ifThen .cIsPctAndRemainingNotTwoHex [.emitError .invalidURLUnit]
                , .appendCharToBuffer false ]) ] ] }
  , -- 20. fragment state
    { states := [.fragment]
    , steps :=
        [ .ifThen .cIsNotEOF
            [ .ifThen .cNotURLCodePointAndNotPct [.emitError .invalidURLUnit]
            , .ifThen .cIsPctAndRemainingNotTwoHex [.emitError .invalidURLUnit]
            , .encodeCharToFragment ] ] }
  ]

def urlStateSpecOf (st : ParserState) : UrlStateSpec :=
  match urlParserStatesSpec.find? (fun sp => sp.states.contains st) with
  | some sp => sp
  | none => { states := [st], steps := [.returnFailure] }

/-! ## Total State-Machine AST Executor -/

/-- Mutable state carried by the `basic URL parser` state machine (`url/url.bs:2344–3154`). -/
structure URLMachineState where
  url : URLRecord
  state : ParserState
  buffer : List Char
  atSignSeen : Bool
  insideBrackets : Bool
  passwordTokenSeen : Bool
  ptr : Nat
  errors : List ValidationError
  deriving Repr

/-- Control result of executing one transition in `basicURLParserFullLoop`, preserving
    any in-place mutations to `url` even on failure (`url/url.bs:2337–2340`). -/
inductive FullStepOutcome where
  | next (ms : URLMachineState)
  | done (url : URLRecord) (errors : List ValidationError)
  | fail (url : URLRecord) (errors : List ValidationError)

/-- Control result of executing one state transition in `basicURLParserLoop` (without override). -/
inductive StepOutcome where
  | next (ms : URLMachineState)
  | done (url : URLRecord) (errors : List ValidationError)
  | fail (errors : List ValidationError)

def StepOutcome.toFull (u : URLRecord) : StepOutcome → FullStepOutcome
  | .next ms => .next ms
  | .done url errs => .done url errs
  | .fail errs => .fail u errs

def preprocessInputList (cs : List Char) : List Char × List ValidationError :=
  let hasEdge :=
    match cs.head?, cs.getLast? with
    | some h, some t => isC0OrSpace h || isC0OrSpace t
    | _, _ => false
  let errs1 := if hasEdge then [.invalidURLUnit] else []
  let cs1 := trimC0SpaceList cs
  let errs2 := if cs1.any isASCIITabOrNewline then errs1 ++ [.invalidURLUnit] else errs1
  (stripTabNLList cs1, errs2)

def preprocessInput (input : String) : String × List ValidationError :=
  let (cs, errs) := preprocessInputList input.toList
  (String.ofList cs, errs)

def hasTwoHexAfter (cs : List Char) (idx : Nat) : Bool :=
  match cs[idx + 1]?, cs[idx + 2]? with
  | some h1, some h2 => isASCIIHexDigit h1 && isASCIIHexDigit h2
  | _, _ => false

def validateURLUnitAt (cs : List Char) (ptr : Nat) (ch : Char) : List ValidationError :=
  if (!isURLCodePoint ch && ch != '%') || (ch == '%' && !hasTwoHexAfter cs ptr) then
    [.invalidURLUnit]
  else
    []

def appendPathSegment (p : URLPath) (seg : String) : URLPath :=
  match p with
  | .list segs => .list (segs ++ [seg])
  | .opaque s => .opaque s

def appendOpaquePath (p : URLPath) (s : String) : URLPath :=
  match p with
  | .opaque cur => .opaque (cur ++ s)
  | .list _ => .opaque s

def foldUserinfoBuffer (atSignSeen passwordTokenSeen : Bool) (username password : String)
    (buf : List Char) : Bool × String × String :=
  let raw := if atSignSeen then ['%', '4', '0'] ++ buf else buf
  raw.foldl
    (fun (pwdSeen, u, p) cp =>
      if cp == ':' && !pwdSeen then
        (true, u, p)
      else
        let enc := String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp)
        if pwdSeen then (true, u, p ++ enc) else (false, u ++ enc, p))
    (passwordTokenSeen, username, password)

def parsePortBuffer (scheme : String) (buf : List Char) : Except ValidationError (Option UInt16) :=
  let portVal := parseDecNatList buf
  if portVal ≥ 65536 then
    .error .portOutOfRange
  else
    let p16 := UInt16.ofNat portVal
    if defaultPort scheme == some p16 then
      .ok none
    else
      .ok (some p16)

def applyPathSegment (url : URLRecord) (buf : List Char) (c : Option Char) :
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

structure UrlExecCtx where
  stateOverride : Option ParserState
  hostFn : UTS46 → String → Bool → ParseOutcome Host
  uts : UTS46
  utf8Enc : QueryEncoder
  enc : QueryEncoder
  cs : List Char
  base : Option URLRecord

structure UrlExecReg where
  ms : URLMachineState
  rawPtr : Int
  hostRes? : Option Host := none
  hostFailed : Bool := false
  portOutOfRangeFlag : Bool := false
  portParsed : Option UInt16 := none

inductive UrlExecSig where
  | normal
  | done
  | fail

def evalUrlExecCond (ctx : UrlExecCtx) (reg : UrlExecReg) : UrlCond → Bool
  | .cIsEOF => reg.ms.ptr ≥ ctx.cs.length
  | .cIsNotEOF => reg.ms.ptr < ctx.cs.length
  | .cIsChar ch _ => ctx.cs[reg.ms.ptr]? == some ch
  | .cNotChar ch _ => ctx.cs[reg.ms.ptr]? != some ch
  | .cIsChars chs =>
      match ctx.cs[reg.ms.ptr]? with
      | none => false
      | some c => chs.any (fun p => p.1 == c)
  | .cIsEOFOrChars chs =>
      match ctx.cs[reg.ms.ptr]? with
      | none => true
      | some c => chs.any (fun p => p.1 == c)
  | .cNeitherChars c1 c2 =>
      match ctx.cs[reg.ms.ptr]? with
      | none => true
      | some c => c != c1.1 && c != c2.1
  | .cIsASCIIAlpha =>
      match ctx.cs[reg.ms.ptr]? with | some c => isASCIIAlpha c | none => false
  | .cIsASCIIDigit =>
      match ctx.cs[reg.ms.ptr]? with | some c => isASCIIDigit c | none => false
  | .cIsSchemeContChar =>
      match ctx.cs[reg.ms.ptr]? with | some c => isSchemeContChar c | none => false
  | .cNotURLCodePointAndNotPct =>
      match ctx.cs[reg.ms.ptr]? with | some c => !isURLCodePoint c && c != '%' | none => false
  | .cIsPctAndRemainingNotTwoHex =>
      ctx.cs[reg.ms.ptr]? == some '%' && !hasTwoHexAfter ctx.cs reg.ms.ptr
  | .remainingStartsWith "//" =>
      ctx.cs[reg.ms.ptr + 1]? == some '/' && ctx.cs[reg.ms.ptr + 2]? == some '/'
  | .remainingStartsWith "/" =>
      ctx.cs[reg.ms.ptr + 1]? == some '/'
  | .remainingStartsWith _ => false
  | .remainingNotStartsWith "//" =>
      !(ctx.cs[reg.ms.ptr + 1]? == some '/' && ctx.cs[reg.ms.ptr + 2]? == some '/')
  | .remainingNotStartsWith "/" =>
      ctx.cs[reg.ms.ptr + 1]? != some '/'
  | .remainingNotStartsWith _ => true
  | .remainingStartsWithAny chs =>
      match ctx.cs[reg.ms.ptr + 1]? with
      | none => false
      | some c => chs.any (fun p => p.1 == c)
  | .remainingFromPtrNotStartsWithWindowsDrive =>
      !(startsWithWindowsDriveLetterList (ctx.cs.drop reg.ms.ptr))
  | .stateOverrideGiven => ctx.stateOverride.isSome
  | .stateOverrideNotGiven => ctx.stateOverride.isNone
  | .stateOverrideIs st => ctx.stateOverride == some st
  | .urlIsSpecial => reg.ms.url.isSpecial
  | .urlIsNotSpecial => !reg.ms.url.isSpecial
  | .urlSchemeIs s => reg.ms.url.scheme == s
  | .urlHostIsNull => reg.ms.url.host.isNone
  | .urlHostIsEmpty => reg.ms.url.host == some .empty
  | .urlPathIsEmpty => reg.ms.url.path == .list []
  | .urlIncludesCreds => reg.ms.url.includesCredentials
  | .urlPortIsNonNull => reg.ms.url.port.isSome
  | .bufferIsSpecialScheme => isSpecialScheme (String.ofList reg.ms.buffer)
  | .bufferNotSpecialScheme => !isSpecialScheme (String.ofList reg.ms.buffer)
  | .bufferIs s => String.ofList reg.ms.buffer == s
  | .bufferIsEmpty => reg.ms.buffer.isEmpty
  | .bufferNotEmpty => !reg.ms.buffer.isEmpty
  | .bufferIsWindowsDrive => isWindowsDriveLetter (String.ofList reg.ms.buffer)
  | .bufferIsSingleDot => isSingleDotSegment (String.ofList reg.ms.buffer)
  | .bufferNotSingleDot => !isSingleDotSegment (String.ofList reg.ms.buffer)
  | .bufferIsDoubleDot => isDoubleDotSegment (String.ofList reg.ms.buffer)
  | .baseIsNonNull => ctx.base.isSome
  | .baseIsNull => ctx.base.isNone
  | .baseOpaquePath =>
      match ctx.base with | some b => b.opaquePath | none => false
  | .baseSchemeIs s =>
      match ctx.base with | some b => b.scheme == s | none => false
  | .baseSchemeNotIs s =>
      match ctx.base with | some b => b.scheme != s | none => false
  | .baseSchemeIsUrlScheme =>
      match ctx.base with | some b => b.scheme == reg.ms.url.scheme | none => false
  | .basePathNotEmpty =>
      match ctx.base with
      | some b => match b.path with | .list (_ :: _) => true | _ => false
      | none => false
  | .basePath0NormalizedWindowsDrive =>
      match ctx.base with
      | some b =>
          match b.path with
          | .list (p0 :: _) => isNormalizedWindowsDriveLetter p0
          | _ => false
      | none => false
  | .atSignSeen => reg.ms.atSignSeen
  | .insideBracketsFalse => !reg.ms.insideBrackets
  | .encodingNotUTF8 => false
  | .hostIsFailure => reg.hostFailed
  | .hostIsStr s => reg.hostRes? == some (.domain s)
  | .portOutOfRange => reg.portOutOfRangeFlag
  | .portIsDefaultForUrlScheme => defaultPort reg.ms.url.scheme == reg.ms.url.port
  | .andCond a b => evalUrlExecCond ctx reg a && evalUrlExecCond ctx reg b
  | .orCond a b => evalUrlExecCond ctx reg a || evalUrlExecCond ctx reg b

def applyUrlAssign (ctx : UrlExecCtx) (reg : UrlExecReg) : UrlFieldAssign → UrlExecReg
  | .schemeBuffer =>
      let u1 := { reg.ms.url with scheme := String.ofList reg.ms.buffer }
      { reg with ms := { reg.ms with url := u1 } }
  | .schemeBase =>
      match ctx.base with
      | none => reg
      | some b => { reg with ms := { reg.ms with url := { reg.ms.url with scheme := b.scheme } } }
  | .schemeFile =>
      { reg with ms := { reg.ms with url := { reg.ms.url with scheme := "file" } } }
  | .hostEmpty =>
      { reg with ms := { reg.ms with url := { reg.ms.url with host := some .empty } }, hostRes? := some .empty }
  | .hostBase =>
      match ctx.base with
      | none => reg
      | some b => { reg with ms := { reg.ms with url := { reg.ms.url with host := b.host } } }
  | .hostVar =>
      { reg with ms := { reg.ms with url := { reg.ms.url with host := reg.hostRes? } } }
  | .portDefaultOrNull =>
      let p :=
        if reg.ms.state == .scheme then none
        else reg.portParsed
      { reg with ms := { reg.ms with url := { reg.ms.url with port := p } } }
  | .portBase =>
      match ctx.base with
      | none => reg
      | some b => { reg with ms := { reg.ms with url := { reg.ms.url with port := b.port } } }
  | .pathEmptyList =>
      { reg with ms := { reg.ms with url := { reg.ms.url with path := .list [] } } }
  | .pathEmptyString =>
      { reg with ms := { reg.ms with url := { reg.ms.url with path := .opaque "" } } }
  | .pathCloneBase =>
      match ctx.base with
      | none => reg
      | some b => { reg with ms := { reg.ms with url := { reg.ms.url with path := b.path } } }
  | .queryNull =>
      { reg with ms := { reg.ms with url := { reg.ms.url with query := none } } }
  | .queryEmptyString =>
      { reg with ms := { reg.ms with url := { reg.ms.url with query := some "" } } }
  | .queryBase =>
      match ctx.base with
      | none => reg
      | some b => { reg with ms := { reg.ms with url := { reg.ms.url with query := b.query } } }
  | .fragmentEmptyString =>
      { reg with ms := { reg.ms with url := { reg.ms.url with fragment := some "" } } }
  | .copyBaseCredsHostPortPathQuery =>
      match ctx.base with
      | none => reg
      | some b =>
          let u2 := { reg.ms.url with
            username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path, query := b.query }
          { reg with ms := { reg.ms with url := u2 } }
  | .copyBaseCredsHostPort =>
      match ctx.base with
      | none => reg
      | some b =>
          let u2 := { reg.ms.url with
            username := b.username, password := b.password,
            host := b.host, port := b.port }
          { reg with ms := { reg.ms with url := u2 } }

def execUrlLeafStmt (ctx : UrlExecCtx) (reg : UrlExecReg) : UrlStmt → UrlExecReg × UrlExecSig
  | .assertStmt _ => (reg, .normal)
  | .setState st => ({ reg with ms := { reg.ms with state := st } }, .normal)
  | .setBufferEmpty => ({ reg with ms := { reg.ms with buffer := [] } }, .normal)
  | .appendCharToBuffer lower =>
      match ctx.cs[reg.ms.ptr]? with
      | none => (reg, .normal)
      | some ch =>
          let ch' := if lower then asciiLowerChar ch else ch
          ({ reg with ms := { reg.ms with buffer := reg.ms.buffer ++ [ch'] } }, .normal)
  | .appendLiteralToBuffer s =>
      ({ reg with ms := { reg.ms with buffer := reg.ms.buffer ++ s.toList } }, .normal)
  | .prependToBuffer s =>
      ({ reg with ms := { reg.ms with buffer := s.toList ++ reg.ms.buffer } }, .normal)
  | .setFlag .atSignSeen v => ({ reg with ms := { reg.ms with atSignSeen := v } }, .normal)
  | .setFlag .insideBrackets v => ({ reg with ms := { reg.ms with insideBrackets := v } }, .normal)
  | .setFlag .passwordTokenSeen v => ({ reg with ms := { reg.ms with passwordTokenSeen := v } }, .normal)
  | .incrPtr n => ({ reg with rawPtr := reg.rawPtr + Int.ofNat n }, .normal)
  | .decrPtr n => ({ reg with rawPtr := reg.rawPtr - Int.ofNat n }, .normal)
  | .decrPtrByBufferLenPlus1 =>
      ({ reg with rawPtr := reg.rawPtr - Int.ofNat (reg.ms.buffer.length + 1) }, .normal)
  | .startOverFromFirstCP => ({ reg with rawPtr := -1 }, .normal)
  | .emitError e => ({ reg with ms := { reg.ms with errors := reg.ms.errors ++ [e] } }, .normal)
  | .assignUrl a => (applyUrlAssign ctx reg a, .normal)
  | .shortenUrlPath => ({ reg with ms := { reg.ms with url := reg.ms.url.shortenPath } }, .normal)
  | .appendEmptyToUrlPath =>
      let u1 := { reg.ms.url with path := appendPathSegment reg.ms.url.path "" }
      ({ reg with ms := { reg.ms with url := u1 } }, .normal)
  | .appendBasePath0ToUrlPath =>
      match ctx.base with
      | some b =>
          match b.path with
          | .list (p0 :: _) =>
              let u1 := { reg.ms.url with path := appendPathSegment reg.ms.url.path p0 }
              ({ reg with ms := { reg.ms with url := u1 } }, .normal)
          | _ => (reg, .normal)
      | none => (reg, .normal)
  | .normalizeBufferDriveLetterIfFileEmptyPath =>
      if reg.ms.url.scheme == "file" && reg.ms.url.path == .list [] &&
         isWindowsDriveLetter (String.ofList reg.ms.buffer) then
        let norm := normalizeWindowsDriveLetter (String.ofList reg.ms.buffer)
        ({ reg with ms := { reg.ms with buffer := norm.toList } }, .normal)
      else (reg, .normal)
  | .appendBufferToUrlPath =>
      let u1 := { reg.ms.url with path := appendPathSegment reg.ms.url.path (String.ofList reg.ms.buffer) }
      ({ reg with ms := { reg.ms with url := u1 } }, .normal)
  | .encodeCharToPathBuffer =>
      match ctx.cs[reg.ms.ptr]? with
      | none => (reg, .normal)
      | some ch =>
          let encCh := utf8PercentEncodeCharList inPathEncodeSet ch
          ({ reg with ms := { reg.ms with buffer := reg.ms.buffer ++ encCh } }, .normal)
  | .appendLitToUrlPath lit =>
      let u1 := { reg.ms.url with path := appendOpaquePath reg.ms.url.path lit }
      ({ reg with ms := { reg.ms with url := u1 } }, .normal)
  | .appendCharToUrlPath =>
      match ctx.cs[reg.ms.ptr]? with
      | none => (reg, .normal)
      | some ch =>
          let u1 := { reg.ms.url with path := appendOpaquePath reg.ms.url.path (String.singleton ch) }
          ({ reg with ms := { reg.ms with url := u1 } }, .normal)
  | .encodeCharToOpaquePathC0 =>
      match ctx.cs[reg.ms.ptr]? with
      | none => (reg, .normal)
      | some ch =>
          let piece := String.ofList (utf8PercentEncodeCharList inC0EncodeSet ch)
          let u1 := { reg.ms.url with path := appendOpaquePath reg.ms.url.path piece }
          ({ reg with ms := { reg.ms with url := u1 } }, .normal)
  | .encodeCharToFragment =>
      match ctx.cs[reg.ms.ptr]? with
      | none => (reg, .normal)
      | some ch =>
          let piece := String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet ch)
          let u1 := { reg.ms.url with fragment := some (reg.ms.url.fragment.getD "" ++ piece) }
          ({ reg with ms := { reg.ms with url := u1 } }, .normal)
  | .encodeQueryBufferAndAppend =>
      let encoded := encodeQueryForScheme ctx.utf8Enc ctx.enc reg.ms.url.scheme (String.ofList reg.ms.buffer)
      let u1 := { reg.ms.url with query := some (reg.ms.url.query.getD "" ++ encoded) }
      ({ reg with ms := { reg.ms with url := u1 } }, .normal)
  | .runHostParserFromBuffer =>
      let nonSpecial := !reg.ms.url.isSpecial
      let hRes := ctx.hostFn ctx.uts (String.ofList reg.ms.buffer) nonSpecial
      let errs1 := reg.ms.errors ++ hRes.errors
      match hRes.value with
      | none =>
          ({ reg with ms := { reg.ms with errors := errs1 }, hostRes? := none, hostFailed := true }, .normal)
      | some h =>
          ({ reg with ms := { reg.ms with errors := errs1 }, hostRes? := some h, hostFailed := false }, .normal)
  | .parsePortFromBuffer =>
      match parsePortBuffer reg.ms.url.scheme reg.ms.buffer with
      | .error _ => ({ reg with portOutOfRangeFlag := true, portParsed := none }, .normal)
      | .ok p => ({ reg with portOutOfRangeFlag := false, portParsed := p }, .normal)
  | .forEachCodePointInBufferUserinfo =>
      -- `prependToBuffer "%40"` already prepended `"%40"` if `atSignSeen` was true, so `false` here
      let (pwdSeen', u', p') :=
        foldUserinfoBuffer false reg.ms.passwordTokenSeen reg.ms.url.username reg.ms.url.password reg.ms.buffer
      ({ reg with ms := { reg.ms with
          url := { reg.ms.url with username := u', password := p' },
          passwordTokenSeen := pwdSeen' } }, .normal)
  | .returnUnit => (reg, .done)
  | .returnFailure => (reg, .fail)
  | _ => (reg, .normal)

mutual
  def execUrlStmts (ctx : UrlExecCtx) : List UrlStmt → UrlExecReg → UrlExecReg × UrlExecSig
    | [], reg => (reg, .normal)
    | s :: ss, reg =>
        let (reg', sig) := execUrlStmt ctx s reg
        match sig with
        | .normal => execUrlStmts ctx ss reg'
        | _ => (reg', sig)
  termination_by stmts _ => sizeOf stmts

  def execUrlStmt (ctx : UrlExecCtx) : UrlStmt → UrlExecReg → UrlExecReg × UrlExecSig
    | .ifThen cond body, reg =>
        if evalUrlExecCond ctx reg cond then execUrlStmts ctx body reg else (reg, .normal)
    | .ifElseChain brs, reg => execUrlIfElse ctx brs reg
    | s, reg => execUrlLeafStmt ctx reg s
  termination_by s _ => sizeOf s

  def execUrlIfElse (ctx : UrlExecCtx) :
      List (Option UrlCond × List UrlStmt) → UrlExecReg → UrlExecReg × UrlExecSig
    | [], reg => (reg, .normal)
    | (none, body) :: _, reg => execUrlStmts ctx body reg
    | (some cond, body) :: more, reg =>
        if evalUrlExecCond ctx reg cond then execUrlStmts ctx body reg
        else execUrlIfElse ctx more reg
  termination_by brs _ => sizeOf brs
end

/-- Execute one state transition directly from `urlStateSpecOf s.state`, implementing
    WHATWG's exact post-run EOF/pointer-advance rule (`url/url.bs:2374–2376`). -/
def urlStepFullSpec (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) : FullStepOutcome :=
  let ctx : UrlExecCtx :=
    { stateOverride := stateOverride, hostFn := hostFn, uts := uts,
      utf8Enc := utf8Enc, enc := enc, cs := cs, base := base }
  let reg0 : UrlExecReg := { ms := s, rawPtr := Int.ofNat s.ptr }
  let (reg1, sig) := execUrlStmts ctx (urlStateSpecOf s.state).steps reg0
  match sig with
  | .done => .done reg1.ms.url reg1.ms.errors
  | .fail => .fail reg1.ms.url reg1.ms.errors
  | .normal =>
      if reg1.rawPtr ≥ Int.ofNat cs.length then
        .done reg1.ms.url reg1.ms.errors
      else
        let nextPtr := (reg1.rawPtr + 1).toNat
        .next { reg1.ms with ptr := nextPtr }

/-! ## Preamble, Loop, `URL parser`, and `set the username` / `set the password` Specs -/

inductive UrlPreambleStep where
  | ifUrlNotGivenInitAndTrimC0Space
  | checkAndStripTabNewline
  | initStateFromOverrideOrSchemeStart
  | resolveOutputEncoding
  | initBufferEmpty
  | initFlagsFalse
  | initPointer
  | runStateMachine
  | returnUrl
  deriving DecidableEq, Repr

def basicURLParserPreambleSpec : List UrlPreambleStep :=
  [ .ifUrlNotGivenInitAndTrimC0Space
  , .checkAndStripTabNewline
  , .initStateFromOverrideOrSchemeStart
  , .resolveOutputEncoding
  , .initBufferEmpty
  , .initFlagsFalse
  , .initPointer
  , .runStateMachine
  , .returnUrl ]

inductive TopUrlParserStep where
  | letUrlBasicParse
  | ifFailureReturnFailure
  | ifSchemeNotBlobReturnUrl
  | setBlobUrlEntry
  | returnUrl
  deriving DecidableEq, Repr

def urlParserTopSpec : List TopUrlParserStep :=
  [ .letUrlBasicParse
  , .ifFailureReturnFailure
  , .ifSchemeNotBlobReturnUrl
  , .setBlobUrlEntry
  , .returnUrl ]

structure SetUserCredSpec where
  id : String
  fnName : String
  dfnId : String
  paramName : String
  fieldName : String
  encodeSet : EncodeSetId
  deriving DecidableEq, Repr

def setTheUsernameSpec : SetUserCredSpec :=
  { id := "set-the-username"
  , fnName := "set the username"
  , dfnId := "set-the-username"
  , paramName := "username"
  , fieldName := "username"
  , encodeSet := .userinfo }

def setThePasswordSpec : SetUserCredSpec :=
  { id := "set-the-password"
  , fnName := "set the password"
  , dfnId := "set-the-password"
  , paramName := "password"
  , fieldName := "password"
  , encodeSet := .userinfo }

def setUsername (u : URLRecord) (username : String) : URLRecord :=
  { u with username := utf8PercentEncodeString username (evalEncodeSet setTheUsernameSpec.encodeSet) }

def setPassword (u : URLRecord) (password : String) : URLRecord :=
  { u with password := utf8PercentEncodeString password (evalEncodeSet setThePasswordSpec.encodeSet) }

def preprocessInputForLoop (hasUrl : Bool) (rawInput : String) :
    List Char × List ValidationError :=
  let hasInit := basicURLParserPreambleSpec.contains .ifUrlNotGivenInitAndTrimC0Space
  let hasTabStrip := basicURLParserPreambleSpec.contains .checkAndStripTabNewline
  let (cs1, errs1) :=
    if !hasUrl && hasInit then
      let cs0 := rawInput.toList
      let hasEdge :=
        match cs0.head?, cs0.getLast? with
        | some h, some t => isC0OrSpace h || isC0OrSpace t
        | _, _ => false
      (trimC0SpaceList cs0, if hasEdge then [.invalidURLUnit] else [])
    else
      (rawInput.toList, [])
  if hasTabStrip then
    let errs2 := if cs1.any isASCIITabOrNewline then errs1 ++ [.invalidURLUnit] else errs1
    (stripTabNLList cs1, errs2)
  else
    (cs1, errs1)

/-- Full bounded execution loop directly running `urlStepFullSpec` (backed by `urlParserStatesSpec`). -/
def basicURLParserFullLoopSpec (stateOverride : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) : URLRecord × List ValidationError × Bool :=
  match urlStepFullSpec stateOverride hostFn uts utf8Enc enc cs base s with
  | .done u errs => (u, errs, false)
  | .fail u errs => (u, errs, true)
  | .next s' =>
      if _hdec : s'.ptr ≤ cs.length ∧
          (s'.state.rank < s.state.rank ∨
            (s'.state.rank = s.state.rank ∧ cs.length - s'.ptr < cs.length - s.ptr)) then
        basicURLParserFullLoopSpec stateOverride hostFn uts utf8Enc enc cs base s'
      else
        (s'.url, s'.errors, true)
termination_by (s.state.rank, cs.length - s.ptr)
decreasing_by
  rcases _hdec.2 with hlt | ⟨heq, hrem⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [heq]; exact Prod.Lex.right _ hrem

/-- Full `basic URL parser` (`url/url.bs:2325-3155`) executed directly from `URL.Spec.UrlParser`. -/
def basicURLParserFullWithSpec (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) (url : Option URLRecord := none)
    (stateOverride : Option ParserState := none) : URLRecord × List ValidationError × Bool :=
  let (cs, preErrs) := preprocessInputForLoop url.isSome input
  let init : URLMachineState :=
    { url := url.getD {}
    , state := stateOverride.getD .schemeStart
    , buffer := []
    , atSignSeen := false
    , insideBrackets := false
    , passwordTokenSeen := false
    , ptr := 0
    , errors := preErrs }
  basicURLParserFullLoopSpec stateOverride hostFn uts utf8Enc enc cs base init

/-- `basic URL parser` without `url` / `state override` executed directly from `URL.Spec.UrlParser`. -/
def basicURLParserWithSpec (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (utf8Enc enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  let (res, errs, failed) := basicURLParserFullWithSpec hostFn uts utf8Enc enc input base none none
  { value := if failed then none else some res, errors := errs }

end URL
