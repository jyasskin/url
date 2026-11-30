import Lean.Data.Json
import URL

/-!
# Standalone WHATWG URL Parser CLI (`url_cli`)

Minimal JSON line/batch CLI built on `basicURLParser_patched`, `applyURLSetter`, `urlSerializer`,
and `hostSerializer`.
-/

open Lean
open URL

private def optStrFromJson (j : Json) : Except String (Option String) :=
  if j.isNull then .ok none
  else some <$> j.getStr?

private def parseToAsciiEntry (j : Json) : Except String (Option String × Option String) := do
  if j.isNull then
    return (none, none)
  match j.getStr? with
  | .ok s => return (some s, some s)
  | .error _ =>
    let sJson := (j.getObjVal? "strict").toOption.getD Json.null
    let rJson := (j.getObjVal? "relaxed").toOption.getD Json.null
    let strict? ← optStrFromJson sJson
    let relaxed? ← optStrFromJson rJson
    return (strict?, relaxed?)

private abbrev ToAsciiTable := Std.TreeMap.Raw String (Option String × Option String) compare

private def parseToAsciiTable (j : Json) : Except String ToAsciiTable := do
  if j.isNull then
    return {}
  let obj ← j.getObj?
  let mut tbl : ToAsciiTable := {}
  for (k, v) in obj do
    let entry ← parseToAsciiEntry v
    let kNorm := stripLeadingBOM k
    if k != kNorm && !tbl.contains kNorm then
      tbl := tbl.insert kNorm entry
    tbl := tbl.insert k entry
  return tbl

private def tableRawToASCII (tbl : ToAsciiTable) (s : String) (beStrict : Bool) : Option String :=
  match tbl.get? s with
  | some (strict?, relaxed?) => if beStrict then strict? else relaxed?
  | none =>
    if s != "" && isAsciiString s && !s.toList.any isForbiddenDomainCodePoint then
      some (asciiLowercase s)
    else
      none

private def failureJson (errs : List ValidationError) : Json :=
  Json.mkObj
    [ ("failure", Json.bool true)
    , ("href", Json.null)
    , ("protocol", Json.null)
    , ("username", Json.null)
    , ("password", Json.null)
    , ("host", Json.null)
    , ("hostname", Json.null)
    , ("port", Json.null)
    , ("pathname", Json.null)
    , ("search", Json.null)
    , ("hash", Json.null)
    , ("errors", Json.arr (errs.toArray.map (fun e => Json.str e.toString)))
    ]

private def successJson (u : URLRecord) (errs : List ValidationError) : Json :=
  let hostNameStr := match u.host with
    | none => ""
    | some h => hostSerializer h
  let hostPortStr := match u.host, u.port with
    | none, _ => ""
    | some _, none => hostNameStr
    | some _, some p => hostNameStr ++ ":" ++ toString p
  let portStr := match u.port with
    | none => ""
    | some p => toString p
  let searchStr := match u.query with
    | none | some "" => ""
    | some q => "?" ++ q
  let hashStr := match u.fragment with
    | none | some "" => ""
    | some f => "#" ++ f
  Json.mkObj
    [ ("failure", Json.bool false)
    , ("href", Json.str (urlSerializer u))
    , ("protocol", Json.str (u.scheme ++ ":"))
    , ("username", Json.str u.username)
    , ("password", Json.str u.password)
    , ("host", Json.str hostPortStr)
    , ("hostname", Json.str hostNameStr)
    , ("port", Json.str portStr)
    , ("pathname", Json.str (urlPathSerializer u.path))
    , ("search", Json.str searchStr)
    , ("hash", Json.str hashStr)
    , ("errors", Json.arr (errs.toArray.map (fun e => Json.str e.toString)))
    ]

private def processRequest (req : Json) : Except String Json := do
  let inputJson ← req.getObjVal? "input"
  let inp ← inputJson.getStr?
  let tbl ←
    match req.getObjVal? "toAscii" with
    | .ok tj => parseToAsciiTable tj
    | .error _ => .ok {}
  let u : UTS46 := mkCheckedUTS46 (tableRawToASCII tbl)
  let setter? ←
    match req.getObjVal? "setter" with
    | .ok sj => optStrFromJson sj
    | .error _ => .ok none
  match setter? with
  | some setter =>
    let newValJson ← req.getObjVal? "newValue"
    let newVal ← newValJson.getStr?
    if !isKnownURLSetter setter then
      .error s!"Unknown URL setter {repr setter}"
    else
      match basicURLParser_patched u utf8QueryEncoder inp none with
      | .error errs =>
        let errNames := String.intercalate ", " (errs.map ValidationError.toString)
        .error s!"Invalid input URL {repr inp}: [{errNames}]"
      | .ok (u0, _) =>
        match applyURLSetter u utf8QueryEncoder setter newVal u0 with
        | .error errs => .ok (failureJson errs)
        | .ok (res, errs) => .ok (successJson res errs)
  | none =>
    let base? ←
      match req.getObjVal? "base" with
      | .ok bj => optStrFromJson bj
      | .error _ => .ok none
    let baseRec? ←
      match base? with
      | none => .ok none
      | some bStr =>
        match basicURLParser_patched u utf8QueryEncoder bStr none with
        | .error errs =>
          let errNames := String.intercalate ", " (errs.map ValidationError.toString)
          .error s!"Invalid base URL {repr bStr}: [{errNames}]"
        | .ok (bRec, _) => .ok (some bRec)
    match basicURLParser_patched u utf8QueryEncoder inp baseRec? with
    | .error errs => .ok (failureJson errs)
    | .ok (res, errs) => .ok (successJson res errs)

private partial def drainStream (stdin : IO.FS.Stream) (acc : String) : IO String := do
  let chunk ← stdin.getLine
  if chunk == "" then
    return acc
  else
    drainStream stdin (acc ++ chunk)

private def emitPayload (stdout stderr : IO.FS.Stream) : Json → IO UInt32
  | .arr items => do
    let mut outs : Array Json := #[]
    for item in items do
      match processRequest item with
      | .ok resp => outs := outs.push resp
      | .error msg =>
        stderr.putStrLn s!"Request error: {msg}"
        return 1
    stdout.putStrLn (Json.compress (Json.arr outs))
    stdout.flush
    return 0
  | req => do
    match processRequest req with
    | .ok resp =>
      stdout.putStrLn (Json.compress resp)
      stdout.flush
      return 0
    | .error msg =>
      stderr.putStrLn s!"Request error: {msg}"
      return 1

private partial def loopLines (stdin stdout stderr : IO.FS.Stream) : IO UInt32 := do
  let line ← stdin.getLine
  if line == "" then
    return 0
  let trimmed := line.trimAscii.toString
  if trimmed == "" then
    loopLines stdin stdout stderr
  else
    match Json.parse trimmed with
    | .ok payload =>
      let rc ← emitPayload stdout stderr payload
      if rc != 0 then return rc
      loopLines stdin stdout stderr
    | .error parseErr =>
      let rest ← drainStream stdin line
      match Json.parse rest with
      | .ok payload => emitPayload stdout stderr payload
      | .error _ =>
        stderr.putStrLn s!"JSON parse error: {parseErr}"
        return 1

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  loopLines stdin stdout stderr
