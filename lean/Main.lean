import Lean.Data.Json
import URL

open Lean
open URL

private def serializeHostPort (u : URLRecord) : String × String × String :=
  let hostname := match u.host with | none => "" | some h => (hostSerializer h).val
  let port := match u.port with | none => "" | some p => toString p
  let host := match u.host with
    | none => ""
    | some _ => if port == "" then hostname else hostname ++ ":" ++ port
  (host, hostname, port)

private def outcomeToJson (res : ParseOutcome URLRecord) : Json :=
  let errsJson := Json.arr (res.errors.map (fun e => Json.str e.toSpecName)).toArray
  match res.value with
  | none =>
      Json.mkObj [
        ("failure", Json.bool true),
        ("href", Json.null),
        ("protocol", Json.null),
        ("username", Json.null),
        ("password", Json.null),
        ("host", Json.null),
        ("hostname", Json.null),
        ("port", Json.null),
        ("pathname", Json.null),
        ("search", Json.null),
        ("hash", Json.null),
        ("errors", errsJson)
      ]
  | some u =>
      let (host, hostname, port) := serializeHostPort u
      let search := match u.query with
        | none => ""
        | some q => if q.val == "" then "" else "?" ++ q.val
      let hash := match u.fragment with
        | none => ""
        | some f => if f.val == "" then "" else "#" ++ f.val
      Json.mkObj [
        ("failure", Json.bool false),
        ("href", Json.str (urlSerializer u).val),
        ("protocol", Json.str (u.scheme.val ++ ":")),
        ("username", Json.str u.username.val),
        ("password", Json.str u.password.val),
        ("host", Json.str host),
        ("hostname", Json.str hostname),
        ("port", Json.str port),
        ("pathname", Json.str (urlPathSerializer u).val),
        ("search", Json.str search),
        ("hash", Json.str hash),
        ("errors", errsJson)
      ]

private def evalRequest (req : Json) : Except String Json := do
  let input ← req.getObjValAs? String "input"
  let basePair : Option { u : URLRecord // BaseURLInvariant u } ←
    match req.getObjVal? "base" with
    | .error _ => pure none
    | .ok .null => pure none
    | .ok bj =>
        let bStr ← bj.getStr?
        let bRaw := basicURLParserFull bStr none
        if hsuc : bRaw.succeeded then
          have h_out : URLStepResult.toParseOutcome (basicURLParserFull bStr none Encoding.utf8 none none
              (by simp) (by simp) trivial (by trivial) (by trivial)) = ⟨some bRaw.env.url, bRaw.errors⟩ := by
            simp [URLStepResult.toParseOutcome, bRaw, hsuc]
          let h_b_inv : BaseURLInvariant bRaw.env.url :=
            basicURLParserFull_preserves_base_url_invariant Encoding.utf8 bStr none (fun _ h => by cases h) trivial h_out
          pure (some ⟨bRaw.env.url, h_b_inv⟩)
        else
          let errNames := bRaw.errors.map (·.toSpecName)
          throw s!"Invalid base URL '{bStr}': {String.intercalate ", " errNames}"
  let base? : Option URLRecord := basePair.map Subtype.val
  let hbase : ∀ b, base? = some b → BaseURLInvariant b := by
    intro b hb
    cases basePair with
    | none => simp [base?] at hb
    | some bp =>
        simp only [base?, Option.map_some, Option.some.injEq] at hb
        subst hb
        exact bp.property
  let h_base_inv : Option.elim base? True URLRecord.Invariant :=
    base_invariant_of_all (fun b hb => (hbase b hb).1)
  let setter? : Option String ←
    match req.getObjVal? "setter" with
    | .error _ => pure none
    | .ok .null => pure none
    | .ok sj => some <$> sj.getStr?
  match setter? with
  | none =>
      let res := URLStepResult.toParseOutcome
        (basicURLParserFull input base? (baseValid := h_base_inv))
      pure (outcomeToJson res)
  | some setter =>
      let newValue ← req.getObjValAs? String "newValue"
      let validSetters : List String :=
        ["protocol", "username", "password", "host", "hostname",
         "port", "pathname", "search", "hash", "href"]
      if !validSetters.contains setter then
        throw s!"Unknown URL setter '{setter}'"
      let initRaw := basicURLParserFull input base? (baseValid := h_base_inv)
      if hsuc : initRaw.succeeded then
        have h_out : URLStepResult.toParseOutcome (basicURLParserFull input base? Encoding.utf8 none none
            (by simp) (by simp) h_base_inv (by trivial) (by trivial)) = ⟨some initRaw.env.url, initRaw.errors⟩ := by
          simp [URLStepResult.toParseOutcome, initRaw, hsuc]
        let h_u0_inv : URLRecord.Invariant initRaw.env.url :=
          (basicURLParserFull_preserves_base_url_invariant Encoding.utf8 input base? hbase h_base_inv h_out).1
        match applyURLSetter setter newValue initRaw.env.url h_u0_inv with
        | .ok (res, errs) => pure (outcomeToJson ⟨some res, errs⟩)
        | .error errs => pure (outcomeToJson ⟨none, errs⟩)
      else
        let errNames := initRaw.errors.map (·.toSpecName)
        throw s!"Invalid input URL '{input}': {String.intercalate ", " errNames}"

private def emitJsonLine (j : Json) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStrLn (Json.compress j)
  stdout.flush

private def processBatchPayload (text : String) : IO UInt32 := do
  let trimmed := text.trimAscii.toString
  if trimmed.isEmpty then
    return 0
  match Json.parse trimmed with
  | .error e =>
      IO.eprintln s!"Failed to parse JSON input: {e}"
      return 1
  | .ok (.arr items) =>
      let mut out : Array Json := #[]
      for item in items do
        match evalRequest item with
        | .ok res => out := out.push res
        | .error msg =>
            IO.eprintln msg
            return 1
      emitJsonLine (Json.arr out)
      return 0
  | .ok j =>
      match evalRequest j with
      | .ok res =>
          emitJsonLine res
          return 0
      | .error msg =>
          IO.eprintln msg
          return 1

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut buf : String := ""
  let mut streaming : Bool := false
  while true do
    let line ← stdin.getLine
    if line.isEmpty then
      break
    if !buf.isEmpty then
      buf := buf ++ line
    else
      let trimmed := line.trimAscii.toString
      if trimmed.isEmpty then
        continue
      match Json.parse trimmed with
      | .ok (.obj kvs) =>
          streaming := true
          match evalRequest (.obj kvs) with
          | .ok res => emitJsonLine res
          | .error msg =>
              IO.eprintln msg
              return 1
      | _ =>
          if streaming then
            IO.eprintln s!"Failed to parse JSONL line: {trimmed}"
            return 1
          buf := line
  if !buf.isEmpty then
    return ← processBatchPayload buf
  return 0
