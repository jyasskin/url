import URL.Types
import URL.Infra
import URL.Spec.Generated
import URL.UTS46
import Std.Data.HashMap

open URL

/-! ## Minimal Pure-Lean JSON Parser & Printer for WPT Differential CLI -/

private inductive JVal where
  | null
  | bool (b : Bool)
  | str (s : String)
  | arr (xs : Array JVal)
  | obj (fs : Array (String × JVal))

private def hexValChar (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHex4 : List Char → Option (Nat × List Char)
  | c1 :: c2 :: c3 :: c4 :: rest => do
      let d1 ← hexValChar c1
      let d2 ← hexValChar c2
      let d3 ← hexValChar c3
      let d4 ← hexValChar c4
      pure (d1 * 4096 + d2 * 256 + d3 * 16 + d4, rest)
  | _ => none

private partial def parseJStringAux : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | '"' :: rest, acc => some (String.ofList acc.reverse, rest)
  | '\\' :: 'n' :: rest, acc => parseJStringAux rest ('\n' :: acc)
  | '\\' :: 'r' :: rest, acc => parseJStringAux rest ('\r' :: acc)
  | '\\' :: 't' :: rest, acc => parseJStringAux rest ('\t' :: acc)
  | '\\' :: 'b' :: rest, acc => parseJStringAux rest ('\x08' :: acc)
  | '\\' :: 'f' :: rest, acc => parseJStringAux rest ('\x0C' :: acc)
  | '\\' :: '"' :: rest, acc => parseJStringAux rest ('"' :: acc)
  | '\\' :: '\\' :: rest, acc => parseJStringAux rest ('\\' :: acc)
  | '\\' :: '/' :: rest, acc => parseJStringAux rest ('/' :: acc)
  | '\\' :: 'u' :: rest, acc => do
      let (u1, rest1) ← parseHex4 rest
      if 0xD800 ≤ u1 && u1 ≤ 0xDBFF then
        match rest1 with
        | '\\' :: 'u' :: rest2 =>
            match parseHex4 rest2 with
            | some (u2, rest3) =>
                if 0xDC00 ≤ u2 && u2 ≤ 0xDFFF then
                  let cp := 0x10000 + ((u1 - 0xD800) <<< 10) + (u2 - 0xDC00)
                  parseJStringAux rest3 (Char.ofNat cp :: acc)
                else
                  parseJStringAux rest1 (Char.ofNat 0xFFFD :: acc)
            | none => none
        | _ => parseJStringAux rest1 (Char.ofNat 0xFFFD :: acc)
      else if 0xDC00 ≤ u1 && u1 ≤ 0xDFFF then
        parseJStringAux rest1 (Char.ofNat 0xFFFD :: acc)
      else
        parseJStringAux rest1 (Char.ofNat u1 :: acc)
  | '\\' :: _ :: _, _ => none
  | c :: rest, acc => parseJStringAux rest (c :: acc)

private def skipWS : List Char → List Char
  | ' ' :: rest | '\n' :: rest | '\r' :: rest | '\t' :: rest => skipWS rest
  | cs => cs

private def skipNumChars : List Char → List Char
  | c :: rest =>
      if ('0' ≤ c && c ≤ '9') || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E' then
        skipNumChars rest
      else c :: rest
  | [] => []

mutual
  private partial def parseJVal : List Char → Option (JVal × List Char)
    | cs =>
        match skipWS cs with
        | '"' :: rest => do
            let (s, rest') ← parseJStringAux rest []
            pure (.str s, rest')
        | '[' :: rest => parseJArr (skipWS rest) #[]
        | '{' :: rest => parseJObj (skipWS rest) #[]
        | 'n' :: 'u' :: 'l' :: 'l' :: rest => pure (.null, rest)
        | 't' :: 'r' :: 'u' :: 'e' :: rest => pure (.bool true, rest)
        | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => pure (.bool false, rest)
        | c :: rest =>
            if ('0' ≤ c && c ≤ '9') || c == '-' then
              pure (.null, skipNumChars rest)
            else none
        | [] => none

  private partial def parseJArr (cs : List Char) (acc : Array JVal) : Option (JVal × List Char) :=
    match cs with
    | ']' :: rest => some (.arr acc, rest)
    | _ => do
        let (v, rest1) ← parseJVal cs
        match skipWS rest1 with
        | ',' :: rest2 => parseJArr (skipWS rest2) (acc.push v)
        | ']' :: rest2 => pure (.arr (acc.push v), rest2)
        | _ => none

  private partial def parseJObj (cs : List Char) (acc : Array (String × JVal)) : Option (JVal × List Char) :=
    match cs with
    | '}' :: rest => some (.obj acc, rest)
    | '"' :: rest => do
        let (k, rest1) ← parseJStringAux rest []
        match skipWS rest1 with
        | ':' :: rest2 => do
            let (v, rest3) ← parseJVal rest2
            match skipWS rest3 with
            | ',' :: rest4 => parseJObj (skipWS rest4) (acc.push (k, v))
            | '}' :: rest4 => pure (.obj (acc.push (k, v)), rest4)
            | _ => none
        | _ => none
    | _ => none
end

private def hexDigitUpper (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('A'.toNat + (n - 10))

private def jsonEscapeString (s : String) : String :=
  let rec go : List Char → List Char → String
    | [], acc => String.ofList ('"' :: acc).reverse
    | c :: rest, acc =>
        let n := c.toNat
        if c == '"' then go rest ('"' :: '\\' :: acc)
        else if c == '\\' then go rest ('\\' :: '\\' :: acc)
        else if c == '\n' then go rest ('n' :: '\\' :: acc)
        else if c == '\r' then go rest ('r' :: '\\' :: acc)
        else if c == '\t' then go rest ('t' :: '\\' :: acc)
        else if n == 0x08 then go rest ('b' :: '\\' :: acc)
        else if n == 0x0C then go rest ('f' :: '\\' :: acc)
        else if n < 0x20 then
          let h1 := hexDigitUpper (n / 16)
          let h2 := hexDigitUpper (n % 16)
          go rest (h2 :: h1 :: '0' :: '0' :: 'u' :: '\\' :: acc)
        else
          go rest (c :: acc)
  go s.toList ['"']

private partial def renderJVal : JVal → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .str s => jsonEscapeString s
  | .arr xs => "[" ++ String.intercalate "," (xs.toList.map renderJVal) ++ "]"
  | .obj fs =>
      let pairs := fs.toList.map fun (k, v) => jsonEscapeString k ++ ":" ++ renderJVal v
      "{" ++ String.intercalate "," pairs ++ "}"

/-! ## Request Handling -/

private def jObjFind? (fs : Array (String × JVal)) (key : String) : Option JVal :=
  fs.findSome? fun (k, v) => if k == key then some v else none

private def buildToASCII (toAsciiVal? : Option JVal) : ToASCIIFn :=
  let tbl : Std.HashMap String (Option String × Option String) :=
    match toAsciiVal? with
    | some (.obj fs) =>
        fs.foldl (init := Std.HashMap.emptyWithCapacity fs.size) fun m (k, v) =>
          match v with
          | .obj entry =>
              let s := match jObjFind? entry "strict" with
                | some (.str sv) => some sv
                | _ => none
              let r := match jObjFind? entry "relaxed" with
                | some (.str rv) => some rv
                | _ => none
              m.insert k (s, r)
          | _ => m
    | _ => Std.HashMap.emptyWithCapacity 0
  fun domain beStrict =>
    match tbl[domain]? with
    | some (s, r) => if beStrict then s else r
    | none => none

private def getterHost (u : URLRecord) : String :=
  match u.host with
  | none => ""
  | some h =>
      match u.port with
      | none => hostSerializer h
      | some p => hostSerializer h ++ ":" ++ natToDec p.toNat

private def getterHostname (u : URLRecord) : String :=
  match u.host with
  | none => ""
  | some h => hostSerializer h

private def getterPort (u : URLRecord) : String :=
  match u.port with
  | none => ""
  | some p => natToDec p.toNat

private def getterSearch (u : URLRecord) : String :=
  match u.query with
  | none => ""
  | some "" => ""
  | some q => "?" ++ q

private def getterHash (u : URLRecord) : String :=
  match u.fragment with
  | none => ""
  | some "" => ""
  | some f => "#" ++ f

private def urlRecordToJVal (u : URLRecord) (errs : List ValidationError) : JVal :=
  .obj #[
    ("failure", .bool false),
    ("errors", .arr (errs.toArray.map (fun e => .str e.toSpecName))),
    ("href", .str (urlSerializer u)),
    ("protocol", .str (u.scheme ++ ":")),
    ("username", .str u.username),
    ("password", .str u.password),
    ("host", .str (getterHost u)),
    ("hostname", .str (getterHostname u)),
    ("port", .str (getterPort u)),
    ("pathname", .str (urlPathSerializer u.path)),
    ("search", .str (getterSearch u)),
    ("hash", .str (getterHash u))
  ]

private def failureToJVal (errs : List ValidationError) : JVal :=
  .obj #[
    ("failure", .bool true),
    ("errors", .arr (errs.toArray.map (fun e => .str e.toSpecName)))
  ]

private def handleRequest : JVal → JVal
  | .obj fs =>
      let input := match jObjFind? fs "input" with
        | some (.str s) => s
        | _ => ""
      let toASCII := buildToASCII (jObjFind? fs "toAscii")
      match jObjFind? fs "setter" with
      | some (.str setter) =>
          let newVal := match jObjFind? fs "newValue" with
            | some (.str s) => s
            | _ => ""
          let baseRes := basicURLParser toASCII utf8QueryEncoder input none
          match baseRes.value with
          | none => failureToJVal baseRes.errors
          | some u =>
              match applyURLSetter toASCII utf8QueryEncoder u setter newVal with
              | none => failureToJVal baseRes.errors
              | some u' => urlRecordToJVal u' baseRes.errors
      | _ =>
          let baseOpt : Option URLRecord :=
            match jObjFind? fs "base" with
            | some (.str baseStr) => (basicURLParser toASCII utf8QueryEncoder baseStr none).value
            | _ => none
          let hasInvalidBase :=
            match jObjFind? fs "base" with
            | some (.str _) => baseOpt.isNone
            | _ => false
          if hasInvalidBase then
            failureToJVal []
          else
            let res := basicURLParser toASCII utf8QueryEncoder input baseOpt
            match res.value with
            | none => failureToJVal res.errors
            | some u => urlRecordToJVal u res.errors
  | _ => failureToJVal []

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  match parseJVal input.toList with
  | some (.arr reqs, rest) =>
      if !(skipWS rest).isEmpty then
        IO.eprintln "Trailing tokens in JSON input"
        return 1
      let outs := reqs.map handleRequest
      IO.println (renderJVal (.arr outs))
      return 0
  | _ =>
      IO.eprintln "Failed to parse JSON request array"
      return 1
