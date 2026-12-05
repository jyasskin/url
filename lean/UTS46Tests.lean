import Lean.Data.Json
import UTS46.Spec

/-!
# Executable Differential Test Harness for Pure-Lean `UTS46.toASCII`

Tests `UTS46.toASCII` directly against:
1. All 6,394 non-surrogate test cases in Unicode 18.0.0 `unicode/18.0.0/idna/IdnaTestV2.txt`
   (both strict and relaxed modes).
2. All 87 test cases in WPT `testdata/toascii.json`.
-/

open Lean

private def hexVal (c : Char) : Option Nat :=
  let n := c.toNat
  if 0x30 ≤ n && n ≤ 0x39 then some (n - 0x30)
  else if 0x41 ≤ n && n ≤ 0x46 then some (n - 0x41 + 10)
  else if 0x61 ≤ n && n ≤ 0x66 then some (n - 0x61 + 10)
  else none

private def parseHexAux (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
      match hexVal c with
      | none => none
      | some d => parseHexAux (acc * 16 + d) cs

private theorem length_dropWhile_le {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      simp only [List.dropWhile]
      split
      · exact Nat.le_trans (length_dropWhile_le p xs) (Nat.le_succ _)
      · exact Nat.le_refl _

private def unescapeAux (cs : List Char) : List Char × Bool :=
  match cs with
  | [] => ([], false)
  | '\\' :: 'u' :: h1 :: h2 :: h3 :: h4 :: rest =>
      match parseHexAux 0 [h1, h2, h3, h4] with
      | some cp =>
          let (tail, hasSurr) := unescapeAux rest
          if 0xD800 ≤ cp && cp ≤ 0xDFFF then
            (Char.ofNat 0xFFFD :: tail, true)
          else
            (Char.ofNat cp :: tail, hasSurr)
      | none =>
          let (tail, hasSurr) := unescapeAux ('u' :: h1 :: h2 :: h3 :: h4 :: rest)
          ('\\' :: tail, hasSurr)
  | '\\' :: 'x' :: '{' :: rest =>
      let hexDigits := rest.takeWhile (· != '}')
      let after := (rest.dropWhile (· != '}')).drop 1
      match parseHexAux 0 hexDigits with
      | some cp =>
          have _hlt : (rest.dropWhile (· != '}')).length - 1 < rest.length + 1 + 1 + 1 := by
            have h2 : (rest.dropWhile (· != '}')).length ≤ rest.length :=
              length_dropWhile_le _ _
            omega
          let (tail, hasSurr) := unescapeAux after
          if 0xD800 ≤ cp && cp ≤ 0xDFFF then
            (Char.ofNat 0xFFFD :: tail, true)
          else
            (Char.ofNat cp :: tail, hasSurr)
      | none =>
          let (tail, hasSurr) := unescapeAux ('x' :: '{' :: rest)
          ('\\' :: tail, hasSurr)
  | c :: rest =>
      let (tail, hasSurr) := unescapeAux rest
      (c :: tail, hasSurr)
termination_by cs.length

private def unescapeField (s : String) : String × Bool :=
  if s == "\"\"" then ("", false)
  else
    let (cs, hasSurr) := unescapeAux s.toList
    (String.ofList cs, hasSurr)

private def stripComment (line : String) : String :=
  match line.splitOn "#" with
  | [] => ""
  | first :: _ => first.trimAscii.toString

private def parseStatusList (s : String) : List String :=
  let t := s.trimAscii.toString
  if t.isEmpty || t == "[]" then []
  else
    let inner := String.ofList ((t.toList.drop 1).dropLast)
    (inner.splitOn ",").filterMap fun tok =>
      let tr := tok.trimAscii.toString
      if tr.isEmpty then none else some tr

private def relaxedIgnored : List String := ["A4_1", "A4_2", "V2", "V3", "U1"]

private def testIdnaTestV2 (path : System.FilePath) : IO Nat := do
  let content ← IO.FS.readFile path
  let mut checked : Nat := 0
  let mut strictMis : Nat := 0
  let mut relaxedMis : Nat := 0
  let mut lineNo : Nat := 0
  for rawLine in content.splitOn "\n" do
    lineNo := lineNo + 1
    let code := stripComment rawLine
    if code.isEmpty then
      continue
    let cols := (code.splitOn ";").map (fun c => c.trimAscii.toString)
    if cols.length < 5 then
      continue
    let c0 := cols[0]!
    let c1 := cols[1]!
    let c2 := cols[2]!
    let c3 := cols[3]!
    let c4 := cols[4]!
    let (src, hasSurr) := unescapeField c0
    if hasSurr then
      continue
    let toU := if c1.isEmpty then src else (unescapeField c1).1
    let stU := parseStatusList c2
    let toAN := if c3.isEmpty then toU else (unescapeField c3).1
    let stAN := if c4.isEmpty then stU else parseStatusList c4
    checked := checked + 1

    let strictErrs := stAN.filter (fun e => !e.startsWith "X")
    let relaxedErrs := strictErrs.filter (fun e => !relaxedIgnored.contains e)

    let expStrict : Option String := if strictErrs.isEmpty then some toAN else none
    let gotStrict := UTS46.toASCII src true
    if gotStrict != expStrict then
      if strictMis < 10 then
        IO.eprintln s!"IdnaTestV2 STRICT mismatch at L{lineNo}: src={repr src}, errs={repr strictErrs}, exp={repr expStrict}, got={repr gotStrict}"
      strictMis := strictMis + 1

    let expRelaxed : Option String := if relaxedErrs.isEmpty then some toAN else none
    let gotRelaxed := UTS46.toASCII src false
    if gotRelaxed != expRelaxed then
      if relaxedMis < 10 then
        IO.eprintln s!"IdnaTestV2 RELAXED mismatch at L{lineNo}: src={repr src}, errs={repr relaxedErrs}, exp={repr expRelaxed}, got={repr gotRelaxed}"
      relaxedMis := relaxedMis + 1

  IO.println s!"[UTS46] IdnaTestV2.txt (Unicode 18.0.0): checked={checked}, strict_mismatches={strictMis}, relaxed_mismatches={relaxedMis}"
  if strictMis > 0 || relaxedMis > 0 then
    throw <| IO.userError s!"IdnaTestV2 failed: strict={strictMis}, relaxed={relaxedMis}"
  return checked

private def isForbiddenDomainCPTest (c : Char) : Bool :=
  let n := c.toNat
  n ≤ 0x1F || n == 0x20 || n == 0x23 || n == 0x25 || n == 0x2F || n == 0x3A ||
  n == 0x3C || n == 0x3E || n == 0x3F || n == 0x40 || n == 0x5B || n == 0x5C ||
  n == 0x5D || n == 0x5E || n == 0x7C || n == 0x7F

-- Mirrors WHATWG URL `domain parser` (beStrict = false) step 5:
-- ASCII domains are ASCII-lowercased directly for web compatibility rather than
-- running `UTS46.toASCII domain false`.
private def whatwgDomainRelaxed (domain : String) : Option String :=
  let res? :=
    if Infra.isASCIIString domain then some (Infra.asciiLowercase domain)
    else UTS46.toASCII domain false
  match res? with
  | none => none
  | some r =>
      if r == "" || r.toList.any isForbiddenDomainCPTest then none
      else some r

private def testToAsciiJson (path : System.FilePath) : IO Nat := do
  let content ← IO.FS.readFile path
  let j ← match Json.parse content with
    | .ok v => pure v
    | .error e => throw <| IO.userError s!"Failed to parse {path}: {e}"
  let items ← match j with
    | .arr arr => pure arr
    | _ => throw <| IO.userError s!"Expected JSON array in {path}"
  let mut checked : Nat := 0
  let mut mismatches : Nat := 0
  let mut idx : Nat := 0
  for item in items do
    idx := idx + 1
    match item with
    | .obj _ =>
        let inp ← match item.getObjValAs? String "input" with
          | .ok s => pure s
          | .error e => throw <| IO.userError s!"toascii.json[{idx}] missing input: {e}"
        let exp : Option String ← match item.getObjVal? "output" with
          | .ok .null => pure none
          | .ok (.str s) => pure (some s)
          | _ => throw <| IO.userError s!"toascii.json[{idx}] unexpected output"
        checked := checked + 1
        let got := whatwgDomainRelaxed inp
        if got != exp then
          if mismatches < 10 then
            IO.eprintln s!"toascii.json mismatch at idx={idx}: inp={repr inp}, exp={repr exp}, got={repr got}"
          mismatches := mismatches + 1
    | _ => continue
  IO.println s!"[UTS46] toascii.json: checked={checked}, mismatches={mismatches}"
  if mismatches > 0 then
    throw <| IO.userError s!"toascii.json failed: mismatches={mismatches}"
  return checked

def main (args : List String) : IO UInt32 := do
  let (idnaPath, toasciiPath) ← match args with
    | [p1, p2] => pure (System.FilePath.mk p1, System.FilePath.mk p2)
    | _ =>
        throw <| IO.userError "Usage: uts46_tests <path/to/IdnaTestV2.txt> <path/to/toascii.json>"
  let n1 ← testIdnaTestV2 idnaPath
  let n2 ← testToAsciiJson toasciiPath
  if n1 != 6394 then
    throw <| IO.userError s!"Expected 6394 IdnaTestV2 cases, got {n1}"
  if n2 != 87 then
    throw <| IO.userError s!"Expected 87 toascii.json cases, got {n2}"
  IO.println "ALL UTS #46 DIFFERENTIAL TESTS PASSED (6394/6394 IdnaTestV2 strict+relaxed, 87/87 toascii.json)."
  return 0
