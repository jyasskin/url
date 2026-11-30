import Lean.Data.Json
import Std.Data.HashMap
import URL

open Lean
open URL

private def stripLeadingBOM : List Char → List Char
  | '\uFEFF' :: cs => stripLeadingBOM cs
  | cs => cs

private theorem isASCII_ne_bom {c : Char} (h : isASCII c = true) : c ≠ '\uFEFF' := by
  intro he
  subst he
  revert h; decide

private theorem stripLeadingBOM_ascii {cs : List Char} (h : cs.all isASCII = true) :
    stripLeadingBOM cs = cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
      have hc : isASCII c = true := by
        simp only [List.all_cons, Bool.and_eq_true] at h
        exact h.1
      by_cases hb : c = '\uFEFF'
      · exact False.elim (isASCII_ne_bom hc hb)
      · unfold stripLeadingBOM
        split
        · next heq => exact False.elim (hb (List.cons.inj heq).1)
        · rfl

private theorem stripLeadingBOM_no_delim {cs : List Char}
    (h : ∀ c ∈ stripLeadingBOM cs, isURLHostDelimiter c = false) :
    ∀ c ∈ cs, isURLHostDelimiter c = false := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons x xs ih =>
      intro c hc
      simp only [List.mem_cons] at hc
      by_cases hx : x = '\uFEFF'
      · subst hx
        rcases hc with rfl | hxs
        · rfl
        · exact ih h c hxs
      · have hsb : stripLeadingBOM (x :: xs) = x :: xs := by
          unfold stripLeadingBOM
          split
          · next heq => exact False.elim (hx (List.cons.inj heq).1)
          · rfl
        rw [hsb] at h
        rcases hc with rfl | hxs
        · exact h _ List.mem_cons_self
        · exact h _ (List.mem_cons_of_mem _ hxs)

private theorem mem_intercalate_elem {sep : Char} {segs : List (List Char)} {c : Char}
    (hc : c ∈ List.intercalate [sep] segs) :
    c = sep ∨ ∃ seg ∈ segs, c ∈ seg := by
  induction segs with
  | nil => cases hc
  | cons s xs ih =>
      cases xs with
      | nil =>
          simp [List.intercalate] at hc
          exact Or.inr ⟨s, List.mem_cons_self, hc⟩
      | cons y ys =>
          simp only [List.intercalate_cons_cons, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rcases hc with (hs | rfl) | htail
          · exact Or.inr ⟨s, List.mem_cons_self, hs⟩
          · exact Or.inl rfl
          · rcases ih htail with rfl | ⟨seg, hseg, hcm⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨seg, List.mem_cons_of_mem _ hseg, hcm⟩

private theorem ipv4CharProps {c : Char} (hc : isASCIIDigit c = true ∨ c = '.') :
    isASCII c = true ∧ isForbiddenDomainCP c = false ∧ isURLHostDelimiter c = false ∧ asciiLowerChar c = c := by
  rcases hc with hd | rfl
  · have hr : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 := by
      simpa [isASCIIDigit, Bool.and_eq_true, decide_eq_true_eq] using hd
    have hnot : ∀ (a : Char), (a.toNat < 0x30 ∨ 0x39 < a.toNat) → (c == a) = false := fun a ha =>
      beq_false_of_ne (fun he => by rw [he] at hr; omega)
    have ha : isASCII c = true := by simp only [isASCII, decide_eq_true_eq]; omega
    have hforb : isForbiddenDomainCP c = false := by
      simp [isForbiddenDomainCP, isForbiddenHostCP, isC0Control,
        show ¬(c.toNat ≤ 0x1F) from by omega,
        show ¬(c.toNat = 0x7F) from by omega,
        hnot '\x00' (by decide), hnot '\t' (by decide), hnot '\n' (by decide), hnot '\r' (by decide),
        hnot ' ' (by decide), hnot '#' (by decide), hnot '/' (by decide), hnot ':' (by decide),
        hnot '<' (by decide), hnot '>' (by decide), hnot '?' (by decide), hnot '@' (by decide),
        hnot '[' (by decide), hnot '\\' (by decide), hnot ']' (by decide), hnot '^' (by decide),
        hnot '|' (by decide), hnot '%' (by decide)]
    have hdel : isURLHostDelimiter c = false := by
      simp [isURLHostDelimiter, isC0Control,
        show ¬(c.toNat ≤ 0x1F) from by omega,
        show ¬(c.toNat = 0x7F) from by omega,
        hnot ' ' (by decide), hnot '#' (by decide), hnot '/' (by decide), hnot ':' (by decide),
        hnot '?' (by decide), hnot '@' (by decide), hnot '[' (by decide), hnot '\\' (by decide),
        hnot ']' (by decide), hnot '%' (by decide)]
    have hlow : asciiLowerChar c = c := by
      simp [asciiLowerChar, isASCIIUpperAlpha, show ¬(0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) from by omega]
    exact ⟨ha, hforb, hdel, hlow⟩
  · decide

private theorem isValidIPv4String_props {s : String} (h : isValidIPv4String s = true) :
    s ≠ "" ∧ isASCIIString s = true ∧
    (∀ c ∈ s.toList, isForbiddenDomainCP c = false) ∧
    (∀ c ∈ s.toList, isURLHostDelimiter c = false) ∧
    asciiLowercase s = s := by
  unfold isValidIPv4String at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨hlen, hall⟩
  have hne : s ≠ "" := by
    intro he
    subst he
    simp [splitOnChar] at hlen
  have hchars : ∀ c ∈ s.toList, isASCIIDigit c = true ∨ c = '.' := by
    intro c hc
    have hmem : c ∈ List.intercalate ['.'] (splitOnChar '.' s.toList) := by
      rwa [splitOnChar_intercalate '.' s.toList]
    rcases mem_intercalate_elem hmem with rfl | ⟨seg, hseg, hc_seg⟩
    · exact Or.inr rfl
    · have hp := hall seg hseg
      simp only [isValidIPv4PartList, Bool.and_eq_true, List.all_eq_true] at hp
      exact Or.inl (hp.1.1.2 c hc_seg)
  have hascii : isASCIIString s = true := by
    simp only [isASCIIString, List.all_eq_true]
    intro c hc
    exact (ipv4CharProps (hchars c hc)).1
  have hforb : ∀ c ∈ s.toList, isForbiddenDomainCP c = false := fun c hc =>
    (ipv4CharProps (hchars c hc)).2.1
  have hdel : ∀ c ∈ s.toList, isURLHostDelimiter c = false := fun c hc =>
    (ipv4CharProps (hchars c hc)).2.2.1
  have hlow : asciiLowercase s = s := by
    unfold asciiLowercase
    apply String.ext
    rw [String.toList_ofList]
    have hmap : ∀ cs : List Char, (∀ c ∈ cs, isASCIIDigit c = true ∨ c = '.') → cs.map asciiLowerChar = cs := by
      intro cs hcs
      induction cs with
      | nil => rfl
      | cons c rest ih =>
          simp only [List.map_cons]
          rw [(ipv4CharProps (hcs c List.mem_cons_self)).2.2.2,
            ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))]
    exact hmap s.toList hchars
  exact ⟨hne, hascii, hforb, hdel, hlow⟩

private def checkedStrictAux (raw : String → Bool → Option String) (cs : List Char) : Option String :=
  let s := String.ofList cs
  if isValidIPv4String s then
    some s
  else
    match raw s true with
    | none => none
    | some r =>
        if (r != "" && isASCIIString r && r.toList.all (fun c => !isForbiddenDomainCP c) &&
            cs.all (fun c => !isURLHostDelimiter c) &&
            (!isASCIIString s || r == asciiLowercase s)) then
          some r
        else
          none

private def checkedToASCIIAux (raw : String → Bool → Option String) (cs : List Char) (beStrict : Bool) : Option String :=
  let strictRes := checkedStrictAux raw cs
  if beStrict then
    strictRes
  else
    match strictRes with
    | some r => some r
    | none => raw (String.ofList cs) false

private theorem checkedToASCIIAux_strict_valid (raw : String → Bool → Option String)
    (cs : List Char) {r : String} (h : checkedToASCIIAux raw cs true = some r) :
    r ≠ "" ∧ isASCIIString r = true ∧ (∀ c ∈ r.toList, isForbiddenDomainCP c = false) ∧
    (∀ c ∈ cs, isURLHostDelimiter c = false) ∧
    (isASCIIString (String.ofList cs) = true → r = asciiLowercase (String.ofList cs)) := by
  simp only [checkedToASCIIAux, ↓reduceIte, checkedStrictAux] at h
  split at h
  · next hipv4 =>
    cases h
    have hp := isValidIPv4String_props hipv4
    refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, fun _ => hp.2.2.2.2.symm⟩
    intro c hc
    exact hp.2.2.2.1 c (by simpa using hc)
  · cases hraw : raw (String.ofList cs) true with
    | none => simp [hraw] at h
    | some r0 =>
        rw [hraw] at h
        dsimp only at h
        split at h
        · next hchk =>
          cases h
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            bne_iff_ne, beq_iff_eq, List.all_eq_true] at hchk
          rcases hchk with ⟨⟨⟨⟨hne, hascii⟩, hforb⟩, hdel⟩, hlow⟩
          refine ⟨hne, hascii, hforb, hdel, fun has => ?_⟩
          rcases hlow with hna | heq
          · simp [has] at hna
          · exact heq
        · cases h

private def mkCheckedUTS46 (raw : String → Bool → Option String) : UTS46 where
  toASCII s beStrict := checkedToASCIIAux raw (stripLeadingBOM s.toList) beStrict
  strict_valid s r h := by
    have hv := checkedToASCIIAux_strict_valid raw (stripLeadingBOM s.toList) h
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  strict_ascii_eq_lower s r hs h := by
    have hv := checkedToASCIIAux_strict_valid raw (stripLeadingBOM s.toList) h
    have has : (s.toList).all isASCII = true := hs
    have hsb : stripLeadingBOM s.toList = s.toList := stripLeadingBOM_ascii has
    have hs' : isASCIIString (String.ofList (stripLeadingBOM s.toList)) = true := by
      simpa [hsb] using hs
    simpa [hsb] using hv.2.2.2.2 hs'
  strict_implies_relaxed s r _ h := by
    unfold checkedToASCIIAux at h ⊢
    simp only [↓reduceIte] at h
    simp only [Bool.false_eq_true, ↓reduceIte, h]
  strict_ipv4 s hipv4 := by
    have hp := isValidIPv4String_props hipv4
    have has : s.toList.all isASCII = true := hp.2.1
    have hsb : stripLeadingBOM s.toList = s.toList := stripLeadingBOM_ascii has
    simp only [checkedToASCIIAux, ↓reduceIte, checkedStrictAux, hsb, String.ofList_toList, hipv4]
  strict_no_delimiters s r h := by
    have hv := checkedToASCIIAux_strict_valid raw (stripLeadingBOM s.toList) h
    exact stripLeadingBOM_no_delim hv.2.2.2.1
  leading_bom_ignored s b := by
    simp only [String.toList_append, show ("\uFEFF" : String).toList = ['\uFEFF'] from rfl,
      List.singleton_append]
    rfl

private abbrev ToAsciiTable := Std.HashMap String (Option String × Option String)

private def jsonOptStr : Json → Option String
  | .str s => some s
  | _ => none

private def parseToAsciiTable (j : Json) : ToAsciiTable :=
  match j.getObj? with
  | .error _ => {}
  | .ok kvs =>
      kvs.foldl (init := {}) fun tbl k v =>
        let entry : Option String × Option String :=
          match v with
          | .obj _ =>
              let st := match v.getObjVal? "strict" with | .ok x => jsonOptStr x | .error _ => none
              let rx := match v.getObjVal? "relaxed" with | .ok x => jsonOptStr x | .error _ => none
              (st, rx)
          | .str s => (some s, some s)
          | _ => (none, none)
        let kNorm := String.ofList (stripLeadingBOM k.toList)
        let tbl' := if k != kNorm && !tbl.contains kNorm then tbl.insert kNorm entry else tbl
        tbl'.insert k entry

private def tableRawToASCII (tbl : ToAsciiTable) (s : String) (beStrict : Bool) : Option String :=
  match tbl[s]? with
  | some entry => if beStrict then entry.1 else entry.2
  | none =>
      if s != "" && isASCIIString s && s.toList.all (fun c => !isForbiddenDomainCP c && !isURLHostDelimiter c) then
        some (asciiLowercase s)
      else
        none

private def serializeHostPort (u : URLRecord) : String × String × String :=
  let hostname := match u.host with | none => "" | some h => hostSerializer h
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
        | some "" => ""
        | some q => "?" ++ q
      let hash := match u.fragment with
        | none => ""
        | some "" => ""
        | some f => "#" ++ f
      Json.mkObj [
        ("failure", Json.bool false),
        ("href", Json.str (urlSerializer u)),
        ("protocol", Json.str (u.scheme ++ ":")),
        ("username", Json.str u.username),
        ("password", Json.str u.password),
        ("host", Json.str host),
        ("hostname", Json.str hostname),
        ("port", Json.str port),
        ("pathname", Json.str (urlPathSerializer u)),
        ("search", Json.str search),
        ("hash", Json.str hash),
        ("errors", errsJson)
      ]

private def evalRequest (req : Json) : Except String Json := do
  let input ← req.getObjValAs? String "input"
  let tbl : ToAsciiTable :=
    match req.getObjVal? "toAscii" with
    | .ok tj => parseToAsciiTable tj
    | .error _ => {}
  let uts := mkCheckedUTS46 (tableRawToASCII tbl)
  let base? : Option URLRecord ←
    match req.getObjVal? "base" with
    | .error _ => pure none
    | .ok .null => pure none
    | .ok bj =>
        let bStr ← bj.getStr?
        let bRes := basicURLParserWithSpec hostParser_patched uts utf8QueryEncoder utf8QueryEncoder bStr none
        match bRes.value with
        | some bRec => pure (some bRec)
        | none =>
            let errNames := bRes.errors.map (·.toSpecName)
            throw s!"Invalid base URL '{bStr}': {String.intercalate ", " errNames}"
  let setter? : Option String ←
    match req.getObjVal? "setter" with
    | .error _ => pure none
    | .ok .null => pure none
    | .ok sj => some <$> sj.getStr?
  match setter? with
  | none =>
      let res := basicURLParserWithSpec hostParser_patched uts utf8QueryEncoder utf8QueryEncoder input base?
      pure (outcomeToJson res)
  | some setter =>
      let newValue ← req.getObjValAs? String "newValue"
      let validSetters : List String :=
        ["protocol", "username", "password", "host", "hostname",
         "port", "pathname", "search", "hash", "href"]
      if !validSetters.contains setter then
        throw s!"Unknown URL setter '{setter}'"
      let initRes := basicURLParserWithSpec hostParser_patched uts utf8QueryEncoder utf8QueryEncoder input base?
      match initRes.value with
      | none =>
          let errNames := initRes.errors.map (·.toSpecName)
          throw s!"Invalid input URL '{input}': {String.intercalate ", " errNames}"
      | some u0 =>
          match applyURLSetterSpec uts utf8QueryEncoder utf8QueryEncoder setter newValue u0 with
          | .ok (res, errs) => pure (outcomeToJson ⟨some res, errs⟩)
          | .error errs => pure (outcomeToJson ⟨none, errs⟩)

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
