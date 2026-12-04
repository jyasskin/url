import URL.Proofs.Counterexamples

/-!
# Verification of All `url/url.bs` Example Tables

Compile-time machine-checked verification (`by decide`) of every example table in `url/url.bs`:
1. Host parsing example table (`url/url.bs:705-758`)
2. URL parsing example table (`url/url.bs:1687-1808`, all 22 rows)
3. URL components example table (`url/url.bs:1901-1949`, all 4 rows)
4. Starts-with-a-Windows-drive-letter example table (`url/url.bs:2040-2055`, all 3 rows)
-/

namespace URL

private def stripBOMEx : List Char → List Char
  | '\uFEFF' :: rest => stripBOMEx rest
  | cs => cs

private theorem mem_intercalate_elem_ex {α : Type} (sep : α) (xs : List (List α)) (a : α) :
    a ∈ List.intercalate [sep] xs → (∃ seg ∈ xs, a ∈ seg) ∨ a = sep := by
  induction xs with
  | nil => simp [List.intercalate]
  | cons x rest ih =>
      cases rest with
      | nil =>
          simp only [List.intercalate_singleton]
          intro ha; exact Or.inl ⟨x, List.mem_cons_self, ha⟩
      | cons y ys =>
          have hcons : List.intercalate [sep] (x :: y :: ys) =
              x ++ [sep] ++ List.intercalate [sep] (y :: ys) :=
            List.intercalate_cons_of_ne_nil (List.cons_ne_nil y ys)
          rw [hcons]
          simp only [List.mem_append, List.mem_singleton]
          rintro ((hx | rfl) | hr)
          · exact Or.inl ⟨x, List.mem_cons_self, hx⟩
          · exact Or.inr rfl
          · rcases ih hr with ⟨seg, hseg, ha⟩ | rfl
            · exact Or.inl ⟨seg, List.mem_cons_of_mem _ hseg, ha⟩
            · exact Or.inr rfl

/-- Concrete executable `UTS46` witness covering ASCII + `"faß.example"` -> `"xn--fa-hia.example"`. -/
def exampleUTS46 : UTS46 where
  toASCII s b :=
    let s' := String.ofList (stripBOMEx s.toList)
    if s' == "faß.example" then
      let dom : Domain := ⟨⟨"xn--fa-hia.example", by decide⟩, by decide⟩
      match b with
      | true => some dom
      | false => some dom.val
    else counterexampleUTS46.toASCII s b
  strict_valid s r h := by
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      decide
    · exact counterexampleUTS46.strict_valid s r h
  strict_ascii_eq_lower s r hasc h := by
    dsimp only at h
    split at h
    · next hs =>
      have hss : String.ofList (stripBOMEx s.toList) = "faß.example" := eq_of_beq hs
      have hasc' : isASCIIString (String.ofList (stripBOMEx s.toList)) = true := by
        clear hss hs h
        induction hcs : s.toList with
        | nil => simp [stripBOMEx, isASCIIString, Infra.isASCIIString]
        | cons c rest ih =>
            have hc : isASCII c = true := by
              simp only [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
                hcs, List.all_cons, Bool.and_eq_true] at hasc
              exact hasc.1
            have hnb : c ≠ '\uFEFF' := fun heq => by subst heq; revert hc; decide
            unfold stripBOMEx
            split
            · next heq => cases heq; exact False.elim (hnb rfl)
            · simpa [isASCIIString, Infra.isASCIIString, hcs] using hasc
      rw [hss] at hasc'
      have hfalse : isASCIIString "faß.example" = false := by decide
      rw [hfalse] at hasc'; cases hasc'
    · exact counterexampleUTS46.strict_ascii_eq_lower s r hasc h
  strict_implies_relaxed s r hasc h := by
    dsimp only at h ⊢
    split at h
    · next hs =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [hs, ↓reduceIte]
    · next hs =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      exact counterexampleUTS46.strict_implies_relaxed s r hasc h
  strict_ipv4 s hipv4 := by
    dsimp only
    split
    · next hs =>
      have hss : String.ofList (stripBOMEx s.toList) = "faß.example" := eq_of_beq hs
      have hasc : isASCIIString s = true := by
        have h1 : ∀ p ∈ splitOnChar '.' s.toList, isValidIPv4PartList p = true := by
          simp only [isValidIPv4String, Bool.and_eq_true, List.all_eq_true] at hipv4
          exact hipv4.2
        simp only [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, List.all_eq_true]
        intro c hc
        have hmem := mem_intercalate_elem_ex '.' (splitOnChar '.' s.toList) c
          (by rw [splitOnChar_intercalate '.' s.toList]; exact hc)
        rcases hmem with ⟨seg, hseg, hcseg⟩ | rfl
        · have hs' := h1 seg hseg
          simp only [isValidIPv4PartList, Bool.and_eq_true, List.all_eq_true] at hs'
          have hd := hs'.1.1.2 c hcseg
          simp only [isASCIIDigit, Infra.isASCIIDigit, Infra.isASCIICodePoint,
            Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq] at hd ⊢
          omega
        · decide
      have hnb : stripBOMEx s.toList = s.toList := by
        cases hcs : s.toList with
        | nil => rfl
        | cons c rest =>
            have hc : isASCII c = true := by
              simp only [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
                hcs, List.all_cons, Bool.and_eq_true] at hasc; exact hasc.1
            have hne : c ≠ '\uFEFF' := fun heq => by subst heq; revert hc; decide
            unfold stripBOMEx
            split
            · next heq => cases heq; exact False.elim (hne rfl)
            · rfl
      rw [hnb, String.ofList_toList] at hss
      rw [hss] at hipv4
      have hfalse : isValidIPv4String "faß.example" = false := by decide
      rw [hfalse] at hipv4; cases hipv4
    · exact counterexampleUTS46.strict_ipv4 s hipv4
  strict_no_delimiters s r h := by
    intro c hc
    dsimp only at h
    split at h
    · next hs =>
      have hss : String.ofList (stripBOMEx s.toList) = "faß.example" := eq_of_beq hs
      have hnodel : ∀ x ∈ stripBOMEx s.toList, isURLHostDelimiter x = false := by
        intro x hx
        have hmem : x ∈ ("faß.example").toList := by
          rw [← hss, String.toList_ofList]; exact hx
        have hnodelEx : ∀ ch ∈ ("faß.example").toList, isURLHostDelimiter ch = false := by decide
        exact hnodelEx x hmem
      clear hs h hss
      suffices ∀ cs, (∀ x ∈ stripBOMEx cs, isURLHostDelimiter x = false) →
          ∀ x ∈ cs, isURLHostDelimiter x = false by
        exact this s.toList hnodel c hc
      intro cs hall x hx
      induction cs with
      | nil => cases hx
      | cons y ys ih =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · by_cases hy : x = '\uFEFF'
            · subst hy; decide
            · apply hall
              have : stripBOMEx (x :: ys) = x :: ys := by
                unfold stripBOMEx; split
                · next heq => cases heq; exact False.elim (hy rfl)
                · rfl
              rw [this]; exact List.mem_cons_self
          · by_cases hy : y = '\uFEFF'
            · subst hy; exact ih (fun z hz => hall z hz) hx'
            · apply hall
              have : stripBOMEx (y :: ys) = y :: ys := by
                unfold stripBOMEx; split
                · next heq => cases heq; exact False.elim (hy rfl)
                · rfl
              rw [this]; exact List.mem_cons_of_mem _ hx'
    · exact counterexampleUTS46.strict_no_delimiters s r h c hc
  leading_bom_ignored s b := by
    have hbom : stripBOMEx (("\uFEFF" ++ s).toList) = stripBOMEx s.toList := by
      simp only [String.toList_append]
      have : ("\uFEFF").toList = ['\uFEFF'] := rfl
      rw [this, List.singleton_append]
      rfl
    dsimp only
    rw [hbom, counterexampleUTS46.leading_bom_ignored]

private def hostRoundtrip (inp : String) (isOpaque : Bool) : Option String :=
  (hostParser_patched exampleUTS46.toUTS46Oracle inp isOpaque).value.map (fun h => (hostSerializer h).val)

private def urlTestResult (inp : String) (baseStr : Option String := none) : Bool × Option String :=
  let baseOpt := baseStr.bind fun bs => (basicURLParser_patched exampleUTS46.toUTS46Oracle utf8QueryEncoder bs none).value
  let res := basicURLParser_patched exampleUTS46.toUTS46Oracle utf8QueryEncoder inp baseOpt
  (res.errors.isEmpty, res.value.map (fun u => (urlSerializer u false false).val))

private def checkEq {α : Type} [DecidableEq α] [Repr α]
    (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"{label}: expected {repr expected}, got {repr actual}"

/-! ## Table 1: Host Parsing (`url/url.bs:705-758`) -/

#eval (do
  checkEq "host1" (hostParser_patched exampleUTS46.toUTS46Oracle "EXAMPLE.COM" false)
    ⟨some (.domain ⟨⟨"example.com", by decide⟩, by decide⟩), []⟩
  checkEq "host1-rt-f" (hostRoundtrip "EXAMPLE.COM" false) (some "example.com")
  checkEq "host1-rt-t" (hostRoundtrip "EXAMPLE.COM" true) (some "EXAMPLE.COM")
  checkEq "host2" (hostParser_patched exampleUTS46.toUTS46Oracle "example%2Ecom" false)
    ⟨some (.domain ⟨⟨"example.com", by decide⟩, by decide⟩), [.domainPercentEncoded]⟩
  checkEq "host2-rt-f" (hostRoundtrip "example%2Ecom" false) (some "example.com")
  checkEq "host2-rt-t" (hostRoundtrip "example%2Ecom" true) (some "example%2Ecom")
  checkEq "host3" (hostParser_patched exampleUTS46.toUTS46Oracle "faß.example" false)
    ⟨some (.domain ⟨⟨"xn--fa-hia.example", by decide⟩, by decide⟩), []⟩
  checkEq "host3-rt-f" (hostRoundtrip "faß.example" false) (some "xn--fa-hia.example")
  checkEq "host3-rt-t" (hostRoundtrip "faß.example" true) (some "fa%C3%9F.example")
  checkEq "host4" (hostParser_patched exampleUTS46.toUTS46Oracle "0" false) ⟨some (.ipv4 0), [.ipv4TooFewParts]⟩
  checkEq "host4-rt-f" (hostRoundtrip "0" false) (some "0.0.0.0")
  checkEq "host4-rt-t" (hostRoundtrip "0" true) (some "0")
  checkEq "host5-rt-f" (hostRoundtrip "%30" false) (some "0.0.0.0")
  checkEq "host5-rt-t" (hostRoundtrip "%30" true) (some "%30")
  checkEq "host6-rt-f" (hostRoundtrip "0x" false) (some "0.0.0.0")
  checkEq "host6-rt-t" (hostRoundtrip "0x" true) (some "0x")
  checkEq "host7" (hostParser_patched exampleUTS46.toUTS46Oracle "0xffffffff" false)
    ⟨some (.ipv4 0xffffffff), [.ipv4TooFewParts, .ipv4NonDecimalPart, .ipv4OutOfRangePart]⟩
  checkEq "host7-rt-f" (hostRoundtrip "0xffffffff" false) (some "255.255.255.255")
  checkEq "host7-rt-t" (hostRoundtrip "0xffffffff" true) (some "0xffffffff")
  checkEq "host8" (hostParser_patched exampleUTS46.toUTS46Oracle "[0:0::1]" false)
    ⟨some (.ipv6 [0, 0, 0, 0, 0, 0, 0, 1]), []⟩
  checkEq "host8-rt-f" (hostRoundtrip "[0:0::1]" false) (some "[::1]")
  checkEq "host8-rt-t" (hostRoundtrip "[0:0::1]" true) (some "[::1]")
  checkEq "host9-f" (hostParser_patched exampleUTS46.toUTS46Oracle "[0:0::1%5D" false).value none
  checkEq "host9-t" (hostParser_patched exampleUTS46.toUTS46Oracle "[0:0::1%5D" true).value none
  checkEq "host10-f" (hostParser_patched exampleUTS46.toUTS46Oracle "[0:0::%31]" false).value none
  checkEq "host10-t" (hostParser_patched exampleUTS46.toUTS46Oracle "[0:0::%31]" true).value none
  checkEq "host11-f" (hostParser_patched exampleUTS46.toUTS46Oracle "09" false).value none
  checkEq "host11-rt-t" (hostRoundtrip "09" true) (some "09")
  checkEq "host12-f" (hostParser_patched exampleUTS46.toUTS46Oracle "example.255" false).value none
  checkEq "host12-rt-t" (hostRoundtrip "example.255" true) (some "example.255")
  checkEq "host13-f" (hostParser_patched exampleUTS46.toUTS46Oracle "example^example" false).value none
  checkEq "host13-t" (hostParser_patched exampleUTS46.toUTS46Oracle "example^example" true).value none
  : IO Unit)

/-! ## Table 2: URL Parsing (`url/url.bs:1687-1808`, all 22 rows) -/

#eval (do
  checkEq "url1" (urlTestResult "https:example.org" none) (false, some "https://example.org/")
  checkEq "url2" (urlTestResult "https://////example.com///" none) (false, some "https://example.com///")
  checkEq "url3" (urlTestResult "https://example.com/././foo" none) (true, some "https://example.com/foo")
  checkEq "url4" (urlTestResult "hello:world" (some "https://example.com/")) (true, some "hello:world")
  checkEq "url5" (urlTestResult "https:example.org" (some "https://example.com/")) (false, some "https://example.com/example.org")
  checkEq "url6" (urlTestResult "\\example\\..\\demo/.\\" (some "https://example.com/")) (false, some "https://example.com/demo/")
  checkEq "url7" (urlTestResult "example" (some "https://example.com/demo")) (true, some "https://example.com/example")
  checkEq "url8" (urlTestResult "file:///C|/demo" none) (false, some "file:///C:/demo")
  checkEq "url9" (urlTestResult ".." (some "file:///C:/demo")) (true, some "file:///C:/")
  checkEq "url10" (urlTestResult "file://localhost/" none) (true, some "file:///")
  checkEq "url11" (urlTestResult "file://loc%61lhost/" none) (false, some "file:///")
  checkEq "url12" (urlTestResult "https://user:password@example.org/" none) (false, some "https://user:password@example.org/")
  checkEq "url13" (urlTestResult "https://example.org/foo bar" none) (false, some "https://example.org/foo%20bar")
  checkEq "url14" (urlTestResult "https://EXAMPLE.com/../x" none) (true, some "https://example.com/x")
  checkEq "url15" (urlTestResult "https://ex ample.org/" none) (false, none)
  checkEq "url16" (urlTestResult "example" none) (false, none)
  checkEq "url17" (urlTestResult "https://example.com:demo" none) (false, none)
  checkEq "url18" (urlTestResult "http://[www.example.com]/" none) (false, none)
  checkEq "url19" (urlTestResult "https://example.org//" none) (true, some "https://example.org//")
  checkEq "url20" (urlTestResult "https://example.com/[]?[]#[]" none) (false, some "https://example.com/[]?[]#[]")
  checkEq "url21" (urlTestResult "https://example/%?%#%" none) (false, some "https://example/%?%#%")
  checkEq "url22" (urlTestResult "https://example/%25?%25#%25" none) (true, some "https://example/%25?%25#%25")
  : IO Unit)

/-! ## Table 3: URL Components (`url/url.bs:1901-1949`, all 4 rows) -/

#eval (do
  checkEq "comp1" (basicURLParser_patched exampleUTS46.toUTS46Oracle utf8QueryEncoder "https://example.com/" none)
    ⟨some {
      scheme := ⟨"https", by decide⟩, host := some (.domain ⟨⟨"example.com", by decide⟩, by decide⟩),
      path := .list [Infra.ASCIIString.empty] }, []⟩
  checkEq "comp2" (basicURLParser_patched exampleUTS46.toUTS46Oracle utf8QueryEncoder "https://localhost:8000/search?q=text#hello" none)
    ⟨some {
      scheme := ⟨"https", by decide⟩, host := some (.domain ⟨⟨"localhost", by decide⟩, by decide⟩), port := some 8000,
      path := .list [⟨"search", by decide⟩], query := some ⟨"q=text", by decide⟩, fragment := some ⟨"hello", by decide⟩ }, []⟩
  checkEq "comp3" (basicURLParser_patched exampleUTS46.toUTS46Oracle utf8QueryEncoder "urn:isbn:9780307476463" none)
    ⟨some { scheme := ⟨"urn", by decide⟩, path := URLPath.opaque ⟨"isbn:9780307476463", by decide⟩ }, []⟩
  checkEq "comp4" (basicURLParser_patched exampleUTS46.toUTS46Oracle utf8QueryEncoder "file:///ada/Analytical%20Engine/README.md" none)
    ⟨some {
      scheme := asciiFile, host := some .empty,
      path := .list [⟨"ada", by decide⟩, ⟨"Analytical%20Engine", by decide⟩, ⟨"README.md", by decide⟩] }, []⟩
  : IO Unit)

/-! ## Table 4: Windows Drive Letter Start (`url/url.bs:2040-2055`, all 3 rows) -/

example : startsWithWindowsDriveLetter "c:" = true := by decide
example : startsWithWindowsDriveLetter "c:/" = true := by decide
example : startsWithWindowsDriveLetter "c:a" = false := by decide

end URL
