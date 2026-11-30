import URL.Spec.Serializer
import URL.Proofs.Equiv

/-!
# Verified UTS #46 Table Adapter & WHATWG Specification Example Tables

1. Provides `mkCheckedUTS46`: wraps any executable `raw : String → Bool → Option String` function
   with structural checks (`stripLeadingBOM`, valid IPv4 bypass, URL host delimiter / forbidden
   domain code point / ASCII lowercase guards) so all 6 `UTS46` axioms hold unconditionally.
2. Instantiates `examplesUTS46 : UTS46` for all examples in `url/url.bs`.
3. Machine-checks every row of all four specification example tables:
   - `example-host-parsing` (`url.bs` lines 705–758, 13 rows)
   - `example-url-parsing` (`url.bs` lines 1687–1808, 22 rows)
   - `example-url-components` (`url.bs` lines 1901–1949, 4 rows)
   - `example-start-with-a-windows-drive-letter` (`url.bs` lines 2040–2055, 3 rows)
-/

namespace URL

/-! ## Checked `UTS46` Adapter for Concrete & CLI Execution -/

/-- Strip any leading BOM characters (`U+FEFF`) from a character list. -/
def stripLeadingBOMChars : List Char → List Char
  | '\uFEFF' :: rest => stripLeadingBOMChars rest
  | cs => cs

/-- Strip leading BOM (`U+FEFF`) characters from a string. -/
def stripLeadingBOM (s : String) : String :=
  String.ofList (stripLeadingBOMChars s.toList)

private theorem stripLeadingBOM_bom (s : String) :
    stripLeadingBOM ("\uFEFF" ++ s) = stripLeadingBOM s := by
  unfold stripLeadingBOM
  have h1 : ("\uFEFF" ++ s).toList = '\uFEFF' :: s.toList := by
    rw [String.toList_append, show ("\uFEFF" : String).toList = ['\uFEFF'] from rfl]
    rfl
  rw [h1]
  rfl

private theorem stripLeadingBOM_of_isAsciiString {s : String} (h : isAsciiString s = true) :
    stripLeadingBOM s = s := by
  unfold stripLeadingBOM
  have hno : ∀ cs : List Char, cs.all isAsciiChar = true → stripLeadingBOMChars cs = cs := by
    intro cs hcs
    cases cs with
    | nil => rfl
    | cons c tl =>
      simp only [List.all_cons, Bool.and_eq_true] at hcs
      have hne : c ≠ '\uFEFF' := by
        intro heq; subst heq
        exact absurd hcs.1 (by decide)
      cases hb : c == '\uFEFF' with
      | true => exact absurd (beq_iff_eq.mp hb) hne
      | false =>
        have hce : stripLeadingBOMChars (c :: tl) = c :: tl := by
          unfold stripLeadingBOMChars
          split <;> simp_all
        exact hce
  unfold isAsciiString at h
  rw [hno s.toList h, String.ofList_toList]

private theorem isURLHostDelimiter_of_stripLeadingBOM {s : String}
    (h : ∀ c ∈ (stripLeadingBOM s).toList, isURLHostDelimiter c = false) :
    ∀ c ∈ s.toList, isURLHostDelimiter c = false := by
  have hbom : ∀ cs : List Char,
      (∀ c ∈ stripLeadingBOMChars cs, isURLHostDelimiter c = false) →
      ∀ c ∈ cs, isURLHostDelimiter c = false := by
    intro cs hsub
    induction cs with
    | nil => intro c hc; contradiction
    | cons x tl ih =>
      by_cases hx : x = '\uFEFF'
      · subst hx
        have htl : stripLeadingBOMChars ('\uFEFF' :: tl) = stripLeadingBOMChars tl := rfl
        rw [htl] at hsub
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hmem
        · decide
        · exact ih hsub c hmem
      · have heq : stripLeadingBOMChars (x :: tl) = x :: tl := by
          unfold stripLeadingBOMChars
          split <;> simp_all
        rw [heq] at hsub
        exact hsub
  unfold stripLeadingBOM at h
  rw [String.toList_ofList] at h
  exact hbom s.toList h

private theorem isDigit_or_dot_char_props {c : Char} (h : isAsciiDigit c = true ∨ c = '.') :
    isForbiddenDomainCodePoint c = false ∧
    isURLHostDelimiter c = false ∧
    asciiLowerChar c = c := by
  rcases h with hd | rfl
  · have hle : c.toNat ≤ 127 := by
      have ha := isAsciiChar_of_isAsciiDigit hd
      simp only [isAsciiChar, decide_eq_true_eq] at ha
      exact ha
    have htbl : (List.range 128).all (fun n =>
        let ch := Char.ofNat n
        !isAsciiDigit ch ||
          (!isForbiddenDomainCodePoint ch && !isURLHostDelimiter ch && asciiLowerChar ch == ch)) = true := by
      decide
    have ht := List.all_eq_true.mp htbl c.toNat (List.mem_range.mpr (Nat.lt_succ_of_le hle))
    have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
    rw [hch] at ht
    simp only [hd, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  · refine ⟨by decide, by decide, by decide⟩

private theorem isValidIPv4String_checkedProps {s : String} (h : IsValidIPv4String s) :
    s ≠ "" ∧ isAsciiString s = true ∧
    (∀ c ∈ s.toList, isForbiddenDomainCodePoint c = false) ∧
    (∀ c ∈ s.toList, isURLHostDelimiter c = false) ∧
    asciiLowercase s = s := by
  have hne := (isValidIPv4String_props h).1
  have hascii := isValidIPv4String_isAscii h
  have hchar := isValidIPv4String_all_digits_or_dot h
  have hforb : ∀ c ∈ s.toList, isForbiddenDomainCodePoint c = false :=
    fun c hc => (isDigit_or_dot_char_props (hchar c hc)).1
  have hdel : ∀ c ∈ s.toList, isURLHostDelimiter c = false :=
    fun c hc => (isDigit_or_dot_char_props (hchar c hc)).2.1
  have hlow : asciiLowercase s = s := by
    apply String.toList_inj.mp
    unfold asciiLowercase
    rw [String.toList_ofList]
    have hmap : ∀ cs : List Char,
        (∀ c ∈ cs, isAsciiDigit c = true ∨ c = '.') → cs.map asciiLowerChar = cs := by
      intro cs hcs
      induction cs with
      | nil => rfl
      | cons c tl ih =>
        have hc := (isDigit_or_dot_char_props (hcs c (List.mem_cons_self))).2.2
        rw [List.map_cons, hc, ih (fun x hx => hcs x (List.mem_cons_of_mem c hx))]
    exact hmap s.toList hchar
  exact ⟨hne, hascii, hforb, hdel, hlow⟩

/-- Guarded strict `ToASCII` check enforcing all non-BOM axioms by construction. -/
def checkedStrictToASCII (raw : String → Bool → Option String) (s' : String) : Option String :=
  if isValidIPv4String s' then some s'
  else if s'.toList.any isURLHostDelimiter then none
  else
    match raw s' true with
    | none => none
    | some r =>
      if r != "" && isAsciiString r && !r.toList.any isForbiddenDomainCodePoint &&
         (!isAsciiString s' || r == asciiLowercase s') then
        some r
      else
        none

/-- Guarded `ToASCII` dispatched after stripping leading `U+FEFF`. -/
def checkedToASCIIAux (raw : String → Bool → Option String) (s' : String) (beStrict : Bool) :
    Option String :=
  if beStrict then
    checkedStrictToASCII raw s'
  else
    match checkedStrictToASCII raw s' with
    | some r => some r
    | none => raw s' false

private theorem checkedStrictToASCII_ok_props {raw : String → Bool → Option String}
    {s' r : String} (h : checkedStrictToASCII raw s' = some r) :
    (r ≠ "" ∧ isAsciiString r = true ∧ ∀ c ∈ r.toList, isForbiddenDomainCodePoint c = false) ∧
    (isAsciiString s' = true → r = asciiLowercase s') ∧
    (∀ c ∈ s'.toList, isURLHostDelimiter c = false) := by
  unfold checkedStrictToASCII at h
  by_cases hv4 : isValidIPv4String s' = true
  · simp only [hv4, ↓reduceIte, Option.some.injEq] at h
    subst h
    obtain ⟨hne, hasc, hforb, hdel, hlow⟩ := isValidIPv4String_checkedProps hv4
    exact ⟨⟨hne, hasc, hforb⟩, fun _ => hlow.symm, hdel⟩
  · have hv4f : isValidIPv4String s' = false := Bool.eq_false_iff.mpr hv4
    simp only [hv4f, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hdel : s'.toList.any isURLHostDelimiter = true
    · simp [hdel] at h
    · have hdelf : s'.toList.any isURLHostDelimiter = false := Bool.eq_false_iff.mpr hdel
      have hdel_all : ∀ c ∈ s'.toList, isURLHostDelimiter c = false := by
        rw [List.any_eq_false] at hdelf
        intro c hc
        exact Bool.eq_false_iff.mpr (hdelf c hc)
      simp only [hdelf, Bool.false_eq_true, ↓reduceIte] at h
      cases hraw : raw s' true with
      | none => simp [hraw] at h
      | some cand =>
        simp only [hraw] at h
        split at h
        · rename_i hchk
          injection h with hr
          subst hr
          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_true,
            beq_iff_eq] at hchk
          have hforb : ∀ c ∈ cand.toList, isForbiddenDomainCodePoint c = false := by
            have hf := hchk.1.2
            rw [List.any_eq_false] at hf
            intro c hc
            exact Bool.eq_false_iff.mpr (hf c hc)
          refine ⟨⟨hchk.1.1.1, hchk.1.1.2, hforb⟩, ?_, hdel_all⟩
          intro hascii
          rcases hchk.2 with hna | hlow
          · simp [hascii] at hna
          · exact hlow
        · contradiction

/-- Wrap any executable `raw : String → Bool → Option String` into a kernel-verified `UTS46`. -/
def mkCheckedUTS46 (raw : String → Bool → Option String) : UTS46 where
  toASCII s beStrict := checkedToASCIIAux raw (stripLeadingBOM s) beStrict
  strict_valid := by
    intro s r h
    simp only [checkedToASCIIAux, ↓reduceIte] at h
    exact (checkedStrictToASCII_ok_props h).1
  strict_ascii_eq_lower := by
    intro s r hascii h
    have hs' : stripLeadingBOM s = s := stripLeadingBOM_of_isAsciiString hascii
    simp only [checkedToASCIIAux, ↓reduceIte, hs'] at h
    exact (checkedStrictToASCII_ok_props h).2.1 hascii
  strict_implies_relaxed := by
    intro s r _ h
    simp only [checkedToASCIIAux, ↓reduceIte, Bool.false_eq_true] at h ⊢
    rw [h]
  strict_ipv4 := by
    intro s hv4
    have hs' : stripLeadingBOM s = s := stripLeadingBOM_of_isAsciiString (isValidIPv4String_isAscii hv4)
    have hv4b : isValidIPv4String s = true := hv4
    simp only [checkedToASCIIAux, ↓reduceIte, checkedStrictToASCII, hs', hv4b]
  strict_no_delimiters := by
    intro s r h
    simp only [checkedToASCIIAux, ↓reduceIte] at h
    exact isURLHostDelimiter_of_stripLeadingBOM (checkedStrictToASCII_ok_props h).2.2
  leading_bom_ignored := by
    intro s b
    simp only [stripLeadingBOM_bom]

/-! ## Executable `UTS46` Oracle for `url.bs` Examples -/

/-- Exact `ToASCII` behavior covering all domains in the four `url/url.bs` example tables. -/
def examplesToASCII (s : String) (_beStrict : Bool) : Option String :=
  if s == "faß.example" then some "xn--fa-hia.example"
  else if s == "" || !isAsciiString s then none
  else if s.toList.any isForbiddenDomainCodePoint then none
  else some (asciiLowercase s)

/-- Verified `UTS46` instance for specification example tables. -/
def examplesUTS46 : UTS46 :=
  mkCheckedUTS46 examplesToASCII

/-! ## 1. `example-start-with-a-windows-drive-letter` (`url.bs` lines 2040-2055) -/

theorem example_windows_drive_c_colon :
    startsWithWindowsDriveLetter "c:" = true := by
  decide

theorem example_windows_drive_c_colon_slash :
    startsWithWindowsDriveLetter "c:/" = true := by
  decide

theorem example_windows_drive_c_colon_a :
    startsWithWindowsDriveLetter "c:a" = false := by
  decide

/-! ## 2. `example-host-parsing` (`url.bs` lines 705-758) -/

private def checkHostRow (inp : String) (isOpaque : Bool) (expected : Option Host)
    (expectedErrsEmpty : Bool) (expectedStr : Option String) : Bool :=
  match hostParser_patched examplesUTS46 inp isOpaque with
  | .error _ => expected.isNone && expectedStr.isNone
  | .ok (h, errs) =>
    (expected == some h) &&
    (errs.isEmpty == expectedErrsEmpty) &&
    (expectedStr == some (hostSerializer h))

private def hostParsingChecks : List (String × Bool) :=
  [ ("EXAMPLE.COM (false)", checkHostRow "EXAMPLE.COM" false (some (.domain "example.com")) true (some "example.com"))
  , ("EXAMPLE.COM (true)", checkHostRow "EXAMPLE.COM" true (some (.opaque "EXAMPLE.COM")) true (some "EXAMPLE.COM"))
  , ("example%2Ecom (false)", checkHostRow "example%2Ecom" false (some (.domain "example.com")) false (some "example.com"))
  , ("example%2Ecom (true)", checkHostRow "example%2Ecom" true (some (.opaque "example%2Ecom")) true (some "example%2Ecom"))
  , ("faß.example (false)", checkHostRow "faß.example" false (some (.domain "xn--fa-hia.example")) true (some "xn--fa-hia.example"))
  , ("faß.example (true)", checkHostRow "faß.example" true (some (.opaque "fa%C3%9F.example")) true (some "fa%C3%9F.example"))
  , ("0 (false)", checkHostRow "0" false (some (.ipv4 0)) false (some "0.0.0.0"))
  , ("0 (true)", checkHostRow "0" true (some (.opaque "0")) true (some "0"))
  , ("%30 (false)", checkHostRow "%30" false (some (.ipv4 0)) false (some "0.0.0.0"))
  , ("%30 (true)", checkHostRow "%30" true (some (.opaque "%30")) true (some "%30"))
  , ("0x (false)", checkHostRow "0x" false (some (.ipv4 0)) false (some "0.0.0.0"))
  , ("0x (true)", checkHostRow "0x" true (some (.opaque "0x")) true (some "0x"))
  , ("0xffffffff (false)", checkHostRow "0xffffffff" false (some (.ipv4 4294967295)) false (some "255.255.255.255"))
  , ("0xffffffff (true)", checkHostRow "0xffffffff" true (some (.opaque "0xffffffff")) true (some "0xffffffff"))
  , ("[0:0::1] (false)", checkHostRow "[0:0::1]" false (some (.ipv6 [0,0,0,0,0,0,0,1])) true (some "[::1]"))
  , ("[0:0::1] (true)", checkHostRow "[0:0::1]" true (some (.ipv6 [0,0,0,0,0,0,0,1])) true (some "[::1]"))
  , ("[0:0::1%5D (false)", checkHostRow "[0:0::1%5D" false none false none)
  , ("[0:0::1%5D (true)", checkHostRow "[0:0::1%5D" true none false none)
  , ("[0:0::%31] (false)", checkHostRow "[0:0::%31]" false none false none)
  , ("[0:0::%31] (true)", checkHostRow "[0:0::%31]" true none false none)
  , ("09 (false)", checkHostRow "09" false none false none)
  , ("09 (true)", checkHostRow "09" true (some (.opaque "09")) true (some "09"))
  , ("example.255 (false)", checkHostRow "example.255" false none false none)
  , ("example.255 (true)", checkHostRow "example.255" true (some (.opaque "example.255")) true (some "example.255"))
  , ("example^example (false)", checkHostRow "example^example" false none false none)
  , ("example^example (true)", checkHostRow "example^example" true none false none)
  ]

#eval (do
  for (label, ok) in hostParsingChecks do
    if !ok then
      throw (IO.userError s!"example-host-parsing mismatch at: {label}") : IO Unit)

/-! ## 3. `example-url-parsing` (`url.bs` lines 1687-1808) -/

private def parseWithOptionalBase (inp : String) (baseStr? : Option String) :
    Except String (Option (URLRecord × Bool)) :=
  match baseStr? with
  | none =>
    match basicURLParser_patched examplesUTS46 utf8QueryEncoder inp none with
    | .error _ => .ok none
    | .ok (url, errs) => .ok (some (url, errs.isEmpty))
  | some baseStr =>
    match basicURLParser_patched examplesUTS46 utf8QueryEncoder baseStr none with
    | .error _ => .error s!"Base failed to parse: {baseStr}"
    | .ok (base, _) =>
      match basicURLParser_patched examplesUTS46 utf8QueryEncoder inp (some base) with
      | .error _ => .ok none
      | .ok (url, errs) => .ok (some (url, errs.isEmpty))

private def checkURLRow (inp : String) (baseStr? : Option String) (expectedValid : Bool)
    (expectedOut : Option String) : Bool :=
  match parseWithOptionalBase inp baseStr? with
  | .error _ => false
  | .ok none => !expectedValid && expectedOut.isNone
  | .ok (some (u, isValid)) =>
    (isValid == expectedValid) && (expectedOut == some (urlSerializer u))

private def urlParsingChecks : List (String × Bool) :=
  [ ("1: https:example.org", checkURLRow "https:example.org" none false (some "https://example.org/"))
  , ("2: https://////example.com///", checkURLRow "https://////example.com///" none false (some "https://example.com///"))
  , ("3: https://example.com/././foo", checkURLRow "https://example.com/././foo" none true (some "https://example.com/foo"))
  , ("4: hello:world", checkURLRow "hello:world" (some "https://example.com/") true (some "hello:world"))
  , ("5: https:example.org + base", checkURLRow "https:example.org" (some "https://example.com/") false (some "https://example.com/example.org"))
  , ("6: \\example\\..\\demo/.\\", checkURLRow "\\example\\..\\demo/.\\" (some "https://example.com/") false (some "https://example.com/demo/"))
  , ("7: example + base", checkURLRow "example" (some "https://example.com/demo") true (some "https://example.com/example"))
  , ("8: file:///C|/demo", checkURLRow "file:///C|/demo" none false (some "file:///C:/demo"))
  , ("9: .. + file base", checkURLRow ".." (some "file:///C:/demo") true (some "file:///C:/"))
  , ("10: file://localhost/", checkURLRow "file://localhost/" none true (some "file:///"))
  , ("11: file://loc%61lhost/", checkURLRow "file://loc%61lhost/" none false (some "file:///"))
  , ("12: user:password", checkURLRow "https://user:password@example.org/" none false (some "https://user:password@example.org/"))
  , ("13: foo bar", checkURLRow "https://example.org/foo bar" none false (some "https://example.org/foo%20bar"))
  , ("14: EXAMPLE.com/../x", checkURLRow "https://EXAMPLE.com/../x" none true (some "https://example.com/x"))
  , ("15: ex ample.org", checkURLRow "https://ex ample.org/" none false none)
  , ("16: example (no base)", checkURLRow "example" none false none)
  , ("17: port demo", checkURLRow "https://example.com:demo" none false none)
  , ("18: http://[www.example.com]/", checkURLRow "http://[www.example.com]/" none false none)
  , ("19: https://example.org//", checkURLRow "https://example.org//" none true (some "https://example.org//"))
  , ("20: /[]?[]#[]", checkURLRow "https://example.com/[]?[]#[]" none false (some "https://example.com/[]?[]#[]"))
  , ("21: /%?%#%", checkURLRow "https://example/%?%#%" none false (some "https://example/%?%#%"))
  , ("22: /%25?%25#%25", checkURLRow "https://example/%25?%25#%25" none true (some "https://example/%25?%25#%25"))
  ]

#eval (do
  for (label, ok) in urlParsingChecks do
    if !ok then
      throw (IO.userError s!"example-url-parsing mismatch at: {label}") : IO Unit)

/-! ## 4. `example-url-components` (`url.bs` lines 1901-1949) -/

private def checkComponents (inp : String) (expected : URLRecord) : Bool :=
  match basicURLParser_patched examplesUTS46 utf8QueryEncoder inp none with
  | .ok (u, []) => u == expected
  | _ => false

private def urlComponentsChecks : List (String × Bool) :=
  [ ( "https://example.com/"
    , checkComponents "https://example.com/"
        { scheme := "https", host := some (.domain "example.com"), path := .segments [""] } )
  , ( "https://localhost:8000/search?q=text#hello"
    , checkComponents "https://localhost:8000/search?q=text#hello"
        { scheme := "https", host := some (.domain "localhost"), port := some 8000
          path := .segments ["search"], query := some "q=text", fragment := some "hello" } )
  , ( "urn:isbn:9780307476463"
    , checkComponents "urn:isbn:9780307476463"
        { scheme := "urn", path := .opaque "isbn:9780307476463" } )
  , ( "file:///ada/Analytical%20Engine/README.md"
    , checkComponents "file:///ada/Analytical%20Engine/README.md"
        { scheme := "file", host := some .empty
          path := .segments ["ada", "Analytical%20Engine", "README.md"] } )
  ]

#eval (do
  for (label, ok) in urlComponentsChecks do
    if !ok then
      throw (IO.userError s!"example-url-components mismatch at: {label}") : IO Unit)

end URL
