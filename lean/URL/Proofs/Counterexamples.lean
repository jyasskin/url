module

public import URL.Proofs.Equiv
public import URL.Proofs.Serializer

/-!
# Counterexamples Against Unmodified `url/url.bs`

Machine-checked counterexamples and BOM-decoding verification against unmodified `url/url.bs`:
1. BOM-prefixed IPv4 domain (`"\uFEFF1.2.3.4"` and `"https://\uFEFF1.2.3.4/"`): under the
   spec-accurate compiled `Encoding.utf8DecodeWithoutBOM` (`encoding.bs:1101-1111`, which
   preserves a leading `0xEF 0xBB 0xBF` BOM rather than stripping it), `domain` remains
   `"\uFEFF1.2.3.4"`, so BOTH `hostParser_unmodified` (checking `isASCIIString domain`) and
   `hostParser_patched` (checking `isASCIIString input`) record `.ipv4NonASCIIInput` while no
   `#host-writing` / `#url-writing` derivation exists.
2. Unmodified `#url-writing` missing `base ≠ null` guard (`url/url.bs:2107-2133`): `""`, `"#frag"`,
   and `"/a"` satisfy `ValidURLDerivation_unmodified uts.toUTS46Oracle none`, yet `basicURLParser_unmodified` fails
   with `.missingSchemeNonRelativeURL` (and patched `ValidURLDerivation uts.toUTS46Oracle none` rejects them).
3. Empty opaque host (`""` with `isOpaque = true`): `hostParser` returns `some .empty` with zero
   validation errors, whereas `ValidOpaqueHostDerivation` requires non-empty (`1*`) opaque hosts.
4. `#url-representation` missing `file` non-empty path invariant: `{ scheme := "file",
   host := some .empty, path := .list [] }` satisfies `URLInvariant`, yet violates
   `BaseURLInvariant` and `file slash state`'s `base.path[0]` assumption (`url/url.bs:2858`).
-/

namespace URL.Proofs

open URL

@[expose] public section

private theorem mem_intercalate_elem {α : Type} (sep : α) (xs : List (List α)) (a : α) :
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

def stripLeadingBOM : List Char → List Char
  | '\uFEFF' :: rest => stripLeadingBOM rest
  | cs => cs

private theorem isASCII_ne_bom {c : Char} (h : isASCII c = true) : c ≠ '\uFEFF' := by
  intro heq; subst heq; revert h; decide

private theorem stripLeadingBOM_ascii {cs : List Char} (h : cs.all isASCII = true) :
    stripLeadingBOM cs = cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      have hnb : c ≠ '\uFEFF' := isASCII_ne_bom h.1
      unfold stripLeadingBOM
      split
      · next heq => cases heq; exact False.elim (hnb rfl)
      · rfl

private theorem isValidIPv4PartList_chars {cs : List Char} (h : isValidIPv4PartList cs = true) :
    ∀ c ∈ cs, isASCII c = true ∧ isForbiddenDomainCP c = false ∧ isURLHostDelimiter c = false ∧
      asciiLowerChar c = c := by
  simp only [isValidIPv4PartList, Bool.and_eq_true, List.all_eq_true] at h
  intro c hc
  have hd : isASCIIDigit c = true := h.1.1.2 c hc
  have hlt : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 := by
    simpa [isASCIIDigit, Infra.isASCIIDigit, Bool.and_eq_true, decide_eq_true_eq] using hd
  have h1 : isASCII c = true := by
    simp only [isASCII, Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
      Bool.and_eq_true, decide_eq_true_eq]; omega
  have htable : ∀ k : Nat, k < 10 →
      let ch := Char.ofNat (0x30 + k)
      isForbiddenDomainCP ch = false ∧ isURLHostDelimiter ch = false ∧ asciiLowerChar ch = ch := by
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
    | _ + 10 => omega
  have hce : Char.ofNat (0x30 + (c.toNat - 0x30)) = c := Char.toNat_inj.mp (by
    rw [char_ofNat_toNat_lt (Or.inl (by omega))]; omega)
  have hp := htable (c.toNat - 0x30) (by omega)
  rw [hce] at hp
  exact ⟨h1, hp⟩

private theorem isValidIPv4String_props {s : String} (h : isValidIPv4String s = true) :
    s ≠ "" ∧ isASCIIString s = true ∧
      (∀ c ∈ s.toList, isForbiddenDomainCP c = false ∧ isURLHostDelimiter c = false) ∧
      asciiLowercase s = s := by
  simp only [isValidIPv4String, Bool.and_eq_true, List.all_eq_true] at h
  have hlen : (splitOnChar '.' s.toList).length = 4 := eq_of_beq h.1
  have hne : s ≠ "" := by
    intro heq; subst heq; revert hlen; decide
  have hall : ∀ c ∈ s.toList,
      isASCII c = true ∧ isForbiddenDomainCP c = false ∧ isURLHostDelimiter c = false ∧
        asciiLowerChar c = c := by
    intro c hc
    have hmem : c ∈ List.intercalate ['.'] (splitOnChar '.' s.toList) := by
      rw [splitOnChar_intercalate '.' s.toList]; exact hc
    rcases mem_intercalate_elem '.' (splitOnChar '.' s.toList) c hmem with ⟨seg, hseg, hcseg⟩ | rfl
    · exact isValidIPv4PartList_chars (h.2 seg hseg) c hcseg
    · decide
  refine ⟨hne, ?_, fun c hc => ⟨(hall c hc).2.1, (hall c hc).2.2.1⟩, ?_⟩
  · simp only [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, List.all_eq_true]
    exact fun c hc => (hall c hc).1
  · apply String.ext
    simp only [asciiLowercase, Infra.asciiLowercase, Bikeshed2Lean.StringLike.toChars_string,
      Bikeshed2Lean.StringLike.ofChars_string, String.toList_ofList]
    suffices ∀ cs : List Char, (∀ c ∈ cs, asciiLowerChar c = c) → cs.map asciiLowerChar = cs from
      this s.toList (fun c hc => (hall c hc).2.2.2)
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, hcs x List.mem_cons_self,
          ih (fun z hz => hcs z (List.mem_cons_of_mem _ hz))]

private theorem asciiLowerChar_props {c : Char}
    (ha : isASCII c = true) (hf : isForbiddenDomainCP c = false) (hd : isURLHostDelimiter c = false) :
    isASCII (asciiLowerChar c) = true ∧
      isForbiddenDomainCP (asciiLowerChar c) = false ∧
      isURLHostDelimiter (asciiLowerChar c) = false := by
  unfold asciiLowerChar Infra.asciiLowerChar
  split
  · next hu =>
    simp only [Infra.isASCIIUpperAlpha, Bikeshed2Lean.CharLike.toNat_char,
      Bool.and_eq_true, decide_eq_true_eq] at hu
    have htable : ∀ k : Nat, k < 26 →
        let ch := Char.ofNat (0x61 + k)
        isASCII ch = true ∧ isForbiddenDomainCP ch = false ∧ isURLHostDelimiter ch = false := by
      intro k hk
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
      | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 => decide
      | _ + 26 => omega
    have hce : Char.ofNat (0x61 + (c.toNat - 0x41)) = Char.ofNat (c.toNat + 32) := by
      congr 1; omega
    have hp := htable (c.toNat - 0x41) (by omega)
    rw [hce] at hp
    exact hp
  · exact ⟨ha, hf, hd⟩

/-- Concrete `UTS46` witness demonstrating satisfiability of the 6 `UTS46` axioms. -/
def counterexampleUTS46 : UTS46 where
  toASCII s beStrict :=
    let s' := String.ofList (stripLeadingBOM s.toList)
    if h : s' != "" && isASCIIString s' &&
        s'.toList.all (fun c => !isForbiddenDomainCP c && !isURLHostDelimiter c) then
      have h1 : s' ≠ "" := by
        simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h.1.1
      have h2 : isASCIIString s' = true := by
        simp only [Bool.and_eq_true] at h; exact h.1.2
      let low : Infra.ASCIIString := Infra.asciiLowercase (⟨s', h2⟩ : Infra.ASCIIString)
      have hne : low.val ≠ "" := by
        intro hnil
        have hnil' : Infra.asciiLowercase s' = "" := by
          simpa [low, Infra.asciiLowercase_asciiString_val] using hnil
        apply h1
        apply String.ext
        simpa [Infra.asciiLowercase] using congrArg String.toList hnil'
      match beStrict with
      | true => some ⟨low, hne⟩
      | false => some low
    else none
  strict_valid s r h := by
    dsimp only at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, isASCIIString, Infra.isASCIIString,
        Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList, List.all_eq_true,
        Bool.not_eq_true'] at hc
      rw [Infra.asciiLowercase_asciiString_val]
      simp only [Infra.asciiLowercase,
        Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.StringLike.ofChars_string,
        String.toList_ofList, List.mem_map]
      rintro c ⟨orig, ho, rfl⟩
      exact (asciiLowerChar_props (hc.1.2 orig ho) (hc.2 orig ho).1 (hc.2 orig ho).2).2.1
    · cases h
  strict_ascii_eq_lower s r hasc h := by
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string] at hasc
      simp [stripLeadingBOM_ascii hasc]
    · cases h
  strict_implies_relaxed s r _ h := by
    dsimp only at h ⊢
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [hc, ↓reduceDIte]
    · cases h
  strict_ipv4 s hipv4 := by
    rcases isValidIPv4String_props hipv4 with ⟨hne, hasc, hch, hlow⟩
    have hsb : stripLeadingBOM s.toList = s.toList := by
      simp only [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string] at hasc
      exact stripLeadingBOM_ascii hasc
    have hcond : (String.ofList (stripLeadingBOM s.toList) != "" &&
        isASCIIString (String.ofList (stripLeadingBOM s.toList)) &&
        (String.ofList (stripLeadingBOM s.toList)).toList.all
          (fun c => !isForbiddenDomainCP c && !isURLHostDelimiter c)) = true := by
      rw [hsb, String.ofList_toList]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hasc, List.all_eq_true, Bool.not_eq_true']
      exact ⟨⟨hne, trivial⟩, fun c hc => hch c hc⟩
    dsimp only
    simp only [hcond, ↓reduceDIte]
    refine ⟨_, rfl, ?_⟩
    simp only [Infra.asciiLowercase_asciiString_val, hsb, String.ofList_toList]
    exact hlow
  strict_no_delimiters s r h := by
    intro c hc
    dsimp only at h
    split at h
    · next hcnd =>
      clear h
      simp only [Bool.and_eq_true, String.toList_ofList, List.all_eq_true, Bool.not_eq_true'] at hcnd
      suffices ∀ cs, (∀ x ∈ stripLeadingBOM cs, isURLHostDelimiter x = false) →
          ∀ x ∈ cs, isURLHostDelimiter x = false by
        exact this s.toList (fun x hx => (hcnd.2 x hx).2) c hc
      intro cs hsb x hx
      induction cs with
      | nil => cases hx
      | cons y ys ih =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · by_cases hy : x = '\uFEFF'
            · subst hy; decide
            · apply hsb
              have : stripLeadingBOM (x :: ys) = x :: ys := by
                unfold stripLeadingBOM; split
                · next heq => cases heq; exact False.elim (hy rfl)
                · rfl
              rw [this]; exact List.mem_cons_self
          · by_cases hy : y = '\uFEFF'
            · subst hy
              apply ih (fun z hz => hsb z hz) hx'
            · apply hsb
              have : stripLeadingBOM (y :: ys) = y :: ys := by
                unfold stripLeadingBOM; split
                · next heq => cases heq; exact False.elim (hy rfl)
                · rfl
              rw [this]; exact List.mem_cons_of_mem _ hx'
    · cases h
  leading_bom_ignored s b := by
    have hbom : stripLeadingBOM (("\uFEFF").toList ++ s.toList) = stripLeadingBOM s.toList := by
      have : ("\uFEFF").toList = ['\uFEFF'] := rfl
      rw [this, List.singleton_append]
      rfl
    simp only [String.toList_append, hbom]

theorem uts46_satisfiable : Nonempty UTS46 := ⟨counterexampleUTS46⟩


/-- Historical unmodified host parser modeling `url/url.bs:1140` (checks `isASCIIString domain`
instead of `isASCIIString inp` on IPv4-like domains). -/
def hostParser_unmodified (uts : UTS46Oracle) (inp : String) (isOpaque : Bool) : ParseOutcome Host :=
  match inp.toList with
  | '[' :: rest =>
      if rest.getLast? != some ']' then
        ⟨none, [.ipv6Unclosed]⟩
      else
        let inner := String.ofList rest.dropLast
        let res := ipv6Parser inner
        ⟨res.value.map .ipv6, res.errors⟩
  | _ =>
    if isOpaque then
      opaqueHostParser inp
    else
      let errs1 := if hasPercentEncodedByte inp then [.domainPercentEncoded] else []
      let domain := utf8DecodeWithoutBOM (percentDecodeString inp)
      let domRes := domainParser uts domain false
      let errs2 := errs1 ++ domRes.errors
      match domRes.value with
      | none => ⟨none, errs2⟩
      | some asciiDomain =>
          if endsInNumber asciiDomain.val asciiDomain.nonEmpty then
            let errs3 := if !isASCIIString domain then errs2 ++ [.ipv4NonASCIIInput] else errs2
            let v4Res := ipv4Parser asciiDomain.val
            ⟨v4Res.value.map .ipv4, errs3 ++ v4Res.errors⟩
          else
            ⟨some (.domain asciiDomain), errs2⟩

/-- Historical unmodified 5-phase URL parser using `hostParser_unmodified`. -/
def phasedParser_unmodified (uts : UTS46Oracle) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  phasedParserWith hostParser_unmodified uts enc input base

/-- Historical unmodified URL parser state machine using `hostParser_unmodified`. -/
def basicURLParser_unmodified (uts : UTS46Oracle) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  basicURLParserWith hostParser_unmodified uts enc input base

theorem basicURLParser_unmodified_eq_phasedParser (uts : UTS46Oracle) (enc : QueryEncoder)
    (input : String) (base : Option URLRecord := none) :
    basicURLParser_unmodified uts enc input base = phasedParser_unmodified uts enc input base :=
  basicURLParserWith_eq_phasedParserWith hostParser_unmodified uts enc input base

/-- Historical unmodified `#url-writing` grammar (without `base ≠ null` guard on relative URLs). -/
inductive ValidURLDerivation_unmodified (uts : UTS46Oracle) (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL uts) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment false uts base)
  deriving DecidableEq, Repr

/-- Render function for `ValidURLDerivation_unmodified`. -/
def renderURLGrammar_unmodified {uts : UTS46Oracle} {base : Option URLRecord} :
    ValidURLDerivation_unmodified uts base → String
  | .absolute abs f? => abs.render ++ (f?.map (fun f => "#" ++ f.render) |>.getD "")
  | .relative rel => rel.render

/-! ## Check 1: BOM-Prefixed IPv4 (`\uFEFF1.2.3.4`) under Spec-Accurate `Encoding.utf8DecodeWithoutBOM` -/

private theorem validIPv4_chars_valid (v4 : ValidIPv4Derivation) (c : Char)
    (hc : c ∈ v4.render.toList) :
    (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨ c = '.' := by
  have hmem : c ∈ List.intercalate ['.'] [v4.p1.chars, v4.p2.chars, v4.p3.chars, v4.p4.chars] := by
    simpa [ValidIPv4Derivation.render, ValidIPv4Derivation.renderList] using hc
  rcases mem_intercalate_elem '.' [v4.p1.chars, v4.p2.chars, v4.p3.chars, v4.p4.chars] c hmem with
    ⟨seg, hseg, hcseg⟩ | rfl
  · have hpart : isValidIPv4PartList seg = true := by
      rcases List.mem_cons.mp hseg with rfl | hseg
      · exact v4.p1.valid
      · rcases List.mem_cons.mp hseg with rfl | hseg
        · exact v4.p2.valid
        · rcases List.mem_cons.mp hseg with rfl | hseg
          · exact v4.p3.valid
          · rcases List.mem_cons.mp hseg with rfl | hseg
            · exact v4.p4.valid
            · cases hseg
    simp only [isValidIPv4PartList, Bool.and_eq_true, List.all_eq_true] at hpart
    left
    simpa [isASCIIDigit, Infra.isASCIIDigit, Bool.and_eq_true, decide_eq_true_eq] using hpart.1.1.2 c hcseg
  · right; rfl

private theorem endsInNumber_1234 : endsInNumber ⟨"1.2.3.4", by decide⟩ (by decide) = true := by
  let d : ValidIPv4Derivation :=
    ⟨⟨['1'], by decide⟩, ⟨['2'], by decide⟩, ⟨['3'], by decide⟩, ⟨['4'], by decide⟩⟩
  exact d.endsInNumber_true

/-- No patched `#host-writing` derivation exists for `"\uFEFF1.2.3.4"`, for ANY `UTS46`. -/
theorem no_valid_host_bom_ipv4 (uts : UTS46) :
    ¬ ∃ d : ValidHostDerivation uts.toUTS46Oracle, renderHost d = "\uFEFF1.2.3.4" := by
  rintro ⟨d, hd⟩
  cases d with
  | ipv6 ps =>
      have : ("\uFEFF1.2.3.4").toList.head? = some '[' := by
        rw [← hd]; simp [renderHost, ValidIPv6Derivation.render]
      revert this; decide
  | ipv4 v4 =>
      have hhead : '\uFEFF' ∈ (@renderHost uts.toUTS46Oracle (.ipv4 v4)).toList := by
        rw [hd]; decide
      have hasc : isASCII '\uFEFF' = true := by
        simp only [renderHost] at hhead
        rcases validIPv4_chars_valid v4 '\uFEFF' hhead with ⟨_, hdec⟩ | hdot
        · simp only [isASCII, Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.zero_le _, Nat.le_trans hdec (by decide)⟩
        · cases hdot
      revert hasc; decide
  | domain dom =>
      simp only [renderHost] at hd
      have hbom : dom.raw = "\uFEFF" ++ "1.2.3.4" := hd
      have hta := dom.strictValid
      rw [hbom, uts.leading_bom_ignored] at hta
      rcases uts.strict_ipv4 "1.2.3.4" (by decide) with ⟨r1234, h1234, hrval⟩
      rw [h1234] at hta
      simp only [Option.some.injEq] at hta
      have hbad : endsInNumber r1234.val r1234.nonEmpty = false := by
        rw [hta]
        exact dom.noEndsInNumber
      rcases r1234 with ⟨⟨rv, hva⟩, hne⟩
      dsimp only at hrval hbad
      subst hrval
      rw [endsInNumber_1234] at hbad; cases hbad

/-- Under spec-accurate compiled `Encoding.utf8DecodeWithoutBOM` (`encoding.bs:1101-1111`, which
preserves a leading `0xEF 0xBB 0xBF` BOM), BOTH `hostParser_unmodified` (checking `isASCIIString domain`)
and `hostParser_patched` (checking `isASCIIString input`) record `.ipv4NonASCIIInput` on `"\uFEFF1.2.3.4"`
for EVERY `UTS46`, and no `ValidHostDerivation` exists. -/
theorem hostParser_bom_ipv4_records_error (uts : UTS46) :
    hostParser_unmodified uts.toUTS46Oracle "\uFEFF1.2.3.4" false = ⟨some (.ipv4 0x01020304), [.ipv4NonASCIIInput]⟩ ∧
    hostParser_patched uts.toUTS46Oracle "\uFEFF1.2.3.4" false = ⟨some (.ipv4 0x01020304), [.ipv4NonASCIIInput]⟩ ∧
    ¬ ∃ d : ValidHostDerivation uts.toUTS46Oracle, renderHost d = "\uFEFF1.2.3.4" := by
  have hpct : hasPercentEncodedByte "\uFEFF1.2.3.4" = false := by decide
  have hdec : utf8DecodeWithoutBOM (percentDecodeString "\uFEFF1.2.3.4") = "\uFEFF1.2.3.4" :=
    utf8DecodeWithoutBOM_percentDecode_of_no_pct hpct
  have hend : endsInNumber ⟨"1.2.3.4", by decide⟩ (by decide) = true := endsInNumber_1234
  have hasc2 : isASCIIString "\uFEFF1.2.3.4" = false := by decide
  have hv4 : ipv4Parser ⟨"1.2.3.4", by decide⟩ = ⟨some 0x01020304, []⟩ := by
    rw [ipv4Parser_eq_clean]; decide
  rcases uts.strict_ipv4 "1.2.3.4" (by decide) with ⟨r1234, h1234, hrval⟩
  have hr_eq : r1234 = ⟨⟨"1.2.3.4", by decide⟩, by decide⟩ :=
    Domain.ext (Infra.ASCIIString.ext hrval)
  subst hr_eq
  have hbom_st : uts.toASCII "\uFEFF1.2.3.4" true = some ⟨⟨"1.2.3.4", by decide⟩, by decide⟩ := by
    have h := uts.leading_bom_ignored "1.2.3.4" true
    simpa [h1234] using h
  have hbom_rel : uts.toASCII "\uFEFF1.2.3.4" false = some ⟨"1.2.3.4", by decide⟩ :=
    uts.strict_implies_relaxed "\uFEFF1.2.3.4" ⟨⟨"1.2.3.4", by decide⟩, by decide⟩ hasc2 hbom_st
  have hdom : domainParser uts.toUTS46Oracle "\uFEFF1.2.3.4" false =
      ⟨some ⟨⟨"1.2.3.4", by decide⟩, by decide⟩, []⟩ := by
    unfold domainParser Bikeshed2Lean.runParseM
    dsimp only
    simp only [parseM_run_bind, parseM_run_ite, parseM_run_dite, parseM_run_pure,
      parseM_run_fail, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hbom_st, Option.isNone_some, show Infra.isASCIIString "\uFEFF1.2.3.4" = false from hasc2,
      ↓reduceDIte, hbom_rel]
    decide
  refine ⟨?_, ?_, no_valid_host_bom_ipv4 uts⟩
  · simp [hostParser_unmodified, hpct, hdec, hdom, hend, hasc2, hv4]
  · have hsw : ("\uFEFF1.2.3.4").startsWith "[" = false := by
      cases hb : ("\uFEFF1.2.3.4").startsWith "["
      · rfl
      · exfalso
        rw [String.startsWith_string_iff] at hb
        rcases hb with ⟨t, ht⟩
        simp at ht
    unfold hostParser_patched hostParser Bikeshed2Lean.runParseM
    dsimp only
    simp only [parseM_run_bind, parseM_run_recordError, parseM_run_recordErrors,
      parseM_run_pure, hsw,
      show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hpct, show String.ofList (Encoding.utf8DecodeWithoutBOM (percentDecodeString "\uFEFF1.2.3.4")) = "\uFEFF1.2.3.4" from hdec,
      hdom, hend, show Infra.isASCIIString "\uFEFF1.2.3.4" = false from hasc2,
      hv4, Bool.not_false, ↓reduceDIte, List.nil_append, List.append_nil]

private theorem nonIPv6Host_no_auth_delims {uts : UTS46}
    (h : ValidHostDerivation uts.toUTS46Oracle) (hn6 : ∀ ps, h ≠ .ipv6 ps) :
    ∀ c ∈ (renderHost h).toList, c ≠ '/' ∧ c ≠ ':' ∧ c ≠ '?' ∧ c ≠ '#' := by
  intro c hc
  cases h with
  | ipv6 ps => exact False.elim (hn6 ps rfl)
  | domain dom =>
      simp only [renderHost] at hc
      have hd := uts.strict_no_delimiters dom.raw _ dom.strictValid c hc
      simp only [isURLHostDelimiter, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hd
      rcases hd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsl, _⟩, hq⟩, hha⟩, hcol⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      exact ⟨hsl, hcol, hq, hha⟩
  | ipv4 v4 =>
      simp only [renderHost] at hc
      rcases validIPv4_chars_valid v4 c hc with ⟨h1, h2⟩ | rfl
      · have hne_s : c ≠ '/' := fun he => by subst he; revert h1; decide
        have hne_c : c ≠ ':' := fun he => by subst he; revert h2; decide
        have hne_q : c ≠ '?' := fun he => by subst he; revert h2; decide
        have hne_h : c ≠ '#' := fun he => by subst he; revert h1; decide
        exact ⟨hne_s, hne_c, hne_q, hne_h⟩
      · decide

private theorem scanSchemePrefixList_exact (pre tail : List Char)
    (hpre : ∃ c0 rest, pre = c0 :: rest ∧ isASCIIAlpha c0 = true ∧ ∀ x ∈ rest, isSchemeContChar x = true) :
    scanSchemePrefixList (pre ++ ':' :: tail) =
      some (String.ofList (pre.map asciiLowerChar), tail) := by
  rcases hpre with ⟨c0, rest, rfl, hc0, hrest⟩
  have hsp : splitFirstChar (fun c => !isSchemeContChar c) (rest ++ ':' :: tail) =
      (rest, some (':', tail)) := by
    apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
    refine ⟨rfl, fun x hx => ?_, by decide⟩
    simp [hrest x hx]
  simp only [List.cons_append, scanSchemePrefixList, hc0, ↓reduceIte, hsp]

private theorem validURLScheme_chars_split (s : ValidURLScheme) (tail : List Char) :
    scanSchemePrefixList (s.raw.toList ++ ':' :: tail) = some (s.lower, tail) := by
  have hvalid := s.valid
  cases hcs : s.raw.toList with
  | nil => simp [isURLSchemeString, hcs] at hvalid
  | cons c0 rest =>
      simp only [isURLSchemeString, hcs, Bool.and_eq_true, List.all_eq_true] at hvalid
      have hres := scanSchemePrefixList_exact (c0 :: rest) tail ⟨c0, rest, rfl, hvalid.1, hvalid.2⟩
      rw [← hcs] at hres
      simpa [ValidURLScheme.lower, asciiLowercase, Infra.asciiLowercase, hcs] using hres

/-- Under spec-accurate compiled `Encoding.utf8DecodeWithoutBOM`, for EVERY `UTS46` and `QueryEncoder`,
both `basicURLParser_unmodified` and `basicURLParser_patched` record `.ipv4NonASCIIInput` on
`"https://\uFEFF1.2.3.4/"`, and no `ValidURLDerivation uts.toUTS46Oracle none` exists for it. -/
theorem urlParser_bom_ipv4_records_error (uts : UTS46) (enc : QueryEncoder) :
    let expected : URLRecord :=
      { scheme := ⟨"https", by decide⟩, host := some (.ipv4 0x01020304), path := .list [Infra.ASCIIString.empty] }
    basicURLParser_unmodified uts.toUTS46Oracle enc "https://\uFEFF1.2.3.4/" none = ⟨some expected, [.ipv4NonASCIIInput]⟩ ∧
    basicURLParser_patched uts.toUTS46Oracle enc "https://\uFEFF1.2.3.4/" none = ⟨some expected, [.ipv4NonASCIIInput]⟩ ∧
    ¬ ∃ d : ValidURLDerivation uts.toUTS46Oracle none, renderURLGrammar d = "https://\uFEFF1.2.3.4/" := by
  rcases hostParser_bom_ipv4_records_error uts with ⟨hunm, hpat, hnohost⟩
  have hpre : preprocessInputList ("https://\uFEFF1.2.3.4/").toList =
      (("https://\uFEFF1.2.3.4/").toList, []) := by decide
  have hscan : scanSchemePrefixList ("https://\uFEFF1.2.3.4/").toList =
      some ("https", ['/', '/', '\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/']) := by decide
  have hdd_emp : isDoubleDotSegmentStr "" = false := by decide
  have hsd_emp : isSingleDotSegmentStr "" = false := by decide
  have hhttps_asc : toASCIIStringOrEmpty "https" = ⟨"https", by decide⟩ :=
    Infra.ASCIIString.ext (by decide)
  have hemp_asc : toASCIIStringOrEmpty "" = Infra.ASCIIString.empty :=
    Infra.ASCIIString.ext (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [basicURLParser_unmodified_eq_phasedParser]
    unfold phasedParser_unmodified phasedParserWith
    rw [hpre]; dsimp only; rw [hscan]; dsimp only
    simp [hhttps_asc, hemp_asc, URLRecord.isSpecial, isSpecialScheme, phaseIgnoreSlashesAuthority,
      stripLeadingIgnoreSlashes, phaseAuthority, Bikeshed2Lean.splitFirst, isAuthDelim,
      Bikeshed2Lean.splitLast, phaseHostPort, splitHostPort,
      show String.ofList ['\uFEFF', '1', '.', '2', '.', '3', '.', '4'] = "\uFEFF1.2.3.4" from rfl,
      hunm, phasePathStart, phasePath, phasePathBody, applyPathSegment,
      hdd_emp, hsd_emp, appendPathSegment]
  · rw [basicURLParser_patched_eq_phasedParser]
    unfold phasedParser_patched phasedParserWith
    rw [hpre]; dsimp only; rw [hscan]; dsimp only
    simp [hhttps_asc, hemp_asc, URLRecord.isSpecial, isSpecialScheme, phaseIgnoreSlashesAuthority,
      stripLeadingIgnoreSlashes, phaseAuthority, Bikeshed2Lean.splitFirst, isAuthDelim,
      Bikeshed2Lean.splitLast, phaseHostPort, splitHostPort,
      show String.ofList ['\uFEFF', '1', '.', '2', '.', '3', '.', '4'] = "\uFEFF1.2.3.4" from rfl,
      hpat, phasePathStart, phasePath, phasePathBody, applyPathSegment,
      hdd_emp, hsd_emp, appendPathSegment]
  · rintro ⟨d, hd⟩
    cases d with
    | relative rel =>
        cases rel with
        | opaqueBaseFrag _ hb _ _ => cases hb
        | nonOpaque hbase _ _ _ => cases hbase.1
    | absolute abs f? =>
        have hlist : (@renderURLGrammar uts.toUTS46Oracle none (.absolute abs f?)).toList = ("https://\uFEFF1.2.3.4/").toList :=
          congrArg String.toList hd
        cases abs with
        | file s hf body q? =>
            have hcs : (@renderURLGrammar uts.toUTS46Oracle none (.absolute (.file s hf body q?) f?)).toList =
                s.raw.toList ++ ':' :: (body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList := by
              simp [renderURLGrammar, ValidAbsoluteURL.render, String.toList_append]
            rw [hcs] at hlist
            have hs1 := validURLScheme_chars_split s
                (body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList
            rw [hlist, hscan] at hs1
            have hs_eq : s.lower = "https" := by
              injection hs1 with hs'; exact (Prod.mk.inj hs').1.symm
            have hkf := hf
            simp only [ValidURLScheme.kind, hs_eq] at hkf
            revert hkf; decide
        | nonSpecial s hnsp body q? =>
            have hcs : (@renderURLGrammar uts.toUTS46Oracle none (.absolute (.nonSpecial s hnsp body q?) f?)).toList =
                s.raw.toList ++ ':' :: (body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList := by
              simp [renderURLGrammar, ValidAbsoluteURL.render, String.toList_append]
            rw [hcs] at hlist
            have hs1 := validURLScheme_chars_split s
                (body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList
            rw [hlist, hscan] at hs1
            have hs_eq : s.lower = "https" := by
              injection hs1 with hs'; exact (Prod.mk.inj hs').1.symm
            have hkn := hnsp
            simp only [ValidURLScheme.kind, hs_eq] at hkn
            revert hkn; decide
        | special s hsp sr q? =>
            have hcs : (@renderURLGrammar uts.toUTS46Oracle none (.absolute (.special s hsp sr q?) f?)).toList =
                s.raw.toList ++ ':' :: ('/' :: '/' :: (renderHost sr.host).toList ++
                  ((sr.port?.map (fun p => ":" ++ p.raw) |>.getD "") ++
                    (sr.path?.map (·.render) |>.getD "") ++
                    (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                    (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList) := by
              simp [renderURLGrammar, ValidAbsoluteURL.render, ValidSchemeRelativeSpecial.render,
                String.toList_append]
            rw [hcs] at hlist
            have hs1 := validURLScheme_chars_split s
                ('/' :: '/' :: (renderHost sr.host).toList ++
                  ((sr.port?.map (fun p => ":" ++ p.raw) |>.getD "") ++
                    (sr.path?.map (·.render) |>.getD "") ++
                    (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                    (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList)
            rw [hlist, hscan] at hs1
            have hcons := (Prod.mk.inj (Option.some.inj hs1)).2
            have htail : (renderHost sr.host).toList ++
                ((sr.port?.map (fun p => ":" ++ p.raw) |>.getD "") ++
                  (sr.path?.map (·.render) |>.getD "") ++
                  (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList =
                ['\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/'] := by
              have hcons' := hcons.symm
              exact List.cons.inj (List.cons.inj hcons').2 |>.2
            have hn6 : ∀ ps, sr.host ≠ .ipv6 ps := by
              rintro ps heq
              rw [heq] at htail
              simp [renderHost, String.toList_append] at htail
            have hno := nonIPv6Host_no_auth_delims sr.host hn6
            have hsplit : splitFirstChar (fun c => c == '/' || c == ':' || c == '?' || c == '#')
                ['\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/'] =
                (['\uFEFF', '1', '.', '2', '.', '3', '.', '4'], some ('/', [])) := by decide
            have hsuf :
                ((sr.port?.map (fun p => ":" ++ p.raw) |>.getD "") ++
                  (sr.path?.map (·.render) |>.getD "") ++
                  (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")) = "" ∨
                ∃ d rem, ((sr.port?.map (fun p => ":" ++ p.raw) |>.getD "") ++
                  (sr.path?.map (·.render) |>.getD "") ++
                  (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList = d :: rem ∧
                  (d = ':' ∨ d = '/' ∨ d = '?' ∨ d = '#') := by
              have hcol : ":".toList = [':'] := rfl
              have hqm : "?".toList = ['?'] := rfl
              have hha : "#".toList = ['#'] := rfl
              cases sr.port? with
              | some p =>
                  right
                  cases hs : ((":" ++ p.raw) ++ (sr.path?.map (·.render) |>.getD "") ++
                      (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                      (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList with
                  | nil =>
                      simp [String.toList_append, hcol] at hs
                  | cons d rem =>
                      have h1 := hs
                      simp [String.toList_append, hcol] at h1
                      exact ⟨d, rem, hs, Or.inl h1.1.symm⟩
              | none =>
                  cases sr.path? with
                  | some pa =>
                      right
                      cases hs : ("" ++ pa.render ++
                          (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                          (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList with
                      | nil =>
                          simp [ValidPathAbsolute.render, ValidPathAbsolute.renderList,
                            String.toList_append] at hs
                      | cons d rem =>
                          have h1 := hs
                          simp [ValidPathAbsolute.render, ValidPathAbsolute.renderList,
                            String.toList_append] at h1
                          exact ⟨d, rem, hs, Or.inr (Or.inl h1.1.symm)⟩
                  | none =>
                      cases q? with
                      | some q =>
                          right
                          cases hs : (("" ++ "") ++ ("?" ++ q.render) ++
                              (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList with
                          | nil =>
                              simp [String.toList_append, hqm] at hs
                          | cons d rem =>
                              have h1 := hs
                              simp [String.toList_append, hqm] at h1
                              exact ⟨d, rem, hs, Or.inr (Or.inr (Or.inl h1.1.symm))⟩
                      | none =>
                          cases f? with
                          | some f =>
                              right
                              cases hs : (("" ++ "" ++ "") ++ ("#" ++ f.render)).toList with
                              | nil =>
                                  simp [String.toList_append, hha] at hs
                              | cons d rem =>
                                  have h1 := hs
                                  simp [String.toList_append, hha] at h1
                                  exact ⟨d, rem, hs, Or.inr (Or.inr (Or.inr h1.1.symm))⟩
                          | none => left; simp
            rcases hsuf with hemp | ⟨d, rem, hrem, hd_del⟩
            · rw [hemp] at htail
              simp only [String.toList_empty, List.append_nil] at htail
              have hmem : '/' ∈ (renderHost sr.host).toList := by rw [htail]; decide
              exact (hno '/' hmem).1 rfl
            · rw [hrem] at htail
              have hsp1 : splitFirstChar (fun c => c == '/' || c == ':' || c == '?' || c == '#')
                  ((renderHost sr.host).toList ++ d :: rem) =
                  ((renderHost sr.host).toList, some (d, rem)) := by
                apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
                refine ⟨rfl, (fun x hx => ?_), ?_⟩
                · rcases hno x hx with ⟨h1, h2, h3, h4⟩
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
                  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
                · rcases hd_del with rfl | rfl | rfl | rfl <;> decide
              rw [htail, hsplit] at hsp1
              have hfst : (renderHost sr.host).toList = ['\uFEFF', '1', '.', '2', '.', '3', '.', '4'] :=
                (congrArg Prod.fst hsp1).symm
              exact hnohost ⟨sr.host, String.ext hfst⟩

/-! ## Counterexample 2: Unmodified `#url-writing` with `base = none` -/

private def emptyPathSegment : ValidURLPathSegment :=
  ⟨[], fun _ h => by cases h⟩

private def charPathSegment (c : Char) (hc : isURLCodePoint c = true) (hns : c ≠ '/') (hnq : c ≠ '?') :
    ValidURLPathSegment :=
  ⟨[.cp c], fun u hu => by
    simp only [List.mem_singleton] at hu
    subst hu
    simp [URLUnit.valid, hc, hns, hnq]⟩

private def makeUnmodifiedRelative (uts : UTS46) (body : ValidRelativeBody uts.toUTS46Oracle none)
    (f? : Option ValidURLFragment) : ValidURLDerivation_unmodified uts.toUTS46Oracle none :=
  .relative (.nonOpaque (fun _ h => by cases h) body none f?)

/-- Counterexample 2: `""`, `"#frag"`, and `"/a"` satisfy `ValidURLDerivation_unmodified uts.toUTS46Oracle none`,
yet `basicURLParser_unmodified` fails with `.missingSchemeNonRelativeURL` and patched
`ValidURLDerivation uts.toUTS46Oracle none` rejects them. -/
theorem unmodified_grammar_no_base_counterexample (uts : UTS46) (enc : QueryEncoder) :
    (∃ d₁ d₂ d₃ : ValidURLDerivation_unmodified uts.toUTS46Oracle none,
      renderURLGrammar_unmodified d₁ = "" ∧
      renderURLGrammar_unmodified d₂ = "#frag" ∧
      renderURLGrammar_unmodified d₃ = "/a") ∧
    basicURLParser_unmodified uts.toUTS46Oracle enc "" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ ∧
    basicURLParser_unmodified uts.toUTS46Oracle enc "#frag" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ ∧
    basicURLParser_unmodified uts.toUTS46Oracle enc "/a" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ ∧
    (¬ ∃ d : ValidURLDerivation uts.toUTS46Oracle none, renderURLGrammar d = "") ∧
    (¬ ∃ d : ValidURLDerivation uts.toUTS46Oracle none, renderURLGrammar d = "#frag") ∧
    (¬ ∃ d : ValidURLDerivation uts.toUTS46Oracle none, renderURLGrammar d = "/a") := by
  let prEmpty : ValidPathRelativeSchemeLess :=
    { path := ⟨[emptyPathSegment], by simp, trivial⟩
      noSchemePrefix := by decide }
  let d₁ : ValidURLDerivation_unmodified uts.toUTS46Oracle none :=
    makeUnmodifiedRelative uts (.pathRelativeSchemeLess prEmpty) none
  let fragUnits : ValidURLFragment :=
    ⟨[.cp 'f', .cp 'r', .cp 'a', .cp 'g'], fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · decide
      · rcases List.mem_cons.mp hu with rfl | hu
        · decide
        · rcases List.mem_cons.mp hu with rfl | hu
          · decide
          · rcases List.mem_cons.mp hu with rfl | hu
            · decide
            · cases hu⟩
  let d₂ : ValidURLDerivation_unmodified uts.toUTS46Oracle none :=
    makeUnmodifiedRelative uts (.pathRelativeSchemeLess prEmpty) (some fragUnits)
  let segA : ValidURLPathSegment := charPathSegment 'a' (by decide) (by decide) (by decide)
  let paA : ValidPathAbsoluteNonAuthority :=
    { path := ⟨[segA], by simp⟩, notDoubleSlash := trivial }
  let d₃ : ValidURLDerivation_unmodified uts.toUTS46Oracle none :=
    makeUnmodifiedRelative uts (.pathAbsoluteNonAuth paA) none
  have hr₁ : renderURLGrammar_unmodified d₁ = "" := rfl
  have hr₂ : renderURLGrammar_unmodified d₂ = "#frag" := rfl
  have hr₃ : renderURLGrammar_unmodified d₃ = "/a" := rfl
  have hpre₁ : preprocessInputList ("").toList = ([], []) := by decide
  have hpre₂ : preprocessInputList ("#frag").toList = (['#', 'f', 'r', 'a', 'g'], []) := by decide
  have hpre₃ : preprocessInputList ("/a").toList = (['/', 'a'], []) := by decide
  have hp₁ : basicURLParser_unmodified uts.toUTS46Oracle enc "" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ := by
    rw [basicURLParser_unmodified_eq_phasedParser]
    unfold phasedParser_unmodified phasedParserWith
    rw [hpre₁]; dsimp only
    simp [scanSchemePrefixList, phaseNoScheme]
  have hp₂ : basicURLParser_unmodified uts.toUTS46Oracle enc "#frag" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ := by
    rw [basicURLParser_unmodified_eq_phasedParser]
    unfold phasedParser_unmodified phasedParserWith
    rw [hpre₂]; dsimp only
    simp [scanSchemePrefixList, Infra.isASCIIAlpha, Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha, phaseNoScheme]
  have hp₃ : basicURLParser_unmodified uts.toUTS46Oracle enc "/a" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ := by
    rw [basicURLParser_unmodified_eq_phasedParser]
    unfold phasedParser_unmodified phasedParserWith
    rw [hpre₃]; dsimp only
    simp [scanSchemePrefixList, Infra.isASCIIAlpha, Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha, phaseNoScheme]
  have hno_abs : ∀ (s : String), (s = "" ∨ s = "#frag" ∨ s = "/a") →
      ¬ ∃ d : ValidURLDerivation uts.toUTS46Oracle none, renderURLGrammar d = s := by
    intro s hs ⟨d, hd⟩
    cases d with
    | relative rel =>
        cases rel with
        | opaqueBaseFrag _ hb _ _ => cases hb
        | nonOpaque hbase _ _ _ => cases hbase.1
    | absolute abs f? =>
        have hcolon : ':' ∈ s.toList := by
          rw [← hd]
          cases abs <;>
            simp [renderURLGrammar, ValidAbsoluteURL.render, String.toList_append]
        rcases hs with rfl | rfl | rfl <;> revert hcolon <;> decide
  exact ⟨⟨d₁, d₂, d₃, hr₁, hr₂, hr₃⟩, hp₁, hp₂, hp₃,
    hno_abs "" (Or.inl rfl), hno_abs "#frag" (Or.inr (Or.inl rfl)), hno_abs "/a" (Or.inr (Or.inr rfl))⟩

/-! ## Counterexample 3: Empty Opaque Host (`""`, `isOpaque = true`) -/

/-- Counterexample 3: `""` parses with `isOpaque = true` to `some .empty` with zero errors,
whereas `ValidOpaqueHostDerivation` models the non-empty (`1*`) `#host-writing` grammar. -/
theorem opaque_empty_host_counterexample (uts : UTS46) :
    hostParser_unmodified uts.toUTS46Oracle "" true = ⟨some .empty, []⟩ ∧
    hostParser_patched uts.toUTS46Oracle "" true = ⟨some .empty, []⟩ ∧
    ¬ ∃ d : ValidOpaqueHostDerivation, renderOpaqueHost d = "" := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hostParser_unmodified
    simp only [opaqueHostParser_eq_clean, opaqueHostParserClean, utf8PercentEncodeString,
      utf8PercentEncodeList, utf8EncodeList, utf8PercentEncodeBytes, opaqueHostUnitsErrors]
    rfl
  · exact (opaqueHostParser_valid_iff uts "" .empty).mpr (Or.inl ⟨rfl, rfl⟩)
  · rintro ⟨d, hd⟩
    cases d with
    | units us hne _ =>
        cases us with
        | nil => exact hne rfl
        | cons u _ =>
            cases u with
            | cp c => simp [renderOpaqueHost, renderURLUnits, renderURLUnitsList, URLUnit.renderList] at hd
            | pct h1 h2 => simp [renderOpaqueHost, renderURLUnits, renderURLUnitsList, URLUnit.renderList] at hd
    | ipv6 v6 =>
        have : "".toList.head? = some '[' := by rw [← hd]; simp [renderOpaqueHost]
        revert this; decide

/-! ## Counterexample 4: `#url-representation` Missing `file` Non-Empty Path Invariant -/

/-- Counterexample 4: A `file` URL record with `path = .list []` satisfies `URLInvariant`,
yet violates `BaseURLInvariant` and leaves `file slash state`'s `base.path[0]` undefined. -/
theorem urlInvariant_file_empty_path_counterexample (uts : UTS46) (enc : QueryEncoder) :
    let badFileBase : URLRecord := { scheme := asciiFile, host := some .empty, path := .list [] }
    URLInvariant badFileBase ∧
    ¬ BaseURLInvariant badFileBase ∧
    badFileBase.path = .list [] ∧
    (basicURLParser_patched uts.toUTS46Oracle enc "file:/a" none).value.map (·.path) =
      some (.list [⟨"a", by decide⟩]) := by
  let badFileBase : URLRecord := { scheme := asciiFile, host := some .empty, path := .list [] }
  have hinv : URLInvariant badFileBase :=
    { scheme_valid := ⟨by decide, by decide⟩
      username_ascii := by decide
      password_ascii := by decide
      host_valid := Or.inl rfl
      credentials_guard := fun _ => ⟨rfl, rfl⟩
      port_guard := fun p hp => by cases hp
      path_valid := fun s hs => by cases hs
      query_ascii := fun q hq => by cases hq
      fragment_ascii := fun f hf => by cases hf }
  have hnbase : ¬ BaseURLInvariant badFileBase := by
    rintro ⟨_, hf⟩
    rcases hf rfl with ⟨segs, hpath, hne⟩
    cases hpath
    exact hne rfl
  have hfa : (basicURLParser_patched uts.toUTS46Oracle enc "file:/a" none).value.map (·.path) =
      some (.list [⟨"a", by decide⟩]) := by
    rw [basicURLParser_patched_eq_phasedParser]
    have hpre : preprocessInputList ("file:/a").toList = (("file:/a").toList, []) := by decide
    have hscan : scanSchemePrefixList ("file:/a").toList = some ("file", ['/', 'a']) := by decide
    have ha_c : String.ofList (utf8PercentEncodeCharList inPathEncodeSet 'a') = "a" := by
      have : utf8PercentEncodeCharList inPathEncodeSet 'a' = ['a'] := by decide
      rw [this]
    have ha_dd : isDoubleDotSegmentStr "a" = false := by decide
    have ha_sd : isSingleDotSegmentStr "a" = false := by decide
    have ha_wd : isWindowsDriveLetter "a" = false := by decide
    have ha_asc : toASCIIStringOrEmpty "a" = ⟨"a", by decide⟩ := Infra.ASCIIString.ext (by decide)
    have hfile_asc : toASCIIStringOrEmpty "file" = asciiFile := Infra.ASCIIString.ext (by decide)
    unfold phasedParser_patched phasedParserWith
    rw [hpre]; dsimp only; rw [hscan]
    simp [phaseFile, phaseFileSlash, phasePath, phasePathBody, applyPathSegment,
      ha_c, ha_dd, ha_sd, ha_wd, ha_asc, hfile_asc, asciiFile, appendPathSegment, Bikeshed2Lean.splitFirst]
  exact ⟨hinv, hnbase, rfl, hfa⟩

end

end URL.Proofs
