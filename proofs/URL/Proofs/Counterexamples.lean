import URL.Proofs.Equiv
import URL.Proofs.Serializer

/-!
# Edge-Case Witnesses & Specification Alignment Checks

Machine-checked witnesses against the natural WHATWG prose specification (`url.bs`):
1. BOM-stripped IPv4 domain (`"\uFEFF1.2.3.4"` and `"https://\uFEFF1.2.3.4/"`): `hostParser` and
   `basicURLParser` record `.ipv4NonASCIIInput` on `input` (matching `url.bs` `#concept-ipv4`), and
   no `#host-writing` / `#url-writing` derivation exists.
2. Empty / relative URLs with `base = none` (`""`, `"#frag"`, `"/a"`): rejected in both
   `basicURLParser` (with `.missingSchemeNonRelativeURL`) and `ValidURLDerivation` (`base ≠ null` in `#url-writing`).
3. Empty opaque host (`""`, `isOpaque = true`): `hostParser` returns `some .empty` with zero errors,
   while `ValidOpaqueHostDerivation` requires non-empty (`1*`) opaque hosts.
4. `file:` empty path (`{ scheme := "file", host := some .empty, path := .list [] }`): satisfies
   `URLInvariant` (`#url-representation`) while violating `BaseURLInvariant`, whereas parsing `"file:/a"`
   produces `.list ["a"]`.
-/

namespace URL

private theorem mem_intercalate_elem_ce {α : Type} (sep : α) (xs : List (List α)) (a : α) :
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

private def stripLeadingBOM : List Char → List Char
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
    ∀ c ∈ cs, isASCII c = true ∧ isForbiddenDomainCP c = false ∧ isStrictDomainDelimiter c = false ∧
      asciiLowerChar c = c := by
  simp only [isValidIPv4PartList, Bool.and_eq_true, List.all_eq_true] at h
  intro c hc
  have hd : isASCIIDigit c = true := h.1.1.2 c hc
  have hlt : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 := by
    simpa [isASCIIDigit, Bool.and_eq_true, decide_eq_true_eq] using hd
  have h1 : isASCII c = true := by simp only [isASCII, decide_eq_true_eq]; omega
  have htable : ∀ k : Nat, k < 10 →
      let ch := Char.ofNat (0x30 + k)
      isForbiddenDomainCP ch = false ∧ isStrictDomainDelimiter ch = false ∧ asciiLowerChar ch = ch := by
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
      (∀ c ∈ s.toList, isForbiddenDomainCP c = false ∧ isStrictDomainDelimiter c = false) ∧
      asciiLowercase s = s := by
  simp only [isValidIPv4String, Bool.and_eq_true, List.all_eq_true] at h
  have hlen : (splitOnChar '.' s.toList).length = 4 := eq_of_beq h.1
  have hne : s ≠ "" := by
    intro heq; subst heq; revert hlen; decide
  have hall : ∀ c ∈ s.toList,
      isASCII c = true ∧ isForbiddenDomainCP c = false ∧ isStrictDomainDelimiter c = false ∧
        asciiLowerChar c = c := by
    intro c hc
    have hmem : c ∈ List.intercalate ['.'] (splitOnChar '.' s.toList) := by
      rw [splitOnChar_intercalate '.' s.toList]; exact hc
    rcases mem_intercalate_elem_ce '.' (splitOnChar '.' s.toList) c hmem with ⟨seg, hseg, hcseg⟩ | rfl
    · exact isValidIPv4PartList_chars (h.2 seg hseg) c hcseg
    · decide
  refine ⟨hne, ?_, fun c hc => ⟨(hall c hc).2.1, (hall c hc).2.2.1⟩, ?_⟩
  · simp only [isASCIIString, List.all_eq_true]
    exact fun c hc => (hall c hc).1
  · apply String.ext
    simp only [asciiLowercase, String.toList_ofList]
    suffices ∀ cs : List Char, (∀ c ∈ cs, asciiLowerChar c = c) → cs.map asciiLowerChar = cs from
      this s.toList (fun c hc => (hall c hc).2.2.2)
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, hcs x List.mem_cons_self,
          ih (fun z hz => hcs z (List.mem_cons_of_mem _ hz))]

private theorem asciiLowerChar_props {c : Char}
    (ha : isASCII c = true) (hf : isForbiddenDomainCP c = false) (hd : isStrictDomainDelimiter c = false) :
    isASCII (asciiLowerChar c) = true ∧
      isForbiddenDomainCP (asciiLowerChar c) = false ∧
      isStrictDomainDelimiter (asciiLowerChar c) = false := by
  unfold asciiLowerChar
  split
  · next hu =>
    simp only [isASCIIUpperAlpha, Bool.and_eq_true, decide_eq_true_eq] at hu
    have htable : ∀ k : Nat, k < 26 →
        let ch := Char.ofNat (0x61 + k)
        isASCII ch = true ∧ isForbiddenDomainCP ch = false ∧ isStrictDomainDelimiter ch = false := by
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
  toASCII s _ :=
    let s' := String.ofList (stripLeadingBOM s.toList)
    if s' != "" && isASCIIString s' &&
        s'.toList.all (fun c => !isForbiddenDomainCP c && !isStrictDomainDelimiter c) then
      some (asciiLowercase s')
    else none
  strict_valid s r h := by
    dsimp only at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, isASCIIString, String.toList_ofList,
        List.all_eq_true, Bool.not_eq_true'] at hc
      refine ⟨?_, ?_, ?_⟩
      · intro hnil
        apply hc.1.1
        apply String.ext
        simpa [asciiLowercase] using congrArg String.toList hnil
      · simp only [isASCIIString, asciiLowercase, String.toList_ofList, List.all_map, List.all_eq_true]
        intro c hc'
        exact (asciiLowerChar_props (hc.1.2 c hc') (hc.2 c hc').1 (hc.2 c hc').2).1
      · simp only [asciiLowercase, String.toList_ofList, List.mem_map]
        rintro c ⟨orig, ho, rfl⟩
        exact (asciiLowerChar_props (hc.1.2 orig ho) (hc.2 orig ho).1 (hc.2 orig ho).2).2.1
    · cases h
  strict_ascii_eq_lower s r hasc h := by
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [isASCIIString] at hasc
      rw [stripLeadingBOM_ascii hasc, String.ofList_toList]
    · cases h
  strict_implies_relaxed s r _ h := h
  strict_ipv4 s hipv4 := by
    rcases isValidIPv4String_props hipv4 with ⟨hne, hasc, hch, hlow⟩
    have hsb : stripLeadingBOM s.toList = s.toList := by
      simp only [isASCIIString] at hasc
      exact stripLeadingBOM_ascii hasc
    have hcond : (String.ofList (stripLeadingBOM s.toList) != "" &&
        isASCIIString (String.ofList (stripLeadingBOM s.toList)) &&
        (String.ofList (stripLeadingBOM s.toList)).toList.all
          (fun c => !isForbiddenDomainCP c && !isStrictDomainDelimiter c)) = true := by
      rw [hsb, String.ofList_toList]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hasc, List.all_eq_true, Bool.not_eq_true']
      exact ⟨⟨hne, trivial⟩, fun c hc => hch c hc⟩
    dsimp only
    simp only [hcond, ↓reduceIte]
    rw [hsb, String.ofList_toList, hlow]
  strict_no_delimiters s r h := by
    intro c hc
    dsimp only at h
    split at h
    · next hcnd =>
      clear h
      simp only [Bool.and_eq_true, String.toList_ofList, List.all_eq_true, Bool.not_eq_true'] at hcnd
      suffices ∀ cs, (∀ x ∈ stripLeadingBOM cs, isStrictDomainDelimiter x = false) →
          ∀ x ∈ cs, isStrictDomainDelimiter x = false by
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
  leading_bom_ignored s := by
    simp only [String.toList_append]
    have hbom : stripLeadingBOM (("\uFEFF").toList ++ s.toList) = stripLeadingBOM s.toList := by
      have : ("\uFEFF").toList = ['\uFEFF'] := rfl
      rw [this, List.singleton_append]
      rfl
    rw [hbom]

theorem uts46_satisfiable : Nonempty UTS46 := ⟨counterexampleUTS46⟩

/-! ## Edge Case 1: BOM-Stripped IPv4 (`\uFEFF1.2.3.4`) -/

/-- No `#host-writing` derivation exists for `"\uFEFF1.2.3.4"`, for ANY `UTS46`. -/
theorem no_valid_host_bom_ipv4 (uts : UTS46) :
    ¬ ∃ d : ValidHostDerivation uts.toASCII, d.render = "\uFEFF1.2.3.4" := by
  rintro ⟨d, hd⟩
  cases d with
  | ipv6 ps =>
      have : ("\uFEFF1.2.3.4").toList.head? = some '[' := by
        rw [← hd]; simp [ValidHostDerivation.render, String.toList_append]
      revert this; decide
  | ipv4 v4 =>
      have hasc : isASCIIString "\uFEFF1.2.3.4" = true := by
        rw [← hd]; exact v4.isASCIIString
      revert hasc; decide
  | domain dom =>
      simp only [ValidHostDerivation.render] at hd
      have hv := dom.valid
      unfold isValidDomain at hv
      have hbom : dom.domain = "\uFEFF" ++ "1.2.3.4" := hd
      have hdom_val : (domainParser uts.toASCII ("\uFEFF" ++ "1.2.3.4") true).value = some "1.2.3.4" := by
        unfold domainParser
        rw [uts.leading_bom_ignored "1.2.3.4", uts.strict_ipv4 "1.2.3.4" (by decide)]
        simp only [↓reduceIte]
      rw [hbom, hdom_val] at hv
      revert hv; decide

/-- For EVERY `UTS46`, `hostParser` records `.ipv4NonASCIIInput` on `"\uFEFF1.2.3.4"` and no
`ValidHostDerivation` exists. -/
theorem hostParser_bom_ipv4_counterexample (uts : UTS46) :
    hostParser uts.toASCII "\uFEFF1.2.3.4" false = ⟨some (.ipv4 0x01020304), [.ipv4NonASCIIInput]⟩ ∧
    ¬ ∃ d : ValidHostDerivation uts.toASCII, d.render = "\uFEFF1.2.3.4" := by
  have hpct : hasPercentEncodedByte "\uFEFF1.2.3.4" = false := by decide
  have hdec : utf8DecodeWithoutBOM (percentDecodeString "\uFEFF1.2.3.4") = "1.2.3.4" := by
    rw [utf8DecodeWithoutBOM_percentDecode_of_no_pct (by decide)]
    decide
  have hend : endsInNumber "1.2.3.4" = true := by decide
  have hasc : isASCIIString "\uFEFF1.2.3.4" = false := by decide
  have hasc1 : isASCIIString "1.2.3.4" = true := by decide
  have hlow : asciiLowercase "1.2.3.4" = "1.2.3.4" := by decide
  have hnf : ("1.2.3.4").toList.any isForbiddenDomainCP = false := by decide
  have hv4 : ipv4Parser "1.2.3.4" = ⟨some 0x01020304, []⟩ := by decide
  have h1234 : uts.toASCII "1.2.3.4" true = some "1.2.3.4" := uts.strict_ipv4 "1.2.3.4" (by decide)
  have hdom : domainParser uts.toASCII "1.2.3.4" false = ⟨some "1.2.3.4", []⟩ := by
    unfold domainParser
    dsimp only
    rw [h1234]
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hasc1, hlow, hnf, Bool.or_false]
    decide
  refine ⟨?_, no_valid_host_bom_ipv4 uts⟩
  simp [hostParser, hpct, hdec, hdom, hend, hasc, hv4]

/-- For EVERY `UTS46` and `QueryEncodeFn`, `"https://\uFEFF1.2.3.4/"` triggers
`.ipv4NonASCIIInput` and admits no `ValidURLDerivation uts.toASCII none`. -/
theorem urlParser_bom_ipv4_counterexample (uts : UTS46) (enc : QueryEncodeFn) :
    let expected : URLRecord := { scheme := "https", host := some (.ipv4 0x01020304), path := .list [""] }
    basicURLParser uts.toASCII enc "https://\uFEFF1.2.3.4/" none true = ⟨some expected, [.ipv4NonASCIIInput]⟩ ∧
    ¬ ∃ d : ValidURLDerivation uts.toASCII none, renderURLGrammar d = "https://\uFEFF1.2.3.4/" := by
  have hhost := (hostParser_bom_ipv4_counterexample uts).1
  have hpre : preprocessInputList "https://\uFEFF1.2.3.4/" true =
      ("https://\uFEFF1.2.3.4/".toList, []) := by decide
  have hscan : scanSchemePrefixList "https://\uFEFF1.2.3.4/".toList =
      some ("https", ['/', '/', '\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/']) := by decide
  have hparse : basicURLParser uts.toASCII enc "https://\uFEFF1.2.3.4/" none true =
      ⟨some { scheme := "https", host := some (.ipv4 0x01020304), path := .list [""] }, [.ipv4NonASCIIInput]⟩ := by
    unfold basicURLParser
    rw [basicURLParserFull_eq_phasedParser]
    unfold phasedParser phasedParserWith
    rw [hpre]; dsimp only; rw [hscan]; dsimp only
    simp [phaseAfterScheme, URLRecord.isSpecial, isSpecialScheme, phaseIgnoreSlashesAuthority,
      stripLeadingIgnoreSlashes, phaseAuthority, splitFirstChar, isAuthDelim, splitLastChar,
      phaseHostPort, splitHostPort, show String.ofList ['\uFEFF', '1', '.', '2', '.', '3', '.', '4'] = "\uFEFF1.2.3.4" from rfl,
      hhost, phasePathStart, phasePath, phasePathBody, applyPhasePathSegment,
      isDoubleDotSegment, isSingleDotSegment, asciiLowercase, appendPathSegment, isWindowsDriveLetter,
      isWindowsDriveLetterList]
  refine ⟨hparse, ?_⟩
  rintro ⟨d, hd⟩
  have hzero := basicURLParser_complete uts enc (base := none) d
  rw [hd, hparse] at hzero
  have herr := congrArg ParseOutcome.errors hzero
  cases herr

/-! ## Edge Case 2: Non-Null Base Requirement (`base = none`) -/

/-- `""`, `"#frag"`, and `"/a"` fail with `.missingSchemeNonRelativeURL` when `base = none`,
and admit no `ValidURLDerivation uts.toASCII none` (`#url-writing`). -/
theorem no_base_rejected_counterexample (uts : UTS46) (enc : QueryEncodeFn) :
    basicURLParser uts.toASCII enc "" none true = ⟨none, [.missingSchemeNonRelativeURL]⟩ ∧
    basicURLParser uts.toASCII enc "#frag" none true = ⟨none, [.missingSchemeNonRelativeURL]⟩ ∧
    basicURLParser uts.toASCII enc "/a" none true = ⟨none, [.missingSchemeNonRelativeURL]⟩ ∧
    (¬ ∃ d : ValidURLDerivation uts.toASCII none, renderURLGrammar d = "") ∧
    (¬ ∃ d : ValidURLDerivation uts.toASCII none, renderURLGrammar d = "#frag") ∧
    (¬ ∃ d : ValidURLDerivation uts.toASCII none, renderURLGrammar d = "/a") := by
  have hp₁ : basicURLParser uts.toASCII enc "" none true = ⟨none, [.missingSchemeNonRelativeURL]⟩ := by
    unfold basicURLParser
    rw [basicURLParserFull_eq_phasedParser]
    have hpre : preprocessInputList "" true = ([], []) := by decide
    unfold phasedParser phasedParserWith
    rw [hpre]; dsimp only
    simp [scanSchemePrefixList, phaseNoScheme]
  have hp₂ : basicURLParser uts.toASCII enc "#frag" none true = ⟨none, [.missingSchemeNonRelativeURL]⟩ := by
    unfold basicURLParser
    rw [basicURLParserFull_eq_phasedParser]
    have hpre : preprocessInputList "#frag" true = ("#frag".toList, []) := by decide
    have hsc : scanSchemePrefixList "#frag".toList = none := by decide
    unfold phasedParser phasedParserWith
    rw [hpre]; dsimp only; rw [hsc]; simp [phaseNoScheme]
  have hp₃ : basicURLParser uts.toASCII enc "/a" none true = ⟨none, [.missingSchemeNonRelativeURL]⟩ := by
    unfold basicURLParser
    rw [basicURLParserFull_eq_phasedParser]
    have hpre : preprocessInputList "/a" true = ("/a".toList, []) := by decide
    have hsc : scanSchemePrefixList "/a".toList = none := by decide
    unfold phasedParser phasedParserWith
    rw [hpre]; dsimp only; rw [hsc]; simp [phaseNoScheme]
  have hno : ∀ s, (basicURLParser uts.toASCII enc s none true = ⟨none, [.missingSchemeNonRelativeURL]⟩) →
      ¬ ∃ d : ValidURLDerivation uts.toASCII none, renderURLGrammar d = s := by
    intro s hs ⟨d, hd⟩
    have hz := basicURLParser_complete uts enc (base := none) d
    rw [hd, hs] at hz
    cases hz
  exact ⟨hp₁, hp₂, hp₃, hno "" hp₁, hno "#frag" hp₂, hno "/a" hp₃⟩

/-! ## Edge Case 3: Empty Opaque Host (`""`, `isOpaque = true`) -/

/-- `""` parses with `isOpaque = true` to `some .empty` with zero errors, whereas
`ValidOpaqueHostDerivation` requires non-empty (`1*`) opaque hosts. -/
theorem opaque_empty_host_counterexample (uts : UTS46) :
    hostParser uts.toASCII "" true = ⟨some .empty, []⟩ ∧
    ¬ ∃ d : ValidOpaqueHostDerivation, d.render = "" := by
  have hopq : opaqueHostParser "" = ⟨some .empty, []⟩ := by decide
  have hcs : ("" : String).toList = [] := by decide
  refine ⟨?_, ?_⟩
  · unfold hostParser
    simp [hcs, hopq]
  · rintro ⟨d, hd⟩
    cases d with
    | units us hne _ =>
        cases us with
        | nil => exact hne rfl
        | cons u _ =>
            cases u with
            | cp c => simp [ValidOpaqueHostDerivation.render, renderURLUnits, renderURLUnitsList, URLUnit.renderList] at hd
            | pct h1 h2 => simp [ValidOpaqueHostDerivation.render, renderURLUnits, renderURLUnitsList, URLUnit.renderList] at hd
    | ipv6 v6 =>
        have : "".toList.head? = some '[' := by
          rw [← hd]; simp [ValidOpaqueHostDerivation.render, String.toList_append]
        revert this; decide

/-! ## Edge Case 4: `#url-representation` Missing `file` Non-Empty Path Invariant -/

/-- A `file` URL record with `path = .list []` satisfies `URLInvariant`, yet violates
`BaseURLInvariant`, while parsing `"file:/a"` yields `.list ["a"]`. -/
theorem urlInvariant_file_empty_path_counterexample (uts : UTS46) (enc : QueryEncodeFn) :
    let badFileBase : URLRecord := { scheme := "file", host := some .empty, path := .list [] }
    URLInvariant badFileBase ∧
    ¬ BaseURLInvariant badFileBase ∧
    (basicURLParser uts.toASCII enc "file:/a" none true).value.map (·.path) = some (.list ["a"]) := by
  let badFileBase : URLRecord := { scheme := "file", host := some .empty, path := .list [] }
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
  have hfa : (basicURLParser uts.toASCII enc "file:/a" none true).value.map (·.path) = some (.list ["a"]) := by
    unfold basicURLParser
    rw [basicURLParserFull_eq_phasedParser]
    have hpre : preprocessInputList "file:/a" true = ("file:/a".toList, []) := by decide
    have hscan : scanSchemePrefixList "file:/a".toList = some ("file", ['/', 'a']) := by decide
    have ha_c : String.ofList (utf8PercentEncodeCharList inPathEncodeSet ['a']) = "a" := by
      have : utf8PercentEncodeCharList inPathEncodeSet ['a'] = ['a'] := by decide
      rw [this]
    have ha_dd : isDoubleDotSegment "a" = false := by decide
    have ha_sd : isSingleDotSegment "a" = false := by decide
    have ha_wd : isWindowsDriveLetter "a" = false := by decide
    unfold phasedParser phasedParserWith
    rw [hpre]; dsimp only; rw [hscan]
    simp [phaseAfterScheme, phaseFile, phaseFileSlash, phasePath, phasePathBody, applyPhasePathSegment,
      ha_c, ha_dd, ha_sd, ha_wd, appendPathSegment, splitFirstChar]
  exact ⟨hinv, hnbase, hfa⟩

end URL
