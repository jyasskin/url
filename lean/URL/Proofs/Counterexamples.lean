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
   and `"/a"` satisfy `ValidURLParseTree_unmodified none`, yet `basicURLParser_unmodified` fails
   with `.missingSchemeNonRelativeURL` (and patched `ValidURLParseTree none` rejects them).
3. Empty opaque host (`""` with `isOpaque = true`): `hostParser` returns `some .empty` with zero
   validation errors, whereas `ValidOpaqueHostParseTree` requires non-empty (`1*`) opaque hosts.
4. `#url-representation` missing `file` non-empty path invariant: `{ scheme := "file",
   host := some .empty, path := .list [] }` satisfies `URLRecord.Invariant`, yet violates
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

/-- Historical unmodified host parser modeling `url/url.bs:1140` (checks `isASCIIString domain`
instead of `isASCIIString inp` on IPv4-like domains). -/
def hostParser_unmodified (inp : String) (isOpaque : Bool) : ParseOutcome Host :=
  match inp.toList with
  | '[' :: rest =>
      if rest.getLast? != some ']' then
        ⟨none, [.ipv6Unclosed]⟩
      else
        let inner := String.ofList rest.dropLast
        let res := ipv6Parser inner
        ⟨res.value.map .ipv6Address, res.errors⟩
  | _ =>
    if isOpaque then
      opaqueHostParser inp
    else
      let errs1 := if hasPercentEncodedByte inp then [.domainPercentEncoded] else []
      let domain := utf8DecodeWithoutBOM (percentDecodeString inp)
      let domRes := domainParser domain false
      let errs2 := errs1 ++ domRes.errors
      match domRes.value with
      | none => ⟨none, errs2⟩
      | some asciiDomain =>
          if endsInNumber asciiDomain.val asciiDomain.nonEmpty_isIdentical then
            let errs3 := if !isASCIIString domain then errs2 ++ [.ipv4NonASCIIInput] else errs2
            let v4Res := ipv4Parser asciiDomain.val
            ⟨v4Res.value.map .ipv4Address, errs3 ++ v4Res.errors⟩
          else
            ⟨some (.domain asciiDomain), errs2⟩

/-- Historical unmodified 5-phase URL parser using `hostParser_unmodified`. -/
def phasedParser_unmodified (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  phasedParserWith hostParser_unmodified enc input base

/-- Historical unmodified URL parser state machine using `hostParser_unmodified`. -/
def basicURLParser_unmodified (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  basicURLParserClean hostParser_unmodified enc input base

theorem basicURLParser_unmodified_eq_phasedParser (enc : QueryEncoder)
    (input : String) (base : Option URLRecord := none) :
    basicURLParser_unmodified enc input base = phasedParser_unmodified enc input base :=
  basicURLParserWith_eq_phasedParserWith hostParser_unmodified enc input base

/-- Historical unmodified `#url-writing` grammar (without `base ≠ null` guard on relative URLs). -/
inductive ValidURLParseTree_unmodified (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment false base)
  deriving Repr

/-- Render function for `ValidURLParseTree_unmodified`. -/
def renderURLGrammar_unmodified {base : Option URLRecord} :
    ValidURLParseTree_unmodified base → String
  | .absolute abs f? => abs.render ++ (f?.map (fun f => "#" ++ f.render) |>.getD "")
  | .relative rel => rel.render

/-! ## Check 1: BOM-Prefixed IPv4 (`\uFEFF1.2.3.4`) under Spec-Accurate `Encoding.utf8DecodeWithoutBOM` -/

private theorem validIPv4_chars_valid (v4 : ValidIPv4AddressParseTree) (c : Char)
    (hc : c ∈ v4.render.toList) :
    (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨ c = '.' := by
  have hmem : c ∈ List.intercalate ['.'] [v4.firstPart.chars, v4.secondPart.chars, v4.thirdPart.chars, v4.fourthPart.chars] := by
    simpa [ValidIPv4AddressParseTree.render, ValidIPv4AddressParseTree.renderList] using hc
  rcases mem_intercalate_elem '.' [v4.firstPart.chars, v4.secondPart.chars, v4.thirdPart.chars, v4.fourthPart.chars] c hmem with
    ⟨seg, hseg, hcseg⟩ | rfl
  · have hpart : isValidIPv4PartList seg = true := by
      rcases List.mem_cons.mp hseg with rfl | hseg
      · exact v4.firstPart.valid
      · rcases List.mem_cons.mp hseg with rfl | hseg
        · exact v4.secondPart.valid
        · rcases List.mem_cons.mp hseg with rfl | hseg
          · exact v4.thirdPart.valid
          · rcases List.mem_cons.mp hseg with rfl | hseg
            · exact v4.fourthPart.valid
            · cases hseg
    simp only [isValidIPv4PartList, Bool.and_eq_true, List.all_eq_true] at hpart
    left
    simpa [isASCIIDigit, Infra.isASCIIDigit, Bool.and_eq_true, decide_eq_true_eq] using hpart.1.1.2 c hcseg
  · right; rfl

private theorem endsInNumber_1234 : endsInNumber ⟨"1.2.3.4", by decide⟩ (by decide) = true := by
  let d : ValidIPv4AddressParseTree :=
    ⟨⟨['1'], by decide⟩, ⟨['2'], by decide⟩, ⟨['3'], by decide⟩, ⟨['4'], by decide⟩⟩
  exact d.endsInNumber_true

/-- No patched `#host-writing` derivation exists for `"\uFEFF1.2.3.4"`. -/
theorem no_valid_host_bom_ipv4 :
    ¬ ∃ d : ValidHostParseTree, d.render = "\uFEFF1.2.3.4" := by
  rintro ⟨d, hd⟩
  cases d with
  | ipv6 ps =>
      have : ("\uFEFF1.2.3.4").toList.head? = some '[' := by
        rw [← hd]; simp [ValidHostParseTree.render, ValidIPv6AddressParseTree.render]
      revert this; decide
  | ipv4 v4 =>
      have hhead : '\uFEFF' ∈ (ValidHostParseTree.render (.ipv4 v4)).toList := by
        rw [hd]; decide
      have hasc : isASCII '\uFEFF' = true := by
        simp only [ValidHostParseTree.render] at hhead
        rcases validIPv4_chars_valid v4 '\uFEFF' hhead with ⟨_, hdec⟩ | hdot
        · simp only [isASCII, Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.zero_le _, Nat.le_trans hdec (by decide)⟩
        · cases hdot
      revert hasc; decide
  | domain dom =>
      simp only [ValidHostParseTree.render] at hd
      have hbom : dom.raw = "\uFEFF" ++ "1.2.3.4" := hd
      have hta := dom.strictValid
      rw [hbom, domainParserToASCII_leading_bom_ignored] at hta
      rcases domainParserToASCII_strict_ipv4 "1.2.3.4" (by decide) with ⟨r1234, h1234, hrval⟩
      rw [h1234] at hta
      simp only [Option.some.injEq] at hta
      have hta_val : r1234.val = dom.asciiDomain.val := congrArg Subtype.val hta
      have hbad : endsInNumber r1234.val r1234.nonEmpty_isIdentical = false := by
        simpa [hta_val] using dom.doesNotEndInNumber
      rcases r1234 with ⟨⟨rv, hva⟩, hne⟩
      dsimp only at hrval hbad
      subst hrval
      rw [endsInNumber_1234] at hbad; cases hbad

/-- Under spec-accurate compiled `Encoding.utf8DecodeWithoutBOM` (`encoding.bs:1101-1111`, which
preserves a leading `0xEF 0xBB 0xBF` BOM), BOTH `hostParser_unmodified` (checking `isASCIIString domain`)
and `hostParser_patched` (checking `isASCIIString input`) record `.ipv4NonASCIIInput` on `"\uFEFF1.2.3.4"`,
and no `ValidHostParseTree` exists. -/
theorem hostParser_bom_ipv4_records_error :
    hostParser_unmodified "\uFEFF1.2.3.4" false = ⟨some (.ipv4Address 0x01020304), [.ipv4NonASCIIInput]⟩ ∧
    hostParser_patched "\uFEFF1.2.3.4" false = ⟨some (.ipv4Address 0x01020304), [.ipv4NonASCIIInput]⟩ ∧
    ¬ ∃ d : ValidHostParseTree, d.render = "\uFEFF1.2.3.4" := by
  have hpct : hasPercentEncodedByte "\uFEFF1.2.3.4" = false := by decide
  have hdec : utf8DecodeWithoutBOM (percentDecodeString "\uFEFF1.2.3.4") = "\uFEFF1.2.3.4" :=
    utf8DecodeWithoutBOM_percentDecode_of_no_pct hpct
  have hend : endsInNumber ⟨"1.2.3.4", by decide⟩ (by decide) = true := endsInNumber_1234
  have hasc2 : isASCIIString "\uFEFF1.2.3.4" = false := by decide
  have hv4 : ipv4Parser ⟨"1.2.3.4", by decide⟩ = ⟨some 0x01020304, []⟩ := by
    rw [ipv4Parser_eq_clean]; decide
  rcases domainParserToASCII_strict_ipv4 "1.2.3.4" (by decide) with ⟨r1234, h1234, hrval⟩
  have hr_eq : r1234 = ⟨⟨"1.2.3.4", by decide⟩, by decide⟩ :=
    Domain.ext (Infra.ASCIIString.ext hrval)
  subst hr_eq
  have hbom_st : domainParserToASCII "\uFEFF1.2.3.4" true = some ⟨⟨"1.2.3.4", by decide⟩, by decide⟩ := by
    have h := domainParserToASCII_leading_bom_ignored "1.2.3.4" true
    simpa [h1234] using h
  have hbom_rel : domainParserToASCII "\uFEFF1.2.3.4" false = some ⟨"1.2.3.4", by decide⟩ :=
    domainParserToASCII_strict_implies_relaxed "\uFEFF1.2.3.4" ⟨⟨"1.2.3.4", by decide⟩, by decide⟩ hbom_st
  have hdom : domainParser "\uFEFF1.2.3.4" false =
      ⟨some ⟨⟨"1.2.3.4", by decide⟩, by decide⟩, []⟩ := by
    unfold domainParser Bikeshed2Lean.runParseM
    dsimp only
    simp only [parseM_run_bind, parseM_run_ite, parseM_run_dite, parseM_run_pure,
      parseM_run_fail, Bikeshed2Lean.isIdentical, show (false == true) = false from rfl,
      Bool.false_eq_true, ↓reduceIte,
      hbom_st, Option.isNone_some, show Infra.isASCIIString "\uFEFF1.2.3.4" = false from hasc2,
      ↓reduceDIte, hbom_rel]
    decide
  refine ⟨?_, ?_, no_valid_host_bom_ipv4⟩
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
      parseM_run_pure, Bikeshed2Lean.isIdentical, hsw,
      show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hpct, show String.ofList (Encoding.utf8DecodeWithoutBOM (Bikeshed2Lean.SeqLike.toList (percentDecodeString "\uFEFF1.2.3.4"))) = "\uFEFF1.2.3.4" from hdec,
      hdom, hend, show Infra.isASCIIString "\uFEFF1.2.3.4" = false from hasc2,
      hv4, Bool.not_false, List.nil_append, List.append_nil]

private theorem nonIPv6Host_no_auth_delims
    (h : ValidHostParseTree) (hn6 : ∀ ps, h ≠ .ipv6 ps) :
    ∀ c ∈ h.render.toList, c ≠ '/' ∧ c ≠ ':' ∧ c ≠ '?' ∧ c ≠ '#' := by
  intro c hc
  cases h with
  | ipv6 ps => exact False.elim (hn6 ps rfl)
  | domain dom =>
      simp only [ValidHostParseTree.render] at hc
      have hd := domainParserToASCII_strict_no_delimiters dom.raw _ dom.strictValid c hc
      simp only [isURLHostDelimiter, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hd
      rcases hd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsl, _⟩, hq⟩, hha⟩, hcol⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      exact ⟨hsl, hcol, hq, hha⟩
  | ipv4 v4 =>
      simp only [ValidHostParseTree.render] at hc
      rcases validIPv4_chars_valid v4 c hc with ⟨h1, h2⟩ | rfl
      · have hne_s : c ≠ '/' := fun he => by subst he; revert h1; decide
        have hne_c : c ≠ ':' := fun he => by subst he; revert h2; decide
        have hne_q : c ≠ '?' := fun he => by subst he; revert h2; decide
        have hne_h : c ≠ '#' := fun he => by subst he; revert h1; decide
        exact ⟨hne_s, hne_c, hne_q, hne_h⟩
      · decide

private theorem scanSchemePrefixList_exact (pre tail : List Char)
    (hpre : ∃ c0 rest, pre = c0 :: rest ∧ isASCIIAlpha c0 = true ∧ ∀ x ∈ rest, isURLSchemeContinuationChar x = true) :
    scanSchemePrefixList (pre ++ ':' :: tail) =
      some (String.ofList (pre.map asciiLowerChar), tail) := by
  rcases hpre with ⟨c0, rest, rfl, hc0, hrest⟩
  have hsp : splitFirstChar (fun c => !isURLSchemeContinuationChar c) (rest ++ ':' :: tail) =
      (rest, some (':', tail)) := by
    apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
    refine ⟨rfl, fun x hx => ?_, by decide⟩
    simp [hrest x hx]
  simp only [List.cons_append, scanSchemePrefixList, hc0, ↓reduceIte, hsp]

private theorem validURLScheme_chars_split (s : ValidURLScheme) (tail : List Char) :
    scanSchemePrefixList (s.raw.toList ++ ':' :: tail) = some (s.lowercase, tail) := by
  have hvalid := s.valid
  cases hcs : s.raw.toList with
  | nil => simp [isURLSchemeString, hcs] at hvalid
  | cons c0 rest =>
      simp only [isURLSchemeString, hcs, Bool.and_eq_true, List.all_eq_true] at hvalid
      have hres := scanSchemePrefixList_exact (c0 :: rest) tail ⟨c0, rest, rfl, hvalid.1, hvalid.2⟩
      rw [← hcs] at hres
      simpa [ValidURLScheme.lowercase, asciiLowercase, Infra.asciiLowercase, hcs] using hres

/-- Under spec-accurate compiled `Encoding.utf8DecodeWithoutBOM`, for EVERY `QueryEncoder`,
both `basicURLParser_unmodified` and `basicURLParser_patched` record `.ipv4NonASCIIInput` on
`"https://\uFEFF1.2.3.4/"`, and no `ValidURLParseTree none` exists for it. -/
theorem urlParser_bom_ipv4_records_error (enc : QueryEncoder) :
    let expected : URLRecord :=
      { scheme := ⟨"https", by decide⟩, host := some (.ipv4Address 0x01020304), path := .list [Infra.ASCIIString.empty] }
    basicURLParser_unmodified enc "https://\uFEFF1.2.3.4/" none = ⟨some expected, [.ipv4NonASCIIInput]⟩ ∧
    basicURLParser_patched enc "https://\uFEFF1.2.3.4/" none = ⟨some expected, [.ipv4NonASCIIInput]⟩ ∧
    ¬ ∃ d : ValidURLParseTree none, d.render = "https://\uFEFF1.2.3.4/" := by
  rcases hostParser_bom_ipv4_records_error with ⟨hunm, hpat, hnohost⟩
  have hpre : preprocessInputList ("https://\uFEFF1.2.3.4/").toList =
      (("https://\uFEFF1.2.3.4/").toList, []) := by decide
  have hscan : scanSchemePrefixList ("https://\uFEFF1.2.3.4/").toList =
      some ("https", ['/', '/', '\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/']) := by decide
  have hdd_emp : isDoubleDotSegmentString "" = false := by decide
  have hsd_emp : isSingleDotSegmentString "" = false := by decide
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
        | opaqueBaseFragment _ hb _ _ => cases hb
        | nonOpaqueBase hbase _ _ _ => cases hbase.1
    | absolute abs f? =>
        have hlist : (@ValidURLParseTree.render none (.absolute abs f?)).toList = ("https://\uFEFF1.2.3.4/").toList :=
          congrArg String.toList hd
        cases abs with
        | file s hf body q? =>
            have hcs : (@ValidURLParseTree.render none (.absolute (.file s hf body q?) f?)).toList =
                s.raw.toList ++ ':' :: (body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList := by
              simp [ValidURLParseTree.render, ValidAbsoluteURL.render, String.toList_append]
            rw [hcs] at hlist
            have hs1 := validURLScheme_chars_split s
                (body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList
            rw [hlist, hscan] at hs1
            have hs_eq : s.lowercase = "https" := by
              injection hs1 with hs'; exact (Prod.mk.inj hs').1.symm
            have hkf := hf
            simp only [ValidURLScheme.kind, hs_eq] at hkf
            revert hkf; decide
        | nonSpecial s hnsp body q? =>
            have hcs : (@ValidURLParseTree.render none (.absolute (.nonSpecial s hnsp body q?) f?)).toList =
                s.raw.toList ++ ':' :: (body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList := by
              simp [ValidURLParseTree.render, ValidAbsoluteURL.render, String.toList_append]
            rw [hcs] at hlist
            have hs1 := validURLScheme_chars_split s
                (body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList
            rw [hlist, hscan] at hs1
            have hs_eq : s.lowercase = "https" := by
              injection hs1 with hs'; exact (Prod.mk.inj hs').1.symm
            have hkn := hnsp
            simp only [ValidURLScheme.kind, hs_eq] at hkn
            revert hkn; decide
        | special s hsp sr q? =>
            have hcs : (@ValidURLParseTree.render none (.absolute (.special s hsp sr q?) f?)).toList =
                s.raw.toList ++ ':' :: ('/' :: '/' :: sr.host.render.toList ++
                  ((sr.port.map (fun p => ":" ++ p.raw) |>.getD "") ++
                    (sr.path.map (·.render) |>.getD "") ++
                    (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                    (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList) := by
              simp [ValidURLParseTree.render, ValidAbsoluteURL.render, ValidSchemeRelativeSpecial.render,
                String.toList_append]
            rw [hcs] at hlist
            have hs1 := validURLScheme_chars_split s
                ('/' :: '/' :: sr.host.render.toList ++
                  ((sr.port.map (fun p => ":" ++ p.raw) |>.getD "") ++
                    (sr.path.map (·.render) |>.getD "") ++
                    (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                    (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList)
            rw [hlist, hscan] at hs1
            have hcons := (Prod.mk.inj (Option.some.inj hs1)).2
            have htail : sr.host.render.toList ++
                ((sr.port.map (fun p => ":" ++ p.raw) |>.getD "") ++
                  (sr.path.map (·.render) |>.getD "") ++
                  (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList =
                ['\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/'] := by
              have hcons' := hcons.symm
              exact List.cons.inj (List.cons.inj hcons').2 |>.2
            have hn6 : ∀ ps, sr.host ≠ .ipv6 ps := by
              rintro ps heq
              rw [heq] at htail
              simp [ValidHostParseTree.render, String.toList_append] at htail
            have hno := nonIPv6Host_no_auth_delims sr.host hn6
            have hsplit : splitFirstChar (fun c => c == '/' || c == ':' || c == '?' || c == '#')
                ['\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/'] =
                (['\uFEFF', '1', '.', '2', '.', '3', '.', '4'], some ('/', [])) := by decide
            have hsuf :
                ((sr.port.map (fun p => ":" ++ p.raw) |>.getD "") ++
                  (sr.path.map (·.render) |>.getD "") ++
                  (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")) = "" ∨
                ∃ d rem, ((sr.port.map (fun p => ":" ++ p.raw) |>.getD "") ++
                  (sr.path.map (·.render) |>.getD "") ++
                  (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                  (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList = d :: rem ∧
                  (d = ':' ∨ d = '/' ∨ d = '?' ∨ d = '#') := by
              have hcol : ":".toList = [':'] := rfl
              have hqm : "?".toList = ['?'] := rfl
              have hha : "#".toList = ['#'] := rfl
              cases sr.port with
              | some p =>
                  right
                  cases hs : ((":" ++ p.raw) ++ (sr.path.map (·.render) |>.getD "") ++
                      (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
                      (f?.map (fun f => "#" ++ f.render) |>.getD "")).toList with
                  | nil =>
                      simp [String.toList_append, hcol] at hs
                  | cons d rem =>
                      have h1 := hs
                      simp [String.toList_append, hcol] at h1
                      exact ⟨d, rem, hs, Or.inl h1.1.symm⟩
              | none =>
                  cases sr.path with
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
              have hmem : '/' ∈ sr.host.render.toList := by rw [htail]; decide
              exact (hno '/' hmem).1 rfl
            · rw [hrem] at htail
              have hsp1 : splitFirstChar (fun c => c == '/' || c == ':' || c == '?' || c == '#')
                  (sr.host.render.toList ++ d :: rem) =
                  (sr.host.render.toList, some (d, rem)) := by
                apply (splitFirstChar_eq_some_iff _ _ _ _ _).mpr
                refine ⟨rfl, (fun x hx => ?_), ?_⟩
                · rcases hno x hx with ⟨h1, h2, h3, h4⟩
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
                  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
                · rcases hd_del with rfl | rfl | rfl | rfl <;> decide
              rw [htail, hsplit] at hsp1
              have hfst : sr.host.render.toList = ['\uFEFF', '1', '.', '2', '.', '3', '.', '4'] :=
                (congrArg Prod.fst hsp1).symm
              exact hnohost ⟨sr.host, String.ext hfst⟩

/-! ## Counterexample 2: Unmodified `#url-writing` with `base = none` -/

private def emptyPathSegment : ValidURLPathSegment :=
  ⟨[], fun _ h => by cases h⟩

private def charPathSegment (c : Char) (hc : isURLCodePoint c = true) (hns : c ≠ '/') (hnq : c ≠ '?') :
    ValidURLPathSegment :=
  ⟨[.codePoint c], fun u hu => by
    simp only [List.mem_singleton] at hu
    subst hu
    simp [URLUnit.isValid, hc, hns, hnq]⟩

private def makeUnmodifiedRelative (body : ValidRelativeBody none)
    (f? : Option ValidURLFragment) : ValidURLParseTree_unmodified none :=
  .relative (.nonOpaqueBase (fun _ h => by cases h) body none f?)

/-- Counterexample 2: `""`, `"#frag"`, and `"/a"` satisfy `ValidURLParseTree_unmodified none`,
yet `basicURLParser_unmodified` fails with `.missingSchemeNonRelativeURL` and patched
`ValidURLParseTree none` rejects them. -/
theorem unmodified_grammar_no_base_counterexample (enc : QueryEncoder) :
    (∃ d₁ d₂ d₃ : ValidURLParseTree_unmodified none,
      renderURLGrammar_unmodified d₁ = "" ∧
      renderURLGrammar_unmodified d₂ = "#frag" ∧
      renderURLGrammar_unmodified d₃ = "/a") ∧
    basicURLParser_unmodified enc "" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ ∧
    basicURLParser_unmodified enc "#frag" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ ∧
    basicURLParser_unmodified enc "/a" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ ∧
    (¬ ∃ d : ValidURLParseTree none, d.render = "") ∧
    (¬ ∃ d : ValidURLParseTree none, d.render = "#frag") ∧
    (¬ ∃ d : ValidURLParseTree none, d.render = "/a") := by
  let prEmpty : ValidPathRelativeSchemeLess :=
    { path := ⟨[emptyPathSegment], by simp, trivial⟩
      noSchemePrefix := by decide }
  let d₁ : ValidURLParseTree_unmodified none :=
    makeUnmodifiedRelative (.pathRelativeSchemeLess prEmpty) none
  let fragUnits : ValidURLFragment :=
    ⟨[.codePoint 'f', .codePoint 'r', .codePoint 'a', .codePoint 'g'], fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · decide
      · rcases List.mem_cons.mp hu with rfl | hu
        · decide
        · rcases List.mem_cons.mp hu with rfl | hu
          · decide
          · rcases List.mem_cons.mp hu with rfl | hu
            · decide
            · cases hu⟩
  let d₂ : ValidURLParseTree_unmodified none :=
    makeUnmodifiedRelative (.pathRelativeSchemeLess prEmpty) (some fragUnits)
  let segA : ValidURLPathSegment := charPathSegment 'a' (by decide) (by decide) (by decide)
  let paA : ValidPathAbsoluteNonAuthority :=
    { path := ⟨[segA], by simp⟩, notDoubleSlash := trivial }
  let d₃ : ValidURLParseTree_unmodified none :=
    makeUnmodifiedRelative (.pathAbsoluteNonAuthority paA) none
  have hr₁ : renderURLGrammar_unmodified d₁ = "" := rfl
  have hr₂ : renderURLGrammar_unmodified d₂ = "#frag" := rfl
  have hr₃ : renderURLGrammar_unmodified d₃ = "/a" := rfl
  have hpre₁ : preprocessInputList ("").toList = ([], []) := by decide
  have hpre₂ : preprocessInputList ("#frag").toList = (['#', 'f', 'r', 'a', 'g'], []) := by decide
  have hpre₃ : preprocessInputList ("/a").toList = (['/', 'a'], []) := by decide
  have hp₁ : basicURLParser_unmodified enc "" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ := by
    rw [basicURLParser_unmodified_eq_phasedParser]
    unfold phasedParser_unmodified phasedParserWith
    rw [hpre₁]; dsimp only
    simp [scanSchemePrefixList, phaseNoScheme]
  have hp₂ : basicURLParser_unmodified enc "#frag" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ := by
    rw [basicURLParser_unmodified_eq_phasedParser]
    unfold phasedParser_unmodified phasedParserWith
    rw [hpre₂]; dsimp only
    simp [scanSchemePrefixList, Infra.isASCIIAlpha, Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha, phaseNoScheme]
  have hp₃ : basicURLParser_unmodified enc "/a" none = ⟨none, [.missingSchemeNonRelativeURL]⟩ := by
    rw [basicURLParser_unmodified_eq_phasedParser]
    unfold phasedParser_unmodified phasedParserWith
    rw [hpre₃]; dsimp only
    simp [scanSchemePrefixList, Infra.isASCIIAlpha, Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha, phaseNoScheme]
  have hno_abs : ∀ (s : String), (s = "" ∨ s = "#frag" ∨ s = "/a") →
      ¬ ∃ d : ValidURLParseTree none, d.render = s := by
    intro s hs ⟨d, hd⟩
    cases d with
    | relative rel =>
        cases rel with
        | opaqueBaseFragment _ hb _ _ => cases hb
        | nonOpaqueBase hbase _ _ _ => cases hbase.1
    | absolute abs f? =>
        have hcolon : ':' ∈ s.toList := by
          rw [← hd]
          cases abs <;>
            simp [ValidURLParseTree.render, ValidAbsoluteURL.render, String.toList_append]
        rcases hs with rfl | rfl | rfl <;> revert hcolon <;> decide
  exact ⟨⟨d₁, d₂, d₃, hr₁, hr₂, hr₃⟩, hp₁, hp₂, hp₃,
    hno_abs "" (Or.inl rfl), hno_abs "#frag" (Or.inr (Or.inl rfl)), hno_abs "/a" (Or.inr (Or.inr rfl))⟩

/-! ## Counterexample 3: Empty Opaque Host (`""`, `isOpaque = true`) -/

/-- Counterexample 3: `""` parses with `isOpaque = true` to `some .empty` with zero errors,
whereas `ValidOpaqueHostParseTree` models the non-empty (`1*`) `#host-writing` grammar. -/
theorem opaque_empty_host_counterexample :
    hostParser_unmodified "" true = ⟨some .empty, []⟩ ∧
    hostParser_patched "" true = ⟨some .empty, []⟩ ∧
    ¬ ∃ d : ValidOpaqueHostParseTree, d.render = "" := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hostParser_unmodified
    simp only [opaqueHostParser_eq_clean, opaqueHostParserClean, utf8PercentEncodeString,
      utf8PercentEncodeList, utf8EncodeList, utf8PercentEncodeBytes, opaqueHostUnitsErrors]
    rfl
  · exact (opaqueHostParser_valid_iff "" .empty).mpr (Or.inl ⟨rfl, rfl⟩)
  · rintro ⟨d, hd⟩
    cases d with
    | units us hne _ =>
        cases us with
        | nil => exact hne rfl
        | cons u _ =>
            cases u with
            | codePoint c => simp [ValidOpaqueHostParseTree.render, renderURLUnits, renderURLUnitsList, URLUnit.renderList] at hd
            | percentEncodedByte h1 h2 => simp [ValidOpaqueHostParseTree.render, renderURLUnits, renderURLUnitsList, URLUnit.renderList] at hd
    | ipv6 v6 =>
        have : "".toList.head? = some '[' := by rw [← hd]; simp [ValidOpaqueHostParseTree.render]
        revert this; decide

/-! ## Counterexample 4: `#url-representation` Missing `file` Non-Empty Path Invariant -/

/-- Counterexample 4: A `file` URL record with `path = .list []` satisfies `URLRecord.Invariant`,
yet violates `BaseURLInvariant` and leaves `file slash state`'s `base.path[0]` undefined. -/
theorem urlInvariant_file_empty_path_counterexample (enc : QueryEncoder) :
    let badFileBase : URLRecord := { scheme := asciiFile, host := some .empty, path := .list [] }
    URLRecord.Invariant badFileBase ∧
    ¬ BaseURLInvariant badFileBase ∧
    badFileBase.path = .list [] ∧
    (basicURLParser_patched enc "file:/a" none).value.map (·.path) =
      some (.list [⟨"a", by decide⟩]) := by
  let badFileBase : URLRecord := { scheme := asciiFile, host := some .empty, path := .list [] }
  have hinv : URLRecord.Invariant badFileBase := by
    refine ⟨(urlSchemeString_iff "file").mpr ⟨⟨"file", by decide⟩, rfl⟩, by decide,
      fun _ => ⟨rfl, rfl⟩, trivial, fun _ => ⟨by simp [badFileBase], trivial, fun _ => rfl⟩,
      fun hns => by simp [badFileBase, URLRecord.isNotSpecial, URLRecord.isSpecial, isSpecialScheme, asciiFile] at hns,
      fun hp => by simp [badFileBase] at hp,
      fun _ => rfl,
      fun hop => by simp [badFileBase, URLRecord.opaquePath] at hop⟩
  have hnbase : ¬ BaseURLInvariant badFileBase := by
    rintro ⟨_, hf⟩
    rcases hf rfl with ⟨segs, hpath, hne⟩
    cases hpath
    exact hne rfl
  have hfa : (basicURLParser_patched enc "file:/a" none).value.map (·.path) =
      some (.list [⟨"a", by decide⟩]) := by
    rw [basicURLParser_patched_eq_phasedParser]
    have hpre : preprocessInputList ("file:/a").toList = (("file:/a").toList, []) := by decide
    have hscan : scanSchemePrefixList ("file:/a").toList = some ("file", ['/', 'a']) := by decide
    have ha_c : String.ofList (utf8PercentEncodeCharList inPathEncodeSet 'a') = "a" := by
      have : utf8PercentEncodeCharList inPathEncodeSet 'a' = ['a'] := by decide
      rw [this]
    have ha_dd : isDoubleDotSegmentString "a" = false := by decide
    have ha_sd : isSingleDotSegmentString "a" = false := by decide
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
