import URL.Proofs.Equiv

/-!
# Counterexamples Against Unmodified `url/url.bs` and Minimality of `URLInvariant`

Machine-checked counterexamples demonstrating each spec bug fixed by the repository patches,
together with strict minimality of the `file_path_nonempty` invariant:

1. **BOM + IPv4 input check bug (`url.bs` line 1140)**:
   - `"\uFEFF1.2.3.4"` in `hostParser_unmodified` succeeds with **0** validation errors as
     `.ipv4 16909060`, even though `hostParser_patched` emits `.ipv4NonAsciiInput` and
     `ValidHostDerivation u "\uFEFF1.2.3.4"` is uninhabited (`False`).
   - `"https://\uFEFF1.2.3.4/"` in `basicURLParser_unmodified` succeeds with **0** validation errors,
     even though `basicURLParser_patched` emits `.ipv4NonAsciiInput` and
     `ValidURLDerivation u "https://\uFEFF1.2.3.4/" none` is uninhabited (`False`).
2. **Relative URLs with `base = none` (`#url-writing` lines 2075–2185)**:
   - Unmodified `#url-writing` (`ValidURLUnmodifiedProp`) accepts `""`, `"#frag"`, and `"/a"`
     under `base = none`, whereas `basicURLParser_unmodified` rejects all three with
     `.error [.missingSchemeNonRelativeURL]` (and `ValidURLDerivation u _ none` rejects them).
3. **Empty opaque host (`#host-writing` line 1088 vs `host parser`)**:
   - `hostParser_unmodified u "" true` returns `.ok (.empty, [])` (and likewise `hostParser_patched`),
     whereas `ValidOpaqueHostDerivation ""` (`valid opaque-host string`, requiring `≥ 1` URL unit)
     is uninhabited.
4. **Minimality of `file_path_nonempty` in `URLInvariant` (`url.bs` line 2859)**:
   - `{ scheme := "file", host := some .empty, path := .segments [] }` satisfies all other nine
     fields of `URLInvariant` (`#url-representation`), yet violates `file_path_nonempty` and has
     `pathList[0]? = none`, breaking `file slash state`'s assumption (`url.bs` line 2859) that
     `base`'s `path[0]` exists when `base.scheme = "file"`.
-/

namespace URL

/-! ## 1. BOM + IPv4 Input Check Counterexamples (`url.bs` line 1140) -/

private theorem bom_ipv4_decode_eq :
    utf8DecodeWithoutBOM (percentDecodeString "\uFEFF1.2.3.4") = "1.2.3.4" := by
  have hnopct : hasPercentEncodedByte "\uFEFF1.2.3.4" = false := by decide
  rw [percentDecodeString_no_pct hnopct]
  unfold utf8EncodeString
  have hlist : ("\uFEFF1.2.3.4" : String).toList = '\uFEFF' :: ['1', '.', '2', '.', '3', '.', '4'] := by
    decide
  rw [hlist, utf8DecodeWithoutBOM_utf8Encode_bom]

private theorem bom_ipv4_domainParser_ok (u : UTS46) :
    domainParser u "1.2.3.4" false = .ok ("1.2.3.4", []) :=
  (domainParser_relaxed_zero_errors u "1.2.3.4" "1.2.3.4").mpr
    (u.strict_ipv4 (by unfold IsValidIPv4String; decide))

theorem counterexample_bom_hostParser_unmodified (u : UTS46) :
    hostParser_unmodified u "\uFEFF1.2.3.4" false = .ok (.ipv4 16909060, []) := by
  unfold hostParser_unmodified hostParserCore
  have hcs : ("\uFEFF1.2.3.4" : String).toList = '\uFEFF' :: ['1', '.', '2', '.', '3', '.', '4'] := by
    decide
  rw [hcs]
  dsimp only
  have hnbr : ('\uFEFF' == '[') = false := by decide
  simp only [hnbr, Bool.false_eq_true, ↓reduceIte]
  unfold hostParserNonBracket
  have hnopct : hasPercentEncodedByte "\uFEFF1.2.3.4" = false := by decide
  have heid : endsInNumber "1.2.3.4" = true := by decide
  have hascii : isAsciiString "1.2.3.4" = true := by decide
  have hv4 : ipv4Parser "1.2.3.4" = .ok (16909060, []) := rfl
  simp [hnopct, bom_ipv4_decode_eq, bom_ipv4_domainParser_ok u, heid, hascii, hv4]

theorem counterexample_bom_hostParser_patched (u : UTS46) :
    hostParser_patched u "\uFEFF1.2.3.4" false = .ok (.ipv4 16909060, [.ipv4NonAsciiInput]) := by
  unfold hostParser_patched hostParserCore
  have hcs : ("\uFEFF1.2.3.4" : String).toList = '\uFEFF' :: ['1', '.', '2', '.', '3', '.', '4'] := by
    decide
  rw [hcs]
  dsimp only
  have hnbr : ('\uFEFF' == '[') = false := by decide
  simp only [hnbr, Bool.false_eq_true, ↓reduceIte]
  unfold hostParserNonBracket
  have hnopct : hasPercentEncodedByte "\uFEFF1.2.3.4" = false := by decide
  have heid : endsInNumber "1.2.3.4" = true := by decide
  have hnot_ascii : isAsciiString "\uFEFF1.2.3.4" = false := by decide
  have hv4 : ipv4Parser "1.2.3.4" = .ok (16909060, []) := rfl
  simp [hnopct, bom_ipv4_decode_eq, bom_ipv4_domainParser_ok u, heid, hnot_ascii, hv4]

theorem counterexample_bom_no_host_derivation (u : UTS46) :
    ValidHostDerivation u "\uFEFF1.2.3.4" → False := by
  intro d
  cases d with
  | domain r hto hend =>
    have hcat : ("\uFEFF" : String) ++ "1.2.3.4" = "\uFEFF1.2.3.4" := by decide
    have hto' : u.toASCII "1.2.3.4" true = some r := by
      rw [← u.leading_bom_ignored "1.2.3.4" true, hcat]
      exact hto
    have hv4 : IsValidIPv4String "1.2.3.4" := by unfold IsValidIPv4String; decide
    have hr : r = "1.2.3.4" := Option.some.inj (hto'.symm.trans (u.strict_ipv4 hv4))
    subst hr
    have heid : endsInNumber "1.2.3.4" = true := by decide
    rw [heid] at hend
    contradiction
  | ipv4 hv4 =>
    have hf : isValidIPv4String "\uFEFF1.2.3.4" = false := by decide
    unfold IsValidIPv4String at hv4
    rw [hv4] at hf
    contradiction
  | ipv6 inner hs _ =>
    have hcs := congrArg String.toList hs
    have h1 : ("\uFEFF1.2.3.4" : String).toList = '\uFEFF' :: ['1', '.', '2', '.', '3', '.', '4'] := by
      decide
    have h2 : ("[" ++ inner ++ "]").toList = '[' :: (inner.toList ++ [']']) := by
      simp [String.toList_append, show ("[" : String).toList = ['['] from rfl]
    rw [h1, h2] at hcs
    injection hcs with hc
    exact absurd hc (by decide)

private theorem ofList_append_singleton (cs : List Char) (c : Char) :
    String.ofList cs ++ String.singleton c = String.ofList (cs ++ [c]) := by
  have hsing : String.singleton c = String.ofList [c] :=
    String.toList_inj.mp (by rw [String.toList_singleton, String.toList_ofList])
  apply String.toList_inj.mp
  rw [hsing, String.toList_append, String.toList_ofList, String.toList_ofList, String.toList_ofList]

private theorem list_getElem_append_cons {α : Type} (pref : List α) (c : α) (tail : List α) :
    (pref ++ c :: tail)[pref.length]? = some c := by
  induction pref with
  | nil => simp
  | cons _ _ _ => simp

private theorem bom_scheme_advance (u : UTS46) (q : QueryEncoder) (chk : Bool)
    (pref buf tail rest : List Char)
    (htail : tail.all isSchemeContChar = true)
    (st : ParserMachineState) (hst : st.state = .scheme)
    (hptr : st.ptr = (pref ++ buf).length)
    (hbuf : st.buffer = asciiLowercase (String.ofList buf)) :
    parserLoop u q chk ((pref ++ buf) ++ tail ++ rest) none st =
      parserLoop u q chk ((pref ++ (buf ++ tail)) ++ rest) none
        { st with
            ptr := (pref ++ (buf ++ tail)).length
            buffer := asciiLowercase (String.ofList (buf ++ tail)) } := by
  induction tail generalizing pref buf st with
  | nil =>
    cases st
    simp only [List.append_nil] at hptr hbuf ⊢
    simp [← hptr, ← hbuf]
  | cons ch tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at htail
    have hcat : (pref ++ buf) ++ (ch :: tl) ++ rest = (pref ++ buf) ++ ch :: (tl ++ rest) := by
      simp [List.append_assoc]
    let st1 : ParserMachineState :=
      { st with buffer := st.buffer ++ String.singleton (asciiLowerChar ch) }
    have hstep : parserStep u q chk ((pref ++ buf) ++ (ch :: tl) ++ rest) none st = (st1, .advance) := by
      rw [hcat]; unfold parserStep
      rw [hst, hptr, list_getElem_append_cons]
      simp [st1, stepScheme, htail.1]
    have hlt : st.ptr < ((pref ++ buf) ++ (ch :: tl) ++ rest).length := by
      rw [hcat, hptr]; simp
    rw [parserLoop_advance_lt hstep hlt]
    have hcat2 : (pref ++ buf) ++ (ch :: tl) ++ rest = (pref ++ (buf ++ [ch])) ++ tl ++ rest := by
      simp [List.append_assoc]
    have hptr1 : st.ptr + 1 = (pref ++ (buf ++ [ch])).length := by
      rw [hptr]; simp [List.length_append, Nat.add_assoc]
    have hbuf1 : st1.buffer = asciiLowercase (String.ofList (buf ++ [ch])) := by
      have hsing : String.singleton (asciiLowerChar ch) = String.ofList [asciiLowerChar ch] :=
        String.toList_inj.mp (by simp)
      apply String.toList_inj.mp
      simp only [st1, hbuf, hsing, asciiLowercase, String.toList_append, String.toList_ofList,
        List.map_append, List.map_cons, List.map_nil]
    rw [hcat2]
    have ih' := ih pref (buf ++ [ch]) htail.2 { st1 with ptr := st.ptr + 1 }
      (by simp [st1, hst]) hptr1 hbuf1
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih'

private theorem bom_authority_advance (u : UTS46) (q : QueryEncoder) (chk : Bool)
    (pref buf tail rest : List Char)
    (htail : tail.all (fun c => c != '@' && c != '/' && c != '?' && c != '#' && c != '\\') = true)
    (st : ParserMachineState) (hst : st.state = .authority)
    (hptr : st.ptr = (pref ++ buf).length)
    (hbuf : st.buffer = String.ofList buf) :
    parserLoop u q chk ((pref ++ buf) ++ tail ++ rest) none st =
      parserLoop u q chk ((pref ++ (buf ++ tail)) ++ rest) none
        { st with
            ptr := (pref ++ (buf ++ tail)).length
            buffer := String.ofList (buf ++ tail) } := by
  induction tail generalizing pref buf st with
  | nil =>
    cases st
    simp only [List.append_nil] at hptr hbuf ⊢
    simp [← hptr, ← hbuf]
  | cons ch tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at htail
    rcases htail with ⟨⟨⟨⟨⟨hneAt, hneSl⟩, hneQ⟩, hneH⟩, hneBs⟩, htl⟩
    have hcat : (pref ++ buf) ++ (ch :: tl) ++ rest = (pref ++ buf) ++ ch :: (tl ++ rest) := by
      simp [List.append_assoc]
    let st1 : ParserMachineState :=
      { st with buffer := st.buffer ++ String.singleton ch }
    have hstep : parserStep u q chk ((pref ++ buf) ++ (ch :: tl) ++ rest) none st = (st1, .advance) := by
      rw [hcat]; unfold parserStep
      rw [hst, hptr, list_getElem_append_cons]
      simp [st1, stepAuthority, hneAt, hneSl, hneQ, hneH, hneBs]
    have hlt : st.ptr < ((pref ++ buf) ++ (ch :: tl) ++ rest).length := by
      rw [hcat, hptr]; simp
    rw [parserLoop_advance_lt hstep hlt]
    have hcat2 : (pref ++ buf) ++ (ch :: tl) ++ rest = (pref ++ (buf ++ [ch])) ++ tl ++ rest := by
      simp [List.append_assoc]
    have hptr1 : st.ptr + 1 = (pref ++ (buf ++ [ch])).length := by
      rw [hptr]; simp [List.length_append, Nat.add_assoc]
    have hbuf1 : st1.buffer = String.ofList (buf ++ [ch]) := by
      simp only [st1, hbuf]
      exact ofList_append_singleton buf ch
    rw [hcat2]
    have ih' := ih pref (buf ++ [ch]) htl { st1 with ptr := st.ptr + 1 }
      (by simp [st1, hst]) hptr1 hbuf1
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih'

private theorem bom_host_advance (u : UTS46) (q : QueryEncoder) (chk : Bool)
    (pref buf tail rest : List Char)
    (htail : tail.all (fun c =>
      c != ':' && c != '/' && c != '?' && c != '#' && c != '\\' && c != '[' && c != ']') = true)
    (st : ParserMachineState) (hst : st.state = .host)
    (hptr : st.ptr = (pref ++ buf).length)
    (hbuf : st.buffer = String.ofList buf) :
    parserLoop u q chk ((pref ++ buf) ++ tail ++ rest) none st =
      parserLoop u q chk ((pref ++ (buf ++ tail)) ++ rest) none
        { st with
            ptr := (pref ++ (buf ++ tail)).length
            buffer := String.ofList (buf ++ tail) } := by
  induction tail generalizing pref buf st with
  | nil =>
    cases st
    simp only [List.append_nil] at hptr hbuf ⊢
    simp [← hptr, ← hbuf]
  | cons ch tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at htail
    rcases htail with ⟨⟨⟨⟨⟨⟨⟨hneCol, hneSl⟩, hneQ⟩, hneH⟩, hneBs⟩, hneLB⟩, hneRB⟩, htl⟩
    have hcat : (pref ++ buf) ++ (ch :: tl) ++ rest = (pref ++ buf) ++ ch :: (tl ++ rest) := by
      simp [List.append_assoc]
    let st1 : ParserMachineState :=
      { st with buffer := st.buffer ++ String.singleton ch }
    have hstep : parserStep u q chk ((pref ++ buf) ++ (ch :: tl) ++ rest) none st = (st1, .advance) := by
      rw [hcat]; unfold parserStep
      rw [hst, hptr, list_getElem_append_cons]
      simp [st1, stepHost, hneCol, hneSl, hneQ, hneH, hneBs, hneLB, hneRB]
    have hlt : st.ptr < ((pref ++ buf) ++ (ch :: tl) ++ rest).length := by
      rw [hcat, hptr]; simp
    rw [parserLoop_advance_lt hstep hlt]
    have hcat2 : (pref ++ buf) ++ (ch :: tl) ++ rest = (pref ++ (buf ++ [ch])) ++ tl ++ rest := by
      simp [List.append_assoc]
    have hptr1 : st.ptr + 1 = (pref ++ (buf ++ [ch])).length := by
      rw [hptr]; simp [List.length_append, Nat.add_assoc]
    have hbuf1 : st1.buffer = String.ofList (buf ++ [ch]) := by
      simp only [st1, hbuf]
      exact ofList_append_singleton buf ch
    rw [hcat2]
    have ih' := ih pref (buf ++ [ch]) htl { st1 with ptr := st.ptr + 1 }
      (by simp [st1, hst]) hptr1 hbuf1
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih'

private theorem bom_url_loop_eval (u : UTS46) (q : QueryEncoder) (chk : Bool) :
    parserLoop u q chk "https://\uFEFF1.2.3.4/".toList none {} =
      match hostParserCore u chk "\uFEFF1.2.3.4" false with
      | .error hErrs => .error hErrs
      | .ok (h, hErrs) =>
        .ok ({ scheme := "https", host := some h, path := .segments [""] }, hErrs) := by
  let authChars : List Char := ['\uFEFF', '1', '.', '2', '.', '3', '.', '4']
  have hcs : ("https://\uFEFF1.2.3.4/" : String).toList =
      ['h', 't', 't', 'p', 's', ':', '/', '/'] ++ authChars ++ ['/'] := by
    decide
  rw [hcs]
  -- SchemeStart at 'h'
  let st1 : ParserMachineState :=
    { state := .scheme, buffer := String.singleton (asciiLowerChar 'h') }
  have hstep0 : parserStep u q chk
      (['h', 't', 't', 'p', 's', ':', '/', '/'] ++ authChars ++ ['/']) none {} =
      (st1, .advance) := by
    unfold parserStep
    simp [st1, stepSchemeStart, show isAsciiAlpha 'h' = true by decide]
  rw [parserLoop_advance_lt hstep0 (by decide)]
  -- Scheme over "ttps"
  have hcat1 : ['h', 't', 't', 'p', 's', ':', '/', '/'] ++ authChars ++ ['/'] =
      ([] ++ ['h']) ++ ['t', 't', 'p', 's'] ++ (':' :: '/' :: '/' :: authChars ++ ['/']) := by
    simp
  rw [hcat1]
  have hbuf1 : st1.buffer = asciiLowercase (String.ofList ['h']) := by
    have hs : String.singleton (asciiLowerChar 'h') = String.ofList ['h'] := by decide
    have hlow : asciiLowercase (String.ofList ['h']) = String.ofList ['h'] := by decide
    simp [st1, hs, hlow]
  rw [bom_scheme_advance u q chk [] ['h'] ['t', 't', 'p', 's']
    (':' :: '/' :: '/' :: authChars ++ ['/']) (by decide)
    { st1 with ptr := 1 } rfl rfl hbuf1]
  -- Scheme ':' -> .specialAuthoritySlashes
  have hhttps : asciiLowercase (String.ofList (['h'] ++ ['t', 't', 'p', 's'])) = "https" := by decide
  have hlen5 : (([] : List Char) ++ (['h'] ++ ['t', 't', 'p', 's'])).length = 5 := by decide
  have hcat2 : ([] ++ (['h'] ++ ['t', 't', 'p', 's'])) ++ (':' :: '/' :: '/' :: authChars ++ ['/']) =
      ['h', 't', 't', 'p', 's'] ++ ':' :: '/' :: '/' :: (authChars ++ ['/']) := by
    simp
  rw [hcat2, hhttps, hlen5]
  let st2 : ParserMachineState :=
    { state := .specialAuthoritySlashes, ptr := 5, url := { scheme := "https" }, buffer := "" }
  have hstep_col : parserStep u q chk
      (['h', 't', 't', 'p', 's'] ++ ':' :: '/' :: '/' :: (authChars ++ ['/'])) none
      { st1 with ptr := 5, buffer := "https" } = (st2, .advance) := by
    unfold parserStep
    simp [st1, st2, stepScheme,
      show isSchemeContChar ':' = false by decide, URLRecord.isSpecial, isSpecialScheme]
  rw [parserLoop_advance_lt hstep_col (by decide)]
  -- Special authority slashes "//" -> .specialAuthorityIgnoreSlashes -> .authority
  let st3 : ParserMachineState :=
    { state := .specialAuthorityIgnoreSlashes, ptr := 6, url := { scheme := "https" }, buffer := "" }
  have hstep_sl : parserStep u q chk
      (['h', 't', 't', 'p', 's'] ++ ':' :: '/' :: '/' :: (authChars ++ ['/'])) none
      { st2 with ptr := 6 } = (st3, .skipOne) := by
    unfold parserStep
    have hsw : startsWithSlash ('/' :: (authChars ++ ['/'])) = true := rfl
    simp [st2, st3, stepSpecialAuthoritySlashes, hsw]
  rw [parserLoop_skipOne_lt hstep_sl (by decide)]
  let st4 : ParserMachineState :=
    { state := .authority, ptr := 8, url := { scheme := "https" }, buffer := "" }
  have hstep_ign : parserStep u q chk
      (['h', 't', 't', 'p', 's'] ++ ':' :: '/' :: '/' :: (authChars ++ ['/'])) none
      { st3 with ptr := 8 } = (st4, .reconsume) := by
    unfold parserStep
    have h0 : (authChars ++ ['/'])[0] = '\uFEFF' := rfl
    simp [st3, st4, stepSpecialAuthorityIgnoreSlashes, h0]
  rw [parserLoop_reconsume hstep_ign]
  -- Authority over authChars (ptrs 8..16)
  have hcat3 : ['h', 't', 't', 'p', 's'] ++ ':' :: '/' :: '/' :: (authChars ++ ['/']) =
      ((['h', 't', 't', 'p', 's', ':', '/', '/'] ++ []) ++ authChars ++ ['/']) := by
    simp
  rw [hcat3]
  have hbuf4 : st4.buffer = String.ofList [] := by decide
  rw [bom_authority_advance u q chk
    ['h', 't', 't', 'p', 's', ':', '/', '/'] [] authChars ['/'] (by decide)
    { st4 with ptr := 8 } rfl (by simp) hbuf4]
  -- Authority rewind at '/' (ptr 16 -> ptr 8 in .host)
  have hlen16 : (['h', 't', 't', 'p', 's', ':', '/', '/'] ++ ([] ++ authChars)).length = 16 := by decide
  have hauth_str : String.ofList ([] ++ authChars) = "\uFEFF1.2.3.4" := by decide
  rw [hlen16, hauth_str]
  simp only [List.nil_append]
  have hcat4 : (['h', 't', 't', 'p', 's', ':', '/', '/'] ++ authChars) ++ ['/'] =
      ['h', 't', 't', 'p', 's', ':', '/', '/', '\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/'] := by
    decide
  rw [hcat4]
  let st5 : ParserMachineState :=
    { state := .host, ptr := 16, url := { scheme := "https" }, buffer := "" }
  have hstep_rew : parserStep u q chk
      ['h', 't', 't', 'p', 's', ':', '/', '/', '\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/'] none
      { st4 with ptr := 16, buffer := "\uFEFF1.2.3.4" } = (st5, .rewind 8) := by
    unfold parserStep
    simp [st4, st5, stepAuthority]
  rw [parserLoop_rewind hstep_rew]
  -- Host over authChars (ptrs 8..16)
  have hcat5 : ['h', 't', 't', 'p', 's', ':', '/', '/', '\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/'] =
      ((['h', 't', 't', 'p', 's', ':', '/', '/'] ++ []) ++ authChars ++ ['/']) := by
    simp [authChars]
  rw [hcat5]
  have hbuf5 : st5.buffer = String.ofList [] := by decide
  rw [bom_host_advance u q chk
    ['h', 't', 't', 'p', 's', ':', '/', '/'] [] authChars ['/'] (by decide)
    { st5 with ptr := 16 - 8 } rfl (by simp) hbuf5]
  rw [hlen16, hauth_str]
  simp only [List.nil_append]
  rw [hcat4]
  -- Host terminator at '/' (ptr 16)
  cases hhost : hostParserCore u chk "\uFEFF1.2.3.4" false with
  | error hErrs =>
    have hstep : parserStep u q chk
        ['h', 't', 't', 'p', 's', ':', '/', '/', '\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/'] none
        { st5 with ptr := 16, buffer := "\uFEFF1.2.3.4" } =
        ({ state := .host, ptr := 16, url := { scheme := "https" }, buffer := "\uFEFF1.2.3.4",
           errs := hErrs }, .fail) := by
      unfold parserStep stepHost
      simp [st5, hhost, URLRecord.isSpecial, isSpecialScheme]
    rw [parserLoop_fail hstep]
  | ok p =>
    rcases p with ⟨h, hErrs⟩
    have hstep : parserStep u q chk
        ['h', 't', 't', 'p', 's', ':', '/', '/', '\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/'] none
        { st5 with ptr := 16, buffer := "\uFEFF1.2.3.4" } =
        ({ state := .pathStart, ptr := 16, url := { scheme := "https", host := some h },
           buffer := "", errs := hErrs }, .reconsume) := by
      unfold parserStep stepHost
      simp [st5, hhost, URLRecord.isSpecial, isSpecialScheme]
    rw [parserLoop_reconsume hstep]
    let st6 : ParserMachineState :=
      { state := .path, ptr := 16, url := { scheme := "https", host := some h },
        buffer := "", errs := hErrs }
    have hstep_ps : parserStep u q chk
        ['h', 't', 't', 'p', 's', ':', '/', '/', '\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/'] none
        { state := .pathStart, ptr := 16, url := { scheme := "https", host := some h },
          buffer := "", errs := hErrs } = (st6, .advance) := by
      unfold parserStep stepPathStart
      simp [st6, URLRecord.isSpecial, isSpecialScheme]
    rw [parserLoop_advance_lt hstep_ps (by simp)]
    let st7 : ParserMachineState :=
      { state := .path, ptr := 17, url := { scheme := "https", host := some h, path := .segments [""] },
        buffer := "", errs := hErrs }
    have hstep_eof : parserStep u q chk
        ['h', 't', 't', 'p', 's', ':', '/', '/', '\uFEFF', '1', '.', '2', '.', '3', '.', '4', '/'] none
        { st6 with ptr := 17 } = (st7, .advance) := by
      unfold parserStep stepPath
      simp [st6, st7, URLRecord.isSpecial, isSpecialScheme, isDoubleDotSegment, isSingleDotSegment,
        asciiLowercase, appendPathSegment]
    rw [parserLoop_advance_eof hstep_eof (by simp)]

theorem counterexample_bom_url_unmodified (u : UTS46) (q : QueryEncoder) :
    basicURLParser_unmodified u q "https://\uFEFF1.2.3.4/" none =
      .ok ({ scheme := "https", host := some (.ipv4 16909060), path := .segments [""] }, []) := by
  have hpre : preprocessURLInput "https://\uFEFF1.2.3.4/" = ("https://\uFEFF1.2.3.4/".toList, []) := by
    decide
  unfold basicURLParser_unmodified basicURLParserCore
  rw [hpre]
  dsimp only
  rw [bom_url_loop_eval u q false]
  have hhost : hostParserCore u false "\uFEFF1.2.3.4" false = .ok (.ipv4 16909060, []) :=
    counterexample_bom_hostParser_unmodified u
  rw [hhost]

theorem counterexample_bom_url_patched (u : UTS46) (q : QueryEncoder) :
    basicURLParser_patched u q "https://\uFEFF1.2.3.4/" none =
      .ok ({ scheme := "https", host := some (.ipv4 16909060), path := .segments [""] },
           [.ipv4NonAsciiInput]) := by
  have hpre : preprocessURLInput "https://\uFEFF1.2.3.4/" = ("https://\uFEFF1.2.3.4/".toList, []) := by
    decide
  unfold basicURLParser_patched basicURLParserCore
  rw [hpre]
  dsimp only
  rw [bom_url_loop_eval u q true]
  have hhost : hostParserCore u true "\uFEFF1.2.3.4" false =
      .ok (.ipv4 16909060, [.ipv4NonAsciiInput]) :=
    counterexample_bom_hostParser_patched u
  rw [hhost]

theorem counterexample_bom_no_url_derivation (u : UTS46) :
    ValidURLDerivation u "https://\uFEFF1.2.3.4/" none → False := by
  intro d
  have h := basicURLParser_patched_sound (u := u) (q := utf8QueryEncoder) (fun _ hm => by simp at hm) d
  rw [counterexample_bom_url_patched] at h
  simp at h

/-! ## 2. Relative URLs with `base = none` (`#url-writing` vs `basicURLParser`) -/

private theorem no_base_parser_fails (u : UTS46) (q : QueryEncoder) (chk : Bool)
    {s : String} (hpre : preprocessURLInput s = (s.toList, []))
    (hnosch : (match s.toList with | [] => true | c :: _ => !isAsciiAlpha c) = true) :
    basicURLParserCore u q chk s none = .error [.missingSchemeNonRelativeURL] := by
  unfold basicURLParserCore
  rw [hpre]
  dsimp only
  have hstep : parserStep u q chk s.toList none {} = ({ state := .noScheme }, .reconsume) := by
    unfold parserStep
    cases hl : s.toList with
    | nil => simp [stepSchemeStart]
    | cons c cs =>
      rw [hl] at hnosch
      simp only [Bool.not_eq_true'] at hnosch
      simp [stepSchemeStart, hnosch]
  rw [parserLoop_reconsume hstep]
  have hstep2 : parserStep u q chk s.toList none { state := .noScheme } =
      ({ state := .noScheme, errs := [.missingSchemeNonRelativeURL] }, .fail) := by
    unfold parserStep
    simp [stepNoScheme]
  rw [parserLoop_fail hstep2]

theorem counterexample_unmodified_grammar_accepts_empty (u : UTS46) :
    ValidURLUnmodifiedProp u "" none := by
  right
  refine ⟨rfl, Or.inr (Or.inl ⟨⟨.mk (.single ⟨[], rfl, by decide⟩) (by decide), by decide⟩⟩)⟩

theorem counterexample_unmodified_grammar_accepts_frag (u : UTS46) :
    ValidURLUnmodifiedProp u "#frag" none := by
  right
  refine ⟨rfl, Or.inr (Or.inr ⟨"", some "frag",
    ⟨.some ⟨[.char 'f', .char 'r', .char 'a', .char 'g'], rfl, by decide⟩⟩,
    ⟨.mk (.single ⟨[], rfl, by decide⟩) (by decide), by decide⟩,
    by decide⟩)⟩

theorem counterexample_unmodified_grammar_accepts_slash_a (u : UTS46) :
    ValidURLUnmodifiedProp u "/a" none := by
  right
  refine ⟨rfl, Or.inl ⟨.mk (.mk "a" rfl (.single ⟨[.char 'a'], rfl, by decide⟩)) (by decide)⟩⟩

theorem counterexample_unmodified_parser_rejects_empty (u : UTS46) (q : QueryEncoder) :
    basicURLParser_unmodified u q "" none = .error [.missingSchemeNonRelativeURL] :=
  no_base_parser_fails u q false (by decide) (by decide)

theorem counterexample_unmodified_parser_rejects_frag (u : UTS46) (q : QueryEncoder) :
    basicURLParser_unmodified u q "#frag" none = .error [.missingSchemeNonRelativeURL] :=
  no_base_parser_fails u q false (by decide) (by decide)

theorem counterexample_unmodified_parser_rejects_slash_a (u : UTS46) (q : QueryEncoder) :
    basicURLParser_unmodified u q "/a" none = .error [.missingSchemeNonRelativeURL] :=
  no_base_parser_fails u q false (by decide) (by decide)

theorem counterexample_patched_no_derivation_empty (u : UTS46) :
    ValidURLDerivation u "" none → False := by
  intro d
  have h := basicURLParser_patched_sound (u := u) (q := utf8QueryEncoder) (fun _ hm => by simp at hm) d
  have hfail : basicURLParser_patched u utf8QueryEncoder "" none = .error [.missingSchemeNonRelativeURL] :=
    no_base_parser_fails u utf8QueryEncoder true (by decide) (by decide)
  rw [hfail] at h
  simp at h

theorem counterexample_patched_no_derivation_frag (u : UTS46) :
    ValidURLDerivation u "#frag" none → False := by
  intro d
  have h := basicURLParser_patched_sound (u := u) (q := utf8QueryEncoder) (fun _ hm => by simp at hm) d
  have hfail : basicURLParser_patched u utf8QueryEncoder "#frag" none = .error [.missingSchemeNonRelativeURL] :=
    no_base_parser_fails u utf8QueryEncoder true (by decide) (by decide)
  rw [hfail] at h
  simp at h

theorem counterexample_patched_no_derivation_slash_a (u : UTS46) :
    ValidURLDerivation u "/a" none → False := by
  intro d
  have h := basicURLParser_patched_sound (u := u) (q := utf8QueryEncoder) (fun _ hm => by simp at hm) d
  have hfail : basicURLParser_patched u utf8QueryEncoder "/a" none = .error [.missingSchemeNonRelativeURL] :=
    no_base_parser_fails u utf8QueryEncoder true (by decide) (by decide)
  rw [hfail] at h
  simp at h

/-! ## 3. Empty Opaque Host (`""` with `isOpaque = true`) -/

theorem counterexample_empty_opaque_host_unmodified (u : UTS46) :
    hostParser_unmodified u "" true = .ok (.empty, []) := by
  unfold hostParser_unmodified hostParserCore
  have hnil : ("" : String).toList = [] := rfl
  rw [hnil]
  dsimp only
  unfold hostParserNonBracket opaqueHostParser
  have hlone : hasLonePercent [] = false := rfl
  have henc : utf8PercentEncode "" inC0ControlEncodeSet = "" := by decide
  simp [hnil, hlone, henc]

theorem counterexample_empty_opaque_host_no_derivation :
    ValidOpaqueHostDerivation "" → False := by
  intro d
  cases d with
  | mk units hs hne _ =>
    cases units with
    | nil => exact hne rfl
    | cons hd tl =>
      have hcs := congrArg String.toList hs
      cases hd with
      | char c =>
        simp [URLUnit.toString, URLUnit.flatten, URLUnit.toChars] at hcs
      | pct h1 h2 =>
        simp [URLUnit.toString, URLUnit.flatten, URLUnit.toChars] at hcs

/-! ## 4. Minimality of `file_path_nonempty` in `URLInvariant` (`url.bs` line 2859) -/

/-- A `file:` record satisfying all `#url-representation` invariants except `file_path_nonempty`.
    Its empty path list leaves `path[0]` out of bounds in `file slash state` (`url.bs` line 2859). -/
def invalidFileBase : URLRecord :=
  { scheme := "file", host := some .empty, path := .segments [] }

theorem counterexample_invalidFileBase_satisfies_other_invariants :
    isValidLowerScheme invalidFileBase.scheme = true ∧
    isAsciiString invalidFileBase.username = true ∧
    isAsciiString invalidFileBase.password = true ∧
    (∀ h, invalidFileBase.host = some h → Host.IsValidProps h) ∧
    HostKindValid invalidFileBase ∧
    (∀ p, invalidFileBase.port = some p → p < 65536 ∧ defaultPort invalidFileBase.scheme ≠ some p) ∧
    (match invalidFileBase.path with
      | .opaque p => !invalidFileBase.isSpecial ∧ isAsciiString p = true
      | .segments segs => ∀ seg ∈ segs, isAsciiString seg = true ∧ '/' ∉ seg.toList) ∧
    (∀ q, invalidFileBase.query = some q → isAsciiString q = true) ∧
    (∀ f, invalidFileBase.fragment = some f → isAsciiString f = true) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh; injection hh with heq; subst heq; trivial
  · unfold HostKindValid; simp [invalidFileBase]
  · intro p hp; simp [invalidFileBase] at hp
  · intro seg hmem; simp at hmem
  · intro q hq; simp [invalidFileBase] at hq
  · intro f hf; simp [invalidFileBase] at hf

theorem counterexample_invalidFileBase_violates_URLInvariant :
    ¬ URLInvariant invalidFileBase := by
  intro hinv
  exact absurd (hinv.file_path_nonempty rfl) (by decide)

theorem counterexample_invalidFileBase_no_path0 :
    invalidFileBase.pathList[0]? = none := by
  rfl

end URL
