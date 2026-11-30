import URL.Proofs.Grammar
import URL.Proofs.Invariants

/-!
# URL Grammar ↔ Basic URL Parser Equivalence (`url/url.bs` lines 2074-3148)

Proves full bidirectional soundness, completeness, and component alignment between the
patched WHATWG `#url-writing` grammar (`ValidURLDerivation`, `evalURLGrammar`) and the
patched `basic URL parser` (`basicURLParser_patched`) at zero validation errors.
-/

namespace URL

/-! ## Slice & List Prefix Helpers -/

private theorem getElem?_append_cons {α : Type} (pref : List α) (c : α) (tail : List α) :
    (pref ++ c :: tail)[pref.length]? = some c := by
  induction pref with
  | nil => simp
  | cons a tl _ => simp

private theorem getElem?_length_none {α : Type} (xs : List α) :
    xs[xs.length]? = none := by
  simp

private theorem drop_append_length {α : Type} (pref suf : List α) :
    (pref ++ suf).drop pref.length = suf := by
  induction pref with
  | nil => simp
  | cons a tl _ => simp

private theorem drop_succ_append_cons {α : Type} (pref : List α) (c : α) (tail : List α) :
    (pref ++ c :: tail).drop (pref.length + 1) = tail := by
  induction pref with
  | nil => simp
  | cons a tl _ => simp

private theorem append_length_lt_cons {α : Type} (pref : List α) (c : α) (tail : List α) :
    pref.length < (pref ++ c :: tail).length := by
  simp

private theorem slice_decompose {α : Type} {cs : List α} {ptr : Nat} (hle : ptr ≤ cs.length) :
    ∃ pref, pref.length = ptr ∧ cs = pref ++ cs.drop ptr :=
  ⟨cs.take ptr, by simp [List.length_take, hle], (List.take_append_drop ptr cs).symm⟩

private theorem singleton_append_eq {α : Type} (pref : List α) (c : α) (tail : List α) :
    pref ++ c :: tail = (pref ++ [c]) ++ tail := by
  simp [List.append_assoc]

private theorem utf8PercentEncode_singleton (c : Char) (pred : UInt8 → Bool) :
    utf8PercentEncode (String.singleton c) pred = utf8PercentEncodeChar c pred := by
  have hsing : String.singleton c = String.ofList [c] :=
    String.toList_inj.mp (by simp)
  rw [hsing, utf8PercentEncode_cons]
  have henil : utf8PercentEncode (String.ofList []) pred = "" := rfl
  rw [henil, String.append_empty]

private theorem utf8PercentEncode_append_char (s : String) (c : Char) (pred : UInt8 → Bool) :
    utf8PercentEncode (s ++ String.singleton c) pred =
      utf8PercentEncode s pred ++ utf8PercentEncodeChar c pred := by
  rw [utf8PercentEncode_append, utf8PercentEncode_singleton]

/-! ## Hex-Digit, Percent-Encode, & URLUnit Check Helpers -/

private theorem hexDigit_urlcp_and_encode (d : Char) (hd : isAsciiHexDigit d = true) :
    isURLCodePoint d = true ∧ d ≠ '%' ∧ d ≠ '/' ∧ d ≠ '?' ∧ d ≠ '#' ∧ d ≠ '\\' ∧ d ≠ ' ' ∧
    utf8PercentEncodeChar d inFragmentEncodeSet = String.singleton d ∧
    utf8PercentEncodeChar d inPathEncodeSet = String.singleton d ∧
    utf8PercentEncodeChar d inC0ControlEncodeSet = String.singleton d := by
  have ha := isAsciiChar_of_isAsciiHexDigit hd
  have hc_le : d.toNat ≤ 127 := by simpa [isAsciiChar, decide_eq_true_eq] using ha
  have htbl : (List.range 128).all (fun n =>
      let ch := Char.ofNat n
      !isAsciiHexDigit ch ||
        (isURLCodePoint ch && ch != '%' && ch != '/' && ch != '?' && ch != '#' && ch != '\\' && ch != ' ')) = true := by
    decide
  have ht := List.all_eq_true.mp htbl d.toNat (List.mem_range.mpr (Nat.lt_succ_of_le hc_le))
  have hch : Char.ofNat d.toNat = d := Char.toNat_inj.mp (char_ofNat_toNat_eq d.valid)
  rw [hch] at ht
  simp only [hd, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at ht
  rcases ht with ⟨⟨⟨⟨⟨⟨hurl, hpct⟩, hsl⟩, hq⟩, hhash⟩, hbs⟩, hsp⟩
  refine ⟨hurl, hpct, hsl, hq, hhash, hbs, hsp,
    utf8PercentEncodeChar_ascii_unencoded ha (inFragmentEncodeSet_ascii_urlcp ha hurl),
    utf8PercentEncodeChar_path_ascii ha hurl hq,
    utf8PercentEncodeChar_ascii_unencoded ha (inC0ControlEncodeSet_ascii_urlcp ha hurl)⟩

private theorem pct_encode_sets :
    utf8PercentEncodeChar '%' inFragmentEncodeSet = "%" ∧
    utf8PercentEncodeChar '%' inPathEncodeSet = "%" ∧
    utf8PercentEncodeChar '%' inC0ControlEncodeSet = "%" := by
  decide

private theorem checkURLUnit_of_nil {c : Char} {rem : List Char} (h : checkURLUnit c rem = []) :
    (c = '%' ∧ ∃ h1 h2 r2, rem = h1 :: h2 :: r2 ∧ isAsciiHexDigit h1 = true ∧ isAsciiHexDigit h2 = true) ∨
    (c ≠ '%' ∧ isURLCodePoint c = true) := by
  unfold checkURLUnit at h
  by_cases hp : c = '%'
  · subst hp
    simp only [beq_self_eq_true, ↓reduceIte] at h
    cases rem with
    | nil => simp at h
    | cons h1 r1 =>
      cases r1 with
      | nil => simp at h
      | cons h2 r2 =>
        dsimp only at h
        by_cases hhex : (isAsciiHexDigit h1 && isAsciiHexDigit h2) = true
        · simp only [Bool.and_eq_true] at hhex
          exact Or.inl ⟨rfl, h1, h2, r2, rfl, hhex.1, hhex.2⟩
        · simp [hhex] at h
  · have hpf : (c == '%') = false := beq_false_of_ne hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hu : isURLCodePoint c = true
    · exact Or.inr ⟨hp, hu⟩
    · simp [hu] at h

private theorem checkURLUnit_eq_nil_char {c : Char} {rem : List Char}
    (hurl : isURLCodePoint c = true) (hne : c ≠ '%') :
    checkURLUnit c rem = [] := by
  have hpf : (c == '%') = false := beq_false_of_ne hne
  simp [checkURLUnit, hpf, hurl]

private theorem checkURLUnit_eq_nil_pct {h1 h2 : Char} {rem : List Char}
    (hh1 : isAsciiHexDigit h1 = true) (hh2 : isAsciiHexDigit h2 = true) :
    checkURLUnit '%' (h1 :: h2 :: rem) = [] := by
  simp [checkURLUnit, hh1, hh2]

/-! ## Error Monotonicity (`parserLoop_errs_prefix`) & Preprocessing -/

private def ErrsPrefix (e : List ValidationError) (r : ParserMachineState × PtrAction) : Prop :=
  ∃ extra, r.1.errs = e ++ extra

private theorem stepSchemeStart_errs (c : Option Char) (st : ParserMachineState) :
    ErrsPrefix st.errs (stepSchemeStart c st) := by
  unfold stepSchemeStart
  cases c with
  | none => exact ⟨[], by simp⟩
  | some ch =>
    by_cases h : isAsciiAlpha ch <;> simp [h, ErrsPrefix]

private theorem stepScheme_errs (c : Option Char) (rem : List Char) (base : Option URLRecord)
    (st : ParserMachineState) : ErrsPrefix st.errs (stepScheme c rem base st) := by
  unfold stepScheme
  dsimp only [ErrsPrefix]
  cases c with
  | none => exact ⟨[], by simp⟩
  | some ch =>
    dsimp only
    split
    · exact ⟨[], by simp⟩
    · split
      · split
        · dsimp only
          split
          · exact ⟨[_], rfl⟩
          · exact ⟨[], by simp⟩
        · cases base with
          | none =>
            dsimp only
            split
            · exact ⟨[], by simp⟩
            · split
              · exact ⟨[], by simp⟩
              · split <;> exact ⟨[], by simp⟩
          | some b =>
            dsimp only
            split
            · exact ⟨[], by simp⟩
            · split
              · exact ⟨[], by simp⟩
              · split <;> exact ⟨[], by simp⟩
      · exact ⟨[], by simp⟩

private theorem stepNoScheme_errs (c : Option Char) (base : Option URLRecord)
    (st : ParserMachineState) : ErrsPrefix st.errs (stepNoScheme c base st) := by
  unfold stepNoScheme
  dsimp only [ErrsPrefix]
  cases base with
  | none => exact ⟨[_], rfl⟩
  | some b =>
    dsimp only
    split
    · exact ⟨[_], rfl⟩
    · split
      · exact ⟨[], by simp⟩
      · split <;> exact ⟨[], by simp⟩

private theorem stepSpecialRelativeOrAuthority_errs (c : Option Char) (rem : List Char)
    (st : ParserMachineState) :
    ErrsPrefix st.errs (stepSpecialRelativeOrAuthority c rem st) := by
  unfold stepSpecialRelativeOrAuthority
  dsimp only [ErrsPrefix]
  split
  · exact ⟨[], by simp⟩
  · exact ⟨[_], rfl⟩

private theorem stepPathOrAuthority_errs (c : Option Char) (st : ParserMachineState) :
    ErrsPrefix st.errs (stepPathOrAuthority c st) := by
  unfold stepPathOrAuthority
  dsimp only [ErrsPrefix]
  split <;> exact ⟨[], by simp⟩

private theorem stepRelative_errs (c : Option Char) (base : Option URLRecord)
    (st : ParserMachineState) : ErrsPrefix st.errs (stepRelative c base st) := by
  unfold stepRelative
  dsimp only [ErrsPrefix]
  cases base with
  | none => exact ⟨[_], rfl⟩
  | some b =>
    dsimp only
    split
    · exact ⟨[], by simp⟩
    · split
      · exact ⟨[_], rfl⟩
      · split
        · exact ⟨[], by simp⟩
        · split
          · exact ⟨[], by simp⟩
          · split <;> exact ⟨[], by simp⟩

private theorem stepRelativeSlash_errs (c : Option Char) (base : Option URLRecord)
    (st : ParserMachineState) : ErrsPrefix st.errs (stepRelativeSlash c base st) := by
  unfold stepRelativeSlash
  dsimp only [ErrsPrefix]
  split
  · dsimp only; split <;> first | exact ⟨[_], rfl⟩ | exact ⟨[], by simp⟩
  · split
    · exact ⟨[], by simp⟩
    · cases base with
      | none => exact ⟨[_], rfl⟩
      | some b => exact ⟨[], by simp⟩

private theorem stepSpecialAuthoritySlashes_errs (c : Option Char) (rem : List Char)
    (st : ParserMachineState) :
    ErrsPrefix st.errs (stepSpecialAuthoritySlashes c rem st) := by
  unfold stepSpecialAuthoritySlashes
  dsimp only [ErrsPrefix]
  split
  · exact ⟨[], by simp⟩
  · exact ⟨[_], rfl⟩

private theorem stepSpecialAuthorityIgnoreSlashes_errs (c : Option Char)
    (st : ParserMachineState) :
    ErrsPrefix st.errs (stepSpecialAuthorityIgnoreSlashes c st) := by
  unfold stepSpecialAuthorityIgnoreSlashes
  dsimp only [ErrsPrefix]
  split
  · exact ⟨[], by simp⟩
  · exact ⟨[_], rfl⟩

private theorem stepAuthority_errs (c : Option Char) (st : ParserMachineState) :
    ErrsPrefix st.errs (stepAuthority c st) := by
  unfold stepAuthority
  dsimp only [ErrsPrefix]
  split
  · exact ⟨[_], rfl⟩
  · split
    · split
      · exact ⟨[_], rfl⟩
      · exact ⟨[], by simp⟩
    · cases c <;> exact ⟨[], by simp⟩

private theorem stepHost_errs (u : UTS46) (chk : Bool) (c : Option Char)
    (st : ParserMachineState) : ErrsPrefix st.errs (stepHost u chk c st) := by
  unfold stepHost
  dsimp only [ErrsPrefix]
  split
  · split
    · exact ⟨[_], rfl⟩
    · cases hostParserCore u chk st.buffer (!st.url.isSpecial) with
      | error e => exact ⟨e, rfl⟩
      | ok p => exact ⟨p.2, rfl⟩
  · split
    · split
      · exact ⟨[_], rfl⟩
      · cases hostParserCore u chk st.buffer (!st.url.isSpecial) with
        | error e => exact ⟨e, rfl⟩
        | ok p => exact ⟨p.2, rfl⟩
    · cases c <;> exact ⟨[], by simp⟩

private theorem stepPort_errs (c : Option Char) (st : ParserMachineState) :
    ErrsPrefix st.errs (stepPort c st) := by
  unfold stepPort
  dsimp only [ErrsPrefix]
  have hfin : ∃ extra, ((if (st.buffer != "") = true then
      let portVal := parseDecimalDigits st.buffer.toList
      if portVal ≥ 65536 then ({ st with errs := st.errs ++ [.portOutOfRange] }, .fail)
      else
        let newPort := if defaultPort st.url.scheme == some portVal then none else some portVal
        ({ st with url := { st.url with port := newPort }, buffer := "", state := .pathStart }, .reconsume)
      else ({ st with state := .pathStart }, .reconsume)) : ParserMachineState × PtrAction).1.errs = st.errs ++ extra := by
    split
    · dsimp only; split
      · exact ⟨[_], rfl⟩
      · exact ⟨[], by simp⟩
    · exact ⟨[], by simp⟩
  cases c with
  | none => exact hfin
  | some ch =>
    dsimp only
    split
    · exact ⟨[], by simp⟩
    · split
      · exact hfin
      · exact ⟨[_], rfl⟩

private theorem stepFile_errs (c : Option Char) (tail : List Char) (base : Option URLRecord)
    (st : ParserMachineState) : ErrsPrefix st.errs (stepFile c tail base st) := by
  unfold stepFile
  dsimp only [ErrsPrefix]
  split
  · dsimp only; split <;> first | exact ⟨[_], rfl⟩ | exact ⟨[], by simp⟩
  · cases base with
    | none => exact ⟨[], by simp⟩
    | some b =>
      dsimp only
      split
      · split
        · exact ⟨[], by simp⟩
        · split
          · exact ⟨[], by simp⟩
          · split
            · split
              · exact ⟨[], by simp⟩
              · exact ⟨[_], rfl⟩
            · exact ⟨[], by simp⟩
      · exact ⟨[], by simp⟩

private theorem stepFileSlash_errs (c : Option Char) (tail : List Char) (base : Option URLRecord)
    (st : ParserMachineState) : ErrsPrefix st.errs (stepFileSlash c tail base st) := by
  unfold stepFileSlash
  dsimp only [ErrsPrefix]
  split
  · dsimp only; split <;> first | exact ⟨[_], rfl⟩ | exact ⟨[], by simp⟩
  · exact ⟨[], by simp⟩

private theorem stepFileHost_errs (u : UTS46) (chk : Bool) (c : Option Char)
    (st : ParserMachineState) : ErrsPrefix st.errs (stepFileHost u chk c st) := by
  unfold stepFileHost
  dsimp only [ErrsPrefix]
  split
  · split
    · exact ⟨[_], rfl⟩
    · split
      · exact ⟨[], by simp⟩
      · cases hostParserCore u chk st.buffer false with
        | error e => exact ⟨e, rfl⟩
        | ok p => exact ⟨p.2, rfl⟩
  · cases c <;> exact ⟨[], by simp⟩

private theorem stepPathStart_errs (c : Option Char) (st : ParserMachineState) :
    ErrsPrefix st.errs (stepPathStart c st) := by
  unfold stepPathStart
  dsimp only [ErrsPrefix]
  split
  · split <;> split <;> first | exact ⟨[_], rfl⟩ | exact ⟨[], by simp⟩
  · split
    · exact ⟨[], by simp⟩
    · split
      · exact ⟨[], by simp⟩
      · split
        · split <;> exact ⟨[], by simp⟩
        · exact ⟨[], by simp⟩

private theorem stepPath_errs (c : Option Char) (rem : List Char) (st : ParserMachineState) :
    ErrsPrefix st.errs (stepPath c rem st) := by
  unfold stepPath
  dsimp only [ErrsPrefix]
  split
  · by_cases hrev : st.url.isSpecial && c == some '\\'
    · by_cases hq : c == some '?' <;> by_cases hh : c == some '#' <;>
        exact ⟨[.invalidReverseSolidus], by simp [hrev, hq, hh]⟩
    · by_cases hq : c == some '?' <;> by_cases hh : c == some '#' <;>
        exact ⟨[], by simp [hrev, hq, hh]⟩
  · cases c with
    | none => exact ⟨[], by simp⟩
    | some ch => exact ⟨checkURLUnit ch rem, rfl⟩

private theorem stepOpaquePath_errs (c : Option Char) (rem : List Char) (st : ParserMachineState) :
    ErrsPrefix st.errs (stepOpaquePath c rem st) := by
  unfold stepOpaquePath
  by_cases h1 : c == some '?'
  · simp [h1, ErrsPrefix]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c == some '#'
    · simp [h2, ErrsPrefix]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : c == some ' '
      · exact ⟨[.invalidURLUnit], by simp [h3]⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases c with
        | none => exact ⟨[], by simp⟩
        | some ch => exact ⟨checkURLUnit ch rem, rfl⟩

private theorem stepQuery_errs (q : QueryEncoder) (c : Option Char) (rem : List Char)
    (st : ParserMachineState) : ErrsPrefix st.errs (stepQuery q c rem st) := by
  unfold stepQuery
  by_cases h1 : c == some '#' || c == none
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c == some '#' <;> simp [h2, ErrsPrefix]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases c with
    | none => exact ⟨[], by simp⟩
    | some ch => exact ⟨checkURLUnit ch rem, rfl⟩

private theorem stepFragment_errs (c : Option Char) (rem : List Char) (st : ParserMachineState) :
    ErrsPrefix st.errs (stepFragment c rem st) := by
  unfold stepFragment
  cases c with
  | none => exact ⟨[], by simp⟩
  | some ch => exact ⟨checkURLUnit ch rem, rfl⟩

theorem parserStep_errs_prefix (u : UTS46) (q : QueryEncoder) (chk : Bool)
    (cs : List Char) (base : Option URLRecord) (st st' : ParserMachineState) (act : PtrAction)
    (h : parserStep u q chk cs base st = (st', act)) :
    ∃ extra, st'.errs = st.errs ++ extra := by
  have hpref : ErrsPrefix st.errs (parserStep u q chk cs base st) := by
    unfold parserStep
    cases st.state with
    | schemeStart => exact stepSchemeStart_errs _ st
    | scheme => exact stepScheme_errs _ _ base st
    | noScheme => exact stepNoScheme_errs _ base st
    | specialRelativeOrAuthority => exact stepSpecialRelativeOrAuthority_errs _ _ st
    | pathOrAuthority => exact stepPathOrAuthority_errs _ st
    | relative => exact stepRelative_errs _ base st
    | relativeSlash => exact stepRelativeSlash_errs _ base st
    | specialAuthoritySlashes => exact stepSpecialAuthoritySlashes_errs _ _ st
    | specialAuthorityIgnoreSlashes => exact stepSpecialAuthorityIgnoreSlashes_errs _ st
    | authority => exact stepAuthority_errs _ st
    | host => exact stepHost_errs u chk _ st
    | hostname => exact stepHost_errs u chk _ st
    | port => exact stepPort_errs _ st
    | file => exact stepFile_errs _ _ base st
    | fileSlash => exact stepFileSlash_errs _ _ base st
    | fileHost => exact stepFileHost_errs u chk _ st
    | pathStart => exact stepPathStart_errs _ st
    | path => exact stepPath_errs _ _ st
    | opaquePath => exact stepOpaquePath_errs _ _ st
    | query => exact stepQuery_errs q _ _ st
    | fragment => exact stepFragment_errs _ _ st
  rw [h] at hpref
  exact hpref

theorem parserLoop_errs_prefix {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st : ParserMachineState}
    {res : URLRecord} {errs' : List ValidationError}
    (h : parserLoop u q chk cs base st = .ok (res, errs')) :
    ∃ extra, errs' = st.errs ++ extra := by
  unfold parserLoop at h
  match hstep : parserStep u q chk cs base st with
  | (st', .advance) =>
    rw [hstep] at h; dsimp only at h
    obtain ⟨e1, he1⟩ := parserStep_errs_prefix u q chk cs base st st' .advance hstep
    by_cases hlt : st.ptr < cs.length
    · simp only [hlt, ↓reduceDIte] at h
      obtain ⟨e2, he2⟩ := parserLoop_errs_prefix h
      exact ⟨e1 ++ e2, by simpa [he1, List.append_assoc] using he2⟩
    · simp only [hlt, ↓reduceDIte] at h
      injection h with hp
      have he : st'.errs = errs' := congrArg Prod.snd hp
      rw [← he, he1]; exact ⟨e1, rfl⟩
  | (st', .reconsume) =>
    rw [hstep] at h; dsimp only at h
    obtain ⟨e1, he1⟩ := parserStep_errs_prefix u q chk cs base st st' .reconsume hstep
    obtain ⟨e2, he2⟩ := parserLoop_errs_prefix h
    exact ⟨e1 ++ e2, by simpa [he1, List.append_assoc] using he2⟩
  | (st', .skipOne) =>
    rw [hstep] at h; dsimp only at h
    obtain ⟨e1, he1⟩ := parserStep_errs_prefix u q chk cs base st st' .skipOne hstep
    by_cases hlt : st.ptr + 1 < cs.length
    · simp only [hlt, ↓reduceDIte] at h
      obtain ⟨e2, he2⟩ := parserLoop_errs_prefix h
      exact ⟨e1 ++ e2, by simpa [he1, List.append_assoc] using he2⟩
    · simp only [hlt, ↓reduceDIte] at h
      injection h with hp
      have he : st'.errs = errs' := congrArg Prod.snd hp
      rw [← he, he1]; exact ⟨e1, rfl⟩
  | (st', .rewind n) =>
    rw [hstep] at h; dsimp only at h
    obtain ⟨e1, he1⟩ := parserStep_errs_prefix u q chk cs base st st' (.rewind n) hstep
    obtain ⟨e2, he2⟩ := parserLoop_errs_prefix h
    exact ⟨e1 ++ e2, by simpa [he1, List.append_assoc] using he2⟩
  | (st', .resetToStart) =>
    rw [hstep] at h; dsimp only at h
    obtain ⟨e1, he1⟩ := parserStep_errs_prefix u q chk cs base st st' .resetToStart hstep
    obtain ⟨e2, he2⟩ := parserLoop_errs_prefix h
    exact ⟨e1 ++ e2, by simpa [he1, List.append_assoc] using he2⟩
  | (st', .fail) =>
    rw [hstep] at h; simp at h
  | (st', .stop failed) =>
    rw [hstep] at h
    cases failed
    · dsimp only at h
      injection h with hp
      have he : st'.errs = errs' := congrArg Prod.snd hp
      obtain ⟨e1, he1⟩ := parserStep_errs_prefix u q chk cs base st st' (.stop false) hstep
      rw [← he, he1]; exact ⟨e1, rfl⟩
    · simp at h
termination_by (st.state.rank, cs.length + 1 - st.ptr)
decreasing_by
  all_goals
    have hprog := parserStep_rank_progress u q chk cs base st
    rw [hstep] at hprog
    dsimp only [StepRankOK] at hprog
    simp_wf
  · by_cases hltR : st'.state.rank < st.state.rank
    · exact Prod.Lex.left _ _ hltR
    · have heqR : st'.state.rank = st.state.rank := by omega
      rw [heqR]
      exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ hprog
  · exact Prod.Lex.left _ _ hprog
  · exact Prod.Lex.left _ _ hprog
  · exact Prod.Lex.left _ _ hprog

private theorem step_errs_nil_of_loop_ok {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st st' : ParserMachineState} {act : PtrAction}
    {res : URLRecord}
    (hstep : parserStep u q chk cs base st = (st', act))
    (hloop : parserLoop u q chk cs base st = .ok (res, [])) :
    st.errs = [] ∧ st'.errs = [] := by
  obtain ⟨e0, he0⟩ := parserLoop_errs_prefix hloop
  have hst0 : st.errs = [] := (List.append_eq_nil_iff.mp he0.symm).1
  have hst' : st'.errs = [] := by
    cases act with
    | advance =>
      unfold parserLoop at hloop
      rw [hstep] at hloop
      dsimp only at hloop
      split at hloop
      · obtain ⟨e2, he2⟩ := parserLoop_errs_prefix hloop
        exact (List.append_eq_nil_iff.mp he2.symm).1
      · injection hloop with hp
        exact congrArg Prod.snd hp
    | reconsume =>
      unfold parserLoop at hloop
      rw [hstep] at hloop
      dsimp only at hloop
      obtain ⟨e2, he2⟩ := parserLoop_errs_prefix hloop
      exact (List.append_eq_nil_iff.mp he2.symm).1
    | skipOne =>
      unfold parserLoop at hloop
      rw [hstep] at hloop
      dsimp only at hloop
      split at hloop
      · obtain ⟨e2, he2⟩ := parserLoop_errs_prefix hloop
        exact (List.append_eq_nil_iff.mp he2.symm).1
      · injection hloop with hp
        exact congrArg Prod.snd hp
    | rewind _ =>
      unfold parserLoop at hloop
      rw [hstep] at hloop
      dsimp only at hloop
      obtain ⟨e2, he2⟩ := parserLoop_errs_prefix hloop
      exact (List.append_eq_nil_iff.mp he2.symm).1
    | resetToStart =>
      unfold parserLoop at hloop
      rw [hstep] at hloop
      dsimp only at hloop
      obtain ⟨e2, he2⟩ := parserLoop_errs_prefix hloop
      exact (List.append_eq_nil_iff.mp he2.symm).1
    | fail =>
      unfold parserLoop at hloop
      rw [hstep] at hloop
      simp at hloop
    | stop failed =>
      unfold parserLoop at hloop
      rw [hstep] at hloop
      cases failed
      · dsimp only at hloop
        injection hloop with hp
        exact congrArg Prod.snd hp
      · simp at hloop
  exact ⟨hst0, hst'⟩

private theorem preprocessURLInput_zero_errs_forward {raw : String}
    (hc0 : ∀ c ∈ raw.toList, isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false) :
    preprocessURLInput raw = (raw.toList, []) := by
  have hlt : hasLeadingOrTrailingC0OrSpace raw.toList = false := by
    cases hcs : raw.toList with
    | nil => rfl
    | cons c tl =>
      have hc := (hc0 c (by rw [hcs]; simp)).1
      simp only [hasLeadingOrTrailingC0OrSpace, hc, Bool.false_or]
      cases hrev : (c :: tl).reverse with
      | nil =>
        have : (c :: tl).reverse ≠ [] := by simp
        contradiction
      | cons d r =>
        have hd_mem : d ∈ raw.toList := by
          rw [hcs, ← List.mem_reverse, hrev]; simp
        exact (hc0 d hd_mem).1
  have htab : raw.toList.any isAsciiTabOrNewline = false := by
    rw [List.any_eq_false]
    intro c hc
    simp [(hc0 c hc).2]
  simp [preprocessURLInput, preprocessURLInputWith, hlt, stripC0OrSpace_eq_self hlt, htab,
    removeAsciiTabOrNewline_eq_self htab]

private theorem preprocessURLInput_zero_errs_backward {raw : String} {cs : List Char}
    (h : preprocessURLInput raw = (cs, [])) : cs = raw.toList := by
  by_cases hlt : hasLeadingOrTrailingC0OrSpace raw.toList = true
  · exfalso
    unfold preprocessURLInput preprocessURLInputWith at h
    simp only [↓reduceIte, hlt] at h
    split at h <;> simp at h
  · have hlt_f : hasLeadingOrTrailingC0OrSpace raw.toList = false := Bool.eq_false_iff.mpr hlt
    by_cases htab : raw.toList.any isAsciiTabOrNewline = true
    · exfalso
      simp [preprocessURLInput, preprocessURLInputWith, hlt_f, stripC0OrSpace_eq_self hlt_f, htab] at h
    · have htab_f : raw.toList.any isAsciiTabOrNewline = false := Bool.eq_false_iff.mpr htab
      simp only [preprocessURLInput, preprocessURLInputWith, ↓reduceIte, hlt_f, Bool.false_eq_true,
        stripC0OrSpace_eq_self hlt_f, htab_f, removeAsciiTabOrNewline_eq_self htab_f,
        Prod.mk.injEq] at h
      exact h.1.symm

/-! ## Fragment State Simulation (`stepFragment`) -/

private theorem fragment_units_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (us : List URLUnit) (hv : ValidURLUnits (fun _ => false) us = true)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .fragment) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (acc : String) (hfrag : st.url.fragment = some acc) :
    parserLoop u q true (pref ++ URLUnit.flatten us) base st =
      .ok ({ st.url with fragment := some (acc ++ utf8PercentEncode (URLUnit.toString us) inFragmentEncodeSet) }, []) := by
  induction us generalizing pref st acc with
  | nil =>
    have hcs : pref ++ URLUnit.flatten [] = pref := by simp [URLUnit.flatten]
    have hstep : parserStep u q true (pref ++ URLUnit.flatten []) base st = (st, .advance) := by
      unfold parserStep
      rw [hst, hcs, hptr, getElem?_length_none]
      simp [stepFragment]
    rw [parserLoop_advance_eof hstep (by rw [hcs, hptr]; exact Nat.lt_irrefl _)]
    have henc0 : utf8PercentEncode (URLUnit.toString []) inFragmentEncodeSet = "" := by
      apply String.toList_inj.mp
      simp [URLUnit.toString, URLUnit.flatten, utf8PercentEncode, utf8EncodeString,
        utf8EncodeChars, percentEncodeBytes]
    rw [henc0, String.append_empty, herr]
    cases hurl : st.url
    simp only [hurl] at hfrag ⊢
    cases hfrag
    rfl
  | cons unit us' ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at hv
    cases unit with
    | char c =>
      have hv1 := hv.1
      simp only [URLUnit.Valid, Bool.and_eq_true, bne_iff_ne, Bool.not_false, Bool.and_true] at hv1
      have hflat : pref ++ URLUnit.flatten (.char c :: us') = pref ++ c :: URLUnit.flatten us' := by
        simp [URLUnit.flatten, URLUnit.toChars]
      have hchk : checkURLUnit c (URLUnit.flatten us') = [] := checkURLUnit_eq_nil_char hv1.1 hv1.2
      let st' : ParserMachineState :=
        { st with url := appendFragment st.url (utf8PercentEncodeChar c inFragmentEncodeSet) }
      have hstep : parserStep u q true (pref ++ URLUnit.flatten (.char c :: us')) base st = (st', .advance) := by
        unfold parserStep
        rw [hst, hflat, hptr, getElem?_append_cons, drop_succ_append_cons]
        simp [st', stepFragment, hchk, herr]
      rw [parserLoop_advance_lt hstep (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
      rw [hflat, singleton_append_eq]
      have hurl_frag : (appendFragment st.url (utf8PercentEncodeChar c inFragmentEncodeSet)).fragment =
          some (acc ++ utf8PercentEncodeChar c inFragmentEncodeSet) := by
        simp [appendFragment, hfrag]
      have ih_res := ih hv.2 (pref ++ [c]) { st' with ptr := st.ptr + 1 }
        hst herr (by simp [hptr]) (acc ++ utf8PercentEncodeChar c inFragmentEncodeSet) hurl_frag
      rw [ih_res]
      congr 2
      have hstr_eq : URLUnit.toString (.char c :: us') =
          String.ofList [c] ++ URLUnit.toString us' := by
        apply String.toList_inj.mp
        simp [URLUnit.toString, URLUnit.flatten, URLUnit.toChars]
      rw [hstr_eq, utf8PercentEncode_append, utf8PercentEncode_cons]
      have henil : utf8PercentEncode (String.ofList []) inFragmentEncodeSet = "" := rfl
      rw [henil, String.append_empty, String.append_assoc]
      cases hurl_eq : st.url
      simp [st', appendFragment, hurl_eq]
    | pct h1 h2 =>
      have hv1 := hv.1
      simp only [URLUnit.Valid, Bool.and_eq_true, Bool.not_false, Bool.true_and] at hv1
      have ⟨hurl1, hpct1, _, _, _, _, _, henc1, _, _⟩ := hexDigit_urlcp_and_encode h1 hv1.1
      have ⟨hurl2, hpct2, _, _, _, _, _, henc2, _, _⟩ := hexDigit_urlcp_and_encode h2 hv1.2
      have henc_pct := pct_encode_sets.1
      have hflat : pref ++ URLUnit.flatten (.pct h1 h2 :: us') =
          pref ++ '%' :: h1 :: h2 :: URLUnit.flatten us' := by
        simp [URLUnit.flatten, URLUnit.toChars]
      let s0 : ParserMachineState := { st with url := appendFragment st.url "%" }
      have hstep1 : parserStep u q true (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) base st = (s0, .advance) := by
        unfold parserStep
        rw [hst, hflat, hptr, getElem?_append_cons, drop_succ_append_cons]
        simp [s0, stepFragment, checkURLUnit_eq_nil_pct hv1.1 hv1.2, herr, henc_pct]
      rw [parserLoop_advance_lt hstep1 (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
      have hflat1 : pref ++ URLUnit.flatten (.pct h1 h2 :: us') =
          (pref ++ ['%']) ++ h1 :: h2 :: URLUnit.flatten us' := by
        rw [hflat, singleton_append_eq]
      let s1 : ParserMachineState := { s0 with ptr := st.ptr + 1 }
      let s1' : ParserMachineState := { s1 with url := appendFragment s1.url (String.singleton h1) }
      have hstep2 : parserStep u q true (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) base s1 = (s1', .advance) := by
        unfold parserStep
        rw [hflat1, show s1.ptr = (pref ++ ['%']).length by simp [s1, hptr]]
        rw [getElem?_append_cons, drop_succ_append_cons]
        simp [s1', s1, s0, stepFragment, hst, herr, checkURLUnit_eq_nil_char hurl1 hpct1, henc1]
      rw [parserLoop_advance_lt hstep2 (by rw [hflat1]; simp [s1, hptr])]
      have hflat2 : pref ++ URLUnit.flatten (.pct h1 h2 :: us') =
          (pref ++ ['%', h1]) ++ h2 :: URLUnit.flatten us' := by
        rw [hflat1, singleton_append_eq]; simp [List.append_assoc]
      let s2 : ParserMachineState := { s1' with ptr := s1.ptr + 1 }
      let s2' : ParserMachineState := { s2 with url := appendFragment s2.url (String.singleton h2) }
      have hstep3 : parserStep u q true (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) base s2 = (s2', .advance) := by
        unfold parserStep
        rw [hflat2, show s2.ptr = (pref ++ ['%', h1]).length by simp [s2, s1, hptr]]
        rw [getElem?_append_cons, drop_succ_append_cons]
        simp [s2', s2, s1', s1, s0, stepFragment, hst, herr, checkURLUnit_eq_nil_char hurl2 hpct2, henc2]
      rw [parserLoop_advance_lt hstep3 (by rw [hflat2]; simp [s2, s1, hptr]; omega)]
      have hflat3 : pref ++ URLUnit.flatten (.pct h1 h2 :: us') =
          (pref ++ ['%', h1, h2]) ++ URLUnit.flatten us' := by
        rw [hflat2, singleton_append_eq]; simp [List.append_assoc]
      let s3 : ParserMachineState := { s2' with ptr := s2.ptr + 1 }
      have hurl_frag : s3.url.fragment = some (acc ++ String.ofList ['%', h1, h2]) := by
        simp [s3, s2', s2, s1', s1, s0, appendFragment, hfrag]
        apply String.toList_inj.mp
        simp [String.toList_singleton, List.append_assoc]
      have ih_res := ih hv.2 (pref ++ ['%', h1, h2]) s3 hst herr (by simp [s3, s2, s1, hptr])
        (acc ++ String.ofList ['%', h1, h2]) hurl_frag
      rw [← hflat3] at ih_res
      rw [ih_res]
      congr 2
      have hstr_eq : URLUnit.toString (.pct h1 h2 :: us') =
          String.ofList ['%', h1, h2] ++ URLUnit.toString us' := by
        apply String.toList_inj.mp
        simp [URLUnit.toString, URLUnit.flatten, URLUnit.toChars]
      have henc_p3 : utf8PercentEncode (String.ofList ['%', h1, h2]) inFragmentEncodeSet =
          String.ofList ['%', h1, h2] := by
        rw [utf8PercentEncode_cons, utf8PercentEncode_cons, utf8PercentEncode_cons]
        have henil : utf8PercentEncode (String.ofList []) inFragmentEncodeSet = "" := rfl
        rw [henc_pct, henc1, henc2, henil, String.append_empty]
        apply String.toList_inj.mp
        simp [String.toList_singleton]
      rw [hstr_eq, utf8PercentEncode_append, henc_p3, String.append_assoc]
      cases hurl_eq : st.url
      simp [s3, s2', s2, s1', s1, s0, appendFragment, hurl_eq]

private theorem fragment_loop_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {f : String} (hf : ValidFragment f) (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .fragment) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hfrag : st.url.fragment = some "") :
    parserLoop u q true (pref ++ f.toList) base st =
      .ok ({ st.url with fragment := some (utf8PercentEncode f inFragmentEncodeSet) }, []) := by
  rcases hf with ⟨us, hs, hv⟩
  have hfl : f.toList = URLUnit.flatten us := by
    simpa [URLUnit.toString] using congrArg String.toList hs
  rw [hfl]
  simpa [hs] using fragment_units_sound us hv pref st hst herr hptr "" hfrag

private theorem fragment_loop_complete_aux {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (n : Nat) (cs : List Char) (st : ParserMachineState) (res : URLRecord)
    (hle : st.ptr ≤ cs.length) (hn : cs.length - st.ptr = n)
    (hst : st.state = .fragment) (acc : String) (hfrag : st.url.fragment = some acc)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (us : List URLUnit), ValidURLUnits (fun _ => false) us = true ∧
      cs.drop st.ptr = URLUnit.flatten us ∧
      res = { st.url with fragment := some (acc ++ utf8PercentEncode (URLUnit.toString us) inFragmentEncodeSet) } := by
  refine Nat.strongRecOn (motive := fun k =>
      ∀ (st : ParserMachineState), st.ptr ≤ cs.length → cs.length - st.ptr = k →
      st.state = .fragment → ∀ acc, st.url.fragment = some acc →
      parserLoop u q true cs base st = .ok (res, []) →
      ∃ (us : List URLUnit), ValidURLUnits (fun _ => false) us = true ∧
        cs.drop st.ptr = URLUnit.flatten us ∧
        res = { st.url with fragment := some (acc ++ utf8PercentEncode (URLUnit.toString us) inFragmentEncodeSet) })
    n (fun k ih st hle hn hst acc hfrag hloop => ?_) st hle hn hst acc hfrag hloop
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have h1 : cs.length = pref.length + (cs.drop st.ptr).length := by
        rw [← List.length_append, ← hcs_eq]
      rw [hdrop, hpref_len] at h1
      simp at h1; exact h1.symm
    have hstep : parserStep u q true cs base st = (st, .advance) := by
      unfold parserStep
      rw [hst, hptr_eq, getElem?_length_none]
      simp [stepFragment]
    rw [parserLoop_advance_eof hstep (by rw [hptr_eq]; exact Nat.lt_irrefl _)] at hloop
    injection hloop with hp
    have hres : res = st.url := (congrArg Prod.fst hp).symm
    refine ⟨[], rfl, rfl, ?_⟩
    have henc0 : utf8PercentEncode (URLUnit.toString []) inFragmentEncodeSet = "" := by
      apply String.toList_inj.mp
      simp [URLUnit.toString, URLUnit.flatten, utf8PercentEncode, utf8EncodeString,
        utf8EncodeChars, percentEncodeBytes]
    rw [henc0, String.append_empty, hres]
    cases hurl : st.url
    simp only [hurl] at hfrag
    simp [hfrag]
  | cons c rem =>
    have hcs_cons : cs = pref ++ c :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    let stStep : ParserMachineState :=
      { st with
          url := appendFragment st.url (utf8PercentEncodeChar c inFragmentEncodeSet)
          errs := st.errs ++ checkURLUnit c rem }
    have hstep : parserStep u q true cs base st = (stStep, .advance) := by
      unfold parserStep
      rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
      rfl
    obtain ⟨herr0, herr1⟩ := step_errs_nil_of_loop_ok hstep hloop
    have hchk : checkURLUnit c rem = [] := (List.append_eq_nil_iff.mp herr1).2
    rw [parserLoop_advance_lt hstep hlt] at hloop
    rcases checkURLUnit_of_nil hchk with ⟨rfl, h1, h2, r2, rfl, hh1, hh2⟩ | ⟨hne, hurl⟩
    · have ⟨hurl1, hpct1, _, _, _, _, _, henc1, _, _⟩ := hexDigit_urlcp_and_encode h1 hh1
      have ⟨hurl2, hpct2, _, _, _, _, _, henc2, _, _⟩ := hexDigit_urlcp_and_encode h2 hh2
      have henc_pct := pct_encode_sets.1
      have hcs1 : cs = (pref ++ ['%']) ++ h1 :: h2 :: r2 := by rw [hcs_cons, singleton_append_eq]
      let st0 : ParserMachineState := { st with url := appendFragment st.url "%", errs := [] }
      let st1 : ParserMachineState := { st0 with ptr := st.ptr + 1 }
      let st1' : ParserMachineState :=
        { st1 with url := appendFragment st1.url (String.singleton h1), errs := st1.errs ++ [] }
      have hstep2 : parserStep u q true cs base st1 = (st1', .advance) := by
        unfold parserStep
        have hp1 : st1.ptr = (pref ++ ['%']).length := by simp [st1, hpref_len]
        rw [hcs1, hp1, getElem?_append_cons, drop_succ_append_cons]
        simp [st1', st1, st0, hst, stepFragment, checkURLUnit_eq_nil_char hurl1 hpct1, henc1]
      have hlt1 : st1.ptr < cs.length := by rw [hcs1]; simp [st1, hpref_len]
      have hloop1 : parserLoop u q true cs base st1 = .ok (res, []) := by
        simpa [st1, st0, stStep, herr0, hchk, henc_pct] using hloop
      rw [parserLoop_advance_lt hstep2 hlt1] at hloop1
      have hcs2 : cs = (pref ++ ['%', h1]) ++ h2 :: r2 := by
        rw [hcs1, singleton_append_eq]; simp [List.append_assoc]
      let st2 : ParserMachineState := { st1' with ptr := st1.ptr + 1 }
      let st2' : ParserMachineState :=
        { st2 with url := appendFragment st2.url (String.singleton h2), errs := st2.errs ++ [] }
      have hstep3 : parserStep u q true cs base st2 = (st2', .advance) := by
        unfold parserStep
        have hp2 : st2.ptr = (pref ++ ['%', h1]).length := by simp [st2, st1, hpref_len]
        rw [hcs2, hp2, getElem?_append_cons, drop_succ_append_cons]
        simp [st2', st2, st1', st1, st0, hst, stepFragment, checkURLUnit_eq_nil_char hurl2 hpct2, henc2]
      have hlt2 : st2.ptr < cs.length := by rw [hcs2]; simp [st2, st1, hpref_len]; omega
      rw [parserLoop_advance_lt hstep3 hlt2] at hloop1
      let st3 : ParserMachineState := { st2' with ptr := st2.ptr + 1 }
      have hhle3 : st3.ptr ≤ cs.length := by rw [hcs2]; simp [st3, st2, st1, hpref_len]; omega
      have hlt_k : cs.length - st3.ptr < k := by
        rw [← hn, hcs_cons]; simp [st3, st2, st1, hpref_len]; omega
      have hfrag3 : st3.url.fragment = some (acc ++ String.ofList ['%', h1, h2]) := by
        simp [st3, st2', st2, st1', st1, st0, appendFragment, hfrag]
        apply String.toList_inj.mp
        simp [String.toList_singleton, List.append_assoc]
      obtain ⟨us_tl, hv_tl, hdrop_tl, hres_tl⟩ :=
        ih (cs.length - st3.ptr) hlt_k st3 hhle3 rfl hst (acc ++ String.ofList ['%', h1, h2]) hfrag3 hloop1
      have hdrop_eq : cs.drop st3.ptr = r2 := by
        have hcs3 : cs = (pref ++ ['%', h1, h2]) ++ r2 := by
          rw [hcs2, singleton_append_eq]; simp [List.append_assoc]
        have hp3 : st3.ptr = (pref ++ ['%', h1, h2]).length := by
          simp [st3, st2, st1, hpref_len]
        rw [hcs3, hp3, drop_append_length]
      have hv_pct : URLUnit.Valid (fun _ => false) (.pct h1 h2) = true := by
        simp [URLUnit.Valid, hh1, hh2]
      refine ⟨.pct h1 h2 :: us_tl, by simpa [ValidURLUnits, hv_pct] using hv_tl, ?_, ?_⟩
      · rw [hdrop_eq] at hdrop_tl
        simp [hdrop_tl, URLUnit.flatten, URLUnit.toChars]
      · rw [hres_tl]
        have hstr_eq : URLUnit.toString (.pct h1 h2 :: us_tl) =
            String.ofList ['%', h1, h2] ++ URLUnit.toString us_tl := by
          apply String.toList_inj.mp
          simp [URLUnit.toString, URLUnit.flatten, URLUnit.toChars]
        have henc_p3 : utf8PercentEncode (String.ofList ['%', h1, h2]) inFragmentEncodeSet =
            String.ofList ['%', h1, h2] := by
          rw [utf8PercentEncode_cons, utf8PercentEncode_cons, utf8PercentEncode_cons]
          have henil : utf8PercentEncode (String.ofList []) inFragmentEncodeSet = "" := rfl
          rw [henc_pct, henc1, henc2, henil, String.append_empty]
          apply String.toList_inj.mp
          simp [String.toList_singleton]
        rw [hstr_eq, utf8PercentEncode_append, henc_p3, String.append_assoc]
        cases hurl_eq : st.url
        simp [st3, st2', st2, st1', st1, st0, appendFragment, hurl_eq]
    · let st1 : ParserMachineState := { stStep with ptr := st.ptr + 1 }
      have hhle1 : st1.ptr ≤ cs.length := hlt
      have hlt_k : cs.length - st1.ptr < k := by simp [st1, ← hn]; omega
      have hfrag1 : st1.url.fragment = some (acc ++ utf8PercentEncodeChar c inFragmentEncodeSet) := by
        simp [st1, stStep, appendFragment, hfrag]
      obtain ⟨us_tl, hv_tl, hdrop_tl, hres_tl⟩ :=
        ih (cs.length - st1.ptr) hlt_k st1 hhle1 rfl hst
          (acc ++ utf8PercentEncodeChar c inFragmentEncodeSet) hfrag1 hloop
      have hdrop_eq : cs.drop st1.ptr = rem := by
        have hp1 : st1.ptr = st.ptr + 1 := rfl
        rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
      have hv_c : URLUnit.Valid (fun _ => false) (.char c) = true := by
        simp [URLUnit.Valid, hurl, hne]
      refine ⟨.char c :: us_tl, by simpa [ValidURLUnits, hv_c] using hv_tl, ?_, ?_⟩
      · rw [hdrop_eq] at hdrop_tl
        simp [hdrop_tl, URLUnit.flatten, URLUnit.toChars]
      · rw [hres_tl]
        have hstr_eq : URLUnit.toString (.char c :: us_tl) =
            String.ofList [c] ++ URLUnit.toString us_tl := by
          apply String.toList_inj.mp
          simp [URLUnit.toString, URLUnit.flatten, URLUnit.toChars]
        rw [hstr_eq, utf8PercentEncode_append, utf8PercentEncode_cons]
        have henil : utf8PercentEncode (String.ofList []) inFragmentEncodeSet = "" := rfl
        rw [henil, String.append_empty, String.append_assoc]
        cases hurl_eq : st.url
        simp [st1, stStep, appendFragment, hurl_eq]

private theorem fragment_loop_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .fragment) (hfrag : st.url.fragment = some "")
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (frag : String), Nonempty (ValidFragment frag) ∧
      cs.drop st.ptr = frag.toList ∧
      res = { st.url with fragment := some (utf8PercentEncode frag inFragmentEncodeSet) } := by
  obtain ⟨us, hv, hdrop, hres⟩ :=
    fragment_loop_complete_aux (cs.length - st.ptr) cs st res hle rfl hst "" hfrag hloop
  refine ⟨URLUnit.toString us, ⟨⟨us, rfl, hv⟩⟩, ?_, ?_⟩
  · simpa [URLUnit.toString] using hdrop
  · simpa using hres

/-! ## Shared Evaluation & Encoding Helpers for Query / OpaquePath / Path -/

private def applyOptFrag (u : URLRecord) : Option String → URLRecord
  | none => u
  | some f => { u with fragment := some (utf8PercentEncode f inFragmentEncodeSet) }

private def applyOptQuery (q : QueryEncoder) (isSpec : Bool) (u : URLRecord) :
    Option String → URLRecord
  | none => u
  | some qs => { u with query := some (q.encodeQuery isSpec qs) }

private theorem urlUnit_toString_char (c : Char) (us : List URLUnit) :
    URLUnit.toString (.char c :: us) = String.ofList [c] ++ URLUnit.toString us := by
  apply String.toList_inj.mp
  simp [URLUnit.toString, URLUnit.flatten, URLUnit.toChars]

private theorem urlUnit_toString_pct (h1 h2 : Char) (us : List URLUnit) :
    URLUnit.toString (.pct h1 h2 :: us) = String.ofList ['%', h1, h2] ++ URLUnit.toString us := by
  apply String.toList_inj.mp
  simp [URLUnit.toString, URLUnit.flatten, URLUnit.toChars]

private theorem utf8PercentEncode_pct3 (h1 h2 : Char) (p : UInt8 → Bool)
    (hpct : utf8PercentEncodeChar '%' p = "%")
    (he1 : utf8PercentEncodeChar h1 p = String.singleton h1)
    (he2 : utf8PercentEncodeChar h2 p = String.singleton h2) :
    utf8PercentEncode (String.ofList ['%', h1, h2]) p = String.ofList ['%', h1, h2] := by
  rw [utf8PercentEncode_cons, utf8PercentEncode_cons, utf8PercentEncode_cons]
  have henil : utf8PercentEncode (String.ofList []) p = "" := rfl
  rw [hpct, he1, he2, henil, String.append_empty]
  apply String.toList_inj.mp
  simp [String.toList_singleton]

private theorem validURLUnit_char_props {excl : Char → Bool} {c : Char}
    (hv : URLUnit.Valid excl (.char c) = true) :
    c ≠ '%' ∧ isURLCodePoint c = true ∧ excl c = false ∧
    isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false ∧ c ≠ '#' ∧ c ≠ '\\' := by
  have hv' := hv
  simp only [URLUnit.Valid, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hv'
  rcases hv' with ⟨⟨hurl, hne⟩, hex⟩
  have h := validURLUnits_isAscii_no_c0_tab_hash_backslash (excl := fun _ => false)
    (us := [.char c]) (by simp [ValidURLUnits, URLUnit.Valid, hurl, hne])
  have hc := h c (by simp [URLUnit.flatten, URLUnit.toChars])
  exact ⟨hne, hurl, hex, hc⟩

private theorem validURLUnit_pct_props {excl : Char → Bool} {h1 h2 : Char}
    (hv : URLUnit.Valid excl (.pct h1 h2) = true) :
    isAsciiHexDigit h1 = true ∧ isAsciiHexDigit h2 = true := by
  simp only [URLUnit.Valid, Bool.and_eq_true] at hv
  exact ⟨hv.1.2, hv.2⟩

private theorem appendOpaquePath_isSpecial (u : URLRecord) (s : String) :
    (appendOpaquePath u s).isSpecial = u.isSpecial := by
  cases h : u.path <;> simp [appendOpaquePath, URLRecord.isSpecial, h]

private theorem appendOpaquePath_with_path {u : URLRecord} {a b c : String}
    (h : u.path = .opaque a) :
    { appendOpaquePath u b with path := .opaque c } = { u with path := .opaque c } := by
  cases u
  simp at h
  simp [appendOpaquePath, h]

private theorem appendOpaquePath_with_path3 {u : URLRecord} {a s1 s2 s3 c : String}
    (h : u.path = .opaque a) :
    { appendOpaquePath (appendOpaquePath (appendOpaquePath u s1) s2) s3 with path := .opaque c } =
      { u with path := .opaque c } := by
  cases u
  simp at h
  simp [appendOpaquePath, h]

/-! ## Query State Soundness & Completeness (`.query`, `url.bs` lines 3072-3126) -/

private theorem query_units_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (us : List URLUnit) (hv : ValidURLUnits (fun _ => false) us = true)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .query) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (acc : String) (hbuf : st.buffer = acc) (hquery : st.url.query = some "")
    (hfrag : st.url.fragment = none)
    {of : Option String} (hf : ValidOptFrag of) :
    parserLoop u q true ((pref ++ URLUnit.flatten us) ++ (optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        { st.url with query := some (q.encodeQuery st.url.isSpecial (acc ++ URLUnit.toString us)) }
        of, []) := by
  induction us generalizing pref st acc with
  | nil =>
    have hflat0 : pref ++ URLUnit.flatten [] = pref := by simp [URLUnit.flatten]
    have hstr0 : URLUnit.toString [] = "" := rfl
    rw [hflat0, hstr0, String.append_empty]
    cases hf with
    | none =>
      have hsuf : (optFragSuffix none).toList = [] := rfl
      rw [hsuf, List.append_nil]
      let enc := q.encodeQuery st.url.isSpecial acc
      let st' : ParserMachineState :=
        { st with url := appendQuery st.url enc, buffer := "" }
      have hstep : parserStep u q true pref base st = (st', .advance) := by
        unfold parserStep
        rw [hst, hptr, getElem?_length_none]
        simp [st', stepQuery, hbuf, herr, enc]
      have hurl_eq : appendQuery st.url enc = { st.url with query := some enc } := by
        cases hurl : st.url
        simp only [hurl] at hquery
        simp [appendQuery, hquery]
      rw [parserLoop_advance_eof hstep (by rw [hptr]; exact Nat.lt_irrefl _)]
      simp only [applyOptFrag, st', hurl_eq, herr]
      rfl
    | @some f hf' =>
      have hsuf : (optFragSuffix (some f)).toList = '#' :: f.toList := by
        simp [optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl]
      rw [hsuf]
      let enc := q.encodeQuery st.url.isSpecial acc
      let st' : ParserMachineState :=
        { st with
            url := { appendQuery st.url enc with fragment := some "" }
            buffer := ""
            state := .fragment }
      have hstep : parserStep u q true (pref ++ '#' :: f.toList) base st = (st', .advance) := by
        unfold parserStep
        rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
        simp [st', stepQuery, hbuf, herr, enc]
      rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
      rw [singleton_append_eq]
      have hurl_eq : appendQuery st.url enc = { st.url with query := some enc } := by
        cases hurl : st.url
        simp only [hurl] at hquery
        simp [appendQuery, hquery]
      have hsub := fragment_loop_sound (u := u) (q := q) (base := base) hf' (pref ++ ['#'])
        { st' with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) rfl
      simpa [applyOptFrag, st', hurl_eq, enc] using hsub
  | @cons unit us' ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at hv
    cases unit with
    | char c =>
      have ⟨hne, hurl, _, _, _, hnh, _⟩ := validURLUnit_char_props hv.1
      have hflat : (pref ++ URLUnit.flatten (.char c :: us')) ++ (optFragSuffix of).toList =
          pref ++ c :: (URLUnit.flatten us' ++ (optFragSuffix of).toList) := by
        simp [URLUnit.flatten, URLUnit.toChars, List.append_assoc]
      have hchk : checkURLUnit c (URLUnit.flatten us' ++ (optFragSuffix of).toList) = [] :=
        checkURLUnit_eq_nil_char hurl hne
      have hcf : (c == '#') = false := beq_false_of_ne hnh
      let st' : ParserMachineState :=
        { st with buffer := st.buffer ++ String.singleton c }
      have hstep : parserStep u q true ((pref ++ URLUnit.flatten (.char c :: us')) ++ (optFragSuffix of).toList)
          base st = (st', .advance) := by
        unfold parserStep
        rw [hst, hflat, hptr, getElem?_append_cons, drop_succ_append_cons]
        simp [st', stepQuery, hcf, hchk, herr]
      rw [parserLoop_advance_lt hstep (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
      rw [hflat, singleton_append_eq]
      have hflat' : (pref ++ [c]) ++ (URLUnit.flatten us' ++ (optFragSuffix of).toList) =
          ((pref ++ [c]) ++ URLUnit.flatten us') ++ (optFragSuffix of).toList := by
        simp [List.append_assoc]
      rw [hflat']
      have hbuf' : st'.buffer = acc ++ String.singleton c := by simp [st', hbuf]
      have ih_res := ih hv.2 (pref ++ [c]) { st' with ptr := st.ptr + 1 } hst herr
        (by simp [hptr]) (acc ++ String.singleton c) hbuf' hquery hfrag
      rw [ih_res]
      have hstr_eq : URLUnit.toString (.char c :: us') = String.ofList [c] ++ URLUnit.toString us' :=
        urlUnit_toString_char c us'
      have hsing : String.singleton c = String.ofList [c] :=
        String.toList_inj.mp (by simp)
      rw [hstr_eq, ← hsing, String.append_assoc]
    | pct h1 h2 =>
      have ⟨hh1, hh2⟩ := validURLUnit_pct_props hv.1
      have ⟨hurl1, _, _, _, hnh1, _, _, _, _, _⟩ := hexDigit_urlcp_and_encode h1 hh1
      have ⟨hurl2, _, _, _, hnh2, _, _, _, _, _⟩ := hexDigit_urlcp_and_encode h2 hh2
      have hne1 : h1 ≠ '%' := (hexDigit_urlcp_and_encode h1 hh1).2.1
      have hne2 : h2 ≠ '%' := (hexDigit_urlcp_and_encode h2 hh2).2.1
      have hnf_pct : ('%' == '#') = false := by decide
      have hnf1 : (h1 == '#') = false := beq_false_of_ne hnh1
      have hnf2 : (h2 == '#') = false := beq_false_of_ne hnh2
      have hflat : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optFragSuffix of).toList =
          pref ++ '%' :: h1 :: h2 :: (URLUnit.flatten us' ++ (optFragSuffix of).toList) := by
        simp [URLUnit.flatten, URLUnit.toChars, List.append_assoc]
      let s0 : ParserMachineState := { st with buffer := st.buffer ++ "%" }
      have hstep1 : parserStep u q true ((pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optFragSuffix of).toList)
          base st = (s0, .advance) := by
        unfold parserStep
        rw [hst, hflat, hptr, getElem?_append_cons, drop_succ_append_cons]
        simp [s0, stepQuery, hnf_pct, checkURLUnit_eq_nil_pct hh1 hh2, herr]
      rw [parserLoop_advance_lt hstep1 (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
      have hflat1 : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optFragSuffix of).toList =
          (pref ++ ['%']) ++ h1 :: h2 :: (URLUnit.flatten us' ++ (optFragSuffix of).toList) := by
        rw [hflat, singleton_append_eq]
      let s1 : ParserMachineState := { s0 with ptr := st.ptr + 1 }
      let s1' : ParserMachineState := { s1 with buffer := s1.buffer ++ String.singleton h1 }
      have hstep2 : parserStep u q true ((pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optFragSuffix of).toList)
          base s1 = (s1', .advance) := by
        unfold parserStep
        rw [hflat1, show s1.ptr = (pref ++ ['%']).length by simp [s1, hptr]]
        rw [getElem?_append_cons, drop_succ_append_cons]
        simp [s1', s1, s0, stepQuery, hst, herr, hnf1, checkURLUnit_eq_nil_char hurl1 hne1]
      rw [parserLoop_advance_lt hstep2 (by rw [hflat1]; simp [s1, hptr])]
      have hflat2 : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optFragSuffix of).toList =
          (pref ++ ['%', h1]) ++ h2 :: (URLUnit.flatten us' ++ (optFragSuffix of).toList) := by
        rw [hflat1, singleton_append_eq]; simp [List.append_assoc]
      let s2 : ParserMachineState := { s1' with ptr := s1.ptr + 1 }
      let s2' : ParserMachineState := { s2 with buffer := s2.buffer ++ String.singleton h2 }
      have hstep3 : parserStep u q true ((pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optFragSuffix of).toList)
          base s2 = (s2', .advance) := by
        unfold parserStep
        rw [hflat2, show s2.ptr = (pref ++ ['%', h1]).length by simp [s2, s1, hptr]]
        rw [getElem?_append_cons, drop_succ_append_cons]
        simp [s2', s2, s1', s1, s0, stepQuery, hst, herr, hnf2, checkURLUnit_eq_nil_char hurl2 hne2]
      rw [parserLoop_advance_lt hstep3 (by rw [hflat2]; simp [s2, s1, hptr]; omega)]
      have hflat3 : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optFragSuffix of).toList =
          ((pref ++ ['%', h1, h2]) ++ URLUnit.flatten us') ++ (optFragSuffix of).toList := by
        rw [hflat2, singleton_append_eq]; simp [List.append_assoc]
      let s3 : ParserMachineState := { s2' with ptr := s2.ptr + 1 }
      have hbuf3 : s3.buffer = acc ++ String.ofList ['%', h1, h2] := by
        simp [s3, s2', s2, s1', s1, s0, hbuf]
        apply String.toList_inj.mp
        simp [String.toList_singleton, List.append_assoc]
      have ih_res := ih hv.2 (pref ++ ['%', h1, h2]) s3 hst herr (by simp [s3, s2, s1, hptr])
        (acc ++ String.ofList ['%', h1, h2]) hbuf3 hquery hfrag
      rw [← hflat3] at ih_res
      rw [ih_res]
      have hstr_eq := urlUnit_toString_pct h1 h2 us'
      rw [hstr_eq, String.append_assoc]

private theorem query_loop_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {qStr : String} (hq : ValidQuery qStr) {of : Option String} (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .query) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "") (hquery : st.url.query = some "") (hfrag : st.url.fragment = none) :
    parserLoop u q true (pref ++ (qStr ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag { st.url with query := some (q.encodeQuery st.url.isSpecial qStr) } of, []) := by
  rcases hq with ⟨us, hs, hv⟩
  have hfl : qStr.toList = URLUnit.flatten us := by
    simpa [URLUnit.toString] using congrArg String.toList hs
  have hcat : pref ++ (qStr ++ optFragSuffix of).toList =
      (pref ++ URLUnit.flatten us) ++ (optFragSuffix of).toList := by
    rw [String.toList_append, hfl, List.append_assoc]
  rw [hcat]
  simpa [hs] using query_units_sound us hv pref st hst herr hptr "" hbuf hquery hfrag hf

private theorem query_loop_complete_aux {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (n : Nat) (cs : List Char) (st : ParserMachineState) (res : URLRecord)
    (hle : st.ptr ≤ cs.length) (hn : cs.length - st.ptr = n)
    (hst : st.state = .query) (acc : String) (hbuf : st.buffer = acc)
    (hquery : st.url.query = some "") (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (qStr : String) (of : Option String), Nonempty (ValidQuery qStr) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (qStr ++ optFragSuffix of).toList ∧
      res = applyOptFrag { st.url with query := some (q.encodeQuery st.url.isSpecial (acc ++ qStr)) } of := by
  refine Nat.strongRecOn (motive := fun k =>
      ∀ (st : ParserMachineState), st.ptr ≤ cs.length → cs.length - st.ptr = k →
      st.state = .query → ∀ acc, st.buffer = acc → st.url.query = some "" → st.url.fragment = none →
      parserLoop u q true cs base st = .ok (res, []) →
      ∃ (qStr : String) (of : Option String), Nonempty (ValidQuery qStr) ∧ Nonempty (ValidOptFrag of) ∧
        cs.drop st.ptr = (qStr ++ optFragSuffix of).toList ∧
        res = applyOptFrag { st.url with query := some (q.encodeQuery st.url.isSpecial (acc ++ qStr)) } of)
    n (fun k ih st hle hn hst acc hbuf hquery hfrag hloop => ?_) st hle hn hst acc hbuf hquery hfrag hloop
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have h1 : cs.length = pref.length + (cs.drop st.ptr).length := by
        rw [← List.length_append, ← hcs_eq]
      rw [hdrop, hpref_len] at h1; simp at h1; exact h1.symm
    let enc := q.encodeQuery st.url.isSpecial acc
    let st' : ParserMachineState := { st with url := appendQuery st.url enc, buffer := "" }
    have hstep : parserStep u q true cs base st = (st', .advance) := by
      unfold parserStep
      rw [hst, hptr_eq, getElem?_length_none]
      simp [st', stepQuery, hbuf, enc]
    rw [parserLoop_advance_eof hstep (by rw [hptr_eq]; exact Nat.lt_irrefl _)] at hloop
    injection hloop with hp
    have hres : res = st'.url := (congrArg Prod.fst hp).symm
    refine ⟨"", none, ⟨⟨[], rfl, rfl⟩⟩, ⟨.none⟩, rfl, ?_⟩
    simp only [applyOptFrag, String.append_empty]
    rw [hres]
    cases hurl : st.url
    simp only [hurl] at hquery
    simp [st', appendQuery, enc, hquery, hurl]
  | cons c rem =>
    have hcs_cons : cs = pref ++ c :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hsharp : c = '#'
    · subst hsharp
      let enc := q.encodeQuery st.url.isSpecial acc
      let st' : ParserMachineState :=
        { st with
            url := { appendQuery st.url enc with fragment := some "" }
            buffer := ""
            state := .fragment }
      have hstep : parserStep u q true cs base st = (st', .advance) := by
        unfold parserStep
        rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
        simp [st', stepQuery, hbuf, enc]
      obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep hloop
      rw [parserLoop_advance_lt hstep hlt] at hloop
      let st1 : ParserMachineState := { st' with ptr := st.ptr + 1 }
      have hloop1 : parserLoop u q true cs base st1 = .ok (res, []) := by
        simpa [st1, herr1] using hloop
      have hle1 : st1.ptr ≤ cs.length := hlt
      obtain ⟨frag, ⟨hf⟩, hdrop1, hres1⟩ :=
        fragment_loop_complete hle1 rfl rfl hloop1
      have hdrop_eq : cs.drop st1.ptr = rem := by
        have hp1 : st1.ptr = st.ptr + 1 := rfl
        rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
      rw [hdrop_eq] at hdrop1
      refine ⟨"", some frag, ⟨⟨[], rfl, rfl⟩⟩, ⟨.some hf⟩, ?_, ?_⟩
      · simp [optFragSuffix, String.toList_append, hdrop1, show ("#" : String).toList = ['#'] from rfl]
      · simp only [applyOptFrag, String.append_empty]
        rw [hres1]
        have hurl_eq : appendQuery st.url enc = { st.url with query := some enc } := by
          cases hurl : st.url
          simp only [hurl] at hquery
          simp [appendQuery, hquery]
        dsimp only [st1, st', enc]
        rw [hurl_eq]
    · have hcf : (c == '#') = false := beq_false_of_ne hsharp
      let stStep : ParserMachineState :=
        { st with
            buffer := st.buffer ++ String.singleton c
            errs := st.errs ++ checkURLUnit c rem }
      have hstep : parserStep u q true cs base st = (stStep, .advance) := by
        unfold parserStep
        rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
        simp [stStep, stepQuery, hcf]
      obtain ⟨herr0, herr1⟩ := step_errs_nil_of_loop_ok hstep hloop
      have hchk : checkURLUnit c rem = [] := (List.append_eq_nil_iff.mp herr1).2
      rw [parserLoop_advance_lt hstep hlt] at hloop
      rcases checkURLUnit_of_nil hchk with ⟨rfl, h1, h2, r2, rfl, hh1, hh2⟩ | ⟨hne, hurl⟩
      · have ⟨hurl1, hne1, _, _, _, _, _, _, _, _⟩ := hexDigit_urlcp_and_encode h1 hh1
        have ⟨hurl2, hne2, _, _, _, _, _, _, _, _⟩ := hexDigit_urlcp_and_encode h2 hh2
        have hnh1 : (h1 == '#') = false := beq_false_of_ne (hexDigit_urlcp_and_encode h1 hh1).2.2.2.2.1
        have hnh2 : (h2 == '#') = false := beq_false_of_ne (hexDigit_urlcp_and_encode h2 hh2).2.2.2.2.1
        have hcs1 : cs = (pref ++ ['%']) ++ h1 :: h2 :: r2 := by rw [hcs_cons, singleton_append_eq]
        let st0 : ParserMachineState := { st with buffer := acc ++ "%", errs := [] }
        let st1 : ParserMachineState := { st0 with ptr := st.ptr + 1 }
        let st1' : ParserMachineState :=
          { st1 with buffer := st1.buffer ++ String.singleton h1, errs := st1.errs ++ [] }
        have hstep2 : parserStep u q true cs base st1 = (st1', .advance) := by
          unfold parserStep
          have hp1 : st1.ptr = (pref ++ ['%']).length := by simp [st1, hpref_len]
          rw [hcs1, hp1, getElem?_append_cons, drop_succ_append_cons]
          simp [st1', st1, st0, hst, stepQuery, hnh1, checkURLUnit_eq_nil_char hurl1 hne1]
        have hlt1 : st1.ptr < cs.length := by rw [hcs1]; simp [st1, hpref_len]
        have hloop1 : parserLoop u q true cs base st1 = .ok (res, []) := by
          simpa [st1, st0, stStep, herr0, hchk, hbuf] using hloop
        rw [parserLoop_advance_lt hstep2 hlt1] at hloop1
        have hcs2 : cs = (pref ++ ['%', h1]) ++ h2 :: r2 := by
          rw [hcs1, singleton_append_eq]; simp [List.append_assoc]
        let st2 : ParserMachineState := { st1' with ptr := st1.ptr + 1 }
        let st2' : ParserMachineState :=
          { st2 with buffer := st2.buffer ++ String.singleton h2, errs := st2.errs ++ [] }
        have hstep3 : parserStep u q true cs base st2 = (st2', .advance) := by
          unfold parserStep
          have hp2 : st2.ptr = (pref ++ ['%', h1]).length := by simp [st2, st1, hpref_len]
          rw [hcs2, hp2, getElem?_append_cons, drop_succ_append_cons]
          simp [st2', st2, st1', st1, st0, hst, stepQuery, hnh2, checkURLUnit_eq_nil_char hurl2 hne2]
        have hlt2 : st2.ptr < cs.length := by rw [hcs2]; simp [st2, st1, hpref_len]; omega
        rw [parserLoop_advance_lt hstep3 hlt2] at hloop1
        let st3 : ParserMachineState := { st2' with ptr := st2.ptr + 1 }
        have hhle3 : st3.ptr ≤ cs.length := by rw [hcs2]; simp [st3, st2, st1, hpref_len]; omega
        have hlt_k : cs.length - st3.ptr < k := by
          rw [← hn, hcs_cons]; simp [st3, st2, st1, hpref_len]; omega
        have hbuf3 : st3.buffer = acc ++ String.ofList ['%', h1, h2] := by
          simp [st3, st2', st2, st1', st1, st0]
          apply String.toList_inj.mp
          simp [String.toList_singleton, List.append_assoc]
        obtain ⟨q_tl, of_tl, ⟨⟨us_tl, hq_tl, hv_tl⟩⟩, ⟨hf_tl⟩, hdrop_tl, hres_tl⟩ :=
          ih (cs.length - st3.ptr) hlt_k st3 hhle3 rfl hst (acc ++ String.ofList ['%', h1, h2])
            hbuf3 hquery hfrag hloop1
        have hdrop_eq : cs.drop st3.ptr = r2 := by
          have hcs3 : cs = (pref ++ ['%', h1, h2]) ++ r2 := by
            rw [hcs2, singleton_append_eq]; simp [List.append_assoc]
          have hp3 : st3.ptr = (pref ++ ['%', h1, h2]).length := by simp [st3, st2, st1, hpref_len]
          rw [hcs3, hp3, drop_append_length]
        have hv_pct : URLUnit.Valid (fun _ => false) (.pct h1 h2) = true := by
          simp [URLUnit.Valid, hh1, hh2]
        have hstr_eq := urlUnit_toString_pct h1 h2 us_tl
        refine ⟨URLUnit.toString (.pct h1 h2 :: us_tl), of_tl,
          ⟨⟨.pct h1 h2 :: us_tl, rfl, by simpa [ValidURLUnits, hv_pct] using hv_tl⟩⟩, ⟨hf_tl⟩, ?_, ?_⟩
        · rw [hdrop_eq] at hdrop_tl
          rw [hstr_eq, String.append_assoc, ← hq_tl, String.toList_append, hdrop_tl]
          simp
        · rw [hres_tl, hstr_eq, ← hq_tl, String.append_assoc]
      · let st1 : ParserMachineState := { stStep with ptr := st.ptr + 1 }
        have hhle1 : st1.ptr ≤ cs.length := hlt
        have hlt_k : cs.length - st1.ptr < k := by simp [st1, ← hn]; omega
        have hbuf1 : st1.buffer = acc ++ String.singleton c := by simp [st1, stStep, hbuf]
        obtain ⟨q_tl, of_tl, ⟨⟨us_tl, hq_tl, hv_tl⟩⟩, ⟨hf_tl⟩, hdrop_tl, hres_tl⟩ :=
          ih (cs.length - st1.ptr) hlt_k st1 hhle1 rfl hst (acc ++ String.singleton c)
            hbuf1 hquery hfrag hloop
        have hdrop_eq : cs.drop st1.ptr = rem := by
          have hp1 : st1.ptr = st.ptr + 1 := rfl
          rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
        have hv_c : URLUnit.Valid (fun _ => false) (.char c) = true := by
          simp [URLUnit.Valid, hurl, hne]
        have hstr_eq := urlUnit_toString_char c us_tl
        have hsing : String.singleton c = String.ofList [c] :=
          String.toList_inj.mp (by simp)
        refine ⟨URLUnit.toString (.char c :: us_tl), of_tl,
          ⟨⟨.char c :: us_tl, rfl, by simpa [ValidURLUnits, hv_c] using hv_tl⟩⟩, ⟨hf_tl⟩, ?_, ?_⟩
        · rw [hdrop_eq] at hdrop_tl
          rw [hstr_eq, String.append_assoc, ← hq_tl, String.toList_append, hdrop_tl]
          simp
        · rw [hres_tl, hstr_eq, ← hq_tl, ← hsing, String.append_assoc]

private theorem query_loop_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .query) (hbuf : st.buffer = "")
    (hquery : st.url.query = some "") (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (qStr : String) (of : Option String), Nonempty (ValidQuery qStr) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (qStr ++ optFragSuffix of).toList ∧
      res = applyOptFrag { st.url with query := some (q.encodeQuery st.url.isSpecial qStr) } of := by
  obtain ⟨qStr, of, hq, hf, hdrop, hres⟩ :=
    query_loop_complete_aux (cs.length - st.ptr) cs st res hle rfl hst "" hbuf hquery hfrag hloop
  exact ⟨qStr, of, hq, hf, hdrop, by simpa using hres⟩

/-! ## Opaque Path State Soundness & Completeness (`.opaquePath`, `url.bs` lines 3035-3070) -/

private theorem opaquePath_units_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (us : List URLUnit) (hv : ValidURLUnits (fun c => c == '?') us = true)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .opaquePath) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "") (acc : String) (hpath : st.url.path = .opaque acc)
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of) :
    parserLoop u q true
        ((pref ++ URLUnit.flatten us) ++ (optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        (applyOptQuery q st.url.isSpecial
          { st.url with path := .opaque (acc ++ utf8PercentEncode (URLUnit.toString us) inC0ControlEncodeSet) }
          oq) of, []) := by
  induction us generalizing pref st acc with
  | nil =>
    have hflat0 : pref ++ URLUnit.flatten [] = pref := by simp [URLUnit.flatten]
    have henc0 : utf8PercentEncode (URLUnit.toString []) inC0ControlEncodeSet = "" := by
      apply String.toList_inj.mp
      simp [URLUnit.toString, URLUnit.flatten, utf8PercentEncode, utf8EncodeString,
        utf8EncodeChars, percentEncodeBytes]
    rw [hflat0, henc0, String.append_empty]
    have hurl_acc : ({ st.url with path := .opaque acc } : URLRecord) = st.url := by
      cases hurl : st.url
      simp only [hurl] at hpath
      simp [hpath]
    rw [hurl_acc]
    cases hq with
    | @some qStr hq' =>
      have hsuf : (optQuerySuffix (some qStr) ++ optFragSuffix of).toList =
          '?' :: (qStr ++ optFragSuffix of).toList := by
        simp [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl]
      rw [hsuf]
      let st' : ParserMachineState :=
        { st with url := { st.url with query := some "" }, state := .query }
      have hstep : parserStep u q true (pref ++ '?' :: (qStr ++ optFragSuffix of).toList) base st =
          (st', .advance) := by
        unfold parserStep
        rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
        simp [st', stepOpaquePath]
      rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
      rw [singleton_append_eq]
      have hsub := query_loop_sound (u := u) (q := q) (base := base) hq' hf (pref ++ ['?'])
        { st' with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) hbuf rfl hfrag
      simpa [applyOptQuery, st', URLRecord.isSpecial] using hsub
    | none =>
      cases hf with
      | @some f hf' =>
        have hsuf : (optQuerySuffix none ++ optFragSuffix (some f)).toList = '#' :: f.toList := by
          simp [optQuerySuffix, optFragSuffix, String.toList_append,
            show ("#" : String).toList = ['#'] from rfl]
        rw [hsuf]
        let st' : ParserMachineState :=
          { st with url := { st.url with fragment := some "" }, state := .fragment }
        have hstep : parserStep u q true (pref ++ '#' :: f.toList) base st = (st', .advance) := by
          unfold parserStep
          rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
          simp [st', stepOpaquePath]
        rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
        rw [singleton_append_eq]
        have hsub := fragment_loop_sound (u := u) (q := q) (base := base) hf' (pref ++ ['#'])
          { st' with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) rfl
        simpa [applyOptQuery, applyOptFrag, st'] using hsub
      | none =>
        have hsuf : (optQuerySuffix none ++ optFragSuffix none).toList = [] := rfl
        rw [hsuf, List.append_nil]
        have hstep : parserStep u q true pref base st = (st, .advance) := by
          unfold parserStep
          rw [hst, hptr, getElem?_length_none]
          simp [stepOpaquePath]
        rw [parserLoop_advance_eof hstep (by rw [hptr]; exact Nat.lt_irrefl _)]
        simp [applyOptQuery, applyOptFrag, herr]
  | @cons unit us' ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at hv
    cases unit with
    | char c =>
      have ⟨hne, hurl, hex, hnc0, _, hnh, _⟩ := validURLUnit_char_props hv.1
      have hnq : (c == '?') = false := by simpa using hex
      have hnf : (c == '#') = false := beq_false_of_ne hnh
      have hnsp_ne : c ≠ ' ' := fun h => by subst h; revert hnc0; decide
      have hnsp : (c == ' ') = false := beq_false_of_ne hnsp_ne
      have hflat : (pref ++ URLUnit.flatten (.char c :: us')) ++ (optQuerySuffix oq ++ optFragSuffix of).toList =
          pref ++ c :: (URLUnit.flatten us' ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
        simp [URLUnit.flatten, URLUnit.toChars, List.append_assoc]
      have hchk : checkURLUnit c (URLUnit.flatten us' ++ (optQuerySuffix oq ++ optFragSuffix of).toList) = [] :=
        checkURLUnit_eq_nil_char hurl hne
      let st' : ParserMachineState :=
        { st with url := appendOpaquePath st.url (utf8PercentEncodeChar c inC0ControlEncodeSet) }
      have hstep : parserStep u q true
          ((pref ++ URLUnit.flatten (.char c :: us')) ++ (optQuerySuffix oq ++ optFragSuffix of).toList)
          base st = (st', .advance) := by
        unfold parserStep
        rw [hst, hflat, hptr, getElem?_append_cons, drop_succ_append_cons]
        simp [st', stepOpaquePath, hnq, hnf, hnsp, checkURLUnit_eq_nil_char hurl hne, herr]
      rw [parserLoop_advance_lt hstep (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
      rw [hflat, singleton_append_eq]
      have hflat' : (pref ++ [c]) ++ (URLUnit.flatten us' ++ (optQuerySuffix oq ++ optFragSuffix of).toList) =
          ((pref ++ [c]) ++ URLUnit.flatten us') ++ (optQuerySuffix oq ++ optFragSuffix of).toList := by
        simp [List.append_assoc]
      rw [hflat']
      have hpath' : st'.url.path = .opaque (acc ++ utf8PercentEncodeChar c inC0ControlEncodeSet) := by
        simp [st', appendOpaquePath, hpath]
      have hq' : st'.url.query = none := by simp [st', appendOpaquePath, hpath, hquery]
      have hf' : st'.url.fragment = none := by simp [st', appendOpaquePath, hpath, hfrag]
      have ih_res := ih hv.2 (pref ++ [c]) { st' with ptr := st.ptr + 1 } hst herr (by simp [hptr])
        hbuf (acc ++ utf8PercentEncodeChar c inC0ControlEncodeSet) hpath' hq' hf'
      rw [ih_res]
      have hstr_eq := urlUnit_toString_char c us'
      rw [hstr_eq, utf8PercentEncode_append, utf8PercentEncode_cons]
      have henil : utf8PercentEncode (String.ofList []) inC0ControlEncodeSet = "" := rfl
      rw [henil, String.append_empty, String.append_assoc]
      simp only [st', appendOpaquePath_isSpecial, appendOpaquePath_with_path hpath]
    | pct h1 h2 =>
      have ⟨hh1, hh2⟩ := validURLUnit_pct_props hv.1
      have ⟨hurl1, hne1, _, hq1, hh1', _, hsp1, _, _, henc1⟩ := hexDigit_urlcp_and_encode h1 hh1
      have ⟨hurl2, hne2, _, hq2, hh2', _, hsp2, _, _, henc2⟩ := hexDigit_urlcp_and_encode h2 hh2
      have henc_pct := pct_encode_sets.2.2
      have hnf_pq : ('%' == '?') = false := by decide
      have hnf_ph : ('%' == '#') = false := by decide
      have hnf_ps : ('%' == ' ') = false := by decide
      have hnf1q : (h1 == '?') = false := beq_false_of_ne hq1
      have hnf1h : (h1 == '#') = false := beq_false_of_ne hh1'
      have hnf1s : (h1 == ' ') = false := beq_false_of_ne hsp1
      have hnf2q : (h2 == '?') = false := beq_false_of_ne hq2
      have hnf2h : (h2 == '#') = false := beq_false_of_ne hh2'
      have hnf2s : (h2 == ' ') = false := beq_false_of_ne hsp2
      have hflat : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optQuerySuffix oq ++ optFragSuffix of).toList =
          pref ++ '%' :: h1 :: h2 :: (URLUnit.flatten us' ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
        simp [URLUnit.flatten, URLUnit.toChars, List.append_assoc]
      let s0 : ParserMachineState := { st with url := appendOpaquePath st.url "%" }
      have hstep1 : parserStep u q true
          ((pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optQuerySuffix oq ++ optFragSuffix of).toList)
          base st = (s0, .advance) := by
        unfold parserStep
        rw [hst, hflat, hptr, getElem?_append_cons, drop_succ_append_cons]
        simp [s0, stepOpaquePath, hnf_pq, hnf_ph, hnf_ps, checkURLUnit_eq_nil_pct hh1 hh2, herr, henc_pct]
      rw [parserLoop_advance_lt hstep1 (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
      have hflat1 : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optQuerySuffix oq ++ optFragSuffix of).toList =
          (pref ++ ['%']) ++ h1 :: h2 :: (URLUnit.flatten us' ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
        rw [hflat, singleton_append_eq]
      let s1 : ParserMachineState := { s0 with ptr := st.ptr + 1 }
      let s1' : ParserMachineState := { s1 with url := appendOpaquePath s1.url (String.singleton h1) }
      have hstep2 : parserStep u q true
          ((pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optQuerySuffix oq ++ optFragSuffix of).toList)
          base s1 = (s1', .advance) := by
        unfold parserStep
        rw [hflat1, show s1.ptr = (pref ++ ['%']).length by simp [s1, hptr]]
        rw [getElem?_append_cons, drop_succ_append_cons]
        simp [s1', s1, s0, stepOpaquePath, hst, herr, hnf1q, hnf1h, hnf1s,
          checkURLUnit_eq_nil_char hurl1 hne1, henc1]
      rw [parserLoop_advance_lt hstep2 (by rw [hflat1]; simp [s1, hptr])]
      have hflat2 : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optQuerySuffix oq ++ optFragSuffix of).toList =
          (pref ++ ['%', h1]) ++ h2 :: (URLUnit.flatten us' ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
        rw [hflat1, singleton_append_eq]; simp [List.append_assoc]
      let s2 : ParserMachineState := { s1' with ptr := s1.ptr + 1 }
      let s2' : ParserMachineState := { s2 with url := appendOpaquePath s2.url (String.singleton h2) }
      have hstep3 : parserStep u q true
          ((pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optQuerySuffix oq ++ optFragSuffix of).toList)
          base s2 = (s2', .advance) := by
        unfold parserStep
        rw [hflat2, show s2.ptr = (pref ++ ['%', h1]).length by simp [s2, s1, hptr]]
        rw [getElem?_append_cons, drop_succ_append_cons]
        simp [s2', s2, s1', s1, s0, stepOpaquePath, hst, herr, hnf2q, hnf2h, hnf2s,
          checkURLUnit_eq_nil_char hurl2 hne2, henc2]
      rw [parserLoop_advance_lt hstep3 (by rw [hflat2]; simp [s2, s1, hptr]; omega)]
      have hflat3 : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ (optQuerySuffix oq ++ optFragSuffix of).toList =
          ((pref ++ ['%', h1, h2]) ++ URLUnit.flatten us') ++ (optQuerySuffix oq ++ optFragSuffix of).toList := by
        rw [hflat2, singleton_append_eq]; simp [List.append_assoc]
      let s3 : ParserMachineState := { s2' with ptr := s2.ptr + 1 }
      have hpath3 : s3.url.path = .opaque (acc ++ String.ofList ['%', h1, h2]) := by
        simp [s3, s2', s2, s1', s1, s0, appendOpaquePath, hpath]
        apply String.toList_inj.mp
        simp [String.toList_singleton, List.append_assoc]
      have hq3 : s3.url.query = none := by simp [s3, s2', s2, s1', s1, s0, appendOpaquePath, hpath, hquery]
      have hf3 : s3.url.fragment = none := by simp [s3, s2', s2, s1', s1, s0, appendOpaquePath, hpath, hfrag]
      have ih_res := ih hv.2 (pref ++ ['%', h1, h2]) s3 hst herr (by simp [s3, s2, s1, hptr])
        hbuf (acc ++ String.ofList ['%', h1, h2]) hpath3 hq3 hf3
      rw [← hflat3] at ih_res
      rw [ih_res]
      have henc_p3 := utf8PercentEncode_pct3 h1 h2 inC0ControlEncodeSet henc_pct henc1 henc2
      have hstr_eq := urlUnit_toString_pct h1 h2 us'
      rw [hstr_eq, utf8PercentEncode_append, henc_p3, String.append_assoc]
      simp only [s3, s2', s2, s1', s1, s0, appendOpaquePath_isSpecial,
        appendOpaquePath_with_path3 hpath]

private theorem opaquePath_loop_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {opStr : String} (hop : ValidOpaquePathURL opStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .opaquePath) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "") (hpath : st.url.path = .opaque "")
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true (pref ++ (opStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        (applyOptQuery q st.url.isSpecial
          { st.url with path := .opaque (utf8PercentEncode opStr inC0ControlEncodeSet) }
          oq) of, []) := by
  rcases hop with ⟨⟨us, hs, hv⟩, _⟩
  have hfl : opStr.toList = URLUnit.flatten us := by
    simpa [URLUnit.toString] using congrArg String.toList hs
  have hcat : pref ++ (opStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      (pref ++ URLUnit.flatten us) ++ (optQuerySuffix oq ++ optFragSuffix of).toList := by
    rw [String.append_assoc, String.toList_append, hfl, List.append_assoc]
  rw [hcat]
  simpa [hs] using opaquePath_units_sound us hv pref st hst herr hptr hbuf "" hpath hquery hfrag hq hf

private theorem opaquePath_loop_complete_aux {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (n : Nat) (cs : List Char) (st : ParserMachineState) (res : URLRecord)
    (hle : st.ptr ≤ cs.length) (hn : cs.length - st.ptr = n)
    (hst : st.state = .opaquePath) (hbuf : st.buffer = "") (acc : String) (hpath : st.url.path = .opaque acc)
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (us : List URLUnit) (oq of : Option String),
      ValidURLUnits (fun c => c == '?') us = true ∧ Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (URLUnit.toString us ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      res = applyOptFrag
        (applyOptQuery q st.url.isSpecial
          { st.url with path := .opaque (acc ++ utf8PercentEncode (URLUnit.toString us) inC0ControlEncodeSet) }
          oq) of := by
  refine Nat.strongRecOn (motive := fun k =>
      ∀ (st : ParserMachineState), st.ptr ≤ cs.length → cs.length - st.ptr = k →
      st.state = .opaquePath → st.buffer = "" → ∀ acc, st.url.path = .opaque acc →
      st.url.query = none → st.url.fragment = none →
      parserLoop u q true cs base st = .ok (res, []) →
      ∃ (us : List URLUnit) (oq of : Option String),
        ValidURLUnits (fun c => c == '?') us = true ∧ Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
        cs.drop st.ptr = (URLUnit.toString us ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
        res = applyOptFrag
          (applyOptQuery q st.url.isSpecial
            { st.url with path := .opaque (acc ++ utf8PercentEncode (URLUnit.toString us) inC0ControlEncodeSet) }
            oq) of)
    n (fun k ih st hle hn hst hbuf acc hpath hquery hfrag hloop => ?_)
    st hle hn hst hbuf acc hpath hquery hfrag hloop
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have h1 : cs.length = pref.length + (cs.drop st.ptr).length := by
        rw [← List.length_append, ← hcs_eq]
      rw [hdrop, hpref_len] at h1; simp at h1; exact h1.symm
    have hstep : parserStep u q true cs base st = (st, .advance) := by
      unfold parserStep
      rw [hst, hptr_eq, getElem?_length_none]
      simp [stepOpaquePath]
    rw [parserLoop_advance_eof hstep (by rw [hptr_eq]; exact Nat.lt_irrefl _)] at hloop
    injection hloop with hp
    have hres : res = st.url := (congrArg Prod.fst hp).symm
    have henc0 : utf8PercentEncode (URLUnit.toString []) inC0ControlEncodeSet = "" := by
      apply String.toList_inj.mp
      simp [URLUnit.toString, URLUnit.flatten, utf8PercentEncode, utf8EncodeString,
        utf8EncodeChars, percentEncodeBytes]
    refine ⟨[], none, none, rfl, ⟨.none⟩, ⟨.none⟩, rfl, ?_⟩
    simp only [applyOptFrag, applyOptQuery, henc0, String.append_empty, hres]
    cases hurl : st.url
    simp only [hurl] at hpath
    simp [hpath]
  | cons c rem =>
    have hcs_cons : cs = pref ++ c :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hqm : c = '?'
    · subst hqm
      let st' : ParserMachineState :=
        { st with url := { st.url with query := some "" }, state := .query }
      have hstep : parserStep u q true cs base st = (st', .advance) := by
        unfold parserStep
        rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
        simp [st', stepOpaquePath]
      obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep hloop
      rw [parserLoop_advance_lt hstep hlt] at hloop
      obtain ⟨qStr, of, ⟨hq⟩, ⟨hf⟩, hdrop1, hres1⟩ :=
        query_loop_complete (u := u) (q := q) (base := base) (st := { st' with ptr := st.ptr + 1 })
          hlt rfl hbuf rfl hfrag hloop
      let st1 : ParserMachineState := { st' with ptr := st.ptr + 1 }
      have hdrop_eq : cs.drop st1.ptr = rem := by
        have hp1 : st1.ptr = st.ptr + 1 := rfl
        rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
      rw [hdrop_eq] at hdrop1
      have henc0 : utf8PercentEncode (URLUnit.toString []) inC0ControlEncodeSet = "" := by
        apply String.toList_inj.mp
        simp [URLUnit.toString, URLUnit.flatten, utf8PercentEncode, utf8EncodeString,
          utf8EncodeChars, percentEncodeBytes]
      refine ⟨[], some qStr, of, rfl, ⟨.some hq⟩, ⟨hf⟩, ?_, ?_⟩
      · have hs0 : URLUnit.toString [] = "" := rfl
        rw [hs0, String.empty_append, optQuerySuffix, String.append_assoc, String.toList_append, hdrop1]
        simp [show ("?" : String).toList = ['?'] from rfl]
      · rw [hres1, henc0, String.append_empty]
        dsimp only [st', applyOptQuery]
        cases hurl : st.url
        simp only [hurl] at hpath
        simp [hpath, URLRecord.isSpecial]
    · by_cases hsharp : c = '#'
      · subst hsharp
        let st' : ParserMachineState :=
          { st with url := { st.url with fragment := some "" }, state := .fragment }
        have hstep : parserStep u q true cs base st = (st', .advance) := by
          unfold parserStep
          rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
          simp [st', stepOpaquePath]
        obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep hloop
        rw [parserLoop_advance_lt hstep hlt] at hloop
        obtain ⟨frag, ⟨hf⟩, hdrop1, hres1⟩ :=
          fragment_loop_complete (u := u) (q := q) (base := base) (st := { st' with ptr := st.ptr + 1 })
            hlt rfl rfl hloop
        let st1 : ParserMachineState := { st' with ptr := st.ptr + 1 }
        have hdrop_eq : cs.drop st1.ptr = rem := by
          have hp1 : st1.ptr = st.ptr + 1 := rfl
          rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
        rw [hdrop_eq] at hdrop1
        have henc0 : utf8PercentEncode (URLUnit.toString []) inC0ControlEncodeSet = "" := by
          apply String.toList_inj.mp
          simp [URLUnit.toString, URLUnit.flatten, utf8PercentEncode, utf8EncodeString,
            utf8EncodeChars, percentEncodeBytes]
        refine ⟨[], none, some frag, rfl, ⟨.none⟩, ⟨.some hf⟩, ?_, ?_⟩
        · have hs0 : URLUnit.toString [] = "" := rfl
          rw [hs0, optQuerySuffix, optFragSuffix, String.append_empty, String.empty_append,
            String.toList_append, hdrop1]
          simp [show ("#" : String).toList = ['#'] from rfl]
        · rw [hres1, henc0, String.append_empty]
          dsimp only [st', applyOptQuery, applyOptFrag]
          cases hurl : st.url
          simp only [hurl] at hpath
          simp [hpath]
      · by_cases hsp : c = ' '
        · subst hsp
          let stSp : ParserMachineState := (stepOpaquePath (some ' ') rem st).1
          have hstep : parserStep u q true cs base st = (stSp, .advance) := by
            unfold parserStep
            rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
            simp [stSp, stepOpaquePath]
          obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep hloop
          simp [stSp, stepOpaquePath] at herr1
        · have hqf : (c == '?') = false := beq_false_of_ne hqm
          have hhf : (c == '#') = false := beq_false_of_ne hsharp
          have hsf : (c == ' ') = false := beq_false_of_ne hsp
          let stStep : ParserMachineState :=
            { st with
                url := appendOpaquePath st.url (utf8PercentEncodeChar c inC0ControlEncodeSet)
                errs := st.errs ++ checkURLUnit c rem }
          have hstep : parserStep u q true cs base st = (stStep, .advance) := by
            unfold parserStep
            rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
            simp [stStep, stepOpaquePath, hqf, hhf, hsf]
          obtain ⟨herr0, herr1⟩ := step_errs_nil_of_loop_ok hstep hloop
          have hchk : checkURLUnit c rem = [] := (List.append_eq_nil_iff.mp herr1).2
          rw [parserLoop_advance_lt hstep hlt] at hloop
          rcases checkURLUnit_of_nil hchk with ⟨rfl, h1, h2, r2, rfl, hh1, hh2⟩ | ⟨hne, hurl⟩
          · have ⟨hurl1, hne1, _, hq1, hh1', _, hsp1, _, _, henc1⟩ := hexDigit_urlcp_and_encode h1 hh1
            have ⟨hurl2, hne2, _, hq2, hh2', _, hsp2, _, _, henc2⟩ := hexDigit_urlcp_and_encode h2 hh2
            have henc_pct := pct_encode_sets.2.2
            have hnf1q : (h1 == '?') = false := beq_false_of_ne hq1
            have hnf1h : (h1 == '#') = false := beq_false_of_ne hh1'
            have hnf1s : (h1 == ' ') = false := beq_false_of_ne hsp1
            have hnf2q : (h2 == '?') = false := beq_false_of_ne hq2
            have hnf2h : (h2 == '#') = false := beq_false_of_ne hh2'
            have hnf2s : (h2 == ' ') = false := beq_false_of_ne hsp2
            have hcs1 : cs = (pref ++ ['%']) ++ h1 :: h2 :: r2 := by rw [hcs_cons, singleton_append_eq]
            let st0 : ParserMachineState := { st with url := appendOpaquePath st.url "%", errs := [] }
            let st1 : ParserMachineState := { st0 with ptr := st.ptr + 1 }
            let st1' : ParserMachineState :=
              { st1 with url := appendOpaquePath st1.url (String.singleton h1), errs := st1.errs ++ [] }
            have hstep2 : parserStep u q true cs base st1 = (st1', .advance) := by
              unfold parserStep
              have hp1 : st1.ptr = (pref ++ ['%']).length := by simp [st1, hpref_len]
              rw [hcs1, hp1, getElem?_append_cons, drop_succ_append_cons]
              simp [st1', st1, st0, hst, stepOpaquePath, hnf1q, hnf1h, hnf1s,
                checkURLUnit_eq_nil_char hurl1 hne1, henc1]
            have hlt1 : st1.ptr < cs.length := by rw [hcs1]; simp [st1, hpref_len]
            have hloop1 : parserLoop u q true cs base st1 = .ok (res, []) := by
              simpa [st1, st0, stStep, herr0, hchk, henc_pct] using hloop
            rw [parserLoop_advance_lt hstep2 hlt1] at hloop1
            have hcs2 : cs = (pref ++ ['%', h1]) ++ h2 :: r2 := by
              rw [hcs1, singleton_append_eq]; simp [List.append_assoc]
            let st2 : ParserMachineState := { st1' with ptr := st1.ptr + 1 }
            let st2' : ParserMachineState :=
              { st2 with url := appendOpaquePath st2.url (String.singleton h2), errs := st2.errs ++ [] }
            have hstep3 : parserStep u q true cs base st2 = (st2', .advance) := by
              unfold parserStep
              have hp2 : st2.ptr = (pref ++ ['%', h1]).length := by simp [st2, st1, hpref_len]
              rw [hcs2, hp2, getElem?_append_cons, drop_succ_append_cons]
              simp [st2', st2, st1', st1, st0, hst, stepOpaquePath, hnf2q, hnf2h, hnf2s,
                checkURLUnit_eq_nil_char hurl2 hne2, henc2]
            have hlt2 : st2.ptr < cs.length := by rw [hcs2]; simp [st2, st1, hpref_len]; omega
            rw [parserLoop_advance_lt hstep3 hlt2] at hloop1
            let st3 : ParserMachineState := { st2' with ptr := st2.ptr + 1 }
            have hhle3 : st3.ptr ≤ cs.length := by rw [hcs2]; simp [st3, st2, st1, hpref_len]; omega
            have hlt_k : cs.length - st3.ptr < k := by
              rw [← hn, hcs_cons]; simp [st3, st2, st1, hpref_len]; omega
            have hpath3 : st3.url.path = .opaque (acc ++ String.ofList ['%', h1, h2]) := by
              simp [st3, st2', st2, st1', st1, st0, appendOpaquePath, hpath]
              apply String.toList_inj.mp
              simp [String.toList_singleton, List.append_assoc]
            have hq3 : st3.url.query = none := by
              simp [st3, st2', st2, st1', st1, st0, appendOpaquePath, hpath, hquery]
            have hf3 : st3.url.fragment = none := by
              simp [st3, st2', st2, st1', st1, st0, appendOpaquePath, hpath, hfrag]
            obtain ⟨us_tl, oq_tl, of_tl, hv_tl, ⟨hq_tl⟩, ⟨hf_tl⟩, hdrop_tl, hres_tl⟩ :=
              ih (cs.length - st3.ptr) hlt_k st3 hhle3 rfl hst hbuf
                (acc ++ String.ofList ['%', h1, h2]) hpath3 hq3 hf3 hloop1
            have hdrop_eq : cs.drop st3.ptr = r2 := by
              have hcs3 : cs = (pref ++ ['%', h1, h2]) ++ r2 := by
                rw [hcs2, singleton_append_eq]; simp [List.append_assoc]
              have hp3 : st3.ptr = (pref ++ ['%', h1, h2]).length := by simp [st3, st2, st1, hpref_len]
              rw [hcs3, hp3, drop_append_length]
            have hv_pct : URLUnit.Valid (fun c => c == '?') (.pct h1 h2) = true := by
              simp [URLUnit.Valid, hh1, hh2]
            have hstr_eq := urlUnit_toString_pct h1 h2 us_tl
            have henc_p3 := utf8PercentEncode_pct3 h1 h2 inC0ControlEncodeSet henc_pct henc1 henc2
            refine ⟨.pct h1 h2 :: us_tl, oq_tl, of_tl,
              by simpa [ValidURLUnits, hv_pct] using hv_tl, ⟨hq_tl⟩, ⟨hf_tl⟩, ?_, ?_⟩
            · rw [hdrop_eq] at hdrop_tl
              rw [hstr_eq, String.append_assoc, String.append_assoc, String.toList_append, hdrop_tl]
              simp
            · rw [hres_tl, hstr_eq, utf8PercentEncode_append, henc_p3, String.append_assoc]
              simp only [st3, st2', st2, st1', st1, st0, appendOpaquePath_isSpecial,
                appendOpaquePath_with_path3 hpath]
          · let st1 : ParserMachineState := { stStep with ptr := st.ptr + 1 }
            have hhle1 : st1.ptr ≤ cs.length := hlt
            have hlt_k : cs.length - st1.ptr < k := by simp [st1, ← hn]; omega
            have hpath1 : st1.url.path = .opaque (acc ++ utf8PercentEncodeChar c inC0ControlEncodeSet) := by
              simp [st1, stStep, appendOpaquePath, hpath]
            have hq1 : st1.url.query = none := by simp [st1, stStep, appendOpaquePath, hpath, hquery]
            have hf1 : st1.url.fragment = none := by simp [st1, stStep, appendOpaquePath, hpath, hfrag]
            obtain ⟨us_tl, oq_tl, of_tl, hv_tl, ⟨hq_tl⟩, ⟨hf_tl⟩, hdrop_tl, hres_tl⟩ :=
              ih (cs.length - st1.ptr) hlt_k st1 hhle1 rfl hst hbuf
                (acc ++ utf8PercentEncodeChar c inC0ControlEncodeSet) hpath1 hq1 hf1 hloop
            have hdrop_eq : cs.drop st1.ptr = rem := by
              have hp1 : st1.ptr = st.ptr + 1 := rfl
              rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
            have hv_c : URLUnit.Valid (fun c => c == '?') (.char c) = true := by
              simp [URLUnit.Valid, hurl, hne, hqf]
            have hstr_eq := urlUnit_toString_char c us_tl
            refine ⟨.char c :: us_tl, oq_tl, of_tl,
              by simpa [ValidURLUnits, hv_c] using hv_tl, ⟨hq_tl⟩, ⟨hf_tl⟩, ?_, ?_⟩
            · rw [hdrop_eq] at hdrop_tl
              rw [hstr_eq, String.append_assoc, String.append_assoc, String.toList_append, hdrop_tl]
              simp
            · rw [hres_tl, hstr_eq, utf8PercentEncode_append, utf8PercentEncode_cons]
              have henil : utf8PercentEncode (String.ofList []) inC0ControlEncodeSet = "" := rfl
              rw [henil, String.append_empty, String.append_assoc]
              simp only [st1, stStep, appendOpaquePath_isSpecial,
                appendOpaquePath_with_path hpath]

private theorem opaquePath_loop_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .opaquePath) (hbuf : st.buffer = "")
    (hpath : st.url.path = .opaque "") (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hns : startsWithSlash (cs.drop st.ptr) = false)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (opStr : String) (oq of : Option String),
      Nonempty (ValidOpaquePathURL opStr) ∧ Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (opStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      res = applyOptFrag
        (applyOptQuery q st.url.isSpecial
          { st.url with path := .opaque (utf8PercentEncode opStr inC0ControlEncodeSet) }
          oq) of := by
  obtain ⟨us, oq, of, hv, ⟨hq⟩, ⟨hf⟩, hdrop, hres⟩ :=
    opaquePath_loop_complete_aux (cs.length - st.ptr) cs st res hle rfl hst hbuf "" hpath hquery hfrag hloop
  have hns_op : !startsWithSlash (URLUnit.toString us).toList = true := by
    rw [hdrop, String.append_assoc, String.toList_append] at hns
    cases hus : (URLUnit.toString us).toList with
    | nil => simp [startsWithSlash]
    | cons a tl =>
      rw [hus, List.cons_append] at hns
      by_cases ha : a = '/'
      · subst ha; simp [startsWithSlash] at hns
      · unfold startsWithSlash
        split
        · rename_i heq; injection heq with ha0; exact absurd ha0 ha
        · rfl
  refine ⟨URLUnit.toString us, oq, of, ⟨.mk ⟨us, rfl, hv⟩ hns_op⟩, ⟨hq⟩, ⟨hf⟩, hdrop, ?_⟩
  simpa using hres

/-! ## Path & Path-Start Soundness & Completeness (`.path`, `.pathStart`, `url.bs` lines 2922-3033) -/

private def nextPathSegs (scheme : String) (initPath : List String) (enc : String) : List String :=
  if isDoubleDotSegment enc then
    URLRecord.shortenPathList scheme initPath
  else if isSingleDotSegment enc then
    initPath
  else
    let seg' :=
      if scheme == "file" && initPath.isEmpty && isWindowsDriveLetter enc then
        normalizeWindowsDriveLetter enc
      else enc
    initPath ++ [seg']

private def finalPathSegs (scheme : String) (initPath : List String) (enc : String) : List String :=
  if isDoubleDotSegment enc then
    URLRecord.shortenPathList scheme initPath ++ [""]
  else if isSingleDotSegment enc then
    initPath ++ [""]
  else
    let seg' :=
      if scheme == "file" && initPath.isEmpty && isWindowsDriveLetter enc then
        normalizeWindowsDriveLetter enc
      else enc
    initPath ++ [seg']

private theorem evalPathSegs_single (scheme : String) (initPath : List String) {s : String}
    (hseg : ValidPathSeg s) :
    evalPathSegs scheme initPath (.single hseg) =
      finalPathSegs scheme initPath (utf8PercentEncode s inPathEncodeSet) := by
  simp only [evalPathSegs, finalPathSegs]

private theorem evalPathSegs_cons (scheme : String) (initPath : List String) {s p rest : String}
    (hs : s = p ++ "/" ++ rest) (hseg : ValidPathSeg p) (hrest : ValidNonEmptySegs rest) :
    evalPathSegs scheme initPath (.cons p rest hs hseg hrest) =
      evalPathSegs scheme (nextPathSegs scheme initPath (utf8PercentEncode p inPathEncodeSet)) hrest := by
  simp only [evalPathSegs, nextPathSegs]

private theorem evalPathSegs_empty_single (scheme : String) (d : ValidNonEmptySegs "") :
    evalPathSegs scheme [] d = [""] := by
  have henc0 : utf8PercentEncode "" inPathEncodeSet = "" := by
    apply String.toList_inj.mp
    simp [utf8PercentEncode, utf8EncodeString, utf8EncodeChars, percentEncodeBytes]
  have hdd : isDoubleDotSegment "" = false := by decide
  have hsd : isSingleDotSegment "" = false := by decide
  have hwd : isWindowsDriveLetter "" = false := by decide
  have hd0 : ValidPathSeg "" := .mk [] rfl rfl
  rw [ValidNonEmptySegs.unambiguous d (.single hd0), evalPathSegs_single]
  simp [finalPathSegs, henc0, hdd, hsd, hwd]

private theorem stepPath_slash_eq {rem : List Char} {st : ParserMachineState}
    {initPath : List String} (hpath : st.url.path = .segments initPath) :
    stepPath (some '/') rem st =
      ({ st with
          url := { st.url with path := .segments (nextPathSegs st.url.scheme initPath st.buffer) }
          buffer := "" }, .advance) := by
  have herr_f : (st.url.isSpecial && some '/' == some '\\') = false := by simp
  have hq : (some '/' == some '?') = false := by decide
  have hh : (some '/' == some '#') = false := by decide
  unfold stepPath
  simp only [herr_f, hq, hh]
  cases hurl : st.url
  simp only [hurl] at hpath
  subst hpath
  by_cases hdd : isDoubleDotSegment st.buffer <;> by_cases hsd : isSingleDotSegment st.buffer <;>
    simp [nextPathSegs, URLRecord.shortenPath, appendPathSegment, URLRecord.pathList,
      URLPath.segmentsList, hdd, hsd]

private theorem stepPath_query_eq {rem : List Char} {st : ParserMachineState}
    {initPath : List String} (hpath : st.url.path = .segments initPath) :
    stepPath (some '?') rem st =
      ({ st with
          url := { st.url with
            path := .segments (finalPathSegs st.url.scheme initPath st.buffer)
            query := some "" }
          buffer := ""
          state := .query }, .advance) := by
  unfold stepPath
  cases hurl : st.url
  simp only [hurl] at hpath
  subst hpath
  by_cases hdd : isDoubleDotSegment st.buffer <;> by_cases hsd : isSingleDotSegment st.buffer <;>
    simp [finalPathSegs, URLRecord.shortenPath, appendPathSegment, URLRecord.pathList,
      URLPath.segmentsList, hdd, hsd]

private theorem stepPath_hash_eq {rem : List Char} {st : ParserMachineState}
    {initPath : List String} (hpath : st.url.path = .segments initPath) :
    stepPath (some '#') rem st =
      ({ st with
          url := { st.url with
            path := .segments (finalPathSegs st.url.scheme initPath st.buffer)
            fragment := some "" }
          buffer := ""
          state := .fragment }, .advance) := by
  unfold stepPath
  cases hurl : st.url
  simp only [hurl] at hpath
  subst hpath
  by_cases hdd : isDoubleDotSegment st.buffer <;> by_cases hsd : isSingleDotSegment st.buffer <;>
    simp [finalPathSegs, URLRecord.shortenPath, appendPathSegment, URLRecord.pathList,
      URLPath.segmentsList, hdd, hsd]

private theorem stepPath_eof_eq {rem : List Char} {st : ParserMachineState}
    {initPath : List String} (hpath : st.url.path = .segments initPath) :
    stepPath none rem st =
      ({ st with
          url := { st.url with path := .segments (finalPathSegs st.url.scheme initPath st.buffer) }
          buffer := "" }, .advance) := by
  unfold stepPath
  cases hurl : st.url
  simp only [hurl] at hpath
  subst hpath
  by_cases hdd : isDoubleDotSegment st.buffer <;> by_cases hsd : isSingleDotSegment st.buffer <;>
    simp [finalPathSegs, URLRecord.shortenPath, appendPathSegment, URLRecord.pathList,
      URLPath.segmentsList, hdd, hsd]

private theorem stepPath_bs_errs {rem : List Char} {st : ParserMachineState}
    (hspec : st.url.isSpecial = true) :
    (stepPath (some '\\') rem st).1.errs ≠ [] := by
  unfold stepPath
  simp [hspec]

private theorem pathSeg_units_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (us : List URLUnit) (hv : ValidURLUnits (fun c => c == '/' || c == '?') us = true)
    (pref suf : List Char) (st : ParserMachineState)
    (hst : st.state = .path) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (acc : String) (hbuf : st.buffer = acc) :
    parserLoop u q true ((pref ++ URLUnit.flatten us) ++ suf) base st =
      parserLoop u q true ((pref ++ URLUnit.flatten us) ++ suf) base
        { st with
            ptr := (pref ++ URLUnit.flatten us).length
            buffer := acc ++ utf8PercentEncode (URLUnit.toString us) inPathEncodeSet } := by
  induction us generalizing pref st acc with
  | nil =>
    have hflat0 : URLUnit.flatten [] = [] := rfl
    have henc0 : utf8PercentEncode (URLUnit.toString []) inPathEncodeSet = "" := by
      apply String.toList_inj.mp
      simp [URLUnit.toString, URLUnit.flatten, utf8PercentEncode, utf8EncodeString,
        utf8EncodeChars, percentEncodeBytes]
    rw [hflat0, henc0, List.append_nil, String.append_empty, ← hptr, ← hbuf]
  | @cons unit us' ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at hv
    cases unit with
    | char c =>
      have ⟨hne, hurl, hex, _, _, hnh, hnbs⟩ := validURLUnit_char_props hv.1
      have hnsl_qm : (c == '/' || c == '?') = false := by simpa using hex
      have hnsl : c ≠ '/' := fun h => by subst h; simp at hnsl_qm
      have hnqm : c ≠ '?' := fun h => by subst h; simp at hnsl_qm
      have hflat : (pref ++ URLUnit.flatten (.char c :: us')) ++ suf =
          pref ++ c :: (URLUnit.flatten us' ++ suf) := by
        simp [URLUnit.flatten, URLUnit.toChars, List.append_assoc]
      let st' : ParserMachineState :=
        { st with buffer := st.buffer ++ utf8PercentEncodeChar c inPathEncodeSet }
      have hstep : parserStep u q true ((pref ++ URLUnit.flatten (.char c :: us')) ++ suf) base st =
          (st', .advance) := by
        unfold parserStep
        rw [hst, hflat, hptr, getElem?_append_cons, drop_succ_append_cons]
        simp [st', stepPath, beq_false_of_ne hnsl, beq_false_of_ne hnbs,
          beq_false_of_ne hnqm, beq_false_of_ne hnh, checkURLUnit_eq_nil_char hurl hne, herr]
      rw [parserLoop_advance_lt hstep (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
      have hflat_rec : ((pref ++ [c]) ++ URLUnit.flatten us') ++ suf =
          (pref ++ URLUnit.flatten (.char c :: us')) ++ suf := by
        simp [URLUnit.flatten, URLUnit.toChars, List.append_assoc]
      have hbuf' : st'.buffer = acc ++ utf8PercentEncodeChar c inPathEncodeSet := by simp [st', hbuf]
      have ih_res := ih hv.2 (pref ++ [c]) { st' with ptr := st.ptr + 1 } hst herr (by simp [hptr])
        (acc ++ utf8PercentEncodeChar c inPathEncodeSet) hbuf'
      rw [hflat_rec] at ih_res
      rw [ih_res]
      have hstr_eq := urlUnit_toString_char c us'
      rw [hstr_eq, utf8PercentEncode_append, utf8PercentEncode_cons]
      have henil : utf8PercentEncode (String.ofList []) inPathEncodeSet = "" := rfl
      rw [henil, String.append_empty, String.append_assoc]
      simp [st', URLUnit.flatten, URLUnit.toChars, List.length_append]
    | pct h1 h2 =>
      have ⟨hh1, hh2⟩ := validURLUnit_pct_props hv.1
      have ⟨hurl1, hne1, hsl1, hq1, hh1', hbs1, _, _, henc1, _⟩ := hexDigit_urlcp_and_encode h1 hh1
      have ⟨hurl2, hne2, hsl2, hq2, hh2', hbs2, _, _, henc2, _⟩ := hexDigit_urlcp_and_encode h2 hh2
      have henc_pct := pct_encode_sets.2.1
      have hflat : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ suf =
          pref ++ '%' :: h1 :: h2 :: (URLUnit.flatten us' ++ suf) := by
        simp [URLUnit.flatten, URLUnit.toChars, List.append_assoc]
      let s0 : ParserMachineState := { st with buffer := st.buffer ++ "%" }
      have hstep1 : parserStep u q true ((pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ suf) base st =
          (s0, .advance) := by
        unfold parserStep
        rw [hst, hflat, hptr, getElem?_append_cons, drop_succ_append_cons]
        simp [s0, stepPath, checkURLUnit_eq_nil_pct hh1 hh2, herr, henc_pct]
      rw [parserLoop_advance_lt hstep1 (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
      have hflat1 : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ suf =
          (pref ++ ['%']) ++ h1 :: h2 :: (URLUnit.flatten us' ++ suf) := by
        rw [hflat, singleton_append_eq]
      let s1 : ParserMachineState := { s0 with ptr := st.ptr + 1 }
      let s1' : ParserMachineState := { s1 with buffer := s1.buffer ++ String.singleton h1 }
      have hstep2 : parserStep u q true ((pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ suf) base s1 =
          (s1', .advance) := by
        unfold parserStep
        rw [hflat1, show s1.ptr = (pref ++ ['%']).length by simp [s1, hptr]]
        rw [getElem?_append_cons, drop_succ_append_cons]
        simp [s1', s1, s0, stepPath, hst, herr, beq_false_of_ne hsl1, beq_false_of_ne hbs1,
          beq_false_of_ne hq1, beq_false_of_ne hh1', checkURLUnit_eq_nil_char hurl1 hne1, henc1]
      rw [parserLoop_advance_lt hstep2 (by rw [hflat1]; simp [s1, hptr])]
      have hflat2 : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ suf =
          (pref ++ ['%', h1]) ++ h2 :: (URLUnit.flatten us' ++ suf) := by
        rw [hflat1, singleton_append_eq]; simp [List.append_assoc]
      let s2 : ParserMachineState := { s1' with ptr := s1.ptr + 1 }
      let s2' : ParserMachineState := { s2 with buffer := s2.buffer ++ String.singleton h2 }
      have hstep3 : parserStep u q true ((pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ suf) base s2 =
          (s2', .advance) := by
        unfold parserStep
        rw [hflat2, show s2.ptr = (pref ++ ['%', h1]).length by simp [s2, s1, hptr]]
        rw [getElem?_append_cons, drop_succ_append_cons]
        simp [s2', s2, s1', s1, s0, stepPath, hst, herr, beq_false_of_ne hsl2, beq_false_of_ne hbs2,
          beq_false_of_ne hq2, beq_false_of_ne hh2', checkURLUnit_eq_nil_char hurl2 hne2, henc2]
      rw [parserLoop_advance_lt hstep3 (by rw [hflat2]; simp [s2, s1, hptr]; omega)]
      have hflat3 : (pref ++ URLUnit.flatten (.pct h1 h2 :: us')) ++ suf =
          ((pref ++ ['%', h1, h2]) ++ URLUnit.flatten us') ++ suf := by
        rw [hflat2, singleton_append_eq]; simp [List.append_assoc]
      let s3 : ParserMachineState := { s2' with ptr := s2.ptr + 1 }
      have hbuf3 : s3.buffer = acc ++ String.ofList ['%', h1, h2] := by
        simp [s3, s2', s2, s1', s1, s0, hbuf]
        apply String.toList_inj.mp
        simp [String.toList_singleton, List.append_assoc]
      have ih_res := ih hv.2 (pref ++ ['%', h1, h2]) s3 hst herr (by simp [s3, s2, s1, hptr])
        (acc ++ String.ofList ['%', h1, h2]) hbuf3
      rw [← hflat3] at ih_res
      rw [ih_res]
      have henc_p3 := utf8PercentEncode_pct3 h1 h2 inPathEncodeSet henc_pct henc1 henc2
      have hstr_eq := urlUnit_toString_pct h1 h2 us'
      rw [hstr_eq, utf8PercentEncode_append, henc_p3, String.append_assoc]
      simp [s3, s2', s2, s1', s1, s0, URLUnit.flatten, URLUnit.toChars, List.length_append, Nat.add_assoc]

private theorem path_segs_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {s : String} (d : ValidNonEmptySegs s)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .path) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "") (initPath : List String) (hpath : st.url.path = .segments initPath)
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true (pref ++ (s ++ optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        (applyOptQuery q st.url.isSpecial
          { st.url with path := .segments (evalPathSegs st.url.scheme initPath d) }
          oq) of, []) := by
  induction d generalizing pref st initPath with
  | @single segStr hseg =>
    rcases hseg with ⟨us, hs, hv⟩
    have hfl : segStr.toList = URLUnit.flatten us := by
      simpa [URLUnit.toString] using congrArg String.toList hs
    have hcat : pref ++ (segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
        (pref ++ URLUnit.flatten us) ++ (optQuerySuffix oq ++ optFragSuffix of).toList := by
      rw [String.append_assoc, String.toList_append, hfl, List.append_assoc]
    rw [hcat]
    rw [pathSeg_units_sound us hv pref _ st hst herr hptr "" hbuf]
    let pref1 := pref ++ URLUnit.flatten us
    let enc := utf8PercentEncode segStr inPathEncodeSet
    let st1 : ParserMachineState := { st with ptr := pref1.length, buffer := enc }
    have hst1 : ({ st with ptr := pref1.length, buffer := "" ++ utf8PercentEncode (URLUnit.toString us) inPathEncodeSet } :
        ParserMachineState) = st1 := by
      simp [st1, enc, hs, pref1]
    rw [hst1, evalPathSegs_single]
    cases hq with
    | @some qStr hq' =>
      have hsuf : (optQuerySuffix (some qStr) ++ optFragSuffix of).toList =
          '?' :: (qStr ++ optFragSuffix of).toList := by
        simp [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl]
      rw [hsuf]
      let st2 : ParserMachineState :=
        { st1 with
            url := { st1.url with
              path := .segments (finalPathSegs st.url.scheme initPath enc)
              query := some "" }
            buffer := ""
            state := .query }
      have hstep : parserStep u q true (pref1 ++ '?' :: (qStr ++ optFragSuffix of).toList) base st1 =
          (st2, .advance) := by
        unfold parserStep
        rw [getElem?_append_cons, drop_succ_append_cons]
        have hst1s : st1.state = .path := hst
        rw [hst1s]
        simpa [st2, st1, enc] using stepPath_query_eq (st := st1) (rem := (qStr ++ optFragSuffix of).toList) hpath
      rw [parserLoop_advance_lt hstep (append_length_lt_cons _ _ _)]
      rw [singleton_append_eq]
      let st3 : ParserMachineState := { st2 with ptr := st1.ptr + 1 }
      have hsub := query_loop_sound (u := u) (q := q) (base := base) hq' hf (pref1 ++ ['?'])
        st3 rfl herr (by simp [st3, st1]) rfl rfl hfrag
      simpa [applyOptQuery, st3, st2, st1, URLRecord.isSpecial] using hsub
    | none =>
      cases hf with
      | @some f hf' =>
        have hsuf : (optQuerySuffix none ++ optFragSuffix (some f)).toList = '#' :: f.toList := by
          simp [optQuerySuffix, optFragSuffix, String.toList_append,
            show ("#" : String).toList = ['#'] from rfl]
        rw [hsuf]
        let st2 : ParserMachineState :=
          { st1 with
              url := { st1.url with
                path := .segments (finalPathSegs st.url.scheme initPath enc)
                fragment := some "" }
              buffer := ""
              state := .fragment }
        have hstep : parserStep u q true (pref1 ++ '#' :: f.toList) base st1 = (st2, .advance) := by
          unfold parserStep
          rw [getElem?_append_cons, drop_succ_append_cons]
          have hst1s : st1.state = .path := hst
          rw [hst1s]
          simpa [st2, st1, enc] using stepPath_hash_eq (st := st1) (rem := f.toList) hpath
        rw [parserLoop_advance_lt hstep (append_length_lt_cons _ _ _)]
        rw [singleton_append_eq]
        let st3 : ParserMachineState := { st2 with ptr := st1.ptr + 1 }
        have hsub := fragment_loop_sound (u := u) (q := q) (base := base) hf' (pref1 ++ ['#'])
          st3 rfl herr (by simp [st3, st1]) rfl
        simpa [applyOptQuery, applyOptFrag, st3, st2, st1] using hsub
      | none =>
        have hsuf : (optQuerySuffix none ++ optFragSuffix none).toList = [] := rfl
        rw [hsuf, List.append_nil]
        let st2 : ParserMachineState :=
          { st1 with
              url := { st1.url with path := .segments (finalPathSegs st.url.scheme initPath enc) }
              buffer := "" }
        have hstep : parserStep u q true pref1 base st1 = (st2, .advance) := by
          unfold parserStep
          rw [getElem?_length_none]
          have hst1s : st1.state = .path := hst
          rw [hst1s]
          simpa [st2, st1, enc] using stepPath_eof_eq (st := st1) (rem := _) hpath
        rw [parserLoop_advance_eof hstep (Nat.lt_irrefl _)]
        simp [applyOptQuery, applyOptFrag, st2, st1, herr, enc]
  | @cons full p rest hs hseg hrest ih =>
    rcases hseg with ⟨us, hp, hv⟩
    have hfl : p.toList = URLUnit.flatten us := by
      simpa [URLUnit.toString] using congrArg String.toList hp
    have hcat : pref ++ (full ++ optQuerySuffix oq ++ optFragSuffix of).toList =
        (pref ++ URLUnit.flatten us) ++ '/' :: (rest ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
      rw [hs, String.append_assoc, String.append_assoc, String.toList_append, String.toList_append,
        hfl, List.append_assoc, String.toList_append, show ("/" : String).toList = ['/'] from rfl]
      simp [List.append_assoc]
    rw [hcat]
    rw [pathSeg_units_sound us hv pref _ st hst herr hptr "" hbuf]
    let pref1 := pref ++ URLUnit.flatten us
    let enc := utf8PercentEncode p inPathEncodeSet
    let st1 : ParserMachineState := { st with ptr := pref1.length, buffer := enc }
    have hst1 : ({ st with ptr := pref1.length, buffer := "" ++ utf8PercentEncode (URLUnit.toString us) inPathEncodeSet } :
        ParserMachineState) = st1 := by
      simp [st1, enc, hp, pref1]
    rw [hst1, evalPathSegs_cons _ _ hs]
    let st2 : ParserMachineState :=
      { st1 with
          url := { st1.url with path := .segments (nextPathSegs st.url.scheme initPath enc) }
          buffer := "" }
    have hstep : parserStep u q true (pref1 ++ '/' :: (rest ++ optQuerySuffix oq ++ optFragSuffix of).toList) base st1 =
        (st2, .advance) := by
      unfold parserStep
      rw [getElem?_append_cons, drop_succ_append_cons]
      have hst1s : st1.state = .path := hst
      rw [hst1s]
      simpa [st2, st1, enc] using
        stepPath_slash_eq (st := st1) (rem := (rest ++ optQuerySuffix oq ++ optFragSuffix of).toList) hpath
    rw [parserLoop_advance_lt hstep (append_length_lt_cons _ _ _)]
    rw [singleton_append_eq]
    exact ih (pref1 ++ ['/']) { st2 with ptr := st1.ptr + 1 } hst herr (by simp [st1])
      rfl (nextPathSegs st.url.scheme initPath enc) rfl hquery hfrag

private theorem errs_nil_of_loop_ok {u : UTS46} {q : QueryEncoder} {chk : Bool}
    {cs : List Char} {base : Option URLRecord} {st : ParserMachineState} {res : URLRecord}
    (hloop : parserLoop u q chk cs base st = .ok (res, [])) : st.errs = [] :=
  let ⟨_, he⟩ := parserLoop_errs_prefix hloop
  (List.append_eq_nil_iff.mp he.symm).1

private theorem pathSeg_scan_complete_aux {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (n : Nat) (cs : List Char) (st : ParserMachineState) (res : URLRecord)
    (hle : st.ptr ≤ cs.length) (hn : cs.length - st.ptr = n)
    (hst : st.state = .path) (acc : String) (hbuf : st.buffer = acc)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (us : List URLUnit) (pref' : List Char) (st' : ParserMachineState),
      ValidURLUnits (fun c => c == '/' || c == '?') us = true ∧
      st'.state = .path ∧ st'.errs = [] ∧ st'.url = st.url ∧
      st'.buffer = acc ++ utf8PercentEncode (URLUnit.toString us) inPathEncodeSet ∧
      st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = URLUnit.flatten us ++ cs.drop st'.ptr ∧
      st'.ptr = pref'.length ∧ st'.ptr ≤ cs.length ∧ cs = pref' ++ cs.drop st'.ptr ∧
      parserLoop u q true cs base st' = .ok (res, []) ∧
      (match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') := by
  refine Nat.strongRecOn (motive := fun k =>
      ∀ (st : ParserMachineState), st.ptr ≤ cs.length → cs.length - st.ptr = k →
      st.state = .path → ∀ acc, st.buffer = acc →
      parserLoop u q true cs base st = .ok (res, []) →
      ∃ (us : List URLUnit) (pref' : List Char) (st' : ParserMachineState),
        ValidURLUnits (fun c => c == '/' || c == '?') us = true ∧
        st'.state = .path ∧ st'.errs = [] ∧ st'.url = st.url ∧
        st'.buffer = acc ++ utf8PercentEncode (URLUnit.toString us) inPathEncodeSet ∧
        st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = URLUnit.flatten us ++ cs.drop st'.ptr ∧
        st'.ptr = pref'.length ∧ st'.ptr ≤ cs.length ∧ cs = pref' ++ cs.drop st'.ptr ∧
        parserLoop u q true cs base st' = .ok (res, []) ∧
        (match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#'))
    n (fun k ih st hle hn hst acc hbuf hloop => ?_) st hle hn hst acc hbuf hloop
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  have herr0 : st.errs = [] := errs_nil_of_loop_ok hloop
  have hfl0 : URLUnit.flatten [] = [] := rfl
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have henc0 : utf8PercentEncode (URLUnit.toString []) inPathEncodeSet = "" := by
      apply String.toList_inj.mp
      simp [URLUnit.toString, URLUnit.flatten, utf8PercentEncode, utf8EncodeString,
        utf8EncodeChars, percentEncodeBytes]
    refine ⟨[], pref, st, rfl, hst, herr0, rfl, by rw [henc0, String.append_empty, hbuf],
      Nat.le_refl _, by rw [hfl0, hdrop, List.nil_append], hpref_len.symm, hle, hcs_eq, hloop,
      by rw [hdrop]; trivial⟩
  | cons c rem =>
    have hcs_cons : cs = pref ++ c :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hstop : c = '/' ∨ c = '?' ∨ c = '#'
    · have henc0 : utf8PercentEncode (URLUnit.toString []) inPathEncodeSet = "" := by
        apply String.toList_inj.mp
        simp [URLUnit.toString, URLUnit.flatten, utf8PercentEncode, utf8EncodeString,
          utf8EncodeChars, percentEncodeBytes]
      refine ⟨[], pref, st, rfl, hst, herr0, rfl, by rw [henc0, String.append_empty, hbuf],
        Nat.le_refl _, by rw [hfl0, hdrop, List.nil_append], hpref_len.symm, hle, hcs_eq, hloop,
        by rw [hdrop]; exact hstop⟩
    · have hnsl : c ≠ '/' := fun h => hstop (Or.inl h)
      have hnqm : c ≠ '?' := fun h => hstop (Or.inr (Or.inl h))
      have hnhh : c ≠ '#' := fun h => hstop (Or.inr (Or.inr h))
      by_cases hbs : st.url.isSpecial = true ∧ c = '\\'
      · have hstep_full : parserStep u q true cs base st = stepPath (some '\\') rem st := by
          unfold parserStep
          rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons, hbs.2]
        obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
        exact absurd herr1 (stepPath_bs_errs (rem := rem) hbs.1)
      · have hnbs : st.url.isSpecial = true → c ≠ '\\' := fun hs hc => hbs ⟨hs, hc⟩
        let stStep : ParserMachineState :=
          { st with
              buffer := st.buffer ++ utf8PercentEncodeChar c inPathEncodeSet
              errs := st.errs ++ checkURLUnit c rem }
        have hstep : parserStep u q true cs base st = (stStep, .advance) := by
          unfold parserStep
          rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
          cases hs : st.url.isSpecial
          · simp [stStep, stepPath, hs, beq_false_of_ne hnsl, beq_false_of_ne hnqm, beq_false_of_ne hnhh]
          · simp [stStep, stepPath, hs, beq_false_of_ne hnsl, beq_false_of_ne hnqm,
              beq_false_of_ne hnhh, beq_false_of_ne (hnbs hs)]
        obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep hloop
        have hchk : checkURLUnit c rem = [] := (List.append_eq_nil_iff.mp herr1).2
        rw [parserLoop_advance_lt hstep hlt] at hloop
        rcases checkURLUnit_of_nil hchk with ⟨rfl, h1, h2, r2, rfl, hh1, hh2⟩ | ⟨hne, hurl⟩
        · have ⟨hurl1, hne1, hsl1, hq1, hh1', hbs1, _, _, henc1, _⟩ := hexDigit_urlcp_and_encode h1 hh1
          have ⟨hurl2, hne2, hsl2, hq2, hh2', hbs2, _, _, henc2, _⟩ := hexDigit_urlcp_and_encode h2 hh2
          have henc_pct := pct_encode_sets.2.1
          have hcs1 : cs = (pref ++ ['%']) ++ h1 :: h2 :: r2 := by rw [hcs_cons, singleton_append_eq]
          let st0 : ParserMachineState := { st with buffer := acc ++ "%", errs := [] }
          let st1 : ParserMachineState := { st0 with ptr := st.ptr + 1 }
          let st1' : ParserMachineState :=
            { st1 with buffer := st1.buffer ++ String.singleton h1, errs := st1.errs ++ [] }
          have hstep2 : parserStep u q true cs base st1 = (st1', .advance) := by
            unfold parserStep
            have hp1 : st1.ptr = (pref ++ ['%']).length := by simp [st1, hpref_len]
            rw [hcs1, hp1, getElem?_append_cons, drop_succ_append_cons]
            simp [st1', st1, st0, hst, stepPath, beq_false_of_ne hsl1, beq_false_of_ne hbs1,
              beq_false_of_ne hq1, beq_false_of_ne hh1', checkURLUnit_eq_nil_char hurl1 hne1, henc1]
          have hlt1 : st1.ptr < cs.length := by rw [hcs1]; simp [st1, hpref_len]
          have hloop1 : parserLoop u q true cs base st1 = .ok (res, []) := by
            simpa [st1, st0, stStep, herr0, hchk, henc_pct, hbuf] using hloop
          rw [parserLoop_advance_lt hstep2 hlt1] at hloop1
          have hcs2 : cs = (pref ++ ['%', h1]) ++ h2 :: r2 := by
            rw [hcs1, singleton_append_eq]; simp [List.append_assoc]
          let st2 : ParserMachineState := { st1' with ptr := st1.ptr + 1 }
          let st2' : ParserMachineState :=
            { st2 with buffer := st2.buffer ++ String.singleton h2, errs := st2.errs ++ [] }
          have hstep3 : parserStep u q true cs base st2 = (st2', .advance) := by
            unfold parserStep
            have hp2 : st2.ptr = (pref ++ ['%', h1]).length := by simp [st2, st1, hpref_len]
            rw [hcs2, hp2, getElem?_append_cons, drop_succ_append_cons]
            simp [st2', st2, st1', st1, st0, hst, stepPath, beq_false_of_ne hsl2, beq_false_of_ne hbs2,
              beq_false_of_ne hq2, beq_false_of_ne hh2', checkURLUnit_eq_nil_char hurl2 hne2, henc2]
          have hlt2 : st2.ptr < cs.length := by rw [hcs2]; simp [st2, st1, hpref_len]; omega
          rw [parserLoop_advance_lt hstep3 hlt2] at hloop1
          let st3 : ParserMachineState := { st2' with ptr := st2.ptr + 1 }
          have hhle3 : st3.ptr ≤ cs.length := by rw [hcs2]; simp [st3, st2, st1, hpref_len]; omega
          have hlt_k : cs.length - st3.ptr < k := by
            rw [← hn, hcs_cons]; simp [st3, st2, st1, hpref_len]; omega
          have hbuf3 : st3.buffer = acc ++ String.ofList ['%', h1, h2] := by
            simp [st3, st2', st2, st1', st1, st0]
            apply String.toList_inj.mp
            simp [String.toList_singleton, List.append_assoc]
          obtain ⟨us_tl, pref', st', hv_tl, hst', herr', hurl', hbuf', hle_3', hdrop_3', hpref', hle', hcs', hloop', hstop'⟩ :=
            ih (cs.length - st3.ptr) hlt_k st3 hhle3 rfl hst (acc ++ String.ofList ['%', h1, h2]) hbuf3 hloop1
          have hdrop_eq : cs.drop st3.ptr = r2 := by
            have hcs3 : cs = (pref ++ ['%', h1, h2]) ++ r2 := by
              rw [hcs2, singleton_append_eq]; simp [List.append_assoc]
            have hp3 : st3.ptr = (pref ++ ['%', h1, h2]).length := by simp [st3, st2, st1, hpref_len]
            rw [hcs3, hp3, drop_append_length]
          have hv_pct : URLUnit.Valid (fun c => c == '/' || c == '?') (.pct h1 h2) = true := by
            simp [URLUnit.Valid, hh1, hh2]
          have henc_p3 := utf8PercentEncode_pct3 h1 h2 inPathEncodeSet henc_pct henc1 henc2
          have hstr_eq := urlUnit_toString_pct h1 h2 us_tl
          refine ⟨.pct h1 h2 :: us_tl, pref', st', by simpa [ValidURLUnits, hv_pct] using hv_tl,
            hst', herr', hurl', ?_, ?_, ?_, hpref', hle', hcs', hloop', hstop'⟩
          · rw [hbuf', hstr_eq, utf8PercentEncode_append, henc_p3, String.append_assoc]
          · simp [st3, st2, st1] at hle_3'; omega
          · rw [hdrop_eq.symm.trans hdrop_3']
            simp [URLUnit.flatten, URLUnit.toChars]
        · let st1 : ParserMachineState := { stStep with ptr := st.ptr + 1 }
          have hhle1 : st1.ptr ≤ cs.length := hlt
          have hlt_k : cs.length - st1.ptr < k := by simp [st1, ← hn]; omega
          have hbuf1 : st1.buffer = acc ++ utf8PercentEncodeChar c inPathEncodeSet := by
            simp [st1, stStep, hbuf]
          obtain ⟨us_tl, pref', st', hv_tl, hst', herr', hurl', hbuf', hle_1', hdrop_1', hpref', hle', hcs', hloop', hstop'⟩ :=
            ih (cs.length - st1.ptr) hlt_k st1 hhle1 rfl hst
              (acc ++ utf8PercentEncodeChar c inPathEncodeSet) hbuf1 hloop
          have hdrop_eq : cs.drop st1.ptr = rem := by
            have hp1 : st1.ptr = st.ptr + 1 := rfl
            rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
          have hnsq_f : (c == '/' || c == '?') = false := by simp [beq_false_of_ne hnsl, beq_false_of_ne hnqm]
          have hv_c : URLUnit.Valid (fun c => c == '/' || c == '?') (.char c) = true := by
            simp [URLUnit.Valid, hurl, hne, hnsq_f]
          have hstr_eq := urlUnit_toString_char c us_tl
          refine ⟨.char c :: us_tl, pref', st', by simpa [ValidURLUnits, hv_c] using hv_tl,
            hst', herr', hurl', ?_, ?_, ?_, hpref', hle', hcs', hloop', hstop'⟩
          · rw [hbuf', hstr_eq, utf8PercentEncode_append, utf8PercentEncode_cons]
            have henil : utf8PercentEncode (String.ofList []) inPathEncodeSet = "" := rfl
            rw [henil, String.append_empty, String.append_assoc]
          · simp [st1] at hle_1'; omega
          · rw [hdrop_eq.symm.trans hdrop_1']
            simp [URLUnit.flatten, URLUnit.toChars]

private theorem path_loop_complete_aux {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (n : Nat) (cs : List Char) (st : ParserMachineState) (res : URLRecord)
    (hle : st.ptr ≤ cs.length) (hn : cs.length - st.ptr = n)
    (hst : st.state = .path) (hbuf : st.buffer = "") (initPath : List String)
    (hpath : st.url.path = .segments initPath)
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (segStr : String) (oq of : Option String),
      Nonempty (ValidNonEmptySegs segStr) ∧ Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidNonEmptySegs segStr),
        res = applyOptFrag
          (applyOptQuery q st.url.isSpecial
            { st.url with path := .segments (evalPathSegs st.url.scheme initPath d) }
            oq) of := by
  refine Nat.strongRecOn (motive := fun k =>
      ∀ (st : ParserMachineState), st.ptr ≤ cs.length → cs.length - st.ptr = k →
      st.state = .path → st.buffer = "" → ∀ initPath, st.url.path = .segments initPath →
      st.url.query = none → st.url.fragment = none →
      parserLoop u q true cs base st = .ok (res, []) →
      ∃ (segStr : String) (oq of : Option String),
        Nonempty (ValidNonEmptySegs segStr) ∧ Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
        cs.drop st.ptr = (segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
        ∀ (d : ValidNonEmptySegs segStr),
          res = applyOptFrag
            (applyOptQuery q st.url.isSpecial
              { st.url with path := .segments (evalPathSegs st.url.scheme initPath d) }
              oq) of)
    n (fun k ih st hle hn hst hbuf initPath hpath hquery hfrag hloop => ?_)
    st hle hn hst hbuf initPath hpath hquery hfrag hloop
  obtain ⟨us, pref', st', hv, hst', herr', hurl', hbuf', hle_st, hdrop_split, hpref', hle', hcs', hloop', hstop'⟩ :=
    pathSeg_scan_complete_aux (cs.length - st.ptr) cs st res hle rfl hst "" hbuf hloop
  let segStr := URLUnit.toString us
  have hseg : ValidPathSeg segStr := .mk us rfl hv
  have hfl : URLUnit.flatten us = segStr.toList := by simp [segStr, URLUnit.toString]
  have hbuf_enc : st'.buffer = utf8PercentEncode segStr inPathEncodeSet := by
    simpa [segStr] using hbuf'
  have hpath' : st'.url.path = .segments initPath := by rw [hurl', hpath]
  have hspec' : st'.url.isSpecial = st.url.isSpecial := by rw [hurl']
  cases hdrop' : cs.drop st'.ptr with
  | nil =>
    have hptr_eq : st'.ptr = cs.length := by
      have hlen := congrArg List.length hcs'
      rw [hdrop'] at hlen
      simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen
      omega
    let enc := utf8PercentEncode segStr inPathEncodeSet
    let st2 : ParserMachineState :=
      { st' with
          url := { st'.url with path := .segments (finalPathSegs st'.url.scheme initPath enc) }
          buffer := "" }
    have hstep : parserStep u q true cs base st' = (st2, .advance) := by
      unfold parserStep
      rw [hptr_eq, getElem?_length_none]
      have hsts : st'.state = .path := hst'
      rw [hsts]
      simpa [st2, hbuf_enc, enc] using stepPath_eof_eq (st := st') (rem := _) hpath'
    rw [parserLoop_advance_eof hstep (by rw [hptr_eq]; exact Nat.lt_irrefl _)] at hloop'
    injection hloop' with hp
    have hres : res = st2.url := (congrArg Prod.fst hp).symm
    let dw : ValidNonEmptySegs segStr := .single hseg
    refine ⟨segStr, none, none, ⟨dw⟩, ⟨.none⟩, ⟨.none⟩, ?_, ?_⟩
    · rw [hdrop_split, hfl, hdrop', List.append_nil]; simp [optQuerySuffix, optFragSuffix]
    · intro d
      rw [ValidNonEmptySegs.unambiguous d dw, evalPathSegs_single, hres]
      simp [st2, hurl', enc, applyOptFrag, applyOptQuery]
  | cons c rem =>
    rw [hdrop'] at hstop'
    have hcs_cons : cs = pref' ++ c :: rem := by rw [hcs', hdrop']
    have hlt' : st'.ptr < cs.length := by rw [hcs_cons, hpref']; exact append_length_lt_cons _ _ _
    rcases hstop' with rfl | rfl | rfl
    · let st2 : ParserMachineState :=
        { st' with
            url := { st'.url with path := .segments (nextPathSegs st'.url.scheme initPath st'.buffer) }
            buffer := "" }
      have hstep : parserStep u q true cs base st' = (st2, .advance) := by
        unfold parserStep
        rw [hcs_cons, hpref', getElem?_append_cons, drop_succ_append_cons]
        have hsts : st'.state = .path := hst'
        rw [hsts]
        exact stepPath_slash_eq (st := st') (rem := rem) hpath'
      rw [parserLoop_advance_lt hstep hlt'] at hloop'
      let st3 : ParserMachineState := { st2 with ptr := st'.ptr + 1 }
      have hhle3 : st3.ptr ≤ cs.length := hlt'
      have hlt_k : cs.length - st3.ptr < k := by simp [st3, ← hn]; omega
      have hq3 : st3.url.query = none := by simp [st3, st2, hurl', hquery]
      have hf3 : st3.url.fragment = none := by simp [st3, st2, hurl', hfrag]
      obtain ⟨restStr, oq, of, ⟨dRest⟩, ⟨hq⟩, ⟨hf⟩, hdrop_tl, hall_tl⟩ :=
        ih (cs.length - st3.ptr) hlt_k st3 hhle3 rfl hst' rfl
          (nextPathSegs st'.url.scheme initPath st'.buffer) rfl hq3 hf3 hloop'
      have hdrop_eq : cs.drop st3.ptr = rem := by
        have hp3 : st3.ptr = st'.ptr + 1 := rfl
        rw [hp3, hcs_cons, hpref', drop_succ_append_cons]
      rw [hdrop_eq] at hdrop_tl
      let full := segStr ++ "/" ++ restStr
      let dw : ValidNonEmptySegs full := .cons segStr restStr rfl hseg dRest
      refine ⟨full, oq, of, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
      · rw [hdrop_split, hfl, hdrop', hdrop_tl]
        simp [full, String.append_assoc, String.toList_append,
          show ("/" : String).toList = ['/'] from rfl]
      · intro d
        rw [ValidNonEmptySegs.unambiguous d dw]
        rw [evalPathSegs_cons _ _ rfl]
        have htl := hall_tl dRest
        rw [hbuf_enc, hurl'] at htl
        simpa [st3, st2, hurl', URLRecord.isSpecial] using htl
    · let enc := utf8PercentEncode segStr inPathEncodeSet
      let st2 : ParserMachineState :=
        { st' with
            url := { st'.url with
              path := .segments (finalPathSegs st'.url.scheme initPath enc)
              query := some "" }
            buffer := ""
            state := .query }
      have hstep : parserStep u q true cs base st' = (st2, .advance) := by
        unfold parserStep
        rw [hcs_cons, hpref', getElem?_append_cons, drop_succ_append_cons]
        have hsts : st'.state = .path := hst'
        rw [hsts]
        simpa [st2, hbuf_enc, enc] using stepPath_query_eq (st := st') (rem := rem) hpath'
      rw [parserLoop_advance_lt hstep hlt'] at hloop'
      let st3 : ParserMachineState := { st2 with ptr := st'.ptr + 1 }
      obtain ⟨qStr, of, ⟨hq⟩, ⟨hf⟩, hdrop_q, hres_q⟩ :=
        query_loop_complete (u := u) (q := q) (base := base) (st := st3)
          hlt' rfl rfl rfl (by simp [st3, st2, hurl', hfrag]) hloop'
      have hdrop_eq : cs.drop st3.ptr = rem := by
        have hp3 : st3.ptr = st'.ptr + 1 := rfl
        rw [hp3, hcs_cons, hpref', drop_succ_append_cons]
      rw [hdrop_eq] at hdrop_q
      let dw : ValidNonEmptySegs segStr := .single hseg
      refine ⟨segStr, some qStr, of, ⟨dw⟩, ⟨.some hq⟩, ⟨hf⟩, ?_, ?_⟩
      · rw [hdrop_split, hfl, hdrop', hdrop_q]
        simp [optQuerySuffix, String.append_assoc, String.toList_append,
          show ("?" : String).toList = ['?'] from rfl]
      · intro d
        rw [ValidNonEmptySegs.unambiguous d dw, evalPathSegs_single]
        rw [hres_q]
        simp [st3, st2, hurl', enc, applyOptQuery, URLRecord.isSpecial]
    · let enc := utf8PercentEncode segStr inPathEncodeSet
      let st2 : ParserMachineState :=
        { st' with
            url := { st'.url with
              path := .segments (finalPathSegs st'.url.scheme initPath enc)
              fragment := some "" }
            buffer := ""
            state := .fragment }
      have hstep : parserStep u q true cs base st' = (st2, .advance) := by
        unfold parserStep
        rw [hcs_cons, hpref', getElem?_append_cons, drop_succ_append_cons]
        have hsts : st'.state = .path := hst'
        rw [hsts]
        simpa [st2, hbuf_enc, enc] using stepPath_hash_eq (st := st') (rem := rem) hpath'
      rw [parserLoop_advance_lt hstep hlt'] at hloop'
      let st3 : ParserMachineState := { st2 with ptr := st'.ptr + 1 }
      obtain ⟨frag, ⟨hf⟩, hdrop_f, hres_f⟩ :=
        fragment_loop_complete (u := u) (q := q) (base := base) (st := st3)
          hlt' rfl rfl hloop'
      have hdrop_eq : cs.drop st3.ptr = rem := by
        have hp3 : st3.ptr = st'.ptr + 1 := rfl
        rw [hp3, hcs_cons, hpref', drop_succ_append_cons]
      rw [hdrop_eq] at hdrop_f
      let dw : ValidNonEmptySegs segStr := .single hseg
      refine ⟨segStr, none, some frag, ⟨dw⟩, ⟨.none⟩, ⟨.some hf⟩, ?_, ?_⟩
      · rw [hdrop_split, hfl, hdrop', hdrop_f]
        simp [optQuerySuffix, optFragSuffix, String.toList_append,
          show ("#" : String).toList = ['#'] from rfl]
      · intro d
        rw [ValidNonEmptySegs.unambiguous d dw, evalPathSegs_single]
        rw [hres_f]
        simp [st3, st2, hurl', enc, applyOptQuery, applyOptFrag]

private theorem path_loop_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .path) (hbuf : st.buffer = "")
    {initPath : List String} (hpath : st.url.path = .segments initPath)
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (segStr : String) (oq of : Option String),
      Nonempty (ValidNonEmptySegs segStr) ∧ Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidNonEmptySegs segStr),
        res = applyOptFrag
          (applyOptQuery q st.url.isSpecial
            { st.url with path := .segments (evalPathSegs st.url.scheme initPath d) }
            oq) of :=
  path_loop_complete_aux (cs.length - st.ptr) cs st res hle rfl hst hbuf initPath hpath hquery hfrag hloop

private theorem pathStart_sound_special_noPath {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .pathStart) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "") (hspec : st.url.isSpecial = true)
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true (pref ++ (optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        (applyOptQuery q st.url.isSpecial { st.url with path := .segments [""] } oq) of, []) := by
  have hc_head : (pref ++ (optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? =
      (optQuerySuffix oq ++ optFragSuffix of).toList.head? := by
    simp only [hptr]
    cases (optQuerySuffix oq ++ optFragSuffix of).toList <;> simp
  let st' : ParserMachineState := { st with state := .path }
  have hstep : parserStep u q true (pref ++ (optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      (st', .reconsume) := by
    unfold parserStep
    rw [hst, hc_head]
    cases hq <;> cases hf <;> simp [st', stepPathStart, optQuerySuffix, optFragSuffix, hspec, herr]
  rw [parserLoop_reconsume hstep]
  have hempty_seg : ValidNonEmptySegs "" := .single (.mk [] rfl rfl)
  let st1 : ParserMachineState := { st' with ptr := st.ptr }
  have hsub := path_segs_sound (u := u) (q := q) (base := base) hempty_seg hq hf pref
    st1 rfl herr hptr hbuf [] hpath hquery hfrag
  have hev := evalPathSegs_empty_single st'.url.scheme hempty_seg
  simpa [st1, st', hev] using hsub

private theorem pathStart_sound_nonSpec_noPath {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .pathStart) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "") (hnonspec : st.url.isSpecial = false)
    (_hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true (pref ++ (optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag (applyOptQuery q false st.url oq) of, []) := by
  cases hq with
  | @some qStr hq' =>
    have hsuf : (optQuerySuffix (some qStr) ++ optFragSuffix of).toList =
        '?' :: (qStr ++ optFragSuffix of).toList := by
      simp [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl]
    rw [hsuf]
    let st' : ParserMachineState :=
      { st with url := { st.url with query := some "" }, state := .query }
    have hstep : parserStep u q true (pref ++ '?' :: (qStr ++ optFragSuffix of).toList) base st =
        (st', .advance) := by
      unfold parserStep
      rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
      simp [st', stepPathStart, hnonspec]
    rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
    rw [singleton_append_eq]
    have hsub := query_loop_sound (u := u) (q := q) (base := base) hq' hf (pref ++ ['?'])
      { st' with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) hbuf rfl hfrag
    have hsch : isSpecialScheme st.url.scheme = false := by
      simpa [URLRecord.isSpecial] using hnonspec
    simpa [applyOptQuery, st', URLRecord.isSpecial, hsch] using hsub
  | none =>
    cases hf with
    | @some f hf' =>
      have hsuf : (optQuerySuffix none ++ optFragSuffix (some f)).toList = '#' :: f.toList := by
        simp [optQuerySuffix, optFragSuffix, String.toList_append,
          show ("#" : String).toList = ['#'] from rfl]
      rw [hsuf]
      let st' : ParserMachineState :=
        { st with url := { st.url with fragment := some "" }, state := .fragment }
      have hstep : parserStep u q true (pref ++ '#' :: f.toList) base st = (st', .advance) := by
        unfold parserStep
        rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
        simp [st', stepPathStart, hnonspec]
      rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
      rw [singleton_append_eq]
      have hsub := fragment_loop_sound (u := u) (q := q) (base := base) hf' (pref ++ ['#'])
        { st' with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) rfl
      simpa [applyOptQuery, applyOptFrag, st'] using hsub
    | none =>
      have hsuf : (optQuerySuffix none ++ optFragSuffix none).toList = [] := rfl
      rw [hsuf, List.append_nil]
      have hstep : parserStep u q true pref base st = (st, .advance) := by
        unfold parserStep
        rw [hst, hptr, getElem?_length_none]
        simp [stepPathStart, hnonspec]
      rw [parserLoop_advance_eof hstep (by rw [hptr]; exact Nat.lt_irrefl _)]
      simp [applyOptQuery, applyOptFrag, herr]

private theorem pathStart_sound_withPath {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {pathStr : String} (hpa : ValidPathAbsolute pathStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .pathStart) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "") (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true (pref ++ (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        (applyOptQuery q st.url.isSpecial
          { st.url with path := .segments (evalPathAbsolute st.url.scheme [] hpa) }
          oq) of, []) := by
  rcases hpa with ⟨body, hs, hsegs⟩
  have hsl : pathStr.toList = '/' :: body.toList := by
    simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using congrArg String.toList hs
  have hcat : pref ++ (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      pref ++ '/' :: (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    simp only [String.append_assoc, String.toList_append, hsl, List.cons_append]
  rw [hcat]
  let st' : ParserMachineState := { st with state := .path }
  have hstep : parserStep u q true (pref ++ '/' :: (body ++ optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      (st', .advance) := by
    unfold parserStep
    rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
    cases hsp : st.url.isSpecial <;> simp [st', stepPathStart, herr, hsp]
  rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
  rw [singleton_append_eq]
  exact path_segs_sound hsegs hq hf (pref ++ ['/']) { st' with ptr := st.ptr + 1 }
    rfl herr (by simp [hptr]) hbuf [] hpath hquery hfrag

private theorem pathStart_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .pathStart) (hbuf : st.buffer = "")
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hc_ok : match cs.drop st.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#')
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    (∃ (pathStr : String) (oq of : Option String),
      Nonempty (ValidPathAbsolute pathStr) ∧ Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (hpa : ValidPathAbsolute pathStr),
        res = applyOptFrag
          (applyOptQuery q st.url.isSpecial
            { st.url with path := .segments (evalPathAbsolute st.url.scheme [] hpa) }
            oq) of) ∨
    (∃ (oq of : Option String),
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (optQuerySuffix oq ++ optFragSuffix of).toList ∧
      res = applyOptFrag
        (applyOptQuery q st.url.isSpecial
          (if st.url.isSpecial then { st.url with path := .segments [""] } else st.url)
          oq) of) := by
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  have herr0 : st.errs = [] := errs_nil_of_loop_ok hloop
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have h1 : cs.length = pref.length + (cs.drop st.ptr).length := by
        rw [← List.length_append, ← hcs_eq]
      rw [hdrop, hpref_len] at h1; simp at h1; exact h1.symm
    cases hsp : st.url.isSpecial with
    | false =>
      have hstep : parserStep u q true cs base st = (st, .advance) := by
        unfold parserStep
        rw [hst, hptr_eq, getElem?_length_none]
        simp [stepPathStart, hsp]
      rw [parserLoop_advance_eof hstep (by rw [hptr_eq]; exact Nat.lt_irrefl _)] at hloop
      injection hloop with hp
      have hres : res = st.url := (congrArg Prod.fst hp).symm
      exact Or.inr ⟨none, none, ⟨.none⟩, ⟨.none⟩, rfl, by simp [applyOptFrag, applyOptQuery, hres]⟩
    | true =>
      let st' : ParserMachineState := { st with state := .path, errs := st.errs }
      have hstep : parserStep u q true cs base st = (st', .reconsume) := by
        unfold parserStep
        rw [hst, hptr_eq, getElem?_length_none]
        simp [st', stepPathStart, hsp]
      rw [parserLoop_reconsume hstep] at hloop
      let st1 : ParserMachineState := { st' with ptr := st.ptr }
      obtain ⟨segStr, oq, of, ⟨d⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall⟩ :=
        path_loop_complete (u := u) (q := q) (base := base) (st := st1)
          hle rfl hbuf hpath hquery hfrag hloop
      have hdrop_nil : cs.drop st1.ptr = [] := hdrop
      rw [hdrop_nil] at hdrop_p
      have hempty_all : segStr = "" ∧ oq = none ∧ of = none := by
        have hs0 : segStr = "" ∧ optQuerySuffix oq = "" ∧ optFragSuffix of = "" := by
          simpa using congrArg List.length hdrop_p.symm
        rcases hs0 with ⟨rfl, hq0, hf0⟩
        refine ⟨rfl, ?_, ?_⟩
        · cases oq with | none => rfl | some _ => simp [optQuerySuffix] at hq0
        · cases of with | none => rfl | some _ => simp [optFragSuffix] at hf0
      rcases hempty_all with ⟨rfl, rfl, rfl⟩
      have hd_res := hall d
      have hd_eq := evalPathSegs_empty_single st.url.scheme d
      refine Or.inr ⟨none, none, ⟨.none⟩, ⟨.none⟩, rfl, ?_⟩
      simpa [applyOptFrag, applyOptQuery, st1, st', hsp, hd_eq] using hd_res
  | cons c rem =>
    rw [hdrop] at hc_ok
    have hcs_cons : cs = pref ++ c :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    rcases hc_ok with rfl | rfl | rfl
    · let st' : ParserMachineState := { st with state := .path }
      have hstep : parserStep u q true cs base st = (st', .advance) := by
        unfold parserStep
        rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
        cases hsp : st.url.isSpecial <;> simp [st', stepPathStart, herr0, hsp]
      rw [parserLoop_advance_lt hstep hlt] at hloop
      let st1 : ParserMachineState := { st' with ptr := st.ptr + 1 }
      obtain ⟨body, oq, of, ⟨dBody⟩, ⟨hq⟩, ⟨hf⟩, hdrop_b, hall_b⟩ :=
        path_loop_complete (u := u) (q := q) (base := base) (st := st1)
          hlt rfl hbuf hpath hquery hfrag hloop
      have hdrop_eq : cs.drop st1.ptr = rem := by
        have hp1 : st1.ptr = st.ptr + 1 := rfl
        rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
      rw [hdrop_eq] at hdrop_b
      let pathStr := "/" ++ body
      let dw : ValidPathAbsolute pathStr := .mk body rfl dBody
      refine Or.inl ⟨pathStr, oq, of, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
      · rw [hdrop_b]
        simp [pathStr, String.append_assoc, String.toList_append,
          show ("/" : String).toList = ['/'] from rfl]
      · intro hpa
        rw [ValidPathAbsolute.unambiguous hpa dw]
        exact hall_b dBody
    · cases hsp : st.url.isSpecial with
      | false =>
        let st' : ParserMachineState :=
          { st with url := { st.url with query := some "" }, state := .query }
        have hstep : parserStep u q true cs base st = (st', .advance) := by
          unfold parserStep
          rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
          simp [st', stepPathStart, hsp]
        rw [parserLoop_advance_lt hstep hlt] at hloop
        let st1 : ParserMachineState := { st' with ptr := st.ptr + 1 }
        obtain ⟨qStr, of, ⟨hq⟩, ⟨hf⟩, hdrop_q, hres_q⟩ :=
          query_loop_complete (u := u) (q := q) (base := base) (st := st1)
            hlt rfl hbuf rfl hfrag hloop
        have hdrop_eq : cs.drop st1.ptr = rem := by
          have hp1 : st1.ptr = st.ptr + 1 := rfl
          rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
        rw [hdrop_eq] at hdrop_q
        refine Or.inr ⟨some qStr, of, ⟨.some hq⟩, ⟨hf⟩, ?_, ?_⟩
        · rw [hdrop_q]
          simp [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl]
        · have hsch : isSpecialScheme st.url.scheme = false := by
            simpa [URLRecord.isSpecial] using hsp
          simpa [st1, st', hsch, applyOptQuery, URLRecord.isSpecial] using hres_q
      | true =>
        let st' : ParserMachineState := { st with state := .path, errs := st.errs }
        have hstep : parserStep u q true cs base st = (st', .reconsume) := by
          unfold parserStep
          rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
          simp [st', stepPathStart, hsp]
        rw [parserLoop_reconsume hstep] at hloop
        let st1 : ParserMachineState := { st' with ptr := st.ptr }
        obtain ⟨segStr, oq, of, ⟨d⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall⟩ :=
          path_loop_complete (u := u) (q := q) (base := base) (st := st1)
            hle rfl hbuf hpath hquery hfrag hloop
        have hdrop_q' : cs.drop st1.ptr = '?' :: rem := hdrop
        rw [hdrop_q'] at hdrop_p
        have hseg0 : segStr = "" := by
          rcases d with ⟨hseg_s⟩ | ⟨p, rest, hs_p, hseg_p, _⟩
          · have hqm : '?' ∉ segStr.toList := (validPathSeg_props hseg_s).2.1
            cases hsp_l : segStr.toList with
            | nil => exact String.toList_inj.mp hsp_l
            | cons a _ =>
              exfalso
              have hceq : ('?' :: rem)[0]? = ((segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList)[0]? :=
                congrArg (·[0]?) hdrop_p
              rw [String.append_assoc, String.toList_append, hsp_l] at hceq
              simp at hceq; subst hceq; exact hqm (hsp_l ▸ List.Mem.head _)
          · have hqm : '?' ∉ p.toList := (validPathSeg_props hseg_p).2.1
            have hsl : segStr.toList = p.toList ++ '/' :: rest.toList := by
              simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
                congrArg String.toList hs_p
            cases hp_l : p.toList with
            | nil =>
              exfalso
              have hceq : ('?' :: rem)[0]? = ((segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList)[0]? :=
                congrArg (·[0]?) hdrop_p
              rw [String.append_assoc, String.toList_append, hsl, hp_l] at hceq
              simp at hceq
            | cons a _ =>
              exfalso
              have hceq : ('?' :: rem)[0]? = ((segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList)[0]? :=
                congrArg (·[0]?) hdrop_p
              rw [String.append_assoc, String.toList_append, hsl, hp_l] at hceq
              simp at hceq; subst hceq; exact hqm (hp_l ▸ List.Mem.head _)
        subst hseg0
        have hd_eq := evalPathSegs_empty_single st.url.scheme d
        refine Or.inr ⟨oq, of, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
        · simpa [hdrop] using hdrop_p
        · simpa [st1, st', hsp, hd_eq] using hall d
    · cases hsp : st.url.isSpecial with
      | false =>
        let st' : ParserMachineState :=
          { st with url := { st.url with fragment := some "" }, state := .fragment }
        have hstep : parserStep u q true cs base st = (st', .advance) := by
          unfold parserStep
          rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
          simp [st', stepPathStart, hsp]
        rw [parserLoop_advance_lt hstep hlt] at hloop
        let st1 : ParserMachineState := { st' with ptr := st.ptr + 1 }
        obtain ⟨frag, ⟨hf⟩, hdrop_f, hres_f⟩ :=
          fragment_loop_complete (u := u) (q := q) (base := base) (st := st1)
            hlt rfl rfl hloop
        have hdrop_eq : cs.drop st1.ptr = rem := by
          have hp1 : st1.ptr = st.ptr + 1 := rfl
          rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
        rw [hdrop_eq] at hdrop_f
        refine Or.inr ⟨none, some frag, ⟨.none⟩, ⟨.some hf⟩, ?_, ?_⟩
        · rw [hdrop_f]
          simp [optQuerySuffix, optFragSuffix, String.toList_append,
            show ("#" : String).toList = ['#'] from rfl]
        · simpa [st1, st', hsp, applyOptQuery, applyOptFrag] using hres_f
      | true =>
        let st' : ParserMachineState := { st with state := .path, errs := st.errs }
        have hstep : parserStep u q true cs base st = (st', .reconsume) := by
          unfold parserStep
          rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
          simp [st', stepPathStart, hsp]
        rw [parserLoop_reconsume hstep] at hloop
        let st1 : ParserMachineState := { st' with ptr := st.ptr }
        obtain ⟨segStr, oq, of, ⟨d⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall⟩ :=
          path_loop_complete (u := u) (q := q) (base := base) (st := st1)
            hle rfl hbuf hpath hquery hfrag hloop
        have hdrop_f' : cs.drop st1.ptr = '#' :: rem := hdrop
        rw [hdrop_f'] at hdrop_p
        have hseg0 : segStr = "" := by
          rcases d with ⟨hseg_s⟩ | ⟨p, rest, hs_p, hseg_p, _⟩
          · have hnh : ∀ c ∈ segStr.toList, c ≠ '#' := fun c hc => (validPathSeg_props hseg_s).2.2 c hc |>.2.2.1
            cases hsp_l : segStr.toList with
            | nil => exact String.toList_inj.mp hsp_l
            | cons a _ =>
              exfalso
              have hceq : ('#' :: rem)[0]? = ((segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList)[0]? :=
                congrArg (·[0]?) hdrop_p
              rw [String.append_assoc, String.toList_append, hsp_l] at hceq
              simp at hceq; exact absurd hceq.symm (hnh a (hsp_l ▸ List.Mem.head _))
          · have hnh : ∀ c ∈ p.toList, c ≠ '#' := fun c hc => (validPathSeg_props hseg_p).2.2 c hc |>.2.2.1
            have hsl : segStr.toList = p.toList ++ '/' :: rest.toList := by
              simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
                congrArg String.toList hs_p
            cases hp_l : p.toList with
            | nil =>
              exfalso
              have hceq : ('#' :: rem)[0]? = ((segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList)[0]? :=
                congrArg (·[0]?) hdrop_p
              rw [String.append_assoc, String.toList_append, hsl, hp_l] at hceq
              simp at hceq
            | cons a _ =>
              exfalso
              have hceq : ('#' :: rem)[0]? = ((segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList)[0]? :=
                congrArg (·[0]?) hdrop_p
              rw [String.append_assoc, String.toList_append, hsl, hp_l] at hceq
              simp at hceq; exact absurd hceq.symm (hnh a (hp_l ▸ List.Mem.head _))
        subst hseg0
        have hd_eq := evalPathSegs_empty_single st.url.scheme d
        refine Or.inr ⟨oq, of, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
        · simpa [hdrop] using hdrop_p
        · simpa [st1, st', hsp, hd_eq] using hall d

/-! ## Port, Host, Authority, and File-Host States -/

private theorem optChar_beq_false {a b : Char} (h : a ≠ b) : (some a == some b) = false :=
  beq_false_of_ne (fun heq => h (Option.some.inj heq))

private theorem pathStart_head_ok {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hst : st.state = .pathStart) (hspec : st.url.isSpecial = true)
    (hle : st.ptr ≤ cs.length)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    match cs.drop st.ptr with | [] => True | c :: _ => c ≠ '\\' := by
  cases hdrop : cs.drop st.ptr with
  | nil => trivial
  | cons c rem =>
    intro hce
    subst hce
    obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
    have hcs_cons : cs = pref ++ '\\' :: rem := by rw [hcs_eq, hdrop]
    have hstep_full : parserStep u q true cs base st =
        ((stepPathStart (some '\\') st).1, (stepPathStart (some '\\') st).2) := by
      unfold parserStep
      rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
    obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
    have herr2 : (stepPathStart (some '\\') st).1.errs = st.errs ++ [.invalidReverseSolidus] := by
      simp [stepPathStart, hspec]
    rw [herr2] at herr1
    simp at herr1

private theorem pathStart_head_ok_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hst : st.state = .pathStart) (hle : st.ptr ≤ cs.length)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    match cs.drop st.ptr with
    | [] => True
    | c :: _ => if st.url.isSpecial then c ≠ '\\' else True := by
  cases hsp : st.url.isSpecial with
  | false => cases cs.drop st.ptr <;> simp
  | true => simpa [hsp] using pathStart_head_ok hst hsp hle hloop

private theorem port_digits_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (ds : List Char) (hdig : ∀ c ∈ ds, isAsciiDigit c = true)
    (pref suf : List Char) (st : ParserMachineState)
    (hst : st.state = .port) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (acc : String) (hbuf : st.buffer = acc) :
    parserLoop u q true ((pref ++ ds) ++ suf) base st =
      parserLoop u q true ((pref ++ ds) ++ suf) base
        { st with ptr := (pref ++ ds).length, buffer := acc ++ String.ofList ds } := by
  induction ds generalizing pref st acc with
  | nil =>
    rw [List.append_nil, String.ofList_nil, String.append_empty, ← hptr, ← hbuf]
  | @cons d ds' ih =>
    have hd : isAsciiDigit d = true := hdig d (List.Mem.head _)
    have hdig' : ∀ c ∈ ds', isAsciiDigit c = true := fun c hc => hdig c (List.Mem.tail _ hc)
    have hflat : (pref ++ d :: ds') ++ suf = pref ++ d :: (ds' ++ suf) := by
      simp [List.append_assoc]
    let st' : ParserMachineState :=
      { st with buffer := st.buffer ++ String.singleton d }
    have hstep : parserStep u q true ((pref ++ d :: ds') ++ suf) base st = (st', .advance) := by
      unfold parserStep
      rw [hst, hflat, hptr, getElem?_append_cons]
      simp [st', stepPort, hd]
    rw [parserLoop_advance_lt hstep (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
    have hflat_rec : ((pref ++ [d]) ++ ds') ++ suf = (pref ++ d :: ds') ++ suf := by
      simp [List.append_assoc]
    have hbuf' : st'.buffer = acc ++ String.singleton d := by simp [st', hbuf]
    have ih_res := ih hdig' (pref ++ [d]) { st' with ptr := st.ptr + 1 } hst herr (by simp [hptr])
      (acc ++ String.singleton d) hbuf'
    rw [hflat_rec] at ih_res
    rw [ih_res]
    have hstr_eq : String.ofList (d :: ds') = String.singleton d ++ String.ofList ds' := by
      apply String.toList_inj.mp
      simp [String.toList_ofList, String.toList_singleton]
    rw [hstr_eq, String.append_assoc]
    simp [st', List.length_append]

private theorem port_to_pathStart_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {pStr : String} (dp : ValidPort pStr)
    (pref suf : List Char) (st : ParserMachineState)
    (hst : st.state = .port) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "") (hport : st.url.port = none)
    (hsuf : match suf with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') :
    parserLoop u q true ((pref ++ pStr.toList) ++ suf) base st =
      parserLoop u q true ((pref ++ pStr.toList) ++ suf) base
        { st with
            ptr := (pref ++ pStr.toList).length
            url := { st.url with port := evalPort st.url.scheme dp }
            buffer := ""
            state := .pathStart } := by
  have hdig := validPort_props dp
  rw [port_digits_sound pStr.toList hdig pref suf st hst herr hptr "" hbuf]
  let pref1 := pref ++ pStr.toList
  let st1 : ParserMachineState :=
    { st with ptr := pref1.length, buffer := "" ++ String.ofList pStr.toList }
  have hst1_buf : st1.buffer = pStr := by simp [st1]
  let st2 : ParserMachineState :=
    { st1 with
        url := { st.url with port := evalPort st.url.scheme dp }
        buffer := ""
        state := .pathStart }
  have hstep : parserStep u q true (pref1 ++ suf) base st1 = (st2, .reconsume) := by
    unfold parserStep
    have hsts : st1.state = .port := hst
    rw [hsts]
    have hfinish : ∀ c?, (match c? with
        | none => True
        | some ch => isAsciiDigit ch = false ∧ (ch = '/' ∨ ch = '?' ∨ ch = '#')) →
        stepPort c? st1 = (st2, .reconsume) := by
      intro c? hc?
      have hterm : stepPort c? st1 =
          (if st1.buffer != "" then
            let portVal := parseDecimalDigits st1.buffer.toList
            if portVal ≥ 65536 then ({ st1 with errs := st1.errs ++ [.portOutOfRange] }, .fail)
            else
              ({ st1 with
                  url := { st1.url with port := if defaultPort st1.url.scheme == some portVal then none else some portVal }
                  buffer := ""
                  state := .pathStart }, .reconsume)
          else ({ st1 with state := .pathStart }, .reconsume)) := by
        cases c? with
        | none => rfl
        | some ch =>
          rcases hc? with ⟨hnd, rfl | rfl | rfl⟩ <;> simp [stepPort, hnd]
      rw [hterm]
      cases dp with
      | empty =>
        have hb0 : (st1.buffer != "") = false := by simp [hst1_buf]
        simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        cases hurl : st.url
        simp only [hurl] at hport
        subst hport
        simp [st2, st1, evalPort, hurl]
      | digits hne _ hlt =>
        have hbn : (st1.buffer != "") = true := by simp [hst1_buf, hne]
        have hnle : ¬ (parseDecimalDigits st1.buffer.toList ≥ 65536) := by
          rw [hst1_buf]; omega
        simp only [hbn, ↓reduceIte, hnle]
        rw [hst1_buf]
        simp [st2, st1, evalPort]
    cases hs : suf with
    | nil =>
      rw [List.append_nil, show st1.ptr = pref1.length from rfl, getElem?_length_none]
      exact hfinish none trivial
    | cons ch rem =>
      rw [getElem?_append_cons]
      rw [hs] at hsuf
      have hnd : isAsciiDigit ch = false := by
        rcases hsuf with rfl | rfl | rfl <;> decide
      exact hfinish (some ch) ⟨hnd, hsuf⟩
  exact parserLoop_reconsume hstep

private theorem port_finish_step_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .port) (herr : st.errs = [])
    (hstop : match cs.drop st.ptr with | [] => True | c :: _ => isAsciiDigit c = false)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ st' : ParserMachineState,
      (st.buffer == "" → st'.url = st.url) ∧
      (st.buffer ≠ "" → parseDecimalDigits st.buffer.toList < 65536 ∧
        st'.url = { st.url with
          port := if defaultPort st.url.scheme == some (parseDecimalDigits st.buffer.toList) then none
                  else some (parseDecimalDigits st.buffer.toList) }) ∧
      st'.state = .pathStart ∧ st'.errs = [] ∧ st'.buffer = "" ∧ st'.ptr = st.ptr ∧
      parserLoop u q true cs base st' = .ok (res, []) ∧
      (match cs.drop st.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') := by
  have finish_with_c : ∀ c? : Option Char,
      (match c? with | none => cs.drop st.ptr = [] | some ch => ∃ rem, cs.drop st.ptr = ch :: rem ∧ isAsciiDigit ch = false) →
      parserStep u q true cs base st = stepPort c? st →
      ∃ st' : ParserMachineState,
        (st.buffer == "" → st'.url = st.url) ∧
        (st.buffer ≠ "" → parseDecimalDigits st.buffer.toList < 65536 ∧
          st'.url = { st.url with
            port := if defaultPort st.url.scheme == some (parseDecimalDigits st.buffer.toList) then none
                    else some (parseDecimalDigits st.buffer.toList) }) ∧
        st'.state = .pathStart ∧ st'.errs = [] ∧ st'.buffer = "" ∧ st'.ptr = st.ptr ∧
        parserLoop u q true cs base st' = .ok (res, []) ∧
        (match cs.drop st.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') := by
    intro c? hc? hstep_eq
    have hterm_or : (match c? with | none => True | some ch => ch = '/' ∨ ch = '?' ∨ ch = '#' ∨ (st.url.isSpecial = true ∧ ch = '\\')) := by
      cases c? with
      | none => trivial
      | some ch =>
        rcases hc? with ⟨rem, _, hnd⟩
        by_cases hok : ch = '/' ∨ ch = '?' ∨ ch = '#' ∨ (st.url.isSpecial = true ∧ ch = '\\')
        · exact hok
        · exfalso
          have hnsl : (ch == '/') = false := beq_false_of_ne (fun h => hok (Or.inl h))
          have hnqm : (ch == '?') = false := beq_false_of_ne (fun h => hok (Or.inr (Or.inl h)))
          have hnhh : (ch == '#') = false := beq_false_of_ne (fun h => hok (Or.inr (Or.inr (Or.inl h))))
          have hsb : (st.url.isSpecial && ch == '\\') = false := by
            cases hs : st.url.isSpecial <;> simp
            intro hb; exact hok (Or.inr (Or.inr (Or.inr ⟨hs, hb⟩)))
          unfold stepPort at hstep_eq
          simp only [hnd, Bool.false_eq_true, ↓reduceIte, hnsl, hnqm, hnhh, hsb, Bool.or_self] at hstep_eq
          rw [parserLoop_fail hstep_eq] at hloop
          contradiction
    have hstep_term : stepPort c? st =
        (if st.buffer != "" then
          let portVal := parseDecimalDigits st.buffer.toList
          if portVal ≥ 65536 then ({ st with errs := st.errs ++ [.portOutOfRange] }, .fail)
          else
            ({ st with
                url := { st.url with port := if defaultPort st.url.scheme == some portVal then none else some portVal }
                buffer := ""
                state := .pathStart }, .reconsume)
        else ({ st with state := .pathStart }, .reconsume)) := by
      cases c? with
      | none => rfl
      | some ch =>
        rcases hc? with ⟨_, _, hnd⟩
        rcases hterm_or with rfl | rfl | rfl | ⟨hs, rfl⟩
        · simp [stepPort, hnd]
        · simp [stepPort, hnd]
        · simp [stepPort, hnd]
        · simp [stepPort, hnd, hs]
    rw [hstep_term] at hstep_eq
    by_cases hbe : st.buffer = ""
    · have hbef : (st.buffer != "") = false := by simp [hbe]
      simp only [hbef, Bool.false_eq_true, ↓reduceIte] at hstep_eq
      let st1 : ParserMachineState := { st with state := .pathStart }
      rw [parserLoop_reconsume hstep_eq] at hloop
      let st' : ParserMachineState := { st1 with ptr := st.ptr }
      have hdrop_ok : match cs.drop st.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
        cases c? with
        | none => rw [hc?]; trivial
        | some ch =>
          rcases hc? with ⟨rem, hdp, _⟩
          rw [hdp]
          rcases hterm_or with rfl | rfl | rfl | ⟨hs, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exfalso
            have hnb := pathStart_head_ok (st := st') rfl hs hle hloop
            simp only [st', hdp] at hnb
            exact hnb rfl
      exact ⟨st', fun _ => rfl, fun hne => absurd hbe hne, rfl, herr, hbe, rfl, hloop, hdrop_ok⟩
    · have hbn : (st.buffer != "") = true := by simp [hbe]
      simp only [hbn, ↓reduceIte] at hstep_eq
      by_cases hge : parseDecimalDigits st.buffer.toList ≥ 65536
      · simp only [hge, ↓reduceIte] at hstep_eq
        rw [parserLoop_fail hstep_eq] at hloop
        contradiction
      · simp only [hge, ↓reduceIte] at hstep_eq
        let st1 : ParserMachineState :=
          { st with
              url := { st.url with
                port := if defaultPort st.url.scheme == some (parseDecimalDigits st.buffer.toList) then none
                        else some (parseDecimalDigits st.buffer.toList) }
              buffer := ""
              state := .pathStart }
        rw [parserLoop_reconsume hstep_eq] at hloop
        let st' : ParserMachineState := { st1 with ptr := st.ptr }
        have hdrop_ok : match cs.drop st.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
          cases c? with
          | none => rw [hc?]; trivial
          | some ch =>
            rcases hc? with ⟨rem, hdp, _⟩
            rw [hdp]
            rcases hterm_or with rfl | rfl | rfl | ⟨hs, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exfalso
              have hspec' : st'.url.isSpecial = true := by simpa [st', st1, URLRecord.isSpecial] using hs
              have hnb := pathStart_head_ok (st := st') rfl hspec' hle hloop
              simp only [st', hdp] at hnb
              exact hnb rfl
        exact ⟨st', fun heq => absurd (by simpa using heq) hbe, fun _ => ⟨Nat.lt_of_not_le hge, rfl⟩,
          rfl, herr, rfl, rfl, hloop, hdrop_ok⟩
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have hlen := congrArg List.length hcs_eq
      rw [hdrop] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    have hstep : parserStep u q true cs base st = stepPort none st := by
      unfold parserStep
      rw [hst, hptr_eq, getElem?_length_none]
    simpa [hdrop] using finish_with_c none hdrop hstep
  | cons ch rem =>
    have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
    have hnd : isAsciiDigit ch = false := by simpa [hdrop] using hstop
    have hstep : parserStep u q true cs base st = stepPort (some ch) st := by
      unfold parserStep
      rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
    simpa [hdrop] using finish_with_c (some ch) ⟨rem, hdrop, hnd⟩ hstep

private theorem port_scan_complete_aux {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (n : Nat) (cs : List Char) (st : ParserMachineState) (res : URLRecord)
    (hle : st.ptr ≤ cs.length) (hn : cs.length - st.ptr = n)
    (hst : st.state = .port) (hurl_p : st.url.port = none)
    (acc : String) (hbuf : st.buffer = acc) (hacc : ∀ c ∈ acc.toList, isAsciiDigit c = true)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (ds : List Char) (st' : ParserMachineState),
      (∀ c ∈ ds, isAsciiDigit c = true) ∧
      st'.state = .port ∧ st'.errs = [] ∧ st'.url = st.url ∧
      st'.buffer = acc ++ String.ofList ds ∧
      st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = ds ++ cs.drop st'.ptr ∧
      st'.ptr ≤ cs.length ∧
      parserLoop u q true cs base st' = .ok (res, []) ∧
      (match cs.drop st'.ptr with | [] => True | c :: _ => isAsciiDigit c = false) := by
  refine Nat.strongRecOn (motive := fun k =>
      ∀ (st : ParserMachineState), st.ptr ≤ cs.length → cs.length - st.ptr = k →
      st.state = .port → st.url.port = none →
      ∀ acc, st.buffer = acc → (∀ c ∈ acc.toList, isAsciiDigit c = true) →
      parserLoop u q true cs base st = .ok (res, []) →
      ∃ (ds : List Char) (st' : ParserMachineState),
        (∀ c ∈ ds, isAsciiDigit c = true) ∧
        st'.state = .port ∧ st'.errs = [] ∧ st'.url = st.url ∧
        st'.buffer = acc ++ String.ofList ds ∧
        st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = ds ++ cs.drop st'.ptr ∧
        st'.ptr ≤ cs.length ∧
        parserLoop u q true cs base st' = .ok (res, []) ∧
        (match cs.drop st'.ptr with | [] => True | c :: _ => isAsciiDigit c = false))
    n (fun k ih st hle hn hst hurl_p acc hbuf hacc hloop => ?_)
    st hle hn hst hurl_p acc hbuf hacc hloop
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  have herr0 : st.errs = [] := errs_nil_of_loop_ok hloop
  cases hdrop : cs.drop st.ptr with
  | nil =>
    exact ⟨[], st, by simp, hst, herr0, rfl,
      by rw [hbuf, String.ofList_nil, String.append_empty], Nat.le_refl _, by simp [hdrop], hle, hloop, by simp [hdrop]⟩
  | cons ch rem =>
    have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hdig : isAsciiDigit ch = true
    · let stStep : ParserMachineState := { st with buffer := st.buffer ++ String.singleton ch }
      have hstep : parserStep u q true cs base st = (stStep, .advance) := by
        unfold parserStep
        rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        simp [stStep, stepPort, hdig]
      rw [parserLoop_advance_lt hstep hlt] at hloop
      let st1 : ParserMachineState := { stStep with ptr := st.ptr + 1 }
      have hhle1 : st1.ptr ≤ cs.length := hlt
      have hlt_k : cs.length - st1.ptr < k := by simp [st1, ← hn]; omega
      have hbuf1 : st1.buffer = acc ++ String.singleton ch := by simp [st1, stStep, hbuf]
      have hacc1 : ∀ c ∈ (acc ++ String.singleton ch).toList, isAsciiDigit c = true := by
        intro c hc
        rw [String.toList_append, String.toList_singleton, List.mem_append, List.mem_singleton] at hc
        rcases hc with hm | rfl
        · exact hacc c hm
        · exact hdig
      obtain ⟨ds_tl, st', hdig_tl, hst', herr', hurl', hbuf', hle1, hdrop1, hle', hloop', hstop'⟩ :=
        ih (cs.length - st1.ptr) hlt_k st1 hhle1 rfl hst hurl_p (acc ++ String.singleton ch) hbuf1 hacc1 hloop
      have hdrop_eq : cs.drop st1.ptr = rem := by
        have hp1 : st1.ptr = st.ptr + 1 := rfl
        rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
      have hstr_eq : String.ofList (ch :: ds_tl) = String.singleton ch ++ String.ofList ds_tl := by
        apply String.toList_inj.mp
        simp [String.toList_ofList, String.toList_singleton]
      refine ⟨ch :: ds_tl, st', ?_, hst', herr', hurl', ?_, ?_, ?_, hle', hloop', hstop'⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hm
        · exact hdig
        · exact hdig_tl x hm
      · rw [hbuf', hstr_eq, String.append_assoc]
      · simp [st1] at hle1; omega
      · rw [hdrop_eq.symm.trans hdrop1]; rfl
    · have hnd : isAsciiDigit ch = false := Bool.eq_false_iff.mpr hdig
      exact ⟨[], st, by simp, hst, herr0, rfl,
        by rw [hbuf, String.ofList_nil, String.append_empty], Nat.le_refl _, by simp [hdrop], hle, hloop, by simp [hdrop, hnd]⟩

private theorem port_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .port) (hbuf : st.buffer = "")
    (hport : st.url.port = none) (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (pStr : String) (st' : ParserMachineState),
      Nonempty (ValidPort pStr) ∧
      st'.state = .pathStart ∧ st'.errs = [] ∧ st'.buffer = "" ∧
      (∀ dp : ValidPort pStr, st'.url = { st.url with port := evalPort st.url.scheme dp }) ∧
      st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = pStr.toList ++ cs.drop st'.ptr ∧
      st'.ptr ≤ cs.length ∧
      parserLoop u q true cs base st' = .ok (res, []) ∧
      (match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') := by
  obtain ⟨ds, st1, hdig, hst1, herr1, hurl1, hbuf1, hle1, hdrop1, hle_st1, hloop1, hstop1⟩ :=
    port_scan_complete_aux (cs.length - st.ptr) cs st res hle rfl hst hport "" hbuf
      (fun _ hm => nomatch hm) hloop
  have hport1 : st1.url.port = none := by rw [hurl1, hport]
  obtain ⟨st2, hbe2, hne2, hst2, herr2, hbuf2, hptr2, hloop2, hdrop2⟩ :=
    port_finish_step_complete hle_st1 hst1 herr1 hstop1 hloop1
  let pStr := String.ofList ds
  have hbuf1_eq : st1.buffer = pStr := by simpa [pStr] using hbuf1
  cases ds with
  | nil =>
    have hurl2 := hbe2 (by simp [hbuf1_eq, pStr])
    refine ⟨"", st2, ⟨.empty⟩, hst2, herr2, hbuf2, ?_, by omega, ?_, by omega, hloop2, ?_⟩
    · intro dp'
      rw [ValidPort.unambiguous dp' .empty]
      rw [hurl2, hurl1]
      cases hurl : st.url
      simp only [hurl] at hport
      subst hport
      rfl
    · rw [hdrop1, hptr2]; simp
    · simpa [hptr2] using hdrop2
  | cons d ds' =>
    have hne : pStr ≠ "" := by
      intro h0
      have := congrArg String.toList h0
      simp [pStr, String.toList_ofList] at this
    have hne_buf : st1.buffer ≠ "" := by simpa [hbuf1_eq] using hne
    obtain ⟨hlt, hurl2⟩ := hne2 hne_buf
    have hdig_all : pStr.toList.all isAsciiDigit = true := by
      rw [List.all_eq_true]
      intro c hc
      simp only [pStr, String.toList_ofList] at hc
      exact hdig c hc
    have hlt' : parseDecimalDigits pStr.toList < 65536 := by
      simpa [hbuf1_eq] using hlt
    let dp : ValidPort pStr := .digits hne hdig_all hlt'
    refine ⟨pStr, st2, ⟨dp⟩, hst2, herr2, hbuf2, ?_, by omega, ?_, by omega, hloop2, ?_⟩
    · intro dp'
      rw [ValidPort.unambiguous dp' dp]
      rw [hurl2, hurl1, hbuf1_eq]
      rfl
    · rw [hdrop1, hptr2]; simp [pStr, String.toList_ofList]
    · simpa [hptr2] using hdrop2

/-! ## Host State (`stepHost`) -/

private def updateInsideBrackets (ins : Bool) (ch : Char) : Bool :=
  if ch == '[' then true else if ch == ']' then false else ins

private def SafeHostScanChars (ins : Bool) : List Char → Bool
  | [] => true
  | c :: cs =>
    (c != '/') && (c != '?') && (c != '#') && (c != '\\') && !(c == ':' && !ins) &&
    SafeHostScanChars (updateInsideBrackets ins c) cs

private theorem safeHostScanChars_of_noColonBrackets (cs : List Char)
    (h : ∀ c ∈ cs, c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']') :
    SafeHostScanChars false cs = true ∧ cs.foldl updateInsideBrackets false = false := by
  induction cs with
  | nil => simp [SafeHostScanChars]
  | cons c cs ih =>
    have hc := h c (List.Mem.head _)
    have htl := ih (fun x hx => h x (List.Mem.tail _ hx))
    have hup : updateInsideBrackets false c = false := by
      simp [updateInsideBrackets, beq_false_of_ne hc.2.2.2.2.2.1, beq_false_of_ne hc.2.2.2.2.2.2]
    refine ⟨?_, ?_⟩
    · simp [SafeHostScanChars, bne, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hup, htl.1]
    · simpa [List.foldl_cons, hup] using htl.2

private theorem safeHostScanChars_of_ipv6 (inner : List Char)
    (h : ∀ c ∈ inner, c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '[' ∧ c ≠ ']') :
    SafeHostScanChars false ('[' :: inner ++ [']']) = true ∧
      ('[' :: inner ++ [']']).foldl updateInsideBrackets false = false := by
  have inner_aux : ∀ xs : List Char,
      (∀ c ∈ xs, c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '[' ∧ c ≠ ']') →
      SafeHostScanChars true (xs ++ [']']) = true ∧
      (xs ++ [']']).foldl updateInsideBrackets true = false := by
    intro xs hxs
    induction xs with
    | nil => simp [SafeHostScanChars, updateInsideBrackets]
    | cons x xs ih =>
      have hx := hxs x (List.Mem.head _)
      have htl := ih (fun y hy => hxs y (List.Mem.tail _ hy))
      have hup : updateInsideBrackets true x = true := by
        simp [updateInsideBrackets, beq_false_of_ne hx.2.2.2.2.1, beq_false_of_ne hx.2.2.2.2.2]
      refine ⟨?_, ?_⟩
      · simp [List.cons_append, SafeHostScanChars, bne, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hup, htl.1]
      · simpa [List.cons_append, List.foldl_cons, hup] using htl.2
  have hin := inner_aux inner h
  have hup0 : updateInsideBrackets false '[' = true := by simp [updateInsideBrackets]
  refine ⟨?_, ?_⟩
  · simp [List.cons_append, SafeHostScanChars, hup0, hin.1]
  · simpa [List.cons_append, List.foldl_cons, hup0] using hin.2

private theorem hex_colon_dot_no_delims {c : Char}
    (h : isAsciiHexDigit c = true ∨ c = ':' ∨ c = '.') :
    c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '[' ∧ c ≠ ']' := by
  rcases h with hh | rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> revert hh <;> decide
  · decide
  · decide

private theorem safeHostScanChars_of_validHost {u : UTS46} {h : String}
    (d : ValidHostDerivation u h) :
    SafeHostScanChars false h.toList = true ∧ h.toList.foldl updateInsideBrackets false = false := by
  cases d with
  | domain r hto _ =>
    apply safeHostScanChars_of_noColonBrackets
    intro c hc
    have hnd := u.strict_no_delimiters hto c hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro heq <;> subst heq <;> exact absurd hnd (by decide)
  | ipv4 hv4 =>
    apply safeHostScanChars_of_noColonBrackets
    intro c hc
    rcases isValidIPv4String_all_digits_or_dot hv4 c hc with hd | rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro heq <;> subst heq <;> revert hd <;> decide
    · decide
  | ipv6 inner hs hv6 =>
    have hchars := validIPv6_chars hv6
    have hl : h.toList = '[' :: inner.toList ++ [']'] := by
      rw [hs]
      simp [String.toList_append, show ("[" : String).toList = ['['] from rfl,
        show ("]" : String).toList = [']'] from rfl]
    rw [hl]
    exact safeHostScanChars_of_ipv6 inner.toList (fun c hc => hex_colon_dot_no_delims (hchars c hc))

private theorem safeHostScanChars_of_validOpaqueHostOrIPv6 {h : String}
    (d : ValidOpaqueHostOrIPv6 h) :
    SafeHostScanChars false h.toList = true ∧ h.toList.foldl updateInsideBrackets false = false := by
  cases d with
  | «opaque» d =>
    apply safeHostScanChars_of_noColonBrackets
    have hp := validOpaqueHostDerivation_props d
    intro c hc
    exact ⟨fun he => hp.2.1 (he ▸ hc), fun he => hp.2.2.1 (he ▸ hc),
      fun he => hp.2.2.2.1 (he ▸ hc), fun he => hp.2.2.2.2.1 (he ▸ hc),
      fun he => hp.2.2.2.2.2.2.2.2.1 (he ▸ hc), fun he => hp.2.2.2.2.2.2.1 (he ▸ hc),
      fun he => hp.2.2.2.2.2.2.2.1 (he ▸ hc)⟩
  | ipv6 inner hs hv6 =>
    have hchars := validIPv6_chars hv6
    have hl : h.toList = '[' :: inner.toList ++ [']'] := by
      rw [hs]
      simp [String.toList_append, show ("[" : String).toList = ['['] from rfl,
        show ("]" : String).toList = [']'] from rfl]
    rw [hl]
    exact safeHostScanChars_of_ipv6 inner.toList (fun c hc => hex_colon_dot_no_delims (hchars c hc))

private theorem hostParser_patched_opaqueOrIPv6_sound (u : UTS46) {s : String}
    (d : ValidOpaqueHostOrIPv6 s) :
    hostParser_patched u s true = .ok (evalOpaqueHostOrIPv6 d, []) := by
  cases d with
  | «opaque» d => exact hostParser_patched_opaque_sound d
  | ipv6 inner hs hv6 =>
    have hcs : s.toList = '[' :: (inner.toList ++ [']']) := by
      rw [hs]
      simp [String.toList_append, show ("[" : String).toList = ['['] from rfl,
        show ("]" : String).toList = [']'] from rfl]
    unfold hostParser_patched hostParserCore
    rw [hcs]
    dsimp only
    have hlast : (inner.toList ++ [']']).getLast? = some ']' := by
      induction inner.toList with
      | nil => rfl
      | cons a t ih =>
        cases t with
        | nil => rfl
        | cons b u => simpa [List.cons_append, List.getLast?_cons_cons] using ih
    have hne_last : ((inner.toList ++ [']']).getLast? != some ']') = false := by simp [hlast]
    have hdrop : (inner.toList ++ [']']).dropLast = inner.toList := by simp
    simp only [beq_self_eq_true, ↓reduceIte, hne_last, Bool.false_eq_true, hdrop, String.ofList_toList]
    rw [ipv6Parser_zero_errors_sound hv6]
    rfl

private theorem host_scan_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (ds : List Char) (ins : Bool) (hsafe : SafeHostScanChars ins ds = true)
    (pref suf : List Char) (st : ParserMachineState)
    (hst : st.state = .host) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (acc : String) (hbuf : st.buffer = acc) (hins : st.insideBrackets = ins) :
    parserLoop u q true ((pref ++ ds) ++ suf) base st =
      parserLoop u q true ((pref ++ ds) ++ suf) base
        { st with
            ptr := (pref ++ ds).length
            buffer := acc ++ String.ofList ds
            insideBrackets := ds.foldl updateInsideBrackets ins } := by
  induction ds generalizing pref st acc ins with
  | nil =>
    rw [List.append_nil, String.ofList_nil, String.append_empty, List.foldl_nil,
      ← hptr, ← hbuf, ← hins]
  | @cons c ds' ih =>
    simp only [SafeHostScanChars, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hsafe
    rcases hsafe with ⟨⟨⟨⟨⟨hnsl, hnqm⟩, hnhh⟩, hnbs⟩, hncl⟩, hsafe'⟩
    have hflat : (pref ++ c :: ds') ++ suf = pref ++ c :: (ds' ++ suf) := by
      simp [List.append_assoc]
    have hnc_col : (some c == some ':' && !ins) = false := by
      cases hb : ins <;> simp
      intro heq; subst heq; simp [hb] at hncl
    have hcond : (some c == none || some c == some '/' || some c == some '?' ||
        some c == some '#' || (st.url.isSpecial && some c == some '\\')) = false := by
      cases st.url.isSpecial <;> simp [beq_false_of_ne hnsl, beq_false_of_ne hnqm,
        beq_false_of_ne hnhh, beq_false_of_ne hnbs]
    let st' : ParserMachineState :=
      { st with
          buffer := st.buffer ++ String.singleton c
          insideBrackets := updateInsideBrackets ins c }
    have hstep : parserStep u q true ((pref ++ c :: ds') ++ suf) base st = (st', .advance) := by
      unfold parserStep
      rw [hst, hflat, hptr, getElem?_append_cons]
      simp only [stepHost, hins, hnc_col, Bool.false_eq_true, ↓reduceIte, hcond]
      rfl
    rw [parserLoop_advance_lt hstep (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
    have hflat_rec : ((pref ++ [c]) ++ ds') ++ suf = (pref ++ c :: ds') ++ suf := by
      simp [List.append_assoc]
    have hbuf' : st'.buffer = acc ++ String.singleton c := by simp [st', hbuf]
    have ih_res := ih (updateInsideBrackets ins c) hsafe' (pref ++ [c]) { st' with ptr := st.ptr + 1 }
      hst herr (by simp [hptr]) (acc ++ String.singleton c) hbuf' rfl
    rw [hflat_rec] at ih_res
    rw [ih_res]
    have hstr_eq : String.ofList (c :: ds') = String.singleton c ++ String.ofList ds' := by
      apply String.toList_inj.mp
      simp [String.toList_ofList, String.toList_singleton]
    rw [hstr_eq, String.append_assoc, List.foldl_cons]
    simp [st', List.length_append]

private theorem hostAndPort_to_pathStart_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {hpStr : String} (hhp : ValidHostAndPort u hpStr)
    (pref suf : List Char) (st : ParserMachineState)
    (hst : st.state = .host) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "") (hins : st.insideBrackets = false)
    (hspec : st.url.isSpecial = true) (hport : st.url.port = none)
    (hsuf : match suf with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') :
    parserLoop u q true ((pref ++ hpStr.toList) ++ suf) base st =
      parserLoop u q true ((pref ++ hpStr.toList) ++ suf) base
        { st with
            ptr := (pref ++ hpStr.toList).length
            url := { st.url with
              host := some (evalHostAndPort st.url.scheme hhp).1
              port := (evalHostAndPort st.url.scheme hhp).2 }
            buffer := ""
            insideBrackets := false
            state := .pathStart } := by
  cases hhp with
  | hostOnly hd =>
    obtain ⟨hsafe, hfold⟩ := safeHostScanChars_of_validHost hd
    rw [host_scan_sound hpStr.toList false hsafe pref suf st hst herr hptr "" hbuf hins, hfold]
    let pref1 := pref ++ hpStr.toList
    let st1 : ParserMachineState :=
      { st with ptr := pref1.length, buffer := "" ++ String.ofList hpStr.toList, insideBrackets := false }
    have hst1_buf : st1.buffer = hpStr := by simp [st1]
    have hne_h : (st1.url.isSpecial && st1.buffer == "") = false := by
      simp [st1, (validHostDerivation_props hd).1]
    have hparser : hostParserCore u true st1.buffer false =
        .ok (evalHostGrammar hd, []) := by
      rw [hst1_buf]
      exact hostParser_patched_sound hd
    let st2 : ParserMachineState :=
      { st1 with
          url := { st.url with host := some (evalHostGrammar hd), port := st.url.port }
          buffer := ""
          state := .pathStart }
    have hstep : parserStep u q true (pref1 ++ suf) base st1 = (st2, .reconsume) := by
      unfold parserStep
      have hsts : st1.state = .host := hst
      rw [hsts]
      have hstep_c : ∀ c?, (match c? with | none => True | some ch => ch = '/' ∨ ch = '?' ∨ ch = '#') →
          stepHost u true c? st1 = (st2, .reconsume) := by
        intro c? hc?
        have hcol_f : (c? == some ':' && !st1.insideBrackets) = false := by
          cases c? with
          | none => simp
          | some ch => rcases hc? with rfl | rfl | rfl <;> simp
        have hterm_t : (c? == none || c? == some '/' || c? == some '?' || c? == some '#' ||
            (st1.url.isSpecial && c? == some '\\')) = true := by
          cases c? with
          | none => simp
          | some ch => rcases hc? with rfl | rfl | rfl <;> simp
        unfold stepHost
        simp only [hcol_f, Bool.false_eq_true, ↓reduceIte, hterm_t, hne_h]
        rw [show (!st1.url.isSpecial) = false by simp [st1, hspec], hparser]
        simp only [st1, st2, herr, List.append_nil]
      cases hs : suf with
      | nil => rw [List.append_nil, show st1.ptr = pref1.length from rfl, getElem?_length_none]; exact hstep_c none trivial
      | cons ch _ => rw [getElem?_append_cons]; rw [hs] at hsuf; exact hstep_c (some ch) hsuf
    rw [parserLoop_reconsume hstep]
    cases hurl : st.url
    simp only [hurl] at hport
    subst hport
    simp [st2, st1, pref1, evalHostAndPort, List.length_append, List.append_assoc, hurl]
  | hostPort h p hs hd hp =>
    have hsl : hpStr.toList = h.toList ++ ':' :: p.toList := by
      simpa [String.toList_append, show (":" : String).toList = [':'] from rfl] using
        congrArg String.toList hs
    rw [hsl, ← List.append_assoc]
    have hcat : (pref ++ h.toList ++ ':' :: p.toList) ++ suf =
        (pref ++ h.toList) ++ (':' :: p.toList ++ suf) := by
      simp [List.append_assoc]
    rw [hcat]
    obtain ⟨hsafe, hfold⟩ := safeHostScanChars_of_validHost hd
    rw [host_scan_sound h.toList false hsafe pref (':' :: p.toList ++ suf) st hst herr hptr "" hbuf hins, hfold]
    let pref1 := pref ++ h.toList
    let st1 : ParserMachineState :=
      { st with ptr := pref1.length, buffer := "" ++ String.ofList h.toList, insideBrackets := false }
    have hst1_buf : st1.buffer = h := by simp [st1]
    have hne_h : (st1.buffer == "") = false := by
      simp [hst1_buf, (validHostDerivation_props hd).1]
    have hparser : hostParserCore u true st1.buffer false =
        .ok (evalHostGrammar hd, []) := by
      rw [hst1_buf]
      exact hostParser_patched_sound hd
    let st2 : ParserMachineState :=
      { st1 with
          url := { st.url with host := some (evalHostGrammar hd) }
          buffer := ""
          state := .port }
    have hstep : parserStep u q true (pref1 ++ ':' :: (p.toList ++ suf)) base st1 =
        (st2, .advance) := by
      unfold parserStep
      have hsts : st1.state = .host := hst
      rw [hsts, getElem?_append_cons]
      unfold stepHost
      simp only [beq_self_eq_true, Bool.true_and, Bool.not_false, st1, ↓reduceIte, hne_h]
      have hne_h' : ("" ++ String.ofList h.toList == "") = false := by simpa [st1] using hne_h
      have hparser' : hostParserCore u true ("" ++ String.ofList h.toList) false =
          .ok (evalHostGrammar hd, []) := by simpa [st1] using hparser
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (!st.url.isSpecial) = false by simp [hspec], hparser']
      simp [st2, st1, herr]
    rw [List.cons_append]
    rw [parserLoop_advance_lt hstep (append_length_lt_cons _ _ _)]
    rw [singleton_append_eq]
    have hflat_p : (pref1 ++ [':']) ++ (p.toList ++ suf) = ((pref1 ++ [':']) ++ p.toList) ++ suf := by
      simp [List.append_assoc]
    rw [hflat_p]
    rw [port_to_pathStart_sound hp (pref1 ++ [':']) suf { st2 with ptr := st1.ptr + 1 }
      rfl herr (by simp [st1]) rfl hport hsuf]
    simp [st2, st1, pref1, evalHostAndPort, List.length_append, List.append_assoc]

private theorem opaqueHostAndPort_to_pathStart_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {hpStr : String} (hhp : ValidOpaqueHostAndPort hpStr)
    (pref suf : List Char) (st : ParserMachineState)
    (hst : st.state = .host) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "") (hins : st.insideBrackets = false)
    (hnonspec : st.url.isSpecial = false) (hport : st.url.port = none)
    (hsuf : match suf with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') :
    parserLoop u q true ((pref ++ hpStr.toList) ++ suf) base st =
      parserLoop u q true ((pref ++ hpStr.toList) ++ suf) base
        { st with
            ptr := (pref ++ hpStr.toList).length
            url := { st.url with
              host := some (evalOpaqueHostAndPort st.url.scheme hhp).1
              port := (evalOpaqueHostAndPort st.url.scheme hhp).2 }
            buffer := ""
            insideBrackets := false
            state := .pathStart } := by
  cases hhp with
  | empty =>
    have hp0 : ("" : String).toList = [] := rfl
    rw [hp0, List.append_nil]
    have hparser : hostParserCore u true st.buffer true = .ok (.empty, []) := by
      rw [hbuf]
      exact hostParser_patched_opaque_empty u
    let st2 : ParserMachineState :=
      { st with
          url := { st.url with host := some .empty }
          buffer := ""
          state := .pathStart }
    have hstep : parserStep u q true (pref ++ suf) base st = (st2, .reconsume) := by
      unfold parserStep
      rw [hst, hptr]
      have hstep_c : ∀ c?, (match c? with | none => True | some ch => ch = '/' ∨ ch = '?' ∨ ch = '#') →
          stepHost u true c? st = (st2, .reconsume) := by
        intro c? hc?
        have hcol_f : (c? == some ':' && !st.insideBrackets) = false := by
          rw [hins]
          cases c? with | none => simp | some ch => rcases hc? with rfl | rfl | rfl <;> simp
        have hterm_t : (c? == none || c? == some '/' || c? == some '?' || c? == some '#' ||
            (st.url.isSpecial && c? == some '\\')) = true := by
          cases c? with | none => simp | some ch => rcases hc? with rfl | rfl | rfl <;> simp
        unfold stepHost
        simp only [hcol_f, Bool.false_eq_true, ↓reduceIte, hterm_t]
        rw [show st.url.isSpecial = false from hnonspec]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hparser]
        simp [st2, herr]
      cases hs : suf with
      | nil => rw [List.append_nil, getElem?_length_none]; exact hstep_c none trivial
      | cons ch _ => rw [getElem?_append_cons]; rw [hs] at hsuf; exact hstep_c (some ch) hsuf
    rw [parserLoop_reconsume hstep]
    cases hurl : st.url
    simp only [hurl] at hport
    subst hport
    simp [st2, hins, hptr, evalOpaqueHostAndPort, hurl]
  | hostOnly hd =>
    obtain ⟨hsafe, hfold⟩ := safeHostScanChars_of_validOpaqueHostOrIPv6 hd
    rw [host_scan_sound hpStr.toList false hsafe pref suf st hst herr hptr "" hbuf hins, hfold]
    let pref1 := pref ++ hpStr.toList
    let st1 : ParserMachineState :=
      { st with ptr := pref1.length, buffer := "" ++ String.ofList hpStr.toList, insideBrackets := false }
    have hst1_buf : st1.buffer = hpStr := by simp [st1]
    have hparser : hostParserCore u true st1.buffer true =
        .ok (evalOpaqueHostOrIPv6 hd, []) := by
      rw [hst1_buf]
      exact hostParser_patched_opaqueOrIPv6_sound u hd
    let st2 : ParserMachineState :=
      { st1 with
          url := { st.url with host := some (evalOpaqueHostOrIPv6 hd) }
          buffer := ""
          state := .pathStart }
    have hstep : parserStep u q true (pref1 ++ suf) base st1 = (st2, .reconsume) := by
      unfold parserStep
      have hsts : st1.state = .host := hst
      rw [hsts]
      have hstep_c : ∀ c?, (match c? with | none => True | some ch => ch = '/' ∨ ch = '?' ∨ ch = '#') →
          stepHost u true c? st1 = (st2, .reconsume) := by
        intro c? hc?
        have hcol_f : (c? == some ':' && !st1.insideBrackets) = false := by
          cases c? with | none => simp | some ch => rcases hc? with rfl | rfl | rfl <;> simp
        have hterm_t : (c? == none || c? == some '/' || c? == some '?' || c? == some '#' ||
            (st1.url.isSpecial && c? == some '\\')) = true := by
          cases c? with | none => simp | some ch => rcases hc? with rfl | rfl | rfl <;> simp
        unfold stepHost
        simp only [hcol_f, Bool.false_eq_true, ↓reduceIte, hterm_t]
        rw [show st1.url.isSpecial = false from hnonspec]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hparser]
        simp [st2, st1, herr]
      cases hs : suf with
      | nil => rw [List.append_nil, show st1.ptr = pref1.length from rfl, getElem?_length_none]; exact hstep_c none trivial
      | cons ch _ => rw [getElem?_append_cons]; rw [hs] at hsuf; exact hstep_c (some ch) hsuf
    rw [parserLoop_reconsume hstep]
    cases hurl : st.url
    simp only [hurl] at hport
    subst hport
    simp [st2, st1, pref1, evalOpaqueHostAndPort, List.length_append, List.append_assoc, hurl]
  | @hostPort _ h p hs hd hp =>
    have hsl : hpStr.toList = h.toList ++ ':' :: p.toList := by
      simpa [String.toList_append, show (":" : String).toList = [':'] from rfl] using
        congrArg String.toList hs
    rw [hsl, ← List.append_assoc]
    have hcat : (pref ++ h.toList ++ ':' :: p.toList) ++ suf =
        (pref ++ h.toList) ++ (':' :: p.toList ++ suf) := by
      simp [List.append_assoc]
    rw [hcat]
    obtain ⟨hsafe, hfold⟩ := safeHostScanChars_of_validOpaqueHostOrIPv6 hd
    rw [host_scan_sound h.toList false hsafe pref (':' :: p.toList ++ suf) st hst herr hptr "" hbuf hins, hfold]
    let pref1 := pref ++ h.toList
    let st1 : ParserMachineState :=
      { st with ptr := pref1.length, buffer := "" ++ String.ofList h.toList, insideBrackets := false }
    have hst1_buf : st1.buffer = h := by simp [st1]
    have hne_h : (st1.buffer == "") = false := by
      simp [hst1_buf, (validOpaqueHostOrIPv6_props hd).1]
    have hparser : hostParserCore u true st1.buffer true =
        .ok (evalOpaqueHostOrIPv6 hd, []) := by
      rw [hst1_buf]
      exact hostParser_patched_opaqueOrIPv6_sound u hd
    let st2 : ParserMachineState :=
      { st1 with
          url := { st.url with host := some (evalOpaqueHostOrIPv6 hd) }
          buffer := ""
          state := .port }
    have hstep : parserStep u q true (pref1 ++ ':' :: (p.toList ++ suf)) base st1 =
        (st2, .advance) := by
      unfold parserStep
      have hsts : st1.state = .host := hst
      rw [hsts, getElem?_append_cons]
      unfold stepHost
      simp only [beq_self_eq_true, Bool.true_and, Bool.not_false, st1, ↓reduceIte]
      have hne_h' : ("" ++ String.ofList h.toList == "") = false := by simpa [st1] using hne_h
      have hparser' : hostParserCore u true ("" ++ String.ofList h.toList) true =
          .ok (evalOpaqueHostOrIPv6 hd, []) := by simpa [st1] using hparser
      simp only [hne_h', Bool.false_eq_true, ↓reduceIte]
      rw [show (!st.url.isSpecial) = true by simp [hnonspec], hparser']
      simp [st2, st1, herr]
    rw [List.cons_append]
    rw [parserLoop_advance_lt hstep (append_length_lt_cons _ _ _)]
    rw [singleton_append_eq]
    have hflat_p : (pref1 ++ [':']) ++ (p.toList ++ suf) = ((pref1 ++ [':']) ++ p.toList) ++ suf := by
      simp [List.append_assoc]
    rw [hflat_p]
    rw [port_to_pathStart_sound hp (pref1 ++ [':']) suf { st2 with ptr := st1.ptr + 1 }
      rfl herr (by simp [st1]) rfl hport hsuf]
    simp [st2, st1, pref1, evalOpaqueHostAndPort, List.length_append]

private theorem host_scan_complete_aux {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (n : Nat) (cs : List Char) (st : ParserMachineState) (res : URLRecord)
    (hle : st.ptr ≤ cs.length) (hn : cs.length - st.ptr = n)
    (hst : st.state = .host) (acc : String) (hbuf : st.buffer = acc)
    (ins : Bool) (hins : st.insideBrackets = ins)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (ds : List Char) (st' : ParserMachineState),
      st'.state = .host ∧ st'.errs = [] ∧ st'.url = st.url ∧
      st'.buffer = acc ++ String.ofList ds ∧
      st'.insideBrackets = ds.foldl updateInsideBrackets ins ∧
      st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = ds ++ cs.drop st'.ptr ∧
      st'.ptr ≤ cs.length ∧
      parserLoop u q true cs base st' = .ok (res, []) ∧
      (match cs.drop st'.ptr with
       | [] => True
       | c :: _ => (c = ':' ∧ st'.insideBrackets = false) ∨
           c = '/' ∨ c = '?' ∨ c = '#' ∨ (st'.url.isSpecial = true ∧ c = '\\')) := by
  refine Nat.strongRecOn (motive := fun k =>
      ∀ (st : ParserMachineState), st.ptr ≤ cs.length → cs.length - st.ptr = k →
      st.state = .host → ∀ acc, st.buffer = acc → ∀ ins, st.insideBrackets = ins →
      parserLoop u q true cs base st = .ok (res, []) →
      ∃ (ds : List Char) (st' : ParserMachineState),
        st'.state = .host ∧ st'.errs = [] ∧ st'.url = st.url ∧
        st'.buffer = acc ++ String.ofList ds ∧
        st'.insideBrackets = ds.foldl updateInsideBrackets ins ∧
        st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = ds ++ cs.drop st'.ptr ∧
        st'.ptr ≤ cs.length ∧
        parserLoop u q true cs base st' = .ok (res, []) ∧
        (match cs.drop st'.ptr with
         | [] => True
         | c :: _ => (c = ':' ∧ st'.insideBrackets = false) ∨
             c = '/' ∨ c = '?' ∨ c = '#' ∨ (st'.url.isSpecial = true ∧ c = '\\')))
    n (fun k ih st hle hn hst acc hbuf ins hins hloop => ?_)
    st hle hn hst acc hbuf ins hins hloop
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  have herr0 : st.errs = [] := errs_nil_of_loop_ok hloop
  cases hdrop : cs.drop st.ptr with
  | nil =>
    exact ⟨[], st, hst, herr0, rfl, by rw [hbuf, String.ofList_nil, String.append_empty],
      by simp [hins], Nat.le_refl _, by simp [hdrop], hle, hloop, by simp [hdrop]⟩
  | cons ch rem =>
    have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hstop : (ch = ':' ∧ st.insideBrackets = false) ∨
        ch = '/' ∨ ch = '?' ∨ ch = '#' ∨ (st.url.isSpecial = true ∧ ch = '\\')
    · exact ⟨[], st, hst, herr0, rfl, by rw [hbuf, String.ofList_nil, String.append_empty],
        by simp [hins], Nat.le_refl _, by simp [hdrop], hle, hloop, by simp [hdrop, hstop]⟩
    · have hcol_f : (some ch == some ':' && !ins) = false := by
        cases hb : ins <;> simp
        intro hc; exact hstop (Or.inl ⟨hc, hins.trans hb⟩)
      have hnsl : ch ≠ '/' := fun h => hstop (Or.inr (Or.inl h))
      have hnqm : ch ≠ '?' := fun h => hstop (Or.inr (Or.inr (Or.inl h)))
      have hnhh : ch ≠ '#' := fun h => hstop (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hterm_f : (some ch == none || some ch == some '/' || some ch == some '?' ||
          some ch == some '#' || (st.url.isSpecial && some ch == some '\\')) = false := by
        cases hs : st.url.isSpecial <;> simp [beq_false_of_ne hnsl,
          beq_false_of_ne hnqm, beq_false_of_ne hnhh]
        intro hc; exact hstop (Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, hc⟩))))
      let stStep : ParserMachineState :=
        { st with
            buffer := st.buffer ++ String.singleton ch
            insideBrackets := updateInsideBrackets ins ch }
      have hstep : parserStep u q true cs base st = (stStep, .advance) := by
        unfold parserStep
        rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        simp only [stepHost, hins, hcol_f, Bool.false_eq_true, ↓reduceIte, hterm_f]
        rfl
      rw [parserLoop_advance_lt hstep hlt] at hloop
      let st1 : ParserMachineState := { stStep with ptr := st.ptr + 1 }
      have hhle1 : st1.ptr ≤ cs.length := hlt
      have hlt_k : cs.length - st1.ptr < k := by simp [st1, ← hn]; omega
      have hbuf1 : st1.buffer = acc ++ String.singleton ch := by simp [st1, stStep, hbuf]
      obtain ⟨ds_tl, st', hst', herr', hurl', hbuf', hins', hle1, hdrop1, hle', hloop', hstop'⟩ :=
        ih (cs.length - st1.ptr) hlt_k st1 hhle1 rfl hst (acc ++ String.singleton ch) hbuf1
          (updateInsideBrackets ins ch) rfl hloop
      have hdrop_eq : cs.drop st1.ptr = rem := by
        have hp1 : st1.ptr = st.ptr + 1 := rfl
        rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
      have hstr_eq : String.ofList (ch :: ds_tl) = String.singleton ch ++ String.ofList ds_tl := by
        apply String.toList_inj.mp
        simp [String.toList_ofList, String.toList_singleton]
      refine ⟨ch :: ds_tl, st', hst', herr', hurl', ?_, ?_, ?_, ?_, hle', hloop', hstop'⟩
      · rw [hbuf', hstr_eq, String.append_assoc]
      · simpa [List.foldl_cons] using hins'
      · simp [st1] at hle1; omega
      · rw [hdrop_eq.symm.trans hdrop1]; rfl

private theorem host_special_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .host) (hbuf : st.buffer = "")
    (hins : st.insideBrackets = false) (hspec : st.url.isSpecial = true)
    (hport : st.url.port = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (hpStr : String) (st' : ParserMachineState),
      Nonempty (ValidHostAndPort u hpStr) ∧
      st'.state = .pathStart ∧ st'.errs = [] ∧ st'.buffer = "" ∧
      (∀ d : ValidHostAndPort u hpStr,
        st'.url = { st.url with
          host := some (evalHostAndPort st.url.scheme d).1
          port := (evalHostAndPort st.url.scheme d).2 }) ∧
      st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = hpStr.toList ++ cs.drop st'.ptr ∧
      st'.ptr ≤ cs.length ∧
      parserLoop u q true cs base st' = .ok (res, []) ∧
      (match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') := by
  obtain ⟨ds, st1, hst1, herr1, hurl1, hbuf1, hins1, hle1, hdrop1, hle_st1, hloop1, hstop1⟩ :=
    host_scan_complete_aux (cs.length - st.ptr) cs st res hle rfl hst "" hbuf false hins hloop
  let hStr := String.ofList ds
  have hbuf1_eq : st1.buffer = hStr := by simpa [hStr] using hbuf1
  have hspec1 : st1.url.isSpecial = true := by rw [hurl1, hspec]
  have hport1 : st1.url.port = none := by rw [hurl1, hport]
  have host_term_branch : ∀ c? : Option Char,
      (match c? with | none => cs.drop st1.ptr = [] | some ch => ∃ rem, cs.drop st1.ptr = ch :: rem ∧ (ch = '/' ∨ ch = '?' ∨ ch = '#' ∨ ch = '\\')) →
      parserStep u q true cs base st1 = stepHost u true c? st1 →
      ∃ (hpStr : String) (st' : ParserMachineState),
        Nonempty (ValidHostAndPort u hpStr) ∧
        st'.state = .pathStart ∧ st'.errs = [] ∧ st'.buffer = "" ∧
        (∀ d : ValidHostAndPort u hpStr,
          st'.url = { st.url with
            host := some (evalHostAndPort st.url.scheme d).1
            port := (evalHostAndPort st.url.scheme d).2 }) ∧
        st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = hpStr.toList ++ cs.drop st'.ptr ∧
        st'.ptr ≤ cs.length ∧
        parserLoop u q true cs base st' = .ok (res, []) ∧
        (match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') := by
    intro c? hc? hstep_eq
    have hc_ok : match c? with | none => True | some ch => ch = '/' ∨ ch = '?' ∨ ch = '#' ∨ ch = '\\' := by
      cases c? with | none => trivial | some _ => rcases hc? with ⟨_, _, hch⟩; exact hch
    have hcol_f : (c? == some ':' && !st1.insideBrackets) = false := by
      cases c? with | none => simp | some ch => rcases hc_ok with rfl | rfl | rfl | rfl <;> simp
    have hterm_t : (c? == none || c? == some '/' || c? == some '?' || c? == some '#' ||
        (st1.url.isSpecial && c? == some '\\')) = true := by
      cases c? with | none => simp | some ch => rcases hc_ok with rfl | rfl | rfl | rfl <;> simp [hspec1]
    unfold stepHost at hstep_eq
    simp only [hcol_f, Bool.false_eq_true, ↓reduceIte, hterm_t] at hstep_eq
    by_cases hbe : st1.buffer = ""
    · have hcond : (st1.url.isSpecial && st1.buffer == "") = true := by simp [hspec1, hbe]
      simp only [hcond, ↓reduceIte] at hstep_eq
      rw [parserLoop_fail hstep_eq] at hloop1; contradiction
    · have hcond : (st1.url.isSpecial && st1.buffer == "") = false := by simp [hbe]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep_eq
      cases hpc : hostParserCore u true st1.buffer (!st1.url.isSpecial) with
      | error e => rw [hpc] at hstep_eq; rw [parserLoop_fail hstep_eq] at hloop1; contradiction
      | ok pair =>
        rcases pair with ⟨h, hErrs⟩
        rw [hpc] at hstep_eq
        dsimp only at hstep_eq
        let st2 : ParserMachineState :=
          { st1 with url := { st1.url with host := some h }, buffer := "", state := .pathStart, errs := st1.errs ++ hErrs }
        have hstep2 : parserStep u q true cs base st1 = (st2, .reconsume) := hstep_eq
        obtain ⟨_, herr_nil⟩ := step_errs_nil_of_loop_ok hstep2 hloop1
        have he_nil : hErrs = [] := (List.append_eq_nil_iff.mp herr_nil).2
        subst he_nil
        have hsp_f : (!st1.url.isSpecial) = false := by simp [hspec1]
        rw [hsp_f, hbuf1_eq] at hpc
        obtain ⟨hd, rfl⟩ := hostParser_patched_complete hpc
        rw [parserLoop_reconsume hstep2] at hloop1
        let st' : ParserMachineState := { st2 with ptr := st1.ptr }
        have hspec' : st'.url.isSpecial = true := by simpa [st', st2, URLRecord.isSpecial] using hspec1
        have hdrop_ok : match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
          cases c? with
          | none => rw [hc?]; trivial
          | some ch =>
            rcases hc? with ⟨rem, hdp, hch⟩
            have hdp' : cs.drop st'.ptr = ch :: rem := hdp
            rw [hdp']
            rcases hch with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exfalso
              have hnb := pathStart_head_ok (st := st') rfl hspec' hle_st1 hloop1
              rw [hdp'] at hnb
              exact hnb rfl
        let dw : ValidHostAndPort u hStr := .hostOnly hd
        refine ⟨hStr, st', ⟨dw⟩, rfl, by simp [st', st2, herr1], rfl, ?_, hle1, ?_, hle_st1, hloop1, hdrop_ok⟩
        · intro d'
          rw [ValidHostAndPort.unambiguous d' dw]
          simp [st', st2, hurl1, hport, evalHostAndPort, dw]
        · rw [hdrop1]; simp [st', hStr]
  obtain ⟨pref1, hpref1_len, hcs1_eq⟩ := slice_decompose hle_st1
  cases hdrop1' : cs.drop st1.ptr with
  | nil =>
    have hptr_eq : st1.ptr = cs.length := by
      have hlen := congrArg List.length hcs1_eq
      rw [hdrop1'] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    have hstep : parserStep u q true cs base st1 = stepHost u true none st1 := by
      unfold parserStep; rw [hst1, hptr_eq, getElem?_length_none]
    exact host_term_branch none hdrop1' hstep
  | cons ch rem =>
    rw [hdrop1'] at hstop1
    have hcs1_cons : cs = pref1 ++ ch :: rem := by rw [hcs1_eq, hdrop1']
    have hlt1' : st1.ptr < cs.length := by rw [hcs1_cons, ← hpref1_len]; exact append_length_lt_cons _ _ _
    rcases hstop1 with ⟨rfl, hins_f⟩ | rfl | rfl | rfl | ⟨_, rfl⟩
    · have hstep_eq : parserStep u q true cs base st1 = stepHost u true (some ':') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      have hcol_t : (some ':' == some ':' && !st1.insideBrackets) = true := by simp [hins_f]
      unfold stepHost at hstep_eq
      simp only [hcol_t, ↓reduceIte] at hstep_eq
      by_cases hbe : st1.buffer = ""
      · have hbt : (st1.buffer == "") = true := by simp [hbe]
        simp only [hbt, ↓reduceIte] at hstep_eq
        rw [parserLoop_fail hstep_eq] at hloop1; contradiction
      · have hbf : (st1.buffer == "") = false := by simp [hbe]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hstep_eq
        cases hpc : hostParserCore u true st1.buffer (!st1.url.isSpecial) with
        | error _ => rw [hpc] at hstep_eq; rw [parserLoop_fail hstep_eq] at hloop1; contradiction
        | ok pair =>
          rcases pair with ⟨h, hErrs⟩
          rw [hpc] at hstep_eq
          dsimp only at hstep_eq
          let st2 : ParserMachineState :=
            { st1 with url := { st1.url with host := some h }, buffer := "", state := .port, errs := st1.errs ++ hErrs }
          have hstep2 : parserStep u q true cs base st1 = (st2, .advance) := hstep_eq
          obtain ⟨_, herr_nil⟩ := step_errs_nil_of_loop_ok hstep2 hloop1
          have he_nil : hErrs = [] := (List.append_eq_nil_iff.mp herr_nil).2
          subst he_nil
          have hsp_f : (!st1.url.isSpecial) = false := by simp [hspec1]
          rw [hsp_f, hbuf1_eq] at hpc
          obtain ⟨hd, rfl⟩ := hostParser_patched_complete hpc
          rw [parserLoop_advance_lt hstep2 hlt1'] at hloop1
          let st3 : ParserMachineState := { st2 with ptr := st1.ptr + 1 }
          obtain ⟨pStr, st', ⟨dp⟩, hst', herr', hbuf', hall_p, hle3, hdrop3, hle', hloop', hdrop_ok⟩ :=
            port_complete (Nat.succ_le_of_lt hlt1') rfl rfl (by simp [st2, hport1]) hloop1
          have hdrop3_eq : cs.drop st1.ptr = ':' :: (pStr.toList ++ cs.drop st'.ptr) := by
            have hds : cs.drop st3.ptr = rem := by
              have hp3 : st3.ptr = st1.ptr + 1 := rfl
              rw [hp3, hcs1_cons, ← hpref1_len, drop_succ_append_cons]
            rw [hdrop1', ← hds, hdrop3]
          let full := hStr ++ ":" ++ pStr
          let dw : ValidHostAndPort u full := .hostPort hStr pStr rfl hd dp
          have hle3' : st1.ptr + 1 ≤ st'.ptr := hle3
          refine ⟨full, st', ⟨dw⟩, hst', herr', hbuf', ?_, by omega, ?_, hle', hloop', hdrop_ok⟩
          · intro d'
            rw [ValidHostAndPort.unambiguous d' dw]
            rw [hall_p dp]
            simp [st2, hurl1, evalHostAndPort, dw]
          · rw [hdrop1, hdrop3_eq]
            simp [full, String.toList_append, show (":" : String).toList = [':'] from rfl, List.append_assoc, hStr]
    · have hstep : parserStep u q true cs base st1 = stepHost u true (some '/') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      exact host_term_branch (some '/') ⟨rem, hdrop1', Or.inl rfl⟩ hstep
    · have hstep : parserStep u q true cs base st1 = stepHost u true (some '?') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      exact host_term_branch (some '?') ⟨rem, hdrop1', Or.inr (Or.inl rfl)⟩ hstep
    · have hstep : parserStep u q true cs base st1 = stepHost u true (some '#') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      exact host_term_branch (some '#') ⟨rem, hdrop1', Or.inr (Or.inr (Or.inl rfl))⟩ hstep
    · have hstep : parserStep u q true cs base st1 = stepHost u true (some '\\') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      exact host_term_branch (some '\\') ⟨rem, hdrop1', Or.inr (Or.inr (Or.inr rfl))⟩ hstep

private theorem host_nonSpecial_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .host) (hbuf : st.buffer = "")
    (hins : st.insideBrackets = false) (hnonspec : st.url.isSpecial = false)
    (hport : st.url.port = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (hpStr : String) (st' : ParserMachineState),
      Nonempty (ValidOpaqueHostAndPort hpStr) ∧
      st'.state = .pathStart ∧ st'.errs = [] ∧ st'.buffer = "" ∧
      (∀ d : ValidOpaqueHostAndPort hpStr,
        st'.url = { st.url with
          host := some (evalOpaqueHostAndPort st.url.scheme d).1
          port := (evalOpaqueHostAndPort st.url.scheme d).2 }) ∧
      st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = hpStr.toList ++ cs.drop st'.ptr ∧
      st'.ptr ≤ cs.length ∧
      parserLoop u q true cs base st' = .ok (res, []) ∧
      (match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') := by
  obtain ⟨ds, st1, hst1, herr1, hurl1, hbuf1, hins1, hle1, hdrop1, hle_st1, hloop1, hstop1⟩ :=
    host_scan_complete_aux (cs.length - st.ptr) cs st res hle rfl hst "" hbuf false hins hloop
  let hStr := String.ofList ds
  have hbuf1_eq : st1.buffer = hStr := by simpa [hStr] using hbuf1
  have hnonspec1 : st1.url.isSpecial = false := by rw [hurl1, hnonspec]
  have hport1 : st1.url.port = none := by rw [hurl1, hport]
  have host_term_branch : ∀ c? : Option Char,
      (match c? with | none => cs.drop st1.ptr = [] | some ch => ∃ rem, cs.drop st1.ptr = ch :: rem ∧ (ch = '/' ∨ ch = '?' ∨ ch = '#')) →
      parserStep u q true cs base st1 = stepHost u true c? st1 →
      ∃ (hpStr : String) (st' : ParserMachineState),
        Nonempty (ValidOpaqueHostAndPort hpStr) ∧
        st'.state = .pathStart ∧ st'.errs = [] ∧ st'.buffer = "" ∧
        (∀ d : ValidOpaqueHostAndPort hpStr,
          st'.url = { st.url with
            host := some (evalOpaqueHostAndPort st.url.scheme d).1
            port := (evalOpaqueHostAndPort st.url.scheme d).2 }) ∧
        st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = hpStr.toList ++ cs.drop st'.ptr ∧
        st'.ptr ≤ cs.length ∧
        parserLoop u q true cs base st' = .ok (res, []) ∧
        (match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') := by
    intro c? hc? hstep_eq
    have hc_ok : match c? with | none => True | some ch => ch = '/' ∨ ch = '?' ∨ ch = '#' := by
      cases c? with | none => trivial | some _ => rcases hc? with ⟨_, _, hch⟩; exact hch
    have hcol_f : (c? == some ':' && !st1.insideBrackets) = false := by
      cases c? with | none => simp | some ch => rcases hc_ok with rfl | rfl | rfl <;> simp
    have hterm_t : (c? == none || c? == some '/' || c? == some '?' || c? == some '#' ||
        (st1.url.isSpecial && c? == some '\\')) = true := by
      cases c? with | none => simp | some ch => rcases hc_ok with rfl | rfl | rfl <;> simp
    have hcond_f : (st1.url.isSpecial && st1.buffer == "") = false := by simp [hnonspec1]
    unfold stepHost at hstep_eq
    simp only [hcol_f, Bool.false_eq_true, ↓reduceIte, hterm_t, hcond_f] at hstep_eq
    cases hpc : hostParserCore u true st1.buffer (!st1.url.isSpecial) with
    | error e => rw [hpc] at hstep_eq; rw [parserLoop_fail hstep_eq] at hloop1; contradiction
    | ok pair =>
      rcases pair with ⟨h, hErrs⟩
      rw [hpc] at hstep_eq
      dsimp only at hstep_eq
      let st2 : ParserMachineState :=
        { st1 with url := { st1.url with host := some h }, buffer := "", state := .pathStart, errs := st1.errs ++ hErrs }
      have hstep2 : parserStep u q true cs base st1 = (st2, .reconsume) := hstep_eq
      obtain ⟨_, herr_nil⟩ := step_errs_nil_of_loop_ok hstep2 hloop1
      have he_nil : hErrs = [] := (List.append_eq_nil_iff.mp herr_nil).2
      subst he_nil
      have hsp_t : (!st1.url.isSpecial) = true := by simp [hnonspec1]
      rw [hsp_t, hbuf1_eq] at hpc
      rw [parserLoop_reconsume hstep2] at hloop1
      let st' : ParserMachineState := { st2 with ptr := st1.ptr }
      have hdrop_ok : match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
        cases c? with
        | none => rw [hc?]; trivial
        | some ch => rcases hc? with ⟨rem, hdp, hch⟩; have hdp' : cs.drop st'.ptr = ch :: rem := hdp; rw [hdp']; exact hch
      by_cases hbe : hStr = ""
      · have hpe : hostParserCore u true "" true = .ok (.empty, []) := hostParser_patched_opaque_empty u
        rw [hbe, hpe] at hpc
        simp only [Except.ok.injEq, Prod.mk.injEq] at hpc
        have hh : h = .empty := hpc.1.symm
        subst hh
        let dw : ValidOpaqueHostAndPort "" := .empty
        refine ⟨"", st', ⟨dw⟩, rfl, by simp [st', st2, herr1], rfl, ?_, hle1, ?_, hle_st1, hloop1, hdrop_ok⟩
        · intro d'
          rw [ValidOpaqueHostAndPort.unambiguous d' dw]
          simp [st', st2, hurl1, hport, evalOpaqueHostAndPort, dw]
        · rw [hdrop1]; simp [st', show ds = [] from by simpa [hStr] using congrArg String.toList hbe]
      · have hor := hostParser_patched_opaque_or_ipv6_complete hbe hpc
        have hex : ∃ hd : ValidOpaqueHostOrIPv6 hStr, evalOpaqueHostOrIPv6 hd = h := by
          rcases hor with ⟨inner, hv6, hs6, rfl⟩ | ⟨dop, rfl⟩
          · exact ⟨.ipv6 inner hs6 hv6, rfl⟩
          · exact ⟨.opaque dop, rfl⟩
        rcases hex with ⟨hd, rfl⟩
        let dw : ValidOpaqueHostAndPort hStr := .hostOnly hd
        refine ⟨hStr, st', ⟨dw⟩, rfl, by simp [st', st2, herr1], rfl, ?_, hle1, ?_, hle_st1, hloop1, hdrop_ok⟩
        · intro d'
          rw [ValidOpaqueHostAndPort.unambiguous d' dw]
          simp [st', st2, hurl1, hport, evalOpaqueHostAndPort, dw]
        · rw [hdrop1]; simp [st', hStr]
  obtain ⟨pref1, hpref1_len, hcs1_eq⟩ := slice_decompose hle_st1
  cases hdrop1' : cs.drop st1.ptr with
  | nil =>
    have hptr_eq : st1.ptr = cs.length := by
      have hlen := congrArg List.length hcs1_eq
      rw [hdrop1'] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    have hstep : parserStep u q true cs base st1 = stepHost u true none st1 := by
      unfold parserStep; rw [hst1, hptr_eq, getElem?_length_none]
    exact host_term_branch none hdrop1' hstep
  | cons ch rem =>
    rw [hdrop1'] at hstop1
    have hcs1_cons : cs = pref1 ++ ch :: rem := by rw [hcs1_eq, hdrop1']
    have hlt1' : st1.ptr < cs.length := by rw [hcs1_cons, ← hpref1_len]; exact append_length_lt_cons _ _ _
    rcases hstop1 with ⟨rfl, hins_f⟩ | rfl | rfl | rfl | ⟨hs_t, _⟩
    · have hstep_eq : parserStep u q true cs base st1 = stepHost u true (some ':') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      have hcol_t : (some ':' == some ':' && !st1.insideBrackets) = true := by simp [hins_f]
      unfold stepHost at hstep_eq
      simp only [hcol_t, ↓reduceIte] at hstep_eq
      by_cases hbe : st1.buffer = ""
      · have hbt : (st1.buffer == "") = true := by simp [hbe]
        simp only [hbt, ↓reduceIte] at hstep_eq
        rw [parserLoop_fail hstep_eq] at hloop1; contradiction
      · have hbf : (st1.buffer == "") = false := by simp [hbe]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hstep_eq
        cases hpc : hostParserCore u true st1.buffer (!st1.url.isSpecial) with
        | error _ => rw [hpc] at hstep_eq; rw [parserLoop_fail hstep_eq] at hloop1; contradiction
        | ok pair =>
          rcases pair with ⟨h, hErrs⟩
          rw [hpc] at hstep_eq
          dsimp only at hstep_eq
          let st2 : ParserMachineState :=
            { st1 with url := { st1.url with host := some h }, buffer := "", state := .port, errs := st1.errs ++ hErrs }
          have hstep2 : parserStep u q true cs base st1 = (st2, .advance) := hstep_eq
          obtain ⟨_, herr_nil⟩ := step_errs_nil_of_loop_ok hstep2 hloop1
          have he_nil : hErrs = [] := (List.append_eq_nil_iff.mp herr_nil).2
          subst he_nil
          have hsp_t : (!st1.url.isSpecial) = true := by simp [hnonspec1]
          rw [hsp_t, hbuf1_eq] at hpc
          have hne_s : hStr ≠ "" := by simpa [hbuf1_eq] using hbe
          have hor := hostParser_patched_opaque_or_ipv6_complete hne_s hpc
          have hex : ∃ hd : ValidOpaqueHostOrIPv6 hStr, evalOpaqueHostOrIPv6 hd = h := by
            rcases hor with ⟨inner, hv6, hs6, rfl⟩ | ⟨dop, rfl⟩
            · exact ⟨.ipv6 inner hs6 hv6, rfl⟩
            · exact ⟨.opaque dop, rfl⟩
          rcases hex with ⟨hd, rfl⟩
          rw [parserLoop_advance_lt hstep2 hlt1'] at hloop1
          let st3 : ParserMachineState := { st2 with ptr := st1.ptr + 1 }
          obtain ⟨pStr, st', ⟨dp⟩, hst', herr', hbuf', hall_p, hle3, hdrop3, hle', hloop', hdrop_ok⟩ :=
            port_complete (Nat.succ_le_of_lt hlt1') rfl rfl (by simp [st2, hport1]) hloop1
          have hdrop3_eq : cs.drop st1.ptr = ':' :: (pStr.toList ++ cs.drop st'.ptr) := by
            have hds : cs.drop st3.ptr = rem := by
              have hp3 : st3.ptr = st1.ptr + 1 := rfl
              rw [hp3, hcs1_cons, ← hpref1_len, drop_succ_append_cons]
            rw [hdrop1', ← hds, hdrop3]
          let full := hStr ++ ":" ++ pStr
          let dw : ValidOpaqueHostAndPort full := .hostPort hStr pStr rfl hd dp
          have hle3' : st1.ptr + 1 ≤ st'.ptr := hle3
          refine ⟨full, st', ⟨dw⟩, hst', herr', hbuf', ?_, by omega, ?_, hle', hloop', hdrop_ok⟩
          · intro d'
            rw [ValidOpaqueHostAndPort.unambiguous d' dw]
            rw [hall_p dp]
            simp [st2, hurl1, evalOpaqueHostAndPort, dw]
          · rw [hdrop1, hdrop3_eq]
            simp [full, String.toList_append, show (":" : String).toList = [':'] from rfl, List.append_assoc, hStr]
    · have hstep : parserStep u q true cs base st1 = stepHost u true (some '/') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      exact host_term_branch (some '/') ⟨rem, hdrop1', Or.inl rfl⟩ hstep
    · have hstep : parserStep u q true cs base st1 = stepHost u true (some '?') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      exact host_term_branch (some '?') ⟨rem, hdrop1', Or.inr (Or.inl rfl)⟩ hstep
    · have hstep : parserStep u q true cs base st1 = stepHost u true (some '#') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      exact host_term_branch (some '#') ⟨rem, hdrop1', Or.inr (Or.inr rfl)⟩ hstep
    · rw [hnonspec1] at hs_t; contradiction

/-! ## Authority State (`stepAuthority`) -/

private theorem authority_scan_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (ds : List Char)
    (hsafe : ∀ c ∈ ds, c ≠ '@' ∧ c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\')
    (pref suf : List Char) (st : ParserMachineState)
    (hst : st.state = .authority) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (acc : String) (hbuf : st.buffer = acc) :
    parserLoop u q true ((pref ++ ds) ++ suf) base st =
      parserLoop u q true ((pref ++ ds) ++ suf) base
        { st with ptr := (pref ++ ds).length, buffer := acc ++ String.ofList ds } := by
  induction ds generalizing pref st acc with
  | nil =>
    rw [List.append_nil, String.ofList_nil, String.append_empty, ← hptr, ← hbuf]
  | @cons c ds' ih =>
    have hc := hsafe c (List.Mem.head _)
    have hsafe' : ∀ x ∈ ds', x ≠ '@' ∧ x ≠ '/' ∧ x ≠ '?' ∧ x ≠ '#' ∧ x ≠ '\\' :=
      fun x hx => hsafe x (List.Mem.tail _ hx)
    have hflat : (pref ++ c :: ds') ++ suf = pref ++ c :: (ds' ++ suf) := by
      simp [List.append_assoc]
    have hnat : (some c == some '@') = false := optChar_beq_false hc.1
    have hcond : (some c == none || some c == some '/' || some c == some '?' ||
        some c == some '#' || (st.url.isSpecial && some c == some '\\')) = false := by
      cases st.url.isSpecial <;> simp [beq_false_of_ne hc.2.1, beq_false_of_ne hc.2.2.1,
        beq_false_of_ne hc.2.2.2.1, beq_false_of_ne hc.2.2.2.2]
    let st' : ParserMachineState := { st with buffer := st.buffer ++ String.singleton c }
    have hstep : parserStep u q true ((pref ++ c :: ds') ++ suf) base st = (st', .advance) := by
      unfold parserStep
      rw [hst, hflat, hptr, getElem?_append_cons]
      unfold stepAuthority
      simp only [hnat, hcond, Bool.false_eq_true, ↓reduceIte]
      simp [st']
    rw [parserLoop_advance_lt hstep (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
    have hflat_rec : ((pref ++ [c]) ++ ds') ++ suf = (pref ++ c :: ds') ++ suf := by
      simp [List.append_assoc]
    have hbuf' : st'.buffer = acc ++ String.singleton c := by simp [st', hbuf]
    have ih_res := ih hsafe' (pref ++ [c]) { st' with ptr := st.ptr + 1 } hst herr (by simp [hptr])
      (acc ++ String.singleton c) hbuf'
    rw [hflat_rec] at ih_res
    rw [ih_res]
    have hstr_eq : String.ofList (c :: ds') = String.singleton c ++ String.ofList ds' := by
      apply String.toList_inj.mp
      simp [String.toList_ofList, String.toList_singleton]
    rw [hstr_eq, String.append_assoc]
    simp [st', List.length_append]

private theorem authority_to_host_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (ds : List Char)
    (hsafe : ∀ c ∈ ds, c ≠ '@' ∧ c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\')
    (pref suf : List Char) (st : ParserMachineState)
    (hst : st.state = .authority) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "") (hat : st.atSignSeen = false)
    (hsuf : match suf with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') :
    parserLoop u q true ((pref ++ ds) ++ suf) base st =
      parserLoop u q true ((pref ++ ds) ++ suf) base { st with buffer := "", state := .host } := by
  rw [authority_scan_sound ds hsafe pref suf st hst herr hptr "" hbuf]
  let pref1 := pref ++ ds
  let st1 : ParserMachineState :=
    { st with ptr := pref1.length, buffer := "" ++ String.ofList ds }
  have hlen_buf : st1.buffer.toList.length = ds.length := by simp [st1]
  let st2 : ParserMachineState := { st1 with buffer := "", state := .host }
  have hstep : parserStep u q true (pref1 ++ suf) base st1 = (st2, .rewind ds.length) := by
    unfold parserStep
    have hsts : st1.state = .authority := hst
    rw [hsts]
    have hterm : ∀ c?, (match c? with | none => True | some ch => ch = '/' ∨ ch = '?' ∨ ch = '#') →
        stepAuthority c? st1 = (st2, .rewind ds.length) := by
      intro c? hc?
      have hnat : (c? == some '@') = false := by
        cases c? with | none => simp | some ch => rcases hc? with rfl | rfl | rfl <;> simp
      have hcond : (c? == none || c? == some '/' || c? == some '?' || c? == some '#' ||
          (st1.url.isSpecial && c? == some '\\')) = true := by
        cases c? with | none => simp | some ch => rcases hc? with rfl | rfl | rfl <;> simp
      unfold stepAuthority
      simp only [hnat, hcond, ↓reduceIte]
      simp [st2, st1, hat]
    cases hs : suf with
    | nil => rw [List.append_nil, show st1.ptr = pref1.length from rfl, getElem?_length_none]; exact hterm none trivial
    | cons ch _ => rw [getElem?_append_cons]; rw [hs] at hsuf; exact hterm (some ch) hsuf
  rw [parserLoop_rewind hstep]
  simp [st2, st1, hptr, pref1, List.append_assoc]

private theorem authority_scan_complete_aux {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (n : Nat) (originPtr : Nat) (cs : List Char) (st : ParserMachineState) (res : URLRecord)
    (hle : st.ptr ≤ cs.length) (hn : cs.length - st.ptr = n)
    (hst : st.state = .authority) (hat : st.atSignSeen = false)
    (acc : List Char) (hbuf : st.buffer = String.ofList acc)
    (hptr : st.ptr = originPtr + acc.length)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    parserLoop u q true cs base { st with ptr := originPtr, buffer := "", state := .host } = .ok (res, []) := by
  refine Nat.strongRecOn (motive := fun k =>
      ∀ (st : ParserMachineState), st.ptr ≤ cs.length → cs.length - st.ptr = k →
      st.state = .authority → st.atSignSeen = false →
      ∀ acc : List Char, st.buffer = String.ofList acc → st.ptr = originPtr + acc.length →
      parserLoop u q true cs base st = .ok (res, []) →
      parserLoop u q true cs base { st with ptr := originPtr, buffer := "", state := .host } = .ok (res, []))
    n (fun k ih st hle hn hst hat acc hbuf hptr hloop => ?_)
    st hle hn hst hat acc hbuf hptr hloop
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  have hrewind_len : st.buffer.toList.length = acc.length := by simp [hbuf]
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have hlen := congrArg List.length hcs_eq
      rw [hdrop] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    let st2 : ParserMachineState := { st with buffer := "", state := .host }
    have hstep : parserStep u q true cs base st = (st2, .rewind acc.length) := by
      unfold parserStep; rw [hst, hptr_eq, getElem?_length_none]
      simp [st2, stepAuthority, hat, hrewind_len]
    rw [parserLoop_rewind hstep] at hloop
    have hp_eq : st.ptr - acc.length = originPtr := by omega
    simpa [st2, hp_eq] using hloop
  | cons ch rem =>
    have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hatc : ch = '@'
    · subst hatc
      have hstep_full : parserStep u q true cs base st =
          ((stepAuthority (some '@') st).1, (stepAuthority (some '@') st).2) := by
        unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
      obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
      have herr2 : (stepAuthority (some '@') st).1.errs = st.errs ++ [.invalidCredentials] := by
        simp [stepAuthority]
      rw [herr2] at herr1
      simp at herr1
    · by_cases hterm : ch = '/' ∨ ch = '?' ∨ ch = '#' ∨ (st.url.isSpecial = true ∧ ch = '\\')
      · let st2 : ParserMachineState := { st with buffer := "", state := .host }
        have hnat : (some ch == some '@') = false := optChar_beq_false hatc
        have hcond : (some ch == none || some ch == some '/' || some ch == some '?' ||
            some ch == some '#' || (st.url.isSpecial && some ch == some '\\')) = true := by
          rcases hterm with rfl | rfl | rfl | ⟨hs, rfl⟩ <;> simp [*]
        have hstep : parserStep u q true cs base st = (st2, .rewind acc.length) := by
          unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
          unfold stepAuthority
          simp only [hnat, hcond, ↓reduceIte]
          simp [st2, hat, hrewind_len]
        rw [parserLoop_rewind hstep] at hloop
        have hp_eq : st.ptr - acc.length = originPtr := by omega
        simpa [st2, hp_eq] using hloop
      · have hnat : (some ch == some '@') = false := optChar_beq_false hatc
        have hnsl : ch ≠ '/' := fun h => hterm (Or.inl h)
        have hnqm : ch ≠ '?' := fun h => hterm (Or.inr (Or.inl h))
        have hnhh : ch ≠ '#' := fun h => hterm (Or.inr (Or.inr (Or.inl h)))
        have hcond : (some ch == none || some ch == some '/' || some ch == some '?' ||
            some ch == some '#' || (st.url.isSpecial && some ch == some '\\')) = false := by
          cases hs : st.url.isSpecial <;> simp [beq_false_of_ne hnsl,
            beq_false_of_ne hnqm, beq_false_of_ne hnhh]
          intro hc; exact hterm (Or.inr (Or.inr (Or.inr ⟨hs, hc⟩)))
        let stStep : ParserMachineState := { st with buffer := st.buffer ++ String.singleton ch }
        have hstep : parserStep u q true cs base st = (stStep, .advance) := by
          unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
          unfold stepAuthority
          simp only [hnat, hcond, Bool.false_eq_true, ↓reduceIte]
          simp [stStep]
        rw [parserLoop_advance_lt hstep hlt] at hloop
        let st1 : ParserMachineState := { stStep with ptr := st.ptr + 1 }
        have hhle1 : st1.ptr ≤ cs.length := hlt
        have hlt_k : cs.length - st1.ptr < k := by simp [st1, ← hn]; omega
        have hbuf1 : st1.buffer = String.ofList (acc ++ [ch]) := by
          simp only [st1, stStep, hbuf]
          apply String.toList_inj.mp
          simp [String.toList_ofList]
        have hp1 : st1.ptr = originPtr + (acc ++ [ch]).length := by
          simp only [st1, List.length_append, List.length_singleton]; omega
        have hsub := ih (cs.length - st1.ptr) hlt_k st1 hhle1 rfl hst hat (acc ++ [ch]) hbuf1 hp1 hloop
        simpa [st1, stStep] using hsub

private theorem authority_to_host_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .authority)
    (hbuf : st.buffer = "") (hat : st.atSignSeen = false)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    parserLoop u q true cs base { st with state := .host } = .ok (res, []) := by
  have hsub := authority_scan_complete_aux (cs.length - st.ptr) st.ptr cs st res
    hle rfl hst hat [] hbuf rfl hloop
  simpa [hbuf] using hsub

/-! ## File-Host State (`stepFileHost`) -/

private theorem validHostDerivation_not_windowsDriveLetter {u : UTS46} {h : String}
    (d : ValidHostDerivation u h) : isWindowsDriveLetter h = false := by
  cases hwd : isWindowsDriveLetter h with
  | false => rfl
  | true =>
    exfalso
    unfold isWindowsDriveLetter at hwd
    cases hl : h.toList with
    | nil => simp [hl] at hwd
    | cons a rest =>
      cases rest with
      | nil => simp [hl] at hwd
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [hl] at hwd
        | nil =>
          rw [hl] at hwd
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwd
          rcases hwd with ⟨ha, hb⟩
          cases d with
          | domain r hto _ =>
            have hasc : isAsciiString h = true := by
              have ha_a := isAsciiChar_of_isAsciiAlpha ha
              have hb_a : isAsciiChar b = true := by rcases hb with rfl | rfl <;> decide
              simp [isAsciiString, hl, ha_a, hb_a]
            have hr := u.strict_ascii_eq_lower hasc hto
            have hb_low : asciiLowerChar b = b := by rcases hb with rfl | rfl <;> decide
            have hmem : b ∈ r.toList := by
              rw [hr, asciiLowercase, String.toList_ofList, hl]
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
              exact Or.inr hb_low.symm
            have hforb := (u.strict_valid hto).2.2 b hmem
            have hfb_t : isForbiddenDomainCodePoint b = true := by rcases hb with rfl | rfl <;> decide
            rw [hfb_t] at hforb
            contradiction
          | ipv4 hv4 =>
            rcases isValidIPv4String_all_digits_or_dot hv4 b (by rw [hl]; simp) with hd | hdot
            · rcases hb with rfl | rfl <;> exact absurd hd (by decide)
            · rcases hb with rfl | rfl <;> cases hdot
          | ipv6 inner hs _ =>
            have hl2 : h.toList = '[' :: (inner.toList ++ [']']) := by
              rw [hs]
              simp [String.toList_append, show ("[" : String).toList = ['['] from rfl,
                show ("]" : String).toList = [']'] from rfl]
            rw [hl] at hl2
            simp only [List.cons.injEq] at hl2
            exact absurd (hl2.1 ▸ ha) (by decide)

private theorem fileHost_scan_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (ds : List Char) (hsafe : ∀ c ∈ ds, c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#')
    (pref suf : List Char) (st : ParserMachineState)
    (hst : st.state = .fileHost) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (acc : String) (hbuf : st.buffer = acc) :
    parserLoop u q true ((pref ++ ds) ++ suf) base st =
      parserLoop u q true ((pref ++ ds) ++ suf) base
        { st with ptr := (pref ++ ds).length, buffer := acc ++ String.ofList ds } := by
  induction ds generalizing pref st acc with
  | nil =>
    rw [List.append_nil, String.ofList_nil, String.append_empty, ← hptr, ← hbuf]
  | @cons c ds' ih =>
    have hc := hsafe c (List.Mem.head _)
    have hsafe' : ∀ x ∈ ds', x ≠ '/' ∧ x ≠ '\\' ∧ x ≠ '?' ∧ x ≠ '#' :=
      fun x hx => hsafe x (List.Mem.tail _ hx)
    have hflat : (pref ++ c :: ds') ++ suf = pref ++ c :: (ds' ++ suf) := by
      simp [List.append_assoc]
    have hcond : (some c == none || some c == some '/' || some c == some '\\' ||
        some c == some '?' || some c == some '#') = false := by
      simp [beq_false_of_ne hc.1, beq_false_of_ne hc.2.1,
        beq_false_of_ne hc.2.2.1, beq_false_of_ne hc.2.2.2]
    let st' : ParserMachineState := { st with buffer := st.buffer ++ String.singleton c }
    have hstep : parserStep u q true ((pref ++ c :: ds') ++ suf) base st = (st', .advance) := by
      unfold parserStep
      rw [hst, hflat, hptr, getElem?_append_cons]
      unfold stepFileHost
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      simp [st']
    rw [parserLoop_advance_lt hstep (by rw [hflat, hptr]; exact append_length_lt_cons _ _ _)]
    have hflat_rec : ((pref ++ [c]) ++ ds') ++ suf = (pref ++ c :: ds') ++ suf := by
      simp [List.append_assoc]
    have hbuf' : st'.buffer = acc ++ String.singleton c := by simp [st', hbuf]
    have ih_res := ih hsafe' (pref ++ [c]) { st' with ptr := st.ptr + 1 } hst herr (by simp [hptr])
      (acc ++ String.singleton c) hbuf'
    rw [hflat_rec] at ih_res
    rw [ih_res]
    have hstr_eq : String.ofList (c :: ds') = String.singleton c ++ String.ofList ds' := by
      apply String.toList_inj.mp
      simp [String.toList_ofList, String.toList_singleton]
    rw [hstr_eq, String.append_assoc]
    simp [st', List.length_append]

private theorem fileHost_empty_to_pathStart_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (pref suf : List Char) (st : ParserMachineState)
    (hst : st.state = .fileHost) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "")
    (hsuf : match suf with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') :
    parserLoop u q true (pref ++ suf) base st =
      parserLoop u q true (pref ++ suf) base
        { st with url := { st.url with host := some .empty }, buffer := "", state := .pathStart } := by
  have hwd : isWindowsDriveLetter st.buffer = false := by rw [hbuf]; decide
  let st2 : ParserMachineState :=
    { st with url := { st.url with host := some .empty }, buffer := "", state := .pathStart }
  have hstep : parserStep u q true (pref ++ suf) base st = (st2, .reconsume) := by
    unfold parserStep
    rw [hst, hptr]
    have hterm : ∀ c?, (match c? with | none => True | some ch => ch = '/' ∨ ch = '?' ∨ ch = '#') →
        stepFileHost u true c? st = (st2, .reconsume) := by
      intro c? hc?
      have hcond : (c? == none || c? == some '/' || c? == some '\\' ||
          c? == some '?' || c? == some '#') = true := by
        cases c? with | none => simp | some ch => rcases hc? with rfl | rfl | rfl <;> simp
      unfold stepFileHost
      simp only [hcond, ↓reduceIte]
      rw [hwd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hbuf]
      simp [st2, herr]
    cases hs : suf with
    | nil => rw [List.append_nil, getElem?_length_none]; exact hterm none trivial
    | cons ch _ => rw [getElem?_append_cons]; rw [hs] at hsuf; exact hterm (some ch) hsuf
  rw [parserLoop_reconsume hstep]

private theorem fileHost_host_to_pathStart_sound {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {h : String} (hd : ValidHostDerivation u h)
    (pref suf : List Char) (st : ParserMachineState)
    (hst : st.state = .fileHost) (herr : st.errs = []) (hptr : st.ptr = pref.length)
    (hbuf : st.buffer = "")
    (hsuf : match suf with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') :
    parserLoop u q true ((pref ++ h.toList) ++ suf) base st =
      parserLoop u q true ((pref ++ h.toList) ++ suf) base
        { st with
            ptr := (pref ++ h.toList).length
            url := { st.url with host := some (normalizeFileHost (evalHostGrammar hd)) }
            buffer := ""
            state := .pathStart } := by
  have hsafe : ∀ c ∈ h.toList, c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧ c ≠ '#' := by
    have hp := validHostDerivation_props hd
    intro c hc
    exact ⟨fun he => hp.2.1 (he ▸ hc), fun he => hp.2.2.2.2.1 (he ▸ hc),
      fun he => hp.2.2.1 (he ▸ hc), fun he => hp.2.2.2.1 (he ▸ hc)⟩
  rw [fileHost_scan_sound h.toList hsafe pref suf st hst herr hptr "" hbuf]
  let pref1 := pref ++ h.toList
  let st1 : ParserMachineState :=
    { st with ptr := pref1.length, buffer := "" ++ String.ofList h.toList }
  have hst1_buf : st1.buffer = h := by simp [st1]
  have hwd : isWindowsDriveLetter st1.buffer = false := by
    rw [hst1_buf]; exact validHostDerivation_not_windowsDriveLetter hd
  have hne : (st1.buffer == "") = false := by simp [hst1_buf, (validHostDerivation_props hd).1]
  have hparser : hostParserCore u true st1.buffer false = .ok (evalHostGrammar hd, []) := by
    rw [hst1_buf]; exact hostParser_patched_sound hd
  let st2 : ParserMachineState :=
    { st1 with
        url := { st.url with host := some (normalizeFileHost (evalHostGrammar hd)) }
        buffer := ""
        state := .pathStart }
  have hstep : parserStep u q true (pref1 ++ suf) base st1 = (st2, .reconsume) := by
    unfold parserStep
    have hsts : st1.state = .fileHost := hst
    rw [hsts]
    have hterm : ∀ c?, (match c? with | none => True | some ch => ch = '/' ∨ ch = '?' ∨ ch = '#') →
        stepFileHost u true c? st1 = (st2, .reconsume) := by
      intro c? hc?
      have hcond : (c? == none || c? == some '/' || c? == some '\\' ||
          c? == some '?' || c? == some '#') = true := by
        cases c? with | none => simp | some ch => rcases hc? with rfl | rfl | rfl <;> simp
      unfold stepFileHost
      simp only [hcond, ↓reduceIte]
      rw [hwd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hparser]
      simp [st2, st1, herr, normalizeFileHost]
      cases evalHostGrammar hd with
      | domain val => by_cases hv : val = "localhost" <;> simp [hv]
      | ipv4 _ => rfl
      | ipv6 _ => rfl
      | «opaque» _ => rfl
      | empty => rfl
    cases hs : suf with
    | nil => rw [List.append_nil, show st1.ptr = pref1.length from rfl, getElem?_length_none]; exact hterm none trivial
    | cons ch _ => rw [getElem?_append_cons]; rw [hs] at hsuf; exact hterm (some ch) hsuf
  rw [parserLoop_reconsume hstep]

private theorem fileHost_scan_complete_aux {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (n : Nat) (cs : List Char) (st : ParserMachineState) (res : URLRecord)
    (hle : st.ptr ≤ cs.length) (hn : cs.length - st.ptr = n)
    (hst : st.state = .fileHost) (acc : String) (hbuf : st.buffer = acc)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (ds : List Char) (st' : ParserMachineState),
      st'.state = .fileHost ∧ st'.errs = [] ∧ st'.url = st.url ∧
      st'.buffer = acc ++ String.ofList ds ∧
      st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = ds ++ cs.drop st'.ptr ∧
      st'.ptr ≤ cs.length ∧
      parserLoop u q true cs base st' = .ok (res, []) ∧
      (match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '\\' ∨ c = '?' ∨ c = '#') := by
  refine Nat.strongRecOn (motive := fun k =>
      ∀ (st : ParserMachineState), st.ptr ≤ cs.length → cs.length - st.ptr = k →
      st.state = .fileHost → ∀ acc, st.buffer = acc →
      parserLoop u q true cs base st = .ok (res, []) →
      ∃ (ds : List Char) (st' : ParserMachineState),
        st'.state = .fileHost ∧ st'.errs = [] ∧ st'.url = st.url ∧
        st'.buffer = acc ++ String.ofList ds ∧
        st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = ds ++ cs.drop st'.ptr ∧
        st'.ptr ≤ cs.length ∧
        parserLoop u q true cs base st' = .ok (res, []) ∧
        (match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '\\' ∨ c = '?' ∨ c = '#'))
    n (fun k ih st hle hn hst acc hbuf hloop => ?_)
    st hle hn hst acc hbuf hloop
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  have herr0 : st.errs = [] := errs_nil_of_loop_ok hloop
  cases hdrop : cs.drop st.ptr with
  | nil =>
    exact ⟨[], st, hst, herr0, rfl, by rw [hbuf, String.ofList_nil, String.append_empty],
      Nat.le_refl _, by simp [hdrop], hle, hloop, by simp [hdrop]⟩
  | cons ch rem =>
    have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hstop : ch = '/' ∨ ch = '\\' ∨ ch = '?' ∨ ch = '#'
    · exact ⟨[], st, hst, herr0, rfl, by rw [hbuf, String.ofList_nil, String.append_empty],
        Nat.le_refl _, by simp [hdrop], hle, hloop, by simp [hdrop, hstop]⟩
    · have hnsl : ch ≠ '/' := fun h => hstop (Or.inl h)
      have hnbs : ch ≠ '\\' := fun h => hstop (Or.inr (Or.inl h))
      have hnqm : ch ≠ '?' := fun h => hstop (Or.inr (Or.inr (Or.inl h)))
      have hnhh : ch ≠ '#' := fun h => hstop (Or.inr (Or.inr (Or.inr h)))
      have hcond : (some ch == none || some ch == some '/' || some ch == some '\\' ||
          some ch == some '?' || some ch == some '#') = false := by
        simp [beq_false_of_ne hnsl, beq_false_of_ne hnbs,
          beq_false_of_ne hnqm, beq_false_of_ne hnhh]
      let stStep : ParserMachineState := { st with buffer := st.buffer ++ String.singleton ch }
      have hstep : parserStep u q true cs base st = (stStep, .advance) := by
        unfold parserStep
        rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        unfold stepFileHost
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        simp [stStep]
      rw [parserLoop_advance_lt hstep hlt] at hloop
      let st1 : ParserMachineState := { stStep with ptr := st.ptr + 1 }
      have hhle1 : st1.ptr ≤ cs.length := hlt
      have hlt_k : cs.length - st1.ptr < k := by simp [st1, ← hn]; omega
      have hbuf1 : st1.buffer = acc ++ String.singleton ch := by simp [st1, stStep, hbuf]
      obtain ⟨ds_tl, st', hst', herr', hurl', hbuf', hle1, hdrop1, hle', hloop', hstop'⟩ :=
        ih (cs.length - st1.ptr) hlt_k st1 hhle1 rfl hst (acc ++ String.singleton ch) hbuf1 hloop
      have hdrop_eq : cs.drop st1.ptr = rem := by
        have hp1 : st1.ptr = st.ptr + 1 := rfl
        rw [hp1, hcs_cons, ← hpref_len, drop_succ_append_cons]
      have hstr_eq : String.ofList (ch :: ds_tl) = String.singleton ch ++ String.ofList ds_tl := by
        apply String.toList_inj.mp
        simp [String.toList_ofList, String.toList_singleton]
      refine ⟨ch :: ds_tl, st', hst', herr', hurl', ?_, ?_, ?_, hle', hloop', hstop'⟩
      · rw [hbuf', hstr_eq, String.append_assoc]
      · simp [st1] at hle1; omega
      · rw [hdrop_eq.symm.trans hdrop1]; rfl

private theorem fileHost_complete {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .fileHost) (hbuf : st.buffer = "")
    (hspec : st.url.isSpecial = true)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (hStr : String) (st' : ParserMachineState),
      ((hStr = "" ∧ st'.url = { st.url with host := some .empty }) ∨
       (Nonempty (ValidHostDerivation u hStr) ∧
         ∀ hd : ValidHostDerivation u hStr, st'.url = { st.url with host := some (normalizeFileHost (evalHostGrammar hd)) })) ∧
      st'.state = .pathStart ∧ st'.errs = [] ∧ st'.buffer = "" ∧
      st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = hStr.toList ++ cs.drop st'.ptr ∧
      st'.ptr ≤ cs.length ∧
      parserLoop u q true cs base st' = .ok (res, []) ∧
      (match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') := by
  obtain ⟨ds, st1, hst1, herr1, hurl1, hbuf1, hle1, hdrop1, hle_st1, hloop1, hstop1⟩ :=
    fileHost_scan_complete_aux (cs.length - st.ptr) cs st res hle rfl hst "" hbuf hloop
  let hStr := String.ofList ds
  have hbuf1_eq : st1.buffer = hStr := by simpa [hStr] using hbuf1
  have hspec1 : st1.url.isSpecial = true := by rw [hurl1, hspec]
  have fileHost_term_branch : ∀ c? : Option Char,
      (match c? with | none => cs.drop st1.ptr = [] | some ch => ∃ rem, cs.drop st1.ptr = ch :: rem ∧ (ch = '/' ∨ ch = '\\' ∨ ch = '?' ∨ ch = '#')) →
      parserStep u q true cs base st1 = stepFileHost u true c? st1 →
      ∃ (hStr : String) (st' : ParserMachineState),
        ((hStr = "" ∧ st'.url = { st.url with host := some .empty }) ∨
         (Nonempty (ValidHostDerivation u hStr) ∧
           ∀ hd : ValidHostDerivation u hStr, st'.url = { st.url with host := some (normalizeFileHost (evalHostGrammar hd)) })) ∧
        st'.state = .pathStart ∧ st'.errs = [] ∧ st'.buffer = "" ∧
        st.ptr ≤ st'.ptr ∧ cs.drop st.ptr = hStr.toList ++ cs.drop st'.ptr ∧
        st'.ptr ≤ cs.length ∧
        parserLoop u q true cs base st' = .ok (res, []) ∧
        (match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#') := by
    intro c? hc? hstep_eq
    have hc_ok : match c? with | none => True | some ch => ch = '/' ∨ ch = '\\' ∨ ch = '?' ∨ ch = '#' := by
      cases c? with | none => trivial | some _ => rcases hc? with ⟨_, _, hch⟩; exact hch
    have hcond : (c? == none || c? == some '/' || c? == some '\\' ||
        c? == some '?' || c? == some '#') = true := by
      cases c? with | none => simp | some ch => rcases hc_ok with rfl | rfl | rfl | rfl <;> simp
    unfold stepFileHost at hstep_eq
    simp only [hcond, ↓reduceIte] at hstep_eq
    by_cases hwd : isWindowsDriveLetter st1.buffer = true
    · simp only [hwd, ↓reduceIte] at hstep_eq
      obtain ⟨_, herr_nil⟩ := step_errs_nil_of_loop_ok hstep_eq hloop1
      simp at herr_nil
    · have hwdf : isWindowsDriveLetter st1.buffer = false := Bool.eq_false_iff.mpr hwd
      simp only [hwdf, Bool.false_eq_true, ↓reduceIte] at hstep_eq
      by_cases hbe : st1.buffer = ""
      · have hbt : (st1.buffer == "") = true := by simp [hbe]
        simp only [hbt, ↓reduceIte] at hstep_eq
        let st2 : ParserMachineState :=
          { st1 with url := { st1.url with host := some .empty }, state := .pathStart }
        rw [parserLoop_reconsume hstep_eq] at hloop1
        let st' : ParserMachineState := { st2 with ptr := st1.ptr }
        have hspec' : st'.url.isSpecial = true := by simpa [st', st2, URLRecord.isSpecial] using hspec1
        have hdrop_ok : match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
          cases c? with
          | none => rw [hc?]; trivial
          | some ch =>
            rcases hc? with ⟨rem, hdp, hch⟩
            have hdp' : cs.drop st'.ptr = ch :: rem := hdp
            rw [hdp']
            rcases hch with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exfalso
              have hnb := pathStart_head_ok (st := st') rfl hspec' hle_st1 hloop1
              rw [hdp'] at hnb; exact hnb rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        have hstr0 : hStr = "" := hbuf1_eq ▸ hbe
        have hbuf' : st'.buffer = "" := by simp [st', st2, hbe]
        refine ⟨"", st', Or.inl ⟨rfl, ?_⟩, rfl, herr1, hbuf', hle1, ?_, hle_st1, hloop1, hdrop_ok⟩
        · simp [st', st2, hurl1]
        · rw [hdrop1]; simp [st', show ds = [] from by simpa [hStr] using congrArg String.toList hstr0]
      · have hbf : (st1.buffer == "") = false := by simp [hbe]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hstep_eq
        cases hpc : hostParserCore u true st1.buffer false with
        | error _ => rw [hpc] at hstep_eq; rw [parserLoop_fail hstep_eq] at hloop1; contradiction
        | ok pair =>
          rcases pair with ⟨h, hErrs⟩
          rw [hpc] at hstep_eq
          dsimp only at hstep_eq
          obtain ⟨_, herr_nil⟩ := step_errs_nil_of_loop_ok hstep_eq hloop1
          have he_nil : hErrs = [] := (List.append_eq_nil_iff.mp herr_nil).2
          subst he_nil
          rw [hbuf1_eq] at hpc
          obtain ⟨hd, rfl⟩ := hostParser_patched_complete hpc
          rw [parserLoop_reconsume hstep_eq] at hloop1
          let h_out :=
            match evalHostGrammar hd with
            | Host.domain "localhost" => Host.empty
            | _ => evalHostGrammar hd
          let st' : ParserMachineState :=
            { st1 with
                url := { st1.url with host := some h_out }
                buffer := ""
                state := .pathStart
                errs := st1.errs ++ [] }
          have hspec' : st'.url.isSpecial = true := by simpa [st', URLRecord.isSpecial] using hspec1
          have hdrop_ok : match cs.drop st'.ptr with | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
            cases c? with
            | none => rw [hc?]; trivial
            | some ch =>
              rcases hc? with ⟨rem, hdp, hch⟩
              have hdp' : cs.drop st'.ptr = ch :: rem := hdp
              rw [hdp']
              rcases hch with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exfalso
                have hnb := pathStart_head_ok (st := st') rfl hspec' hle_st1 hloop1
                rw [hdp'] at hnb; exact hnb rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
          refine ⟨hStr, st', Or.inr ⟨⟨hd⟩, ?_⟩, rfl, by simp [st', herr1], rfl, hle1, ?_, hle_st1, hloop1, hdrop_ok⟩
          · intro hd'
            rw [ValidHostDerivation.unambiguous hd' hd]
            simp only [st', hurl1, normalizeFileHost, h_out]
            clear hstep_eq herr_nil hloop1
            cases evalHostGrammar hd with
            | domain val => by_cases hv : val = "localhost" <;> simp [hv]
            | ipv4 _ => rfl
            | ipv6 _ => rfl
            | «opaque» _ => rfl
            | empty => rfl
          · rw [hdrop1]; simp [st', hStr]
  obtain ⟨pref1, hpref1_len, hcs1_eq⟩ := slice_decompose hle_st1
  cases hdrop1' : cs.drop st1.ptr with
  | nil =>
    have hptr_eq : st1.ptr = cs.length := by
      have hlen := congrArg List.length hcs1_eq
      rw [hdrop1'] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    have hstep : parserStep u q true cs base st1 = stepFileHost u true none st1 := by
      unfold parserStep; rw [hst1, hptr_eq, getElem?_length_none]
    exact fileHost_term_branch none hdrop1' hstep
  | cons ch rem =>
    rw [hdrop1'] at hstop1
    have hcs1_cons : cs = pref1 ++ ch :: rem := by rw [hcs1_eq, hdrop1']
    rcases hstop1 with rfl | rfl | rfl | rfl
    · have hstep : parserStep u q true cs base st1 = stepFileHost u true (some '/') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      exact fileHost_term_branch (some '/') ⟨rem, hdrop1', Or.inl rfl⟩ hstep
    · have hstep : parserStep u q true cs base st1 = stepFileHost u true (some '\\') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      exact fileHost_term_branch (some '\\') ⟨rem, hdrop1', Or.inr (Or.inl rfl)⟩ hstep
    · have hstep : parserStep u q true cs base st1 = stepFileHost u true (some '?') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      exact fileHost_term_branch (some '?') ⟨rem, hdrop1', Or.inr (Or.inr (Or.inl rfl))⟩ hstep
    · have hstep : parserStep u q true cs base st1 = stepFileHost u true (some '#') st1 := by
        unfold parserStep; rw [hst1, hcs1_cons, ← hpref1_len, getElem?_append_cons]
      exact fileHost_term_branch (some '#') ⟨rem, hdrop1', Or.inr (Or.inr (Or.inr rfl))⟩ hstep

/-! ## Group B Helpers: Query/Frag Head & Schemeless Relative Drive-Letter Exclusion -/

private theorem optQueryFrag_head_ok {oq of : Option String} :
    match (optQuerySuffix oq ++ optFragSuffix of).toList with
    | [] => True
    | c :: _ => c = '?' ∨ c = '#' := by
  cases oq with
  | some qStr =>
    have hq : (optQuerySuffix (some qStr) ++ optFragSuffix of).toList =
        '?' :: (qStr ++ optFragSuffix of).toList := by
      simp [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl]
    rw [hq]; exact Or.inl rfl
  | none =>
    cases of with
    | none => simp [optQuerySuffix, optFragSuffix]
    | some fStr =>
      have hf : (optQuerySuffix none ++ optFragSuffix (some fStr)).toList = '#' :: fStr.toList := by
        simp [optQuerySuffix, optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl]
      rw [hf]; exact Or.inr rfl

private theorem validURLUnits_no_pipe {excl : Char → Bool} {us : List URLUnit}
    (hv : ValidURLUnits excl us = true) : '|' ∉ URLUnit.flatten us := by
  induction us with
  | nil => simp [URLUnit.flatten]
  | cons u us ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at hv
    simp only [URLUnit.flatten, List.flatMap_cons, List.mem_append, not_or]
    refine ⟨?_, ih hv.2⟩
    cases u with
    | char c =>
      have hcp : isURLCodePoint c = true := by
        have hv1 := hv.1; simp [URLUnit.Valid] at hv1; exact hv1.1.1
      simp only [URLUnit.toChars, List.mem_singleton]
      intro heq; subst heq; exact absurd hcp (by decide)
    | pct h1 h2 =>
      have hv1 := hv.1
      simp only [URLUnit.Valid, Bool.and_eq_true] at hv1
      simp only [URLUnit.toChars, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact absurd h (by decide)
      · exact absurd (h ▸ hv1.1.2) (by decide)
      · exact absurd (h ▸ hv1.2) (by decide)

private theorem validPathSeg_no_pipe {s : String} (d : ValidPathSeg s) : '|' ∉ s.toList := by
  rcases d with ⟨us, hs, hv⟩
  have hfl : s.toList = URLUnit.flatten us := by
    simpa [URLUnit.toString] using congrArg String.toList hs
  rw [hfl]
  exact validURLUnits_no_pipe hv

private theorem validNonEmptySegs_no_pipe {s : String} (d : ValidNonEmptySegs s) : '|' ∉ s.toList := by
  induction d with
  | single seg => exact validPathSeg_no_pipe seg
  | @cons s' p rest hs hseg _ ih =>
    have hsl : (p.toList ++ '/' :: rest.toList) = s'.toList := by
      simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using congrArg String.toList hs.symm
    rw [← hsl, List.mem_append, List.mem_cons]
    rintro (h1 | h2 | h3)
    · exact validPathSeg_no_pipe hseg h1
    · exact absurd h2 (by decide)
    · exact ih h3

private theorem startsWithWindowsDriveLetterChars_of_optQueryFrag
    {oq of : Option String} :
    startsWithWindowsDriveLetterChars (optQuerySuffix oq ++ optFragSuffix of).toList = false := by
  have h := optQueryFrag_head_ok (oq := oq) (of := of)
  cases hlist : (optQuerySuffix oq ++ optFragSuffix of).toList with
  | nil => simp [startsWithWindowsDriveLetterChars]
  | cons c tl =>
    rw [hlist] at h
    have hna : isAsciiAlpha c = false := by rcases h with rfl | rfl <;> decide
    cases tl with
    | nil => simp [startsWithWindowsDriveLetterChars]
    | cons _ tl2 =>
      cases tl2 <;> simp only [startsWithWindowsDriveLetterChars, hna, Bool.false_and]

private theorem validPathRelativeSchemeless_not_windowsDriveLetter
    {s : String} (d : ValidPathRelativeSchemeless s) (oq of : Option String) :
    startsWithWindowsDriveLetterChars (s ++ optQuerySuffix oq ++ optFragSuffix of).toList = false := by
  rw [String.append_assoc, String.toList_append]
  rcases d with ⟨⟨hsegs, _⟩, hnosch⟩
  have hnp := validNonEmptySegs_no_pipe hsegs
  cases hs : s.toList with
  | nil =>
    simpa using startsWithWindowsDriveLetterChars_of_optQueryFrag (oq := oq) (of := of)
  | cons a tl1 =>
    cases tl1 with
    | nil =>
      have hhd := optQueryFrag_head_ok (oq := oq) (of := of)
      cases hoq : (optQuerySuffix oq ++ optFragSuffix of).toList with
      | nil => simp [startsWithWindowsDriveLetterChars]
      | cons b tl_oq =>
        rw [hoq] at hhd
        have hncp : (b == ':' || b == '|') = false := by rcases hhd with rfl | rfl <;> decide
        cases tl_oq with
        | nil => simp only [startsWithWindowsDriveLetterChars, List.cons_append, List.nil_append, hncp, Bool.and_false]
        | cons _ _ => simp only [startsWithWindowsDriveLetterChars, List.cons_append, List.nil_append, hncp, Bool.and_false, Bool.false_and]
    | cons b tl2 =>
      by_cases hpipe : b = '|'
      · exfalso; apply hnp; rw [hs, hpipe]; simp
      · by_cases hcol : b = ':'
        · by_cases ha : isAsciiAlpha a = true
          · exfalso
            rw [hs, hcol] at hnosch
            simp [startsWithSchemeColon, startsWithSchemeColonLoop, ha] at hnosch
          · have haf : isAsciiAlpha a = false := Bool.eq_false_iff.mpr ha
            cases htail : tl2 ++ (optQuerySuffix oq ++ optFragSuffix of).toList with
            | nil => simp only [List.cons_append, htail, startsWithWindowsDriveLetterChars, haf, Bool.false_and]
            | cons _ _ => simp only [List.cons_append, htail, startsWithWindowsDriveLetterChars, haf, Bool.false_and]
        · have hncp : (b == ':' || b == '|') = false := by
            simp [beq_false_of_ne hcol, beq_false_of_ne hpipe]
          cases htail : tl2 ++ (optQuerySuffix oq ++ optFragSuffix of).toList with
          | nil => simp only [List.cons_append, htail, startsWithWindowsDriveLetterChars, hncp, Bool.and_false]
          | cons _ _ => simp only [List.cons_append, htail, startsWithWindowsDriveLetterChars, hncp, Bool.and_false, Bool.false_and]

private theorem startsWithWindowsDriveLetterChars_body_optQueryFrag
    {body : String} {oq of : Option String} :
    startsWithWindowsDriveLetterChars (body ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      startsWithWindowsDriveLetter body := by
  have append_oq : ∀ (xs : List Char) (qOpt : Option String),
      startsWithWindowsDriveLetterChars (xs ++ (optQuerySuffix qOpt).toList) =
        startsWithWindowsDriveLetterChars xs := by
    intro xs qOpt
    cases qOpt with
    | none => simp [optQuerySuffix]
    | some qStr =>
      have hq : (optQuerySuffix (some qStr)).toList = '?' :: qStr.toList := by
        simp [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl]
      rw [hq]
      exact startsWithWindowsDriveLetterChars_append_stop (Or.inl rfl) xs qStr.toList
  have append_of : ∀ (xs : List Char) (fOpt : Option String),
      startsWithWindowsDriveLetterChars (xs ++ (optFragSuffix fOpt).toList) =
        startsWithWindowsDriveLetterChars xs := by
    intro xs fOpt
    cases fOpt with
    | none => simp [optFragSuffix]
    | some fStr =>
      have hf : (optFragSuffix (some fStr)).toList = '#' :: fStr.toList := by
        simp [optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl]
      rw [hf]
      exact startsWithWindowsDriveLetterChars_append_stop (Or.inr rfl) xs fStr.toList
  rw [String.toList_append, String.toList_append, append_of, append_oq]
  rfl

private theorem startsWithSchemeColon_body_optQueryFrag
    {xs : List Char} (oq of : Option String) :
    startsWithSchemeColon (xs ++ (optQuerySuffix oq ++ optFragSuffix of).toList) =
      startsWithSchemeColon xs := by
  have append_of : ∀ (ys : List Char) (fOpt : Option String),
      startsWithSchemeColon (ys ++ (optFragSuffix fOpt).toList) = startsWithSchemeColon ys := by
    intro ys fOpt
    cases fOpt with
    | none => simp [optFragSuffix]
    | some fStr =>
      have hf : (optFragSuffix (some fStr)).toList = '#' :: fStr.toList := by
        simp [optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl]
      rw [hf]
      exact startsWithSchemeColon_append_hash ys fStr.toList
  have append_oq : ∀ (ys : List Char) (qOpt : Option String),
      startsWithSchemeColon (ys ++ (optQuerySuffix qOpt).toList) = startsWithSchemeColon ys := by
    intro ys qOpt
    cases qOpt with
    | none => simp [optQuerySuffix]
    | some qStr =>
      have hq : (optQuerySuffix (some qStr)).toList = '?' :: qStr.toList := by
        simp [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl]
      rw [hq]
      exact startsWithSchemeColon_append_q ys qStr.toList
  rw [String.toList_append, ← List.append_assoc, append_of, append_oq]

/-! ## Scheme-Relative Special & Non-Special States (`stepSpecial*`, `stepPathOrAuthority`) -/

private def schemeRelativeSpecialTail {u : UTS46} : {s : String} →
    ValidSchemeRelativeSpecial u s → String
  | _, .noPath hpStr _ _ => hpStr
  | _, .withPath hpStr pathStr _ _ _ => hpStr ++ pathStr

private theorem schemeRelativeSpecialTail_eq {u : UTS46} {s : String}
    (d : ValidSchemeRelativeSpecial u s) :
    s = "//" ++ schemeRelativeSpecialTail d := by
  cases d with
  | noPath _ hs _ => exact hs
  | withPath _ _ hs _ _ => simpa [schemeRelativeSpecialTail, String.append_assoc] using hs

private def schemeRelativeTail : {s : String} → ValidSchemeRelative s → String
  | _, .noPath hpStr _ _ => hpStr
  | _, .withPath hpStr pathStr _ _ _ => hpStr ++ pathStr

private theorem schemeRelativeTail_eq {s : String} (d : ValidSchemeRelative s) :
    s = "//" ++ schemeRelativeTail d := by
  cases d with
  | noPath _ hs _ => exact hs
  | withPath _ _ hs _ _ => simpa [schemeRelativeTail, String.append_assoc] using hs

private def schemeRelativeFileTail {u : UTS46} : {s : String} →
    ValidSchemeRelativeFile u s → String
  | _, .empty => ""
  | _, .hostOnly h _ _ => h
  | _, .hostAndPath h pathStr _ _ _ => h ++ pathStr
  | _, .pathOnly pathStr _ _ => pathStr

private theorem schemeRelativeFileTail_eq {u : UTS46} {s : String}
    (d : ValidSchemeRelativeFile u s) :
    s = "//" ++ schemeRelativeFileTail d := by
  cases d with
  | empty => rfl
  | hostOnly _ hs _ => exact hs
  | hostAndPath _ _ hs _ _ => simpa [schemeRelativeFileTail, String.append_assoc] using hs
  | pathOnly _ hs _ => exact hs

private theorem hostAndPort_head_not_slash_bs {u : UTS46} {hpStr : String}
    (hhp : ValidHostAndPort u hpStr) :
    ∃ c rem, hpStr.toList = c :: rem ∧ c ≠ '/' ∧ c ≠ '\\' := by
  have hp := validHostAndPort_props hhp
  cases hl : hpStr.toList with
  | nil => exact absurd (String.toList_inj.mp (by simpa using hl)) hp.1
  | cons c rem =>
    exact ⟨c, rem, rfl, fun h => hp.2.1 (hl ▸ h ▸ List.Mem.head _),
      fun h => hp.2.2.2.2.1 (hl ▸ h ▸ List.Mem.head _)⟩

private theorem schemeRelativeSpecial_from_ignoreSlashes_sound
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {srStr : String} (d : ValidSchemeRelativeSpecial u srStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .specialAuthorityIgnoreSlashes) (herr : st.errs = [])
    (hptr : st.ptr = pref.length) (hbuf : st.buffer = "") (hins : st.insideBrackets = false)
    (hat : st.atSignSeen = false) (hspec : st.url.isSpecial = true)
    (hport : st.url.port = none) (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ ((schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList)) base st =
      .ok (applyOptFrag
        (applyOptQuery q true
          { st.url with
              host := some (evalSchemeRelativeSpecial st.url.scheme d).1
              port := (evalSchemeRelativeSpecial st.url.scheme d).2.1
              path := .segments (evalSchemeRelativeSpecial st.url.scheme d).2.2 }
          oq) of, []) := by
  have hp_hhp : ∀ {hpStr : String} (hhp : ValidHostAndPort u hpStr) (suf : List Char),
      parserStep u q true ((pref ++ hpStr.toList) ++ suf) base st =
        ({ st with state := .authority }, .reconsume) := by
    intro hpStr hhp suf
    obtain ⟨c, rem, hhl, hnsl, hnbs⟩ := hostAndPort_head_not_slash_bs hhp
    have hcat : (pref ++ hpStr.toList) ++ suf = pref ++ c :: (rem ++ suf) := by
      simp [hhl, List.append_assoc]
    unfold parserStep
    rw [hst, hcat, hptr, getElem?_append_cons]
    simp [stepSpecialAuthorityIgnoreSlashes, hnsl, hnbs, hptr]
  cases d with
  | noPath hpStr _ hhp =>
    dsimp only [schemeRelativeSpecialTail, evalSchemeRelativeSpecial]
    rw [String.append_assoc, String.toList_append, ← List.append_assoc]
    have hstep := hp_hhp hhp (optQuerySuffix oq ++ optFragSuffix of).toList
    rw [parserLoop_reconsume hstep]
    let st1 : ParserMachineState := { st with state := .authority, ptr := st.ptr }
    have hhp_safe : ∀ c ∈ hpStr.toList, c ≠ '@' ∧ c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' := by
      have hp := validHostAndPort_props hhp
      intro c hc
      exact ⟨fun h => hp.2.2.2.2.2.1 (h ▸ hc), fun h => hp.2.1 (h ▸ hc),
        fun h => hp.2.2.1 (h ▸ hc), fun h => hp.2.2.2.1 (h ▸ hc),
        fun h => hp.2.2.2.2.1 (h ▸ hc)⟩
    have hsuf_hd : match (optQuerySuffix oq ++ optFragSuffix of).toList with
        | [] => True | c :: _ => c = '?' ∨ c = '#' := optQueryFrag_head_ok
    rw [authority_to_host_sound hpStr.toList hhp_safe pref
        (optQuerySuffix oq ++ optFragSuffix of).toList st1 rfl herr hptr hbuf hat
        (by
          cases h_oql : (optQuerySuffix oq ++ optFragSuffix of).toList with
          | nil => trivial
          | cons c _ =>
            rw [h_oql] at hsuf_hd
            rcases hsuf_hd with rfl | rfl <;> simp)]
    let st2 : ParserMachineState := { st1 with buffer := "", state := .host }
    rw [hostAndPort_to_pathStart_sound hhp pref
        (optQuerySuffix oq ++ optFragSuffix of).toList st2 rfl herr hptr rfl hins hspec hport
        (by
          cases h_oql : (optQuerySuffix oq ++ optFragSuffix of).toList with
          | nil => trivial
          | cons c _ =>
            rw [h_oql] at hsuf_hd
            rcases hsuf_hd with rfl | rfl <;> simp)]
    let pref1 := pref ++ hpStr.toList
    let st3 : ParserMachineState :=
      { st2 with
          ptr := pref1.length
          url := { st2.url with
            host := some (evalHostAndPort st2.url.scheme hhp).1
            port := (evalHostAndPort st2.url.scheme hhp).2 }
          buffer := ""
          insideBrackets := false
          state := .pathStart }
    rw [List.append_assoc]
    have hsp_raw : isSpecialScheme st.url.scheme = true := by
      simpa [URLRecord.isSpecial] using hspec
    have hsub := pathStart_sound_special_noPath (u := u) (q := q) (base := base) hq hf
      pref1 st3 rfl herr rfl rfl (by simpa [st3, st2, st1, URLRecord.isSpecial] using hspec)
      (by simpa [st3, st2, st1] using hpath) hquery hfrag
    simpa [pref1, List.append_assoc, List.length_append, st3, st2, st1, URLRecord.isSpecial,
      hsp_raw, evalHostAndPort] using hsub
  | withPath hpStr pathStr _ hhp hpa =>
    dsimp only [schemeRelativeSpecialTail, evalSchemeRelativeSpecial]
    have hcat1 : (hpStr ++ pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
        hpStr.toList ++ (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
      simp [String.append_assoc, String.toList_append]
    rw [hcat1, ← List.append_assoc]
    have hstep := hp_hhp hhp (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList
    rw [parserLoop_reconsume hstep]
    let st1 : ParserMachineState := { st with state := .authority, ptr := st.ptr }
    have hhp_safe : ∀ c ∈ hpStr.toList, c ≠ '@' ∧ c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' := by
      have hp := validHostAndPort_props hhp
      intro c hc
      exact ⟨fun h => hp.2.2.2.2.2.1 (h ▸ hc), fun h => hp.2.1 (h ▸ hc),
        fun h => hp.2.2.1 (h ▸ hc), fun h => hp.2.2.2.1 (h ▸ hc),
        fun h => hp.2.2.2.2.1 (h ▸ hc)⟩
    have hsl_head : match (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList with
        | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
      rcases hpa with ⟨body, hps, _⟩
      have hsl : pathStr.toList = '/' :: body.toList := by
        simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
          congrArg String.toList hps
      simp [String.append_assoc, String.toList_append, hsl]
    rw [authority_to_host_sound hpStr.toList hhp_safe pref
        (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList st1 rfl herr hptr hbuf hat hsl_head]
    let st2 : ParserMachineState := { st1 with buffer := "", state := .host }
    rw [hostAndPort_to_pathStart_sound hhp pref
        (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList st2 rfl herr hptr rfl hins hspec hport hsl_head]
    let pref1 := pref ++ hpStr.toList
    let st3 : ParserMachineState :=
      { st2 with
          ptr := pref1.length
          url := { st2.url with
            host := some (evalHostAndPort st2.url.scheme hhp).1
            port := (evalHostAndPort st2.url.scheme hhp).2 }
          buffer := ""
          insideBrackets := false
          state := .pathStart }
    have hsp_raw : isSpecialScheme st.url.scheme = true := by
      simpa [URLRecord.isSpecial] using hspec
    have hsub := pathStart_sound_withPath (u := u) (q := q) (base := base) hpa hq hf
      pref1 st3 rfl herr rfl rfl (by simpa [st3, st2, st1] using hpath) hquery hfrag
    simpa [pref1, List.append_assoc, List.length_append, st3, st2, st1, URLRecord.isSpecial,
      hsp_raw, evalHostAndPort] using hsub

private theorem specialAuthorityIgnoreSlashes_complete_step
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .specialAuthorityIgnoreSlashes)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    parserLoop u q true cs base { st with state := .authority } = .ok (res, []) := by
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have hlen := congrArg List.length hcs_eq
      rw [hdrop] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    have hstep : parserStep u q true cs base st = ({ st with state := .authority }, .reconsume) := by
      unfold parserStep; rw [hst, hptr_eq, getElem?_length_none]
      simp [stepSpecialAuthorityIgnoreSlashes, hptr_eq]
    rw [parserLoop_reconsume hstep] at hloop
    simpa using hloop
  | cons ch rem =>
    have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
    by_cases hbad : ch = '/' ∨ ch = '\\'
    · exfalso
      have hstep_full : parserStep u q true cs base st =
          ((stepSpecialAuthorityIgnoreSlashes (some ch) st).1,
           (stepSpecialAuthorityIgnoreSlashes (some ch) st).2) := by
        unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
      obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
      have herr2 : (stepSpecialAuthorityIgnoreSlashes (some ch) st).1.errs =
          st.errs ++ [.specialSchemeMissingFollowingSolidus] := by
        rcases hbad with rfl | rfl <;> simp [stepSpecialAuthorityIgnoreSlashes]
      rw [herr2] at herr1
      simp at herr1
    · have hbad1 : ch ≠ '/' := fun h => hbad (Or.inl h)
      have hbad2 : ch ≠ '\\' := fun h => hbad (Or.inr h)
      have hstep : parserStep u q true cs base st = ({ st with state := .authority }, .reconsume) := by
        unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        simp [stepSpecialAuthorityIgnoreSlashes, hbad1, hbad2, hpref_len]
      rw [parserLoop_reconsume hstep] at hloop
      simpa using hloop

private theorem schemeRelativeSpecial_from_ignoreSlashes_complete
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .specialAuthorityIgnoreSlashes)
    (hbuf : st.buffer = "") (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hspec : st.url.isSpecial = true) (hport : st.url.port = none)
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (srStr tail : String) (oq of : Option String),
      srStr = "//" ++ tail ∧
      Nonempty (ValidSchemeRelativeSpecial u srStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (tail ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidSchemeRelativeSpecial u srStr),
        res = applyOptFrag
          (applyOptQuery q true
            { st.url with
                host := some (evalSchemeRelativeSpecial st.url.scheme d).1
                port := (evalSchemeRelativeSpecial st.url.scheme d).2.1
                path := .segments (evalSchemeRelativeSpecial st.url.scheme d).2.2 }
            oq) of := by
  have hauth := specialAuthorityIgnoreSlashes_complete_step hle hst hloop
  have hhost := authority_to_host_complete (st := { st with state := .authority }) hle rfl hbuf hat hauth
  obtain ⟨hpStr, st1, ⟨hhp⟩, hst1, _, hbuf1, hall1, _, hdrop1, hle1, hloop1, hdrop1_ok⟩ :=
    host_special_complete (st := { { st with state := .authority } with state := .host })
      hle rfl hbuf hins hspec hport hhost
  have hsp_raw : isSpecialScheme st.url.scheme = true := by
    simpa [URLRecord.isSpecial] using hspec
  have hurl1 := hall1 hhp
  have hspec1 : st1.url.isSpecial = true := by rw [hurl1]; simpa [URLRecord.isSpecial] using hspec
  have hpath1 : st1.url.path = .segments [] := by rw [hurl1]; simpa using hpath
  have hquery1 : st1.url.query = none := by rw [hurl1]; simpa using hquery
  have hfrag1 : st1.url.fragment = none := by rw [hurl1]; simpa using hfrag
  rcases pathStart_complete hle1 hst1 hbuf1 hpath1 hquery1 hfrag1 hdrop1_ok hloop1 with
    ⟨pathStr, oq, of, ⟨hpa⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall_p⟩ |
    ⟨oq, of, ⟨hq⟩, ⟨hf⟩, hdrop_p, hres_p⟩
  · let tail := hpStr ++ pathStr
    let srStr := "//" ++ tail
    let dw : ValidSchemeRelativeSpecial u srStr := .withPath hpStr pathStr String.append_assoc.symm hhp hpa
    refine ⟨srStr, tail, oq, of, rfl, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
    · rw [hdrop1, hdrop_p]
      simp [tail, String.append_assoc, String.toList_append]
    · intro d'
      rw [ValidSchemeRelativeSpecial.unambiguous d' dw]
      have hres1 := hall_p hpa
      simpa [dw, evalSchemeRelativeSpecial, hurl1, hspec1, URLRecord.isSpecial, hsp_raw] using hres1
  · let srStr := "//" ++ hpStr
    let dw : ValidSchemeRelativeSpecial u srStr := .noPath hpStr rfl hhp
    refine ⟨srStr, hpStr, oq, of, rfl, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
    · rw [hdrop1, hdrop_p]
      simp [String.append_assoc, String.toList_append]
    · intro d'
      rw [ValidSchemeRelativeSpecial.unambiguous d' dw]
      simpa [dw, evalSchemeRelativeSpecial, hurl1, hspec1, URLRecord.isSpecial, hsp_raw] using hres_p

private theorem schemeRelative_from_authority_sound
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {srStr : String} (d : ValidSchemeRelative srStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .authority) (herr : st.errs = [])
    (hptr : st.ptr = pref.length) (hbuf : st.buffer = "") (hins : st.insideBrackets = false)
    (hat : st.atSignSeen = false) (hnonspec : st.url.isSpecial = false)
    (hport : st.url.port = none) (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ ((schemeRelativeTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList)) base st =
      .ok (applyOptFrag
        (applyOptQuery q false
          { st.url with
              host := some (evalSchemeRelative st.url.scheme d).1
              port := (evalSchemeRelative st.url.scheme d).2.1
              path := .segments (evalSchemeRelative st.url.scheme d).2.2 }
          oq) of, []) := by
  have hhp_safe_fn : ∀ {hpStr : String}, ValidOpaqueHostAndPort hpStr →
      ∀ c ∈ hpStr.toList, c ≠ '@' ∧ c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' := by
    intro hpStr hhp c hc
    have hp := validOpaqueHostAndPort_props hhp
    exact ⟨fun h => hp.2.2.2.2.1 (h ▸ hc), fun h => hp.1 (h ▸ hc),
      fun h => hp.2.1 (h ▸ hc), fun h => hp.2.2.1 (h ▸ hc),
      fun h => hp.2.2.2.1 (h ▸ hc)⟩
  cases d with
  | noPath hpStr _ hhp =>
    dsimp only [schemeRelativeTail, evalSchemeRelative]
    rw [String.append_assoc, String.toList_append, ← List.append_assoc]
    have hsuf_hd : match (optQuerySuffix oq ++ optFragSuffix of).toList with
        | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
      have hok := optQueryFrag_head_ok (oq := oq) (of := of)
      cases h_oql : (optQuerySuffix oq ++ optFragSuffix of).toList with
      | nil => trivial
      | cons c _ =>
        rw [h_oql] at hok
        rcases hok with rfl | rfl <;> simp
    rw [authority_to_host_sound hpStr.toList (hhp_safe_fn hhp) pref
        (optQuerySuffix oq ++ optFragSuffix of).toList st hst herr hptr hbuf hat hsuf_hd]
    let st2 : ParserMachineState := { st with buffer := "", state := .host }
    rw [opaqueHostAndPort_to_pathStart_sound hhp pref
        (optQuerySuffix oq ++ optFragSuffix of).toList st2 rfl herr hptr rfl hins hnonspec hport hsuf_hd]
    let pref1 := pref ++ hpStr.toList
    let st3 : ParserMachineState :=
      { st2 with
          ptr := pref1.length
          url := { st2.url with
            host := some (evalOpaqueHostAndPort st2.url.scheme hhp).1
            port := (evalOpaqueHostAndPort st2.url.scheme hhp).2 }
          buffer := ""
          insideBrackets := false
          state := .pathStart }
    rw [List.append_assoc]
    have hsub := pathStart_sound_nonSpec_noPath (u := u) (q := q) (base := base) hq hf
      pref1 st3 rfl herr rfl rfl (by simpa [st3, st2, URLRecord.isSpecial] using hnonspec)
      hquery hfrag
    simpa [pref1, List.append_assoc, List.length_append, st3, st2, evalOpaqueHostAndPort, hpath] using hsub
  | withPath hpStr pathStr _ hhp hpa =>
    dsimp only [schemeRelativeTail, evalSchemeRelative]
    have hcat1 : (hpStr ++ pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
        hpStr.toList ++ (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
      simp [String.append_assoc, String.toList_append]
    rw [hcat1, ← List.append_assoc]
    have hsl_head : match (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList with
        | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
      rcases hpa with ⟨body, hps, _⟩
      have hsl : pathStr.toList = '/' :: body.toList := by
        simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
          congrArg String.toList hps
      simp [String.append_assoc, String.toList_append, hsl]
    rw [authority_to_host_sound hpStr.toList (hhp_safe_fn hhp) pref
        (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList st hst herr hptr hbuf hat hsl_head]
    let st2 : ParserMachineState := { st with buffer := "", state := .host }
    rw [opaqueHostAndPort_to_pathStart_sound hhp pref
        (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList st2 rfl herr hptr rfl hins hnonspec hport hsl_head]
    let pref1 := pref ++ hpStr.toList
    let st3 : ParserMachineState :=
      { st2 with
          ptr := pref1.length
          url := { st2.url with
            host := some (evalOpaqueHostAndPort st2.url.scheme hhp).1
            port := (evalOpaqueHostAndPort st2.url.scheme hhp).2 }
          buffer := ""
          insideBrackets := false
          state := .pathStart }
    have hns_raw : isSpecialScheme st.url.scheme = false := by
      simpa [URLRecord.isSpecial] using hnonspec
    have hsub := pathStart_sound_withPath (u := u) (q := q) (base := base) hpa hq hf
      pref1 st3 rfl herr rfl rfl (by simpa [st3, st2] using hpath) hquery hfrag
    simpa [pref1, List.append_assoc, List.length_append, st3, st2, URLRecord.isSpecial,
      hns_raw, evalOpaqueHostAndPort] using hsub

private theorem schemeRelative_from_authority_complete
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .authority)
    (hbuf : st.buffer = "") (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hnonspec : st.url.isSpecial = false) (hport : st.url.port = none)
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (srStr tail : String) (oq of : Option String),
      srStr = "//" ++ tail ∧
      Nonempty (ValidSchemeRelative srStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (tail ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidSchemeRelative srStr),
        res = applyOptFrag
          (applyOptQuery q false
            { st.url with
                host := some (evalSchemeRelative st.url.scheme d).1
                port := (evalSchemeRelative st.url.scheme d).2.1
                path := .segments (evalSchemeRelative st.url.scheme d).2.2 }
            oq) of := by
  have hhost := authority_to_host_complete hle hst hbuf hat hloop
  obtain ⟨hpStr, st1, ⟨hhp⟩, hst1, _, hbuf1, hall1, _, hdrop1, hle1, hloop1, hdrop1_ok⟩ :=
    host_nonSpecial_complete (st := { st with state := .host }) hle rfl hbuf hins hnonspec hport hhost
  have hns_raw : isSpecialScheme st.url.scheme = false := by
    simpa [URLRecord.isSpecial] using hnonspec
  have hurl1 := hall1 hhp
  have hspec1 : st1.url.isSpecial = false := by rw [hurl1]; simpa [URLRecord.isSpecial] using hnonspec
  have hpath1 : st1.url.path = .segments [] := by rw [hurl1]; simpa using hpath
  have hquery1 : st1.url.query = none := by rw [hurl1]; simpa using hquery
  have hfrag1 : st1.url.fragment = none := by rw [hurl1]; simpa using hfrag
  rcases pathStart_complete hle1 hst1 hbuf1 hpath1 hquery1 hfrag1 hdrop1_ok hloop1 with
    ⟨pathStr, oq, of, ⟨hpa⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall_p⟩ |
    ⟨oq, of, ⟨hq⟩, ⟨hf⟩, hdrop_p, hres_p⟩
  · let tail := hpStr ++ pathStr
    let srStr := "//" ++ tail
    let dw : ValidSchemeRelative srStr := .withPath hpStr pathStr String.append_assoc.symm hhp hpa
    refine ⟨srStr, tail, oq, of, rfl, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
    · rw [hdrop1, hdrop_p]
      simp [tail, String.append_assoc, String.toList_append]
    · intro d'
      rw [ValidSchemeRelative.unambiguous d' dw]
      have hres1 := hall_p hpa
      simpa [dw, evalSchemeRelative, hurl1, hspec1, URLRecord.isSpecial, hns_raw] using hres1
  · let srStr := "//" ++ hpStr
    let dw : ValidSchemeRelative srStr := .noPath hpStr rfl hhp
    refine ⟨srStr, hpStr, oq, of, rfl, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
    · rw [hdrop1, hdrop_p]
      simp [String.append_assoc, String.toList_append]
    · intro d'
      rw [ValidSchemeRelative.unambiguous d' dw]
      simpa [dw, evalSchemeRelative, hurl1, hspec1, URLRecord.isSpecial, hns_raw, hpath] using hres_p

private theorem specialAuthoritySlashes_sound
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {srStr : String} (d : ValidSchemeRelativeSpecial u srStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .specialAuthoritySlashes) (herr : st.errs = [])
    (hptr : st.ptr = pref.length) (hbuf : st.buffer = "") (hins : st.insideBrackets = false)
    (hat : st.atSignSeen = false) (hspec : st.url.isSpecial = true)
    (hport : st.url.port = none) (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        (applyOptQuery q true
          { st.url with
              host := some (evalSchemeRelativeSpecial st.url.scheme d).1
              port := (evalSchemeRelativeSpecial st.url.scheme d).2.1
              path := .segments (evalSchemeRelativeSpecial st.url.scheme d).2.2 }
          oq) of, []) := by
  have hds := schemeRelativeSpecialTail_eq d
  have hcat : pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      pref ++ '/' :: '/' :: (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    conv => lhs; rw [hds]
    simp [String.append_assoc, String.toList_append]
  rw [hcat]
  let st1 : ParserMachineState := { st with state := .specialAuthorityIgnoreSlashes }
  have hstep : parserStep u q true
      (pref ++ '/' :: '/' :: (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList)
      base st = (st1, .skipOne) := by
    unfold parserStep
    rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
    simp [st1, stepSpecialAuthoritySlashes, startsWithSlash]
  have hlt : st.ptr + 1 < (pref ++ '/' :: '/' :: (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList).length := by
    rw [hptr]; simp [List.length_append]
  rw [parserLoop_skipOne_lt hstep hlt]
  have hcat2 : pref ++ '/' :: '/' :: (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      (pref ++ ['/', '/']) ++ (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    simp [List.append_assoc]
  rw [hcat2]
  exact schemeRelativeSpecial_from_ignoreSlashes_sound d hq hf (pref ++ ['/', '/'])
    { st1 with ptr := st.ptr + 2 } rfl herr (by simp [hptr]) hbuf hins hat hspec hport hpath hquery hfrag

private theorem specialAuthoritySlashes_complete
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .specialAuthoritySlashes)
    (hbuf : st.buffer = "") (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hspec : st.url.isSpecial = true) (hport : st.url.port = none)
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (srStr : String) (oq of : Option String),
      Nonempty (ValidSchemeRelativeSpecial u srStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidSchemeRelativeSpecial u srStr),
        res = applyOptFrag
          (applyOptQuery q true
            { st.url with
                host := some (evalSchemeRelativeSpecial st.url.scheme d).1
                port := (evalSchemeRelativeSpecial st.url.scheme d).2.1
                path := .segments (evalSchemeRelativeSpecial st.url.scheme d).2.2 }
            oq) of := by
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  cases hdrop : cs.drop st.ptr with
  | nil =>
    exfalso
    have hptr_eq : st.ptr = cs.length := by
      have hlen := congrArg List.length hcs_eq
      rw [hdrop] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    have hstep_full : parserStep u q true cs base st =
        ((stepSpecialAuthoritySlashes none (cs.drop (cs.length + 1)) st).1,
         (stepSpecialAuthoritySlashes none (cs.drop (cs.length + 1)) st).2) := by
      unfold parserStep; rw [hst, hptr_eq, getElem?_length_none]
    obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
    simp [stepSpecialAuthoritySlashes] at herr1
  | cons c1 rem1 =>
    have hcs1 : cs = pref ++ c1 :: rem1 := by rw [hcs_eq, hdrop]
    by_cases hcond : c1 = '/' ∧ startsWithSlash rem1 = true
    · rcases hcond with ⟨rfl, hsr⟩
      cases rem1 with
      | nil => simp [startsWithSlash] at hsr
      | cons c2 rem2 =>
        have hc2 : c2 = '/' := by
          by_cases hc : c2 = '/'
          · exact hc
          · simp [startsWithSlash, hc] at hsr
        subst hc2
        let st1 : ParserMachineState := { st with state := .specialAuthorityIgnoreSlashes }
        have hstep : parserStep u q true cs base st = (st1, .skipOne) := by
          unfold parserStep
          rw [hst, hcs1, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
          simp [st1, stepSpecialAuthoritySlashes, startsWithSlash]
        have hlt1 : st.ptr + 1 < cs.length := by
          rw [hcs1, ← hpref_len, List.length_append]; simp
        rw [parserLoop_skipOne_lt hstep hlt1] at hloop
        let st2 : ParserMachineState := { st1 with ptr := st.ptr + 2 }
        have hle2 : st2.ptr ≤ cs.length := hlt1
        obtain ⟨srStr, tail, oq, of, hsr_eq, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop2, hall⟩ :=
          schemeRelativeSpecial_from_ignoreSlashes_complete hle2 rfl hbuf hins hat hspec hport hpath hquery hfrag hloop
        have hdrop2_eq : cs.drop st2.ptr = rem2 := by
          have hp2 : st2.ptr = st.ptr + 2 := rfl
          rw [hp2, hcs1, ← hpref_len]
          simp
        rw [hdrop2_eq] at hdrop2
        refine ⟨srStr, oq, of, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, ?_, hall⟩
        rw [hdrop2, hsr_eq]
        simp [String.append_assoc, String.toList_append, show ("//" : String).toList = ['/', '/'] from rfl]
    · exfalso
      have hstep_full : parserStep u q true cs base st =
          ((stepSpecialAuthoritySlashes (some c1) rem1 st).1,
           (stepSpecialAuthoritySlashes (some c1) rem1 st).2) := by
        unfold parserStep; rw [hst, hcs1, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
      obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
      have herr2 : (stepSpecialAuthoritySlashes (some c1) rem1 st).1.errs =
          st.errs ++ [.specialSchemeMissingFollowingSolidus] := by
        by_cases hc1 : c1 = '/'
        · subst hc1
          have hsr_f : startsWithSlash rem1 = false := by
            cases hs : startsWithSlash rem1 with
            | false => rfl
            | true => exact absurd ⟨rfl, hs⟩ hcond
          simp [stepSpecialAuthoritySlashes, hsr_f]
        · simp [stepSpecialAuthoritySlashes, beq_false_of_ne hc1]
      rw [herr2] at herr1
      simp at herr1

private theorem specialRelativeOrAuthority_sound
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {srStr : String} (d : ValidSchemeRelativeSpecial u srStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .specialRelativeOrAuthority) (herr : st.errs = [])
    (hptr : st.ptr = pref.length) (hbuf : st.buffer = "") (hins : st.insideBrackets = false)
    (hat : st.atSignSeen = false) (hspec : st.url.isSpecial = true)
    (hport : st.url.port = none) (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        (applyOptQuery q true
          { st.url with
              host := some (evalSchemeRelativeSpecial st.url.scheme d).1
              port := (evalSchemeRelativeSpecial st.url.scheme d).2.1
              path := .segments (evalSchemeRelativeSpecial st.url.scheme d).2.2 }
          oq) of, []) := by
  have hds := schemeRelativeSpecialTail_eq d
  have hcat : pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      pref ++ '/' :: '/' :: (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    conv => lhs; rw [hds]
    simp [String.append_assoc, String.toList_append]
  rw [hcat]
  let st1 : ParserMachineState := { st with state := .specialAuthorityIgnoreSlashes }
  have hstep : parserStep u q true
      (pref ++ '/' :: '/' :: (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList)
      base st = (st1, .skipOne) := by
    unfold parserStep
    rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
    simp [st1, stepSpecialRelativeOrAuthority, startsWithSlash]
  have hlt : st.ptr + 1 < (pref ++ '/' :: '/' :: (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList).length := by
    rw [hptr]; simp [List.length_append]
  rw [parserLoop_skipOne_lt hstep hlt]
  have hcat2 : pref ++ '/' :: '/' :: (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      (pref ++ ['/', '/']) ++ (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    simp [List.append_assoc]
  rw [hcat2]
  exact schemeRelativeSpecial_from_ignoreSlashes_sound d hq hf (pref ++ ['/', '/'])
    { st1 with ptr := st.ptr + 2 } rfl herr (by simp [hptr]) hbuf hins hat hspec hport hpath hquery hfrag

private theorem specialRelativeOrAuthority_complete
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .specialRelativeOrAuthority)
    (hbuf : st.buffer = "") (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hspec : st.url.isSpecial = true) (hport : st.url.port = none)
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (srStr : String) (oq of : Option String),
      Nonempty (ValidSchemeRelativeSpecial u srStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidSchemeRelativeSpecial u srStr),
        res = applyOptFrag
          (applyOptQuery q true
            { st.url with
                host := some (evalSchemeRelativeSpecial st.url.scheme d).1
                port := (evalSchemeRelativeSpecial st.url.scheme d).2.1
                path := .segments (evalSchemeRelativeSpecial st.url.scheme d).2.2 }
            oq) of := by
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  cases hdrop : cs.drop st.ptr with
  | nil =>
    exfalso
    have hptr_eq : st.ptr = cs.length := by
      have hlen := congrArg List.length hcs_eq
      rw [hdrop] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    have hstep_full : parserStep u q true cs base st =
        ((stepSpecialRelativeOrAuthority none (cs.drop (cs.length + 1)) st).1,
         (stepSpecialRelativeOrAuthority none (cs.drop (cs.length + 1)) st).2) := by
      unfold parserStep; rw [hst, hptr_eq, getElem?_length_none]
    obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
    simp [stepSpecialRelativeOrAuthority] at herr1
  | cons c1 rem1 =>
    have hcs1 : cs = pref ++ c1 :: rem1 := by rw [hcs_eq, hdrop]
    by_cases hcond : c1 = '/' ∧ startsWithSlash rem1 = true
    · rcases hcond with ⟨rfl, hsr⟩
      cases rem1 with
      | nil => simp [startsWithSlash] at hsr
      | cons c2 rem2 =>
        have hc2 : c2 = '/' := by
          by_cases hc : c2 = '/'
          · exact hc
          · simp [startsWithSlash, hc] at hsr
        subst hc2
        let st1 : ParserMachineState := { st with state := .specialAuthorityIgnoreSlashes }
        have hstep : parserStep u q true cs base st = (st1, .skipOne) := by
          unfold parserStep
          rw [hst, hcs1, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
          simp [st1, stepSpecialRelativeOrAuthority, startsWithSlash]
        have hlt1 : st.ptr + 1 < cs.length := by
          rw [hcs1, ← hpref_len, List.length_append]; simp
        rw [parserLoop_skipOne_lt hstep hlt1] at hloop
        let st2 : ParserMachineState := { st1 with ptr := st.ptr + 2 }
        have hle2 : st2.ptr ≤ cs.length := hlt1
        obtain ⟨srStr, tail, oq, of, hsr_eq, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop2, hall⟩ :=
          schemeRelativeSpecial_from_ignoreSlashes_complete hle2 rfl hbuf hins hat hspec hport hpath hquery hfrag hloop
        have hdrop2_eq : cs.drop st2.ptr = rem2 := by
          have hp2 : st2.ptr = st.ptr + 2 := rfl
          rw [hp2, hcs1, ← hpref_len]
          simp
        rw [hdrop2_eq] at hdrop2
        refine ⟨srStr, oq, of, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, ?_, hall⟩
        rw [hdrop2, hsr_eq]
        simp [String.append_assoc, String.toList_append, show ("//" : String).toList = ['/', '/'] from rfl]
    · exfalso
      have hstep_full : parserStep u q true cs base st =
          ((stepSpecialRelativeOrAuthority (some c1) rem1 st).1,
           (stepSpecialRelativeOrAuthority (some c1) rem1 st).2) := by
        unfold parserStep; rw [hst, hcs1, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
      obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
      have herr2 : (stepSpecialRelativeOrAuthority (some c1) rem1 st).1.errs =
          st.errs ++ [.specialSchemeMissingFollowingSolidus] := by
        by_cases hc1 : c1 = '/'
        · subst hc1
          have hsr_f : startsWithSlash rem1 = false := by
            cases hs : startsWithSlash rem1 with
            | false => rfl
            | true => exact absurd ⟨rfl, hs⟩ hcond
          simp [stepSpecialRelativeOrAuthority, hsr_f]
        · simp [stepSpecialRelativeOrAuthority, beq_false_of_ne hc1]
      rw [herr2] at herr1
      simp at herr1

private theorem pathOrAuthority_sound_schemeRel
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {srStr : String} (d : ValidSchemeRelative srStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .pathOrAuthority) (herr : st.errs = [])
    (hptr : st.ptr = (pref ++ ['/']).length) (hbuf : st.buffer = "")
    (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hnonspec : st.url.isSpecial = false) (hport : st.url.port = none)
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none)
    (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        (applyOptQuery q false
          { st.url with
              host := some (evalSchemeRelative st.url.scheme d).1
              port := (evalSchemeRelative st.url.scheme d).2.1
              path := .segments (evalSchemeRelative st.url.scheme d).2.2 }
          oq) of, []) := by
  have hds := schemeRelativeTail_eq d
  have hcat : pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      (pref ++ ['/']) ++ '/' :: (schemeRelativeTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    conv => lhs; rw [hds]
    simp [String.append_assoc, String.toList_append]
  rw [hcat]
  let st1 : ParserMachineState := { st with state := .authority }
  have hstep : parserStep u q true
      ((pref ++ ['/']) ++ '/' :: (schemeRelativeTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList)
      base st = (st1, .advance) := by
    unfold parserStep; rw [hst, hptr, getElem?_append_cons]; simp [st1, stepPathOrAuthority]
  rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
  rw [singleton_append_eq]
  exact schemeRelative_from_authority_sound d hq hf ((pref ++ ['/']) ++ ['/'])
    { st1 with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) hbuf hins hat hnonspec hport hpath hquery hfrag

private theorem pathOrAuthority_sound_pathAbs
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {pathStr : String} (d : ValidPathAbsoluteNonAuth pathStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .pathOrAuthority) (herr : st.errs = [])
    (hptr : st.ptr = (pref ++ ['/']).length) (hbuf : st.buffer = "")
    (hnonspec : st.url.isSpecial = false) (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        (applyOptQuery q false
          { st.url with path := .segments (evalPathAbsoluteNonAuth st.url.scheme [] d) }
          oq) of, []) := by
  rcases d with ⟨⟨body, hps, hsegs⟩, hnot2⟩
  have hps_list : pathStr.toList = '/' :: body.toList := by
    simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
      congrArg String.toList hps
  have hcat : pref ++ (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      (pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    simp [String.append_assoc, String.toList_append, hps_list, List.append_assoc]
  rw [hcat]
  have hne_head : ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? ≠ some '/' := by
    rw [hptr]
    cases hrem : (body ++ optQuerySuffix oq ++ optFragSuffix of).toList with
    | nil => simp
    | cons ch rem =>
      rw [getElem?_append_cons]
      intro hce
      injection hce with hce'
      subst hce'
      have hb_sl : body.toList ≠ [] → ∃ tl, body.toList = '/' :: tl := by
        intro hne
        cases hbd : body.toList with
        | nil => exact absurd hbd hne
        | cons a tl =>
          have h1 : (body ++ optQuerySuffix oq ++ optFragSuffix of).toList = a :: (tl ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
            simp [String.append_assoc, String.toList_append, hbd]
          rw [h1] at hrem; injection hrem with ha; subst ha; exact ⟨tl, rfl⟩
      by_cases hbd0 : body.toList = []
      · have hoq : (optQuerySuffix oq ++ optFragSuffix of).toList = '/' :: rem := by
          simpa [String.append_assoc, String.toList_append, hbd0] using hrem
        have hok := optQueryFrag_head_ok (oq := oq) (of := of)
        rw [hoq] at hok; rcases hok with h | h <;> cases h
      · obtain ⟨tl, htl⟩ := hb_sl hbd0
        rw [hps_list, htl] at hnot2
        simp [startsWithDoubleSlash] at hnot2
  have hc_ne : (((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? == some '/') = false := by
    cases hx : ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? with
    | none => rfl
    | some c =>
      by_cases hc : c = '/'
      · exfalso; apply hne_head; rw [hx, hc]
      · simp [hc]
  let st1 : ParserMachineState := { st with state := .path }
  have hstep : parserStep u q true
      ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)
      base st = (st1, .reconsume) := by
    unfold parserStep; rw [hst]
    dsimp only [stepPathOrAuthority]
    rw [hc_ne]
    rfl
  rw [parserLoop_reconsume hstep]
  have hsub := path_segs_sound (u := u) (q := q) (base := base) hsegs hq hf (pref ++ ['/'])
    { st1 with ptr := st.ptr } rfl herr hptr hbuf [] hpath hquery hfrag
  have hsp_eq : isSpecialScheme st.url.scheme = false := by
    simpa [URLRecord.isSpecial] using hnonspec
  simpa [st1, URLRecord.isSpecial, hsp_eq, evalPathAbsoluteNonAuth, evalPathAbsolute] using hsub

private theorem pathOrAuthority_complete
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .pathOrAuthority)
    (hptr_pos : 0 < st.ptr) (hprev : cs[st.ptr - 1]? = some '/')
    (hbuf : st.buffer = "") (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hnonspec : st.url.isSpecial = false) (hport : st.url.port = none)
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    (∃ (srStr : String) (oq of : Option String),
      Nonempty (ValidSchemeRelative srStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop (st.ptr - 1) = (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidSchemeRelative srStr),
        res = applyOptFrag
          (applyOptQuery q false
            { st.url with
                host := some (evalSchemeRelative st.url.scheme d).1
                port := (evalSchemeRelative st.url.scheme d).2.1
                path := .segments (evalSchemeRelative st.url.scheme d).2.2 }
            oq) of) ∨
    (∃ (pathStr : String) (oq of : Option String),
      Nonempty (ValidPathAbsoluteNonAuth pathStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop (st.ptr - 1) = (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidPathAbsoluteNonAuth pathStr),
        res = applyOptFrag
          (applyOptQuery q false
            { st.url with path := .segments (evalPathAbsoluteNonAuth st.url.scheme [] d) }
            oq) of) := by
  have hprev_eq : cs.drop (st.ptr - 1) = '/' :: cs.drop st.ptr := by
    have hp1 : st.ptr = (st.ptr - 1) + 1 := by omega
    obtain ⟨p0, hp0_len, hp0_eq⟩ := slice_decompose (by omega : st.ptr - 1 ≤ cs.length)
    cases hd0 : cs.drop (st.ptr - 1) with
    | nil =>
      have hlen := congrArg List.length hp0_eq
      rw [hd0, List.length_append, List.length_nil, Nat.add_zero] at hlen
      have hnone : cs[st.ptr - 1]? = none := List.getElem?_eq_none (by omega)
      rw [hprev] at hnone; contradiction
    | cons a rem0 =>
      have hcons : cs = p0 ++ a :: rem0 := by rw [hp0_eq, hd0]
      have hget : cs[st.ptr - 1]? = some a := by rw [hcons, ← hp0_len, getElem?_append_cons]
      rw [hprev] at hget; injection hget with ha; subst ha
      have hds : cs.drop st.ptr = rem0 := by
        rw [hp1, hcons, ← hp0_len, drop_succ_append_cons]
      rw [hds]
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have hlen := congrArg List.length hcs_eq
      rw [hdrop] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    let st1 : ParserMachineState := { st with state := .path }
    have hstep : parserStep u q true cs base st = (st1, .reconsume) := by
      unfold parserStep; rw [hst, hptr_eq, getElem?_length_none]; rfl
    rw [parserLoop_reconsume hstep] at hloop
    let st2 : ParserMachineState := { st1 with ptr := st.ptr }
    obtain ⟨segStr, oq, of, ⟨hsegs⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall_p⟩ :=
      path_loop_complete (st := st2) hle rfl hbuf hpath hquery hfrag hloop
    let hpathStr : ValidPathAbsolute ("/" ++ segStr) := .mk segStr rfl hsegs
    have hnot2 : !startsWithDoubleSlash ("/" ++ segStr).toList = true := by
      rw [hdrop] at hdrop_p
      have hs0 : segStr = "" := by
        have hlen := congrArg List.length hdrop_p.symm
        simp at hlen; exact hlen.1
      subst hs0; decide
    let dw : ValidPathAbsoluteNonAuth ("/" ++ segStr) := .mk hpathStr hnot2
    have hns_raw : isSpecialScheme st.url.scheme = false := by
      simpa [URLRecord.isSpecial] using hnonspec
    refine Or.inr ⟨"/" ++ segStr, oq, of, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
    · rw [hprev_eq, hdrop_p]
      simp [String.toList_append, show ("/" : String).toList = ['/'] from rfl]
    · intro d'
      rw [ValidPathAbsoluteNonAuth.unambiguous d' dw]
      simpa [dw, evalPathAbsoluteNonAuth, evalPathAbsolute, st2, st1, URLRecord.isSpecial, hns_raw] using hall_p hsegs
  | cons ch rem =>
    have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hch : ch = '/'
    · subst hch
      let st1 : ParserMachineState := { st with state := .authority }
      have hstep : parserStep u q true cs base st = (st1, .advance) := by
        unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]; rfl
      rw [parserLoop_advance_lt hstep hlt] at hloop
      let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
      have hle2 : st2.ptr ≤ cs.length := Nat.succ_le_of_lt hlt
      obtain ⟨srStr, tail, oq, of, hsr_eq, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop2, hall2⟩ :=
        schemeRelative_from_authority_complete hle2 rfl hbuf hins hat hnonspec hport hpath hquery hfrag hloop
      have hdrop2_eq : cs.drop st2.ptr = rem := by
        have hp2 : st2.ptr = st.ptr + 1 := rfl
        rw [hp2, hcs_cons, ← hpref_len, drop_succ_append_cons]
      rw [hdrop2_eq] at hdrop2
      refine Or.inl ⟨srStr, oq, of, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, ?_, hall2⟩
      rw [hprev_eq, hdrop, hdrop2, hsr_eq]
      simp [String.append_assoc, String.toList_append, show ("//" : String).toList = ['/', '/'] from rfl]
    · let st1 : ParserMachineState := { st with state := .path }
      have hstep : parserStep u q true cs base st = (st1, .reconsume) := by
        unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        simp [st1, stepPathOrAuthority, hch]
      rw [parserLoop_reconsume hstep] at hloop
      let st2 : ParserMachineState := { st1 with ptr := st.ptr }
      obtain ⟨segStr, oq, of, ⟨hsegs⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall_p⟩ :=
        path_loop_complete (st := st2) hle rfl hbuf hpath hquery hfrag hloop
      let hpathStr : ValidPathAbsolute ("/" ++ segStr) := .mk segStr rfl hsegs
      have hnot2 : !startsWithDoubleSlash ("/" ++ segStr).toList = true := by
        have hsl : ("/" ++ segStr).toList = '/' :: segStr.toList := by
          simp [String.toList_append, show ("/" : String).toList = ['/'] from rfl]
        rw [hsl]
        cases hseg : segStr.toList with
        | nil => simp [startsWithDoubleSlash]
        | cons a tl =>
          have h1 : cs.drop st.ptr = a :: (tl ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
            simpa [String.append_assoc, String.toList_append, hseg] using hdrop_p
          rw [hdrop] at h1
          injection h1 with ha
          subst ha
          simp [startsWithDoubleSlash, hch]
      let dw : ValidPathAbsoluteNonAuth ("/" ++ segStr) := .mk hpathStr hnot2
      have hns_raw : isSpecialScheme st.url.scheme = false := by
        simpa [URLRecord.isSpecial] using hnonspec
      refine Or.inr ⟨"/" ++ segStr, oq, of, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
      · rw [hprev_eq, hdrop_p]
        simp [String.append_assoc, String.toList_append, show ("/" : String).toList = ['/'] from rfl]
      · intro d'
        rw [ValidPathAbsoluteNonAuth.unambiguous d' dw]
        simpa [dw, evalPathAbsoluteNonAuth, evalPathAbsolute, st2, st1, URLRecord.isSpecial, hns_raw] using hall_p hsegs

/-! ## File States (`stepFileHost`, `stepFileSlash`, `stepFile`) -/

private theorem schemeRelativeFile_from_fileHost_sound
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {srStr : String} (d : ValidSchemeRelativeFile u srStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .fileHost) (herr : st.errs = [])
    (hptr : st.ptr = pref.length) (hbuf : st.buffer = "")
    (hspec : st.url.isSpecial = true) (hsch : st.url.scheme = "file")
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none)
    (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ ((schemeRelativeFileTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList)) base st =
      .ok (applyOptFrag
        (applyOptQuery q true
          { st.url with
              host := some (evalSchemeRelativeFile d).1
              path := .segments (evalSchemeRelativeFile d).2 }
          oq) of, []) := by
  have hsuf_hd : match (optQuerySuffix oq ++ optFragSuffix of).toList with
      | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
    have hok := optQueryFrag_head_ok (oq := oq) (of := of)
    cases h_oql : (optQuerySuffix oq ++ optFragSuffix of).toList with
    | nil => trivial
    | cons c _ =>
      rw [h_oql] at hok
      rcases hok with rfl | rfl <;> simp
  have hsp_raw : isSpecialScheme st.url.scheme = true := by
    simpa [URLRecord.isSpecial] using hspec
  cases d with
  | empty =>
    dsimp only [schemeRelativeFileTail, evalSchemeRelativeFile]
    rw [show "" ++ optQuerySuffix oq ++ optFragSuffix of = optQuerySuffix oq ++ optFragSuffix of from rfl]
    rw [fileHost_empty_to_pathStart_sound pref (optQuerySuffix oq ++ optFragSuffix of).toList
      st hst herr hptr hbuf hsuf_hd]
    let st1 : ParserMachineState :=
      { st with url := { st.url with host := some .empty }, buffer := "", state := .pathStart }
    have hsub := pathStart_sound_special_noPath (u := u) (q := q) (base := base) hq hf pref st1
      rfl herr hptr rfl (by simpa [st1, URLRecord.isSpecial] using hspec)
      (by simpa [st1] using hpath) hquery hfrag
    simpa [st1, URLRecord.isSpecial, hsp_raw] using hsub
  | hostOnly h _ hd =>
    dsimp only [schemeRelativeFileTail, evalSchemeRelativeFile]
    rw [String.append_assoc, String.toList_append, ← List.append_assoc]
    rw [fileHost_host_to_pathStart_sound hd pref (optQuerySuffix oq ++ optFragSuffix of).toList
      st hst herr hptr hbuf hsuf_hd]
    let pref1 := pref ++ h.toList
    let st1 : ParserMachineState :=
      { st with
          ptr := pref1.length
          url := { st.url with host := some (normalizeFileHost (evalHostGrammar hd)) }
          buffer := ""
          state := .pathStart }
    rw [List.append_assoc]
    have hsub := pathStart_sound_special_noPath (u := u) (q := q) (base := base) hq hf pref1 st1
      rfl herr rfl rfl (by simpa [st1, URLRecord.isSpecial] using hspec)
      (by simpa [st1] using hpath) hquery hfrag
    simpa [pref1, List.append_assoc, List.length_append, st1, URLRecord.isSpecial, hsp_raw] using hsub
  | hostAndPath h pathStr _ hd hpa =>
    dsimp only [schemeRelativeFileTail, evalSchemeRelativeFile]
    have hcat : (h ++ pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
        h.toList ++ (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
      simp [String.append_assoc, String.toList_append]
    rw [hcat, ← List.append_assoc]
    have hsl_head : match (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList with
        | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
      rcases hpa with ⟨body, hps, _⟩
      have hsl : pathStr.toList = '/' :: body.toList := by
        simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
          congrArg String.toList hps
      simp [String.append_assoc, String.toList_append, hsl]
    rw [fileHost_host_to_pathStart_sound hd pref
      (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList st hst herr hptr hbuf hsl_head]
    let pref1 := pref ++ h.toList
    let st1 : ParserMachineState :=
      { st with
          ptr := pref1.length
          url := { st.url with host := some (normalizeFileHost (evalHostGrammar hd)) }
          buffer := ""
          state := .pathStart }
    have hsub := pathStart_sound_withPath (u := u) (q := q) (base := base) hpa hq hf pref1 st1
      rfl herr rfl rfl (by simpa [st1] using hpath) hquery hfrag
    rw [hsch] at hsub
    simpa [pref1, List.append_assoc, List.length_append, st1, URLRecord.isSpecial, hsch,
      show isSpecialScheme "file" = true by decide] using hsub
  | pathOnly pathStr _ hpa =>
    dsimp only [schemeRelativeFileTail, evalSchemeRelativeFile]
    have hsl_head : match (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList with
        | [] => True | c :: _ => c = '/' ∨ c = '?' ∨ c = '#' := by
      rcases hpa with ⟨body, hps, _⟩
      have hsl : pathStr.toList = '/' :: body.toList := by
        simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
          congrArg String.toList hps
      simp [String.append_assoc, String.toList_append, hsl]
    rw [fileHost_empty_to_pathStart_sound pref
      (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList st hst herr hptr hbuf hsl_head]
    let st1 : ParserMachineState :=
      { st with url := { st.url with host := some .empty }, buffer := "", state := .pathStart }
    have hsub := pathStart_sound_withPath (u := u) (q := q) (base := base) hpa hq hf pref st1
      rfl herr hptr rfl (by simpa [st1] using hpath) hquery hfrag
    rw [hsch] at hsub
    simpa [st1, URLRecord.isSpecial, hsch, show isSpecialScheme "file" = true by decide] using hsub

private theorem schemeRelativeFile_from_fileHost_complete
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .fileHost) (hbuf : st.buffer = "")
    (hspec : st.url.isSpecial = true) (hsch : st.url.scheme = "file")
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (srStr tail : String) (oq of : Option String),
      srStr = "//" ++ tail ∧
      Nonempty (ValidSchemeRelativeFile u srStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (tail ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidSchemeRelativeFile u srStr),
        res = applyOptFrag
          (applyOptQuery q true
            { st.url with
                host := some (evalSchemeRelativeFile d).1
                path := .segments (evalSchemeRelativeFile d).2 }
            oq) of := by
  obtain ⟨hStr, st1, hor_h, hst1, _, hbuf1, hle1, hdrop1, hle_st1, hloop1, hdrop1_ok⟩ :=
    fileHost_complete hle hst hbuf hspec hloop
  have hsp_raw : isSpecialScheme st.url.scheme = true := by
    simpa [URLRecord.isSpecial] using hspec
  rcases hor_h with ⟨rfl, hurl1⟩ | ⟨⟨hd⟩, hall_h⟩
  · have hspec1 : st1.url.isSpecial = true := by rw [hurl1]; simpa [URLRecord.isSpecial] using hspec
    have hpath1 : st1.url.path = .segments [] := by rw [hurl1]; simpa using hpath
    have hquery1 : st1.url.query = none := by rw [hurl1]; simpa using hquery
    have hfrag1 : st1.url.fragment = none := by rw [hurl1]; simpa using hfrag
    rcases pathStart_complete hle_st1 hst1 hbuf1 hpath1 hquery1 hfrag1 hdrop1_ok hloop1 with
      ⟨pathStr, oq, of, ⟨hpa⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall_p⟩ |
      ⟨oq, of, ⟨hq⟩, ⟨hf⟩, hdrop_p, hres_p⟩
    · let srStr := "//" ++ pathStr
      let dw : ValidSchemeRelativeFile u srStr := .pathOnly pathStr rfl hpa
      refine ⟨srStr, pathStr, oq, of, rfl, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
      · rw [hdrop1, hdrop_p]; rfl
      · intro d'
        rw [ValidSchemeRelativeFile.unambiguous d' dw]
        have hres1 := hall_p hpa
        simpa [dw, evalSchemeRelativeFile, hurl1, hspec1, URLRecord.isSpecial, hsch,
          show isSpecialScheme "file" = true by decide] using hres1
    · let dw : ValidSchemeRelativeFile u "//" := .empty
      refine ⟨"//", "", oq, of, rfl, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
      · rw [hdrop1, hdrop_p]; rfl
      · intro d'
        rw [ValidSchemeRelativeFile.unambiguous d' dw]
        simpa [dw, evalSchemeRelativeFile, hurl1, hspec1, URLRecord.isSpecial, hsp_raw] using hres_p
  · have hurl1 := hall_h hd
    have hspec1 : st1.url.isSpecial = true := by rw [hurl1]; simpa [URLRecord.isSpecial] using hspec
    have hpath1 : st1.url.path = .segments [] := by rw [hurl1]; simpa using hpath
    have hquery1 : st1.url.query = none := by rw [hurl1]; simpa using hquery
    have hfrag1 : st1.url.fragment = none := by rw [hurl1]; simpa using hfrag
    rcases pathStart_complete hle_st1 hst1 hbuf1 hpath1 hquery1 hfrag1 hdrop1_ok hloop1 with
      ⟨pathStr, oq, of, ⟨hpa⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall_p⟩ |
      ⟨oq, of, ⟨hq⟩, ⟨hf⟩, hdrop_p, hres_p⟩
    · let tail := hStr ++ pathStr
      let srStr := "//" ++ tail
      let dw : ValidSchemeRelativeFile u srStr := .hostAndPath hStr pathStr String.append_assoc.symm hd hpa
      refine ⟨srStr, tail, oq, of, rfl, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
      · rw [hdrop1, hdrop_p]; simp [tail, String.append_assoc, String.toList_append]
      · intro d'
        rw [ValidSchemeRelativeFile.unambiguous d' dw]
        have hres1 := hall_p hpa
        simpa [dw, evalSchemeRelativeFile, hurl1, hspec1, URLRecord.isSpecial, hsch,
          show isSpecialScheme "file" = true by decide] using hres1
    · let srStr := "//" ++ hStr
      let dw : ValidSchemeRelativeFile u srStr := .hostOnly hStr rfl hd
      refine ⟨srStr, hStr, oq, of, rfl, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
      · rw [hdrop1, hdrop_p]; simp [String.append_assoc, String.toList_append]
      · intro d'
        rw [ValidSchemeRelativeFile.unambiguous d' dw]
        simpa [dw, evalSchemeRelativeFile, hurl1, hspec1, URLRecord.isSpecial, hsp_raw] using hres_p

private theorem fileSlash_sound_schemeRel
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {srStr : String} (d : ValidSchemeRelativeFile u srStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .fileSlash) (herr : st.errs = [])
    (hptr : st.ptr = (pref ++ ['/']).length) (hbuf : st.buffer = "")
    (hspec : st.url.isSpecial = true) (hsch : st.url.scheme = "file")
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none)
    (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        (applyOptQuery q true
          { st.url with
              host := some (evalSchemeRelativeFile d).1
              path := .segments (evalSchemeRelativeFile d).2 }
          oq) of, []) := by
  have hds := schemeRelativeFileTail_eq d
  have hcat : pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      (pref ++ ['/']) ++ '/' :: (schemeRelativeFileTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    conv => lhs; rw [hds]
    simp [String.append_assoc, String.toList_append]
  rw [hcat]
  let st1 : ParserMachineState := { st with state := .fileHost }
  have hstep : parserStep u q true
      ((pref ++ ['/']) ++ '/' :: (schemeRelativeFileTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList)
      base st = (st1, .advance) := by
    unfold parserStep; rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
    simp [st1, stepFileSlash, herr]
  rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
  rw [singleton_append_eq]
  exact schemeRelativeFile_from_fileHost_sound d hq hf ((pref ++ ['/']) ++ ['/'])
    { st1 with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) hbuf hspec hsch hpath hquery hfrag

private def fileBaseDriveAppend (b : URLRecord) (body : String) : List String :=
  if !startsWithWindowsDriveLetter body then
    match b.pathList with
    | h0 :: _ => if isNormalizedWindowsDriveLetter h0 then [h0] else []
    | [] => []
  else []

private theorem fileSlash_sound_pathAbs
    {u : UTS46} {q : QueryEncoder} {b : URLRecord} (hb_file : b.scheme = "file")
    {pathStr : String} (d : ValidPathAbsoluteNonAuth pathStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .fileSlash) (herr : st.errs = [])
    (hptr : st.ptr = (pref ++ ['/']).length) (hbuf : st.buffer = "")
    (hsch : st.url.scheme = "file") (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) (some b) st =
      .ok (applyOptFrag
        (applyOptQuery q true
          { st.url with
              host := b.host
              path := .segments (evalPathAbsoluteNonAuth "file" (match d with | .mk (.mk body _ _) _ => fileBaseDriveAppend b body) d) }
          oq) of, []) := by
  rcases d with ⟨⟨body, hps, hsegs⟩, hnot2⟩
  have hps_list : pathStr.toList = '/' :: body.toList := by
    simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
      congrArg String.toList hps
  have hcat : pref ++ (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      (pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    simp [String.append_assoc, String.toList_append, hps_list, List.append_assoc]
  rw [hcat]
  have hdrop_eq : ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList).drop st.ptr =
      (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    rw [hptr, drop_append_length]
  have hc_not_sl_bs : ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? ≠ some '/' ∧
      ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? ≠ some '\\' := by
    rw [hptr]
    cases hrem : (body ++ optQuerySuffix oq ++ optFragSuffix of).toList with
    | nil => simp
    | cons ch rem =>
      rw [getElem?_append_cons]
      have hch_ne_bs : ch ≠ '\\' := by
        have hmem : ch ∈ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by rw [hrem]; simp
        rw [String.toList_append, String.toList_append, List.mem_append, List.mem_append] at hmem
        rcases hmem with (h1 | h2) | h3
        · exact (validNonEmptySegs_no_q_hash_bs hsegs ch h1).2.2.1
        · exact (validOptQuery_no_hash_c0_tab_bs hq ch h2).2.2.2
        · exact (validOptFrag_no_c0_tab_bs hf ch h3).2.2
      refine ⟨?_, fun hce => by injection hce with h; exact hch_ne_bs h⟩
      intro hce; injection hce with h; subst h
      by_cases hbd0 : body.toList = []
      · have hoq : (optQuerySuffix oq ++ optFragSuffix of).toList = '/' :: rem := by
          simpa [String.append_assoc, String.toList_append, hbd0] using hrem
        have hok := optQueryFrag_head_ok (oq := oq) (of := of)
        rw [hoq] at hok; rcases hok with h | h <;> cases h
      · cases hbd : body.toList with
        | nil => exact absurd hbd hbd0
        | cons a tl =>
          have h1 : (body ++ optQuerySuffix oq ++ optFragSuffix of).toList = a :: (tl ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
            simp [String.append_assoc, String.toList_append, hbd]
          rw [h1] at hrem; injection hrem with ha; subst ha
          rw [hps_list, hbd] at hnot2; simp [startsWithDoubleSlash] at hnot2
  have hc_cond : ((((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? == some '/') ||
      (((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? == some '\\')) = false := by
    cases hx : ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? with
    | none => simp
    | some c =>
      have h1 : c ≠ '/' := fun he => hc_not_sl_bs.1 (by rw [hx, he])
      have h2 : c ≠ '\\' := fun he => hc_not_sl_bs.2 (by rw [hx, he])
      simp [beq_false_of_ne h1, beq_false_of_ne h2]
  have hwd_eq : startsWithWindowsDriveLetterChars
      (((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList).drop st.ptr) =
      startsWithWindowsDriveLetter body := by
    rw [hdrop_eq]
    exact startsWithWindowsDriveLetterChars_body_optQueryFrag
  let st1 : ParserMachineState :=
    { st with
        url := { st.url with host := b.host, path := .segments (fileBaseDriveAppend b body) }
        state := .path }
  have hstep : parserStep u q true
      ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)
      (some b) st = (st1, .reconsume) := by
    unfold parserStep; rw [hst]
    simp only [stepFileSlash, hc_cond, Bool.false_eq_true, ↓reduceIte, hb_file, beq_self_eq_true,
      hwd_eq, hpath, List.nil_append]
    cases hwd_b : startsWithWindowsDriveLetter body <;> cases hbp : b.pathList <;>
      simp [st1, fileBaseDriveAppend, hwd_b, hbp]
  rw [parserLoop_reconsume hstep]
  have hsub := path_segs_sound (u := u) (q := q) (base := some b) hsegs hq hf (pref ++ ['/'])
    { st1 with ptr := st.ptr } rfl herr hptr hbuf (fileBaseDriveAppend b body) rfl hquery hfrag
  simpa [st1, URLRecord.isSpecial, hsch, show isSpecialScheme "file" = true by decide,
    evalPathAbsoluteNonAuth, evalPathAbsolute] using hsub

private theorem fileSlash_complete
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (hb_file : ∀ b, base = some b → b.scheme = "file")
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .fileSlash)
    (hptr_pos : 0 < st.ptr) (hprev : cs[st.ptr - 1]? = some '/')
    (hbuf : st.buffer = "") (hspec : st.url.isSpecial = true) (hsch : st.url.scheme = "file")
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    (∃ (srStr : String) (oq of : Option String),
      Nonempty (ValidSchemeRelativeFile u srStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop (st.ptr - 1) = (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidSchemeRelativeFile u srStr),
        res = applyOptFrag
          (applyOptQuery q true
            { st.url with
                host := some (evalSchemeRelativeFile d).1
                path := .segments (evalSchemeRelativeFile d).2 }
            oq) of) ∨
    (∃ (pathStr body : String) (oq of : Option String),
      pathStr = "/" ++ body ∧
      Nonempty (ValidPathAbsoluteNonAuth pathStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop (st.ptr - 1) = (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidPathAbsoluteNonAuth pathStr),
        res = match base with
          | some b =>
            applyOptFrag
              (applyOptQuery q true
                { st.url with
                    host := b.host
                    path := .segments (evalPathAbsoluteNonAuth "file" (fileBaseDriveAppend b body) d) }
                oq) of
          | none =>
            applyOptFrag
              (applyOptQuery q true
                { st.url with path := .segments (evalPathAbsoluteNonAuth "file" [] d) }
                oq) of) := by
  have hprev_eq : cs.drop (st.ptr - 1) = '/' :: cs.drop st.ptr := by
    have hp1 : st.ptr = (st.ptr - 1) + 1 := by omega
    obtain ⟨p0, hp0_len, hp0_eq⟩ := slice_decompose (by omega : st.ptr - 1 ≤ cs.length)
    cases hd0 : cs.drop (st.ptr - 1) with
    | nil =>
      have hlen := congrArg List.length hp0_eq
      rw [hd0, List.length_append, List.length_nil, Nat.add_zero] at hlen
      have hnone : cs[st.ptr - 1]? = none := List.getElem?_eq_none (by omega)
      rw [hprev] at hnone; contradiction
    | cons a rem0 =>
      have hcons : cs = p0 ++ a :: rem0 := by rw [hp0_eq, hd0]
      have hget : cs[st.ptr - 1]? = some a := by rw [hcons, ← hp0_len, getElem?_append_cons]
      rw [hprev] at hget; injection hget with ha; subst ha
      have hds : cs.drop st.ptr = rem0 := by rw [hp1, hcons, ← hp0_len, drop_succ_append_cons]
      rw [hds]
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  have finish_non_slash : ∀ (c? : Option Char),
      (match c? with
       | none => cs.drop st.ptr = []
       | some ch => ∃ rem, cs.drop st.ptr = ch :: rem ∧ ch ≠ '/' ∧ ch ≠ '\\') →
      parserStep u q true cs base st = stepFileSlash c? (cs.drop st.ptr) base st →
      (∃ (pathStr body : String) (oq of : Option String),
        pathStr = "/" ++ body ∧
        Nonempty (ValidPathAbsoluteNonAuth pathStr) ∧
        Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
        cs.drop (st.ptr - 1) = (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
        ∀ (d : ValidPathAbsoluteNonAuth pathStr),
          res = match base with
            | some b =>
              applyOptFrag
                (applyOptQuery q true
                  { st.url with
                      host := b.host
                      path := .segments (evalPathAbsoluteNonAuth "file" (fileBaseDriveAppend b body) d) }
                  oq) of
            | none =>
              applyOptFrag
                (applyOptQuery q true
                  { st.url with path := .segments (evalPathAbsoluteNonAuth "file" [] d) }
                  oq) of) := by
    intro c? hc? hstep_eq
    have hc_cond : (c? == some '/' || c? == some '\\') = false := by
      cases c? with
      | none => rfl
      | some ch =>
        rcases hc? with ⟨_, _, h1, h2⟩
        simp [beq_false_of_ne h1, beq_false_of_ne h2]
    unfold stepFileSlash at hstep_eq
    simp only [hc_cond, Bool.false_eq_true, ↓reduceIte] at hstep_eq
    have mk_not2 : ∀ (segStr : String) (oq of : Option String),
        cs.drop st.ptr = (segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList →
        !startsWithDoubleSlash ("/" ++ segStr).toList = true := by
      intro segStr oq of hdrop_p
      have hsl : ("/" ++ segStr).toList = '/' :: segStr.toList := by
        simp [String.toList_append, show ("/" : String).toList = ['/'] from rfl]
      rw [hsl]
      cases c? with
      | none =>
        rw [hc?] at hdrop_p
        have hlen := congrArg List.length hdrop_p.symm
        simp only [String.toList_append, List.length_append, List.length_nil, Nat.add_eq_zero_iff] at hlen
        have hseg0 : segStr = "" := String.toList_inj.mp (List.length_eq_zero_iff.mp hlen.1.1)
        subst hseg0; decide
      | some ch =>
        rcases hc? with ⟨rem, hdp, h1, _⟩
        cases hseg : segStr.toList with
        | nil => simp [startsWithDoubleSlash]
        | cons a tl =>
          have h1' : cs.drop st.ptr = a :: (tl ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
            simpa [String.append_assoc, String.toList_append, hseg] using hdrop_p
          rw [hdp] at h1'; injection h1' with ha; subst ha
          simp [startsWithDoubleSlash, h1]
    cases base with
    | none =>
      let st1 : ParserMachineState := { st with state := .path }
      have hstep1 : parserStep u q true cs none st = (st1, .reconsume) := hstep_eq
      rw [parserLoop_reconsume hstep1] at hloop
      let st2 : ParserMachineState := { st1 with ptr := st.ptr }
      obtain ⟨segStr, oq, of, ⟨hsegs⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall_p⟩ :=
        path_loop_complete (st := st2) hle rfl hbuf hpath hquery hfrag hloop
      let hpathStr : ValidPathAbsolute ("/" ++ segStr) := .mk segStr rfl hsegs
      let dw : ValidPathAbsoluteNonAuth ("/" ++ segStr) := .mk hpathStr (mk_not2 segStr oq of hdrop_p)
      refine ⟨"/" ++ segStr, segStr, oq, of, rfl, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
      · rw [hprev_eq, hdrop_p]
        simp [String.append_assoc, String.toList_append, show ("/" : String).toList = ['/'] from rfl]
      · intro d'
        rw [ValidPathAbsoluteNonAuth.unambiguous d' dw]
        simpa [dw, evalPathAbsoluteNonAuth, evalPathAbsolute, st2, st1, URLRecord.isSpecial,
          hsch, show isSpecialScheme "file" = true by decide] using hall_p hsegs
    | some b =>
      have hbf : b.scheme = "file" := hb_file b rfl
      simp only [hbf, beq_self_eq_true, ↓reduceIte, hpath, List.nil_append] at hstep_eq
      let driveAppend : List String :=
        if !startsWithWindowsDriveLetterChars (cs.drop st.ptr) then
          match b.pathList.head? with
          | some h0 => if isNormalizedWindowsDriveLetter h0 then [h0] else []
          | none => []
        else []
      let st1 : ParserMachineState :=
        { st with
            url := { st.url with host := b.host, path := .segments driveAppend }
            state := .path }
      have hstep1 : parserStep u q true cs (some b) st = (st1, .reconsume) := hstep_eq
      rw [parserLoop_reconsume hstep1] at hloop
      let st2 : ParserMachineState := { st1 with ptr := st.ptr }
      obtain ⟨segStr, oq, of, ⟨hsegs⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall_p⟩ :=
        path_loop_complete (st := st2) hle rfl hbuf rfl hquery hfrag hloop
      have hdrive_eq : driveAppend = fileBaseDriveAppend b segStr := by
        have hwd_eq : startsWithWindowsDriveLetterChars (cs.drop st.ptr) =
            startsWithWindowsDriveLetter segStr := by
          rw [hdrop_p]
          exact startsWithWindowsDriveLetterChars_body_optQueryFrag
        dsimp only [driveAppend, fileBaseDriveAppend]
        rw [hwd_eq]
        cases b.pathList <;> rfl
      let hpathStr : ValidPathAbsolute ("/" ++ segStr) := .mk segStr rfl hsegs
      let dw : ValidPathAbsoluteNonAuth ("/" ++ segStr) := .mk hpathStr (mk_not2 segStr oq of hdrop_p)
      refine ⟨"/" ++ segStr, segStr, oq, of, rfl, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
      · rw [hprev_eq, hdrop_p]
        simp [String.append_assoc, String.toList_append, show ("/" : String).toList = ['/'] from rfl]
      · intro d'
        rw [ValidPathAbsoluteNonAuth.unambiguous d' dw]
        have hres1 := hall_p hsegs
        rw [hdrive_eq] at hres1
        simpa [dw, evalPathAbsoluteNonAuth, evalPathAbsolute, st2, st1, URLRecord.isSpecial,
          hsch, show isSpecialScheme "file" = true by decide] using hres1
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have hlen := congrArg List.length hcs_eq
      rw [hdrop] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    have hstep : parserStep u q true cs base st = stepFileSlash none (cs.drop st.ptr) base st := by
      have hdl : cs.drop st.ptr = cs.drop cs.length := by rw [hptr_eq]
      rw [hdl]; unfold parserStep; rw [hst, hptr_eq, getElem?_length_none]
    exact Or.inr (finish_non_slash none hdrop hstep)
  | cons ch rem =>
    have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hch_sl : ch = '/'
    · subst hch_sl
      let st1 : ParserMachineState := { st with state := .fileHost }
      have hstep : parserStep u q true cs base st = (st1, .advance) := by
        unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        simp [st1, stepFileSlash, errs_nil_of_loop_ok hloop]
      rw [parserLoop_advance_lt hstep hlt] at hloop
      let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
      have hle2 : st2.ptr ≤ cs.length := Nat.succ_le_of_lt hlt
      obtain ⟨srStr, tail, oq, of, hsr_eq, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop2, hall2⟩ :=
        schemeRelativeFile_from_fileHost_complete hle2 rfl hbuf hspec hsch hpath hquery hfrag hloop
      have hdrop2_eq : cs.drop st2.ptr = rem := by
        have hp2 : st2.ptr = st.ptr + 1 := rfl
        rw [hp2, hcs_cons, ← hpref_len, drop_succ_append_cons]
      rw [hdrop2_eq] at hdrop2
      refine Or.inl ⟨srStr, oq, of, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, ?_, hall2⟩
      rw [hprev_eq, hdrop, hdrop2, hsr_eq]
      simp [String.append_assoc, String.toList_append, show ("//" : String).toList = ['/', '/'] from rfl]
    · by_cases hch_bs : ch = '\\'
      · exfalso
        subst hch_bs
        have hstep_full : parserStep u q true cs base st =
            ((stepFileSlash (some '\\') (cs.drop st.ptr) base st).1,
             (stepFileSlash (some '\\') (cs.drop st.ptr) base st).2) := by
          unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
        have herr2 : (stepFileSlash (some '\\') (cs.drop st.ptr) base st).1.errs =
            st.errs ++ [.invalidReverseSolidus] := by
          simp [stepFileSlash]
        rw [herr2] at herr1
        simp at herr1
      · have hstep : parserStep u q true cs base st = stepFileSlash (some ch) (cs.drop st.ptr) base st := by
          unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        exact Or.inr (finish_non_slash (some ch) ⟨rem, hdrop, hch_sl, hch_bs⟩ hstep)

private theorem file_schemeRel_sound
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {srStr : String} (d : ValidSchemeRelativeFile u srStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .file) (herr : st.errs = [])
    (hptr : st.ptr = pref.length) (hbuf : st.buffer = "")
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none)
    (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) base st =
      .ok (applyOptFrag
        (applyOptQuery q true
          { st.url with
              scheme := "file"
              host := some (evalSchemeRelativeFile d).1
              path := .segments (evalSchemeRelativeFile d).2 }
          oq) of, []) := by
  have hds := schemeRelativeFileTail_eq d
  have hcat : pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      pref ++ '/' :: ('/' :: (schemeRelativeFileTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList) := by
    conv => lhs; rw [hds]
    simp [String.append_assoc, String.toList_append]
  rw [hcat]
  let st1 : ParserMachineState :=
    { st with
        url := { st.url with scheme := "file", host := some .empty }
        state := .fileSlash }
  have hstep : parserStep u q true
      (pref ++ '/' :: ('/' :: (schemeRelativeFileTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList))
      base st = (st1, .advance) := by
    unfold parserStep; rw [hst, hptr, getElem?_append_cons]
    simp [st1, stepFile, herr]
  rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
  have hsub := fileSlash_sound_schemeRel (u := u) (q := q) (base := base) d hq hf
    pref { st1 with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) hbuf
    (by simp [st1, URLRecord.isSpecial, isSpecialScheme]) rfl
    (by simp [st1, hpath]) hquery hfrag
  rw [hcat] at hsub
  simpa [st1] using hsub

private theorem file_schemeRel_complete
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .file)
    (hds : startsWithDoubleSlash (cs.drop st.ptr) = true)
    (hbuf : st.buffer = "") (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (srStr : String) (oq of : Option String),
      Nonempty (ValidSchemeRelativeFile u srStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop st.ptr = (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidSchemeRelativeFile u srStr),
        res = applyOptFrag
          (applyOptQuery q true
            { st.url with
                scheme := "file"
                host := some (evalSchemeRelativeFile d).1
                path := .segments (evalSchemeRelativeFile d).2 }
            oq) of := by
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  cases hdrop : cs.drop st.ptr with
  | nil => rw [hdrop] at hds; simp [startsWithDoubleSlash] at hds
  | cons c1 rem1 =>
    cases rem1 with
    | nil => rw [hdrop] at hds; simp [startsWithDoubleSlash] at hds
    | cons c2 rem2 =>
      rw [hdrop] at hds
      have hc1 : c1 = '/' := by
        by_cases h : c1 = '/'
        · exact h
        · simp [startsWithDoubleSlash, h] at hds
      subst hc1
      have hc2 : c2 = '/' := by
        by_cases h : c2 = '/'
        · exact h
        · simp [startsWithDoubleSlash, h] at hds
      subst hc2
      have hcs1 : cs = pref ++ '/' :: ('/' :: rem2) := by rw [hcs_eq, hdrop]
      have hlt1 : st.ptr < cs.length := by rw [hcs1, ← hpref_len]; exact append_length_lt_cons _ _ _
      let st1 : ParserMachineState :=
        { st with
            url := { st.url with scheme := "file", host := some .empty }
            state := .fileSlash }
      have hstep1 : parserStep u q true cs base st = (st1, .advance) := by
        unfold parserStep; rw [hst, hcs1, ← hpref_len, getElem?_append_cons]
        simp [st1, stepFile, errs_nil_of_loop_ok hloop]
      rw [parserLoop_advance_lt hstep1 hlt1] at hloop
      let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
      have hlt2 : st2.ptr < cs.length := by
        have hp2 : st2.ptr = st.ptr + 1 := rfl
        rw [hp2, hcs1, ← hpref_len, List.length_append]
        simp
      let st3 : ParserMachineState := { st2 with state := .fileHost }
      have hdrop2 : cs.drop st2.ptr = '/' :: rem2 := by
        have hp2 : st2.ptr = st.ptr + 1 := rfl
        rw [hp2, hcs1, ← hpref_len, drop_succ_append_cons]
      have hstep2 : parserStep u q true cs base st2 = (st3, .advance) := by
        unfold parserStep
        have hst2 : st2.state = .fileSlash := rfl
        rw [hst2]
        have hp2 : st2.ptr = pref.length + 1 := by simp [st2, hpref_len]
        have hget : cs[st2.ptr]? = some '/' := by
          rw [hcs1, hp2]; simp
        rw [hget, hdrop2]
        simp [st3, st2, stepFileSlash]
      rw [parserLoop_advance_lt hstep2 hlt2] at hloop
      let st4 : ParserMachineState := { st3 with ptr := st2.ptr + 1 }
      have hle4 : st4.ptr ≤ cs.length := Nat.succ_le_of_lt hlt2
      obtain ⟨srStr, tail, oq, of, hsr_eq, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop4, hall4⟩ :=
        schemeRelativeFile_from_fileHost_complete hle4 rfl hbuf
          (by simp [st4, st3, st2, st1, URLRecord.isSpecial, isSpecialScheme]) rfl
          (by simp [st4, st3, st2, st1, hpath]) hquery hfrag hloop
      have hdrop4_eq : cs.drop st4.ptr = rem2 := by
        have hp4 : st4.ptr = pref.length + 2 := by simp [st4, st2, hpref_len]
        rw [hp4, hcs1]; simp
      rw [hdrop4_eq] at hdrop4
      refine ⟨srStr, oq, of, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
      · rw [hdrop4, hsr_eq]
        simp [String.append_assoc, String.toList_append, show ("//" : String).toList = ['/', '/'] from rfl]
      · intro d'
        simpa [st4, st3, st2, st1] using hall4 d'

private theorem file_relative_sound
    {u : UTS46} {q : QueryEncoder} {b : URLRecord}
    (hb_inv : URLInvariant b) (hb_file : b.scheme = "file")
    {relStr : String} (d : ValidRelativeURL u b relStr) {of : Option String} (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .file) (herr : st.errs = [])
    (hptr : st.ptr = pref.length) (hbuf : st.buffer = "")
    (huser : st.url.username = "") (hpw : st.url.password = "") (hport : st.url.port = none)
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none)
    (hfrag : st.url.fragment = none) :
    parserLoop u q true (pref ++ (relStr ++ optFragSuffix of).toList) (some b) st =
      .ok (evalRelativeURLWithFragment q (.nonOpaqueBase (by
          cases hp : b.path with
          | segments _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp]
          | «opaque» _ =>
            have hv := hb_inv.path_valid
            have hsp : b.isSpecial = true := by simp [URLRecord.isSpecial, hb_file, isSpecialScheme]
            rw [hp, hsp] at hv; simp at hv)
        relStr of hf rfl d), []) := by
  have hb_nonopaque : ∃ bsegs, b.path = .segments bsegs := by
    cases hp : b.path with
    | segments bsegs => exact ⟨bsegs, rfl⟩
    | «opaque» _ =>
      have hv := hb_inv.path_valid
      have hsp : b.isSpecial = true := by simp [URLRecord.isSpecial, hb_file, isSpecialScheme]
      rw [hp, hsp] at hv; simp at hv
  rcases hb_nonopaque with ⟨bsegs, hb_path⟩
  have eval_frag_eq : ∀ {of' : Option String} (hf' : ValidOptFrag of')
      (hb_no : b.hasOpaquePath = false) {rStr : String} (d' : ValidRelativeURL u b rStr),
      evalRelativeURLWithFragment q (.nonOpaqueBase hb_no rStr of' hf' rfl d') =
        applyOptFrag (evalRelativeURL q d') of' := by
    intro of' hf' hb_no rStr d'
    dsimp only [evalRelativeURLWithFragment]
    cases hf' <;> rfl
  rcases d with ⟨body, oq, hq, hs_rel, hbody⟩
  conv => lhs; rw [hs_rel, String.append_assoc]
  cases hbody with
  | schemeRelSpecial _ hnef _ => exact absurd hb_file hnef
  | schemeRelFile _ srf =>
    have hsub := file_schemeRel_sound (u := u) (q := q) (base := some b) srf hq hf pref st
      hst herr hptr hbuf hpath hquery hfrag
    rw [String.append_assoc] at hsub
    have heq_url : { st.url with
        scheme := "file", host := some (evalSchemeRelativeFile srf).1,
        path := .segments (evalSchemeRelativeFile srf).2 } =
      { scheme := "file", host := some (evalSchemeRelativeFile srf).1,
        port := none, path := .segments (evalSchemeRelativeFile srf).2, query := none } := by
      cases hst_url : st.url
      simp [hst_url] at huser hpw hport hquery hfrag
      simp [huser, hpw, hport, hquery, hfrag]
    have hq_eq : applyOptQuery q true
        { scheme := "file", host := some (evalSchemeRelativeFile srf).1,
          port := none, path := .segments (evalSchemeRelativeFile srf).2, query := none } oq =
      { scheme := "file", host := some (evalSchemeRelativeFile srf).1,
        port := none, path := .segments (evalSchemeRelativeFile srf).2,
        query := evalOptQuery q (isSpecialScheme b.scheme) hq } := by
      cases hq <;> simp [applyOptQuery, evalOptQuery, hb_file, isSpecialScheme]
    rw [heq_url, hq_eq] at hsub
    rw [eval_frag_eq]
    dsimp only [evalRelativeURL]
    exact hsub
  | schemeRelOther hns _ =>
    rw [hb_file] at hns
    exact absurd hns (by decide)
  | pathAbs dpa =>
    rcases dpa with ⟨⟨pbody, hps, hsegs⟩, hnot2⟩
    have hps_list : body.toList = '/' :: pbody.toList := by
      simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
        congrArg String.toList hps
    have hcat : pref ++ (body ++ (optQuerySuffix oq ++ optFragSuffix of)).toList =
        pref ++ '/' :: (pbody ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
      simp [String.append_assoc, String.toList_append, hps_list]
    rw [hcat]
    let st1 : ParserMachineState :=
      { st with
          url := { st.url with scheme := "file", host := some .empty }
          state := .fileSlash }
    have hstep : parserStep u q true
        (pref ++ '/' :: (pbody ++ optQuerySuffix oq ++ optFragSuffix of).toList)
        (some b) st = (st1, .advance) := by
      unfold parserStep; rw [hst, hptr, getElem?_append_cons]
      simp [st1, stepFile, herr]
    rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
    have hsub := fileSlash_sound_pathAbs (u := u) (q := q) hb_file
      (.mk (.mk pbody hps hsegs) hnot2) hq hf pref { st1 with ptr := st.ptr + 1 }
      rfl herr (by simp [hptr]) hbuf rfl (by simp [st1, hpath]) hquery hfrag
    rw [String.append_assoc, hcat] at hsub
    rw [hsub]
    congr 1
    rw [eval_frag_eq]
    dsimp only [evalRelativeURL]
    simp only [hb_file, beq_self_eq_true, ↓reduceIte]
    have heq_rec : { st1.url with
          host := b.host,
          path := .segments (evalPathAbsoluteNonAuth "file" (fileBaseDriveAppend b pbody)
            (.mk (.mk pbody hps hsegs) hnot2)) } =
        { scheme := "file", host := b.host,
          path := .segments (evalPathSegs "file" (fileBaseDriveAppend b pbody) hsegs) } := by
      cases hst_url : st.url
      simp [hst_url] at huser hpw hport hquery hfrag
      simp [st1, hst_url, huser, hpw, hport, hquery, hfrag, evalPathAbsoluteNonAuth, evalPathAbsolute]
    rw [heq_rec]
    cases hq <;>
      (simp [applyOptQuery, evalOptQuery, fileBaseDriveAppend, URLRecord.pathList,
        URLPath.segmentsList, hb_path]
       cases startsWithWindowsDriveLetter pbody <;> cases bsegs <;> simp)
  | pathRel drel =>
    rcases drel with ⟨⟨hsegs, hns_sl⟩, hnosch⟩
    by_cases he : body = ""
    · subst he
      have hzero : ("" ++ (optQuerySuffix oq ++ optFragSuffix of)).toList =
          (optQuerySuffix oq ++ optFragSuffix of).toList := by simp
      rw [hzero]
      let url2 : URLRecord :=
        { st.url with scheme := "file", host := b.host, path := b.path, query := b.query }
      have hurl2_spec : url2.isSpecial = true := by simp [url2, URLRecord.isSpecial, isSpecialScheme]
      cases hq with
      | @some qStr hq' =>
        have hq_list : (optQuerySuffix (some qStr) ++ optFragSuffix of).toList =
            '?' :: (qStr ++ optFragSuffix of).toList := by
          simp [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl]
        rw [hq_list]
        let st1 : ParserMachineState := { st with url := { url2 with query := some "" }, state := .query }
        have hstep : parserStep u q true (pref ++ '?' :: (qStr ++ optFragSuffix of).toList) (some b) st =
            (st1, .advance) := by
          unfold parserStep; rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
          simp [st1, url2, stepFile, hb_file]
        rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
        rw [singleton_append_eq]
        have hsub := query_loop_sound (u := u) (q := q) (base := some b) hq' hf (pref ++ ['?'])
          { st1 with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) hbuf rfl hfrag
        rw [hsub]
        congr 1
        rw [eval_frag_eq]
        dsimp only [evalRelativeURL]
        cases hst_url : st.url
        simp [hst_url] at huser hpw hport hfrag
        simp [st1, url2, hst_url, URLRecord.isSpecial, isSpecialScheme, evalOptQuery, hb_file, huser, hpw, hport, hfrag]
      | none =>
        cases hf with
        | @some fStr hf' =>
          have hf_list : (optQuerySuffix none ++ optFragSuffix (some fStr)).toList = '#' :: fStr.toList := by
            simp [optQuerySuffix, optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl]
          rw [hf_list]
          let st1 : ParserMachineState := { st with url := { url2 with fragment := some "" }, state := .fragment }
          have hstep : parserStep u q true (pref ++ '#' :: fStr.toList) (some b) st = (st1, .advance) := by
            unfold parserStep; rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
            simp [st1, url2, stepFile, hb_file]
          rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
          rw [singleton_append_eq]
          have hsub := fragment_loop_sound (u := u) (q := q) (base := some b) hf' (pref ++ ['#'])
            { st1 with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) rfl
          rw [hsub]
          congr 1
          dsimp only [evalRelativeURLWithFragment, evalRelativeURL]
          cases hst_url : st.url
          simp [hst_url] at huser hpw hport
          simp [st1, url2, hst_url, hb_file, huser, hpw, hport]
        | none =>
          have hnil : (optQuerySuffix none ++ optFragSuffix none).toList = [] := rfl
          rw [hnil, List.append_nil]
          let st1 : ParserMachineState := { st with url := url2 }
          have hstep : parserStep u q true pref (some b) st = (st1, .advance) := by
            have hdl : pref.drop st.ptr = [] := by rw [hptr]; exact List.drop_length
            unfold parserStep; rw [hst, hptr, getElem?_length_none, ← hptr, hdl]
            simp [st1, url2, stepFile, hb_file]
          rw [parserLoop_advance_eof hstep (by rw [hptr]; exact Nat.lt_irrefl _)]
          rw [eval_frag_eq]
          dsimp only [evalRelativeURL]
          simp [st1, url2, hb_file, applyOptFrag, huser, hpw, hport, hfrag, herr]
    · have hbd_ne : body.toList ≠ [] := fun h0 => he (String.toList_inj.mp (by simpa using h0))
      cases hb_cs : body.toList with
      | nil => exact absurd hb_cs hbd_ne
      | cons ch rem =>
        have hch_ne : ch ≠ '/' ∧ ch ≠ '\\' ∧ ch ≠ '?' ∧ ch ≠ '#' := by
          have hmem : ch ∈ body.toList := by rw [hb_cs]; simp
          have hprops := validNonEmptySegs_no_q_hash_bs hsegs ch hmem
          refine ⟨fun h => by rw [hb_cs, h] at hns_sl; simp [startsWithSlash] at hns_sl,
            hprops.2.2.1, hprops.1, hprops.2.1⟩
        have hcat : pref ++ (body ++ (optQuerySuffix oq ++ optFragSuffix of)).toList =
            pref ++ ch :: (rem ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
          simp [String.toList_append, hb_cs]
        have hwd_f : startsWithWindowsDriveLetterChars
            ((pref ++ (body ++ (optQuerySuffix oq ++ optFragSuffix of)).toList).drop st.ptr) = false := by
          rw [hptr, drop_append_length, ← String.append_assoc]
          exact validPathRelativeSchemeless_not_windowsDriveLetter ⟨⟨hsegs, hns_sl⟩, hnosch⟩ oq of
        let url3 : URLRecord :=
          { st.url with scheme := "file", host := b.host, path := b.path, query := none }
        let st1 : ParserMachineState := { st with url := url3.shortenPath, state := .path }
        have hstep : parserStep u q true
            (pref ++ (body ++ (optQuerySuffix oq ++ optFragSuffix of)).toList)
            (some b) st = (st1, .reconsume) := by
          have hwd_f' : startsWithWindowsDriveLetterChars
              (ch :: (rem ++ ((optQuerySuffix oq).toList ++ (optFragSuffix of).toList))) = false := by
            simpa [hptr, hb_cs, String.toList_append] using hwd_f
          rw [hcat]
          unfold parserStep
          rw [hst, hptr, getElem?_append_cons]
          simp [st1, url3, stepFile, hb_file, hch_ne.1, hch_ne.2.1, hch_ne.2.2.1, hch_ne.2.2.2, hwd_f']
        rw [parserLoop_reconsume hstep]
        have hpath_st1 : st1.url.path = .segments (URLRecord.shortenPathList "file" b.pathList) := by
          simp [st1, url3, URLRecord.shortenPath, hb_path, URLRecord.pathList, URLPath.segmentsList]
        have hquery_st1 : st1.url.query = none := by
          simp [st1, url3, URLRecord.shortenPath, hb_path]
        have hfrag_st1 : st1.url.fragment = none := by
          simp [st1, url3, URLRecord.shortenPath, hb_path, hfrag]
        have hsub := path_segs_sound (u := u) (q := q) (base := some b) hsegs hq hf pref
          { st1 with ptr := st.ptr } rfl herr hptr hbuf
          (URLRecord.shortenPathList "file" b.pathList) hpath_st1 hquery_st1 hfrag_st1
        rw [String.append_assoc] at hsub
        rw [hsub]
        congr 1
        rw [eval_frag_eq]
        dsimp only [evalRelativeURL]
        have hbe_f : (body == "") = false := beq_false_of_ne he
        simp only [hbe_f, Bool.false_eq_true, ↓reduceIte, hb_file, beq_self_eq_true]
        simp [st1, url3, URLRecord.shortenPath, hb_path, URLRecord.isSpecial, isSpecialScheme,
          evalOptQuery, huser, hpw, hport, hfrag]
        cases hq <;> rfl

private theorem file_relative_complete
    {u : UTS46} {q : QueryEncoder} {b : URLRecord}
    (hb_inv : URLInvariant b) (hb_file : b.scheme = "file")
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .file)
    (hnosch : startsWithSchemeColon (cs.drop st.ptr) = false)
    (hbuf : st.buffer = "") (huser : st.url.username = "") (hpw : st.url.password = "")
    (hport : st.url.port = none) (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs (some b) st = .ok (res, [])) :
    ∃ (relStr : String) (of : Option String) (hf : Nonempty (ValidOptFrag of))
      (d : ValidRelativeURL u b relStr),
      cs.drop st.ptr = (relStr ++ optFragSuffix of).toList ∧
      res = evalRelativeURLWithFragment q
        (.nonOpaqueBase (by
          cases hp : b.path with
          | segments _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp]
          | «opaque» _ =>
            have hv := hb_inv.path_valid
            have hsp : b.isSpecial = true := by simp [URLRecord.isSpecial, hb_file, isSpecialScheme]
            rw [hp, hsp] at hv; simp at hv)
          relStr of (Classical.choice hf) rfl d) := by
  have hb_nonopaque : ∃ bsegs, b.path = .segments bsegs := by
    cases hp : b.path with
    | segments bsegs => exact ⟨bsegs, rfl⟩
    | «opaque» _ =>
      have hv := hb_inv.path_valid
      have hsp : b.isSpecial = true := by simp [URLRecord.isSpecial, hb_file, isSpecialScheme]
      rw [hp, hsp] at hv; simp at hv
  rcases hb_nonopaque with ⟨bsegs, hb_path⟩
  have eval_frag_apply : ∀ {of : Option String} (hf' : Nonempty (ValidOptFrag of))
      (hb_no : b.hasOpaquePath = false) {relStr : String} (d : ValidRelativeURL u b relStr),
      evalRelativeURLWithFragment q (.nonOpaqueBase hb_no relStr of (Classical.choice hf') rfl d) =
        applyOptFrag (evalRelativeURL q d) of := by
    intro of hf' hb_no relStr d
    dsimp only [evalRelativeURLWithFragment]
    cases (Classical.choice hf') <;> rfl
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  have hempty_rel : ValidPathRelative "" := .mk (.single (.mk [] rfl rfl)) (by decide)
  have hempty_rsl : ValidPathRelativeSchemeless "" := .mk hempty_rel (by decide)
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have hlen := congrArg List.length hcs_eq
      rw [hdrop] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    let url2 : URLRecord :=
      { st.url with scheme := "file", host := b.host, path := b.path, query := b.query }
    let st1 : ParserMachineState := { st with url := url2 }
    have hstep : parserStep u q true cs (some b) st = (st1, .advance) := by
      have hdlen : cs.drop cs.length = [] := by rw [← hptr_eq]; exact hdrop
      unfold parserStep; rw [hst, hptr_eq, getElem?_length_none, hdlen]
      simp [st1, url2, stepFile, hb_file]
    rw [parserLoop_advance_eof hstep (by rw [hptr_eq]; exact Nat.lt_irrefl _)] at hloop
    injection hloop with hp
    have hres : res = url2 := (congrArg Prod.fst hp).symm
    let d : ValidRelativeURL u b "" := .mk "" none .none rfl (.pathRel hempty_rsl)
    refine ⟨"", none, ⟨.none⟩, d, by rfl, ?_⟩
    rw [eval_frag_apply]
    simp [hres, url2, applyOptFrag, evalRelativeURL, d, hb_file, huser, hpw, hport, hfrag]
  | cons ch rem =>
    have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hch_sl : ch = '/'
    · subst hch_sl
      let st1 : ParserMachineState :=
        { st with
            url := { st.url with scheme := "file", host := some .empty }
            state := .fileSlash }
      have hstep : parserStep u q true cs (some b) st = (st1, .advance) := by
        unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        simp [st1, stepFile, errs_nil_of_loop_ok hloop]
      rw [parserLoop_advance_lt hstep hlt] at hloop
      let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
      have hle2 : st2.ptr ≤ cs.length := Nat.succ_le_of_lt hlt
      have hprev : cs[st2.ptr - 1]? = some '/' := by
        have hp2 : st2.ptr - 1 = pref.length := by simp [st2, hpref_len]
        rw [hp2, hcs_cons]; exact getElem?_append_cons pref '/' rem
      rcases fileSlash_complete (fun b' hb' => by cases hb'; exact hb_file)
          hle2 rfl (by simp [st2]) hprev hbuf
          (by simp [st2, st1, URLRecord.isSpecial, isSpecialScheme]) rfl
          (by simp [st2, st1, hpath]) hquery hfrag hloop with
        ⟨srStr, oq, of, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop_s, hall_s⟩ |
        ⟨pathStr, pbody, oq, of, hps, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop_s, hall_s⟩
      · let relStr := srStr ++ optQuerySuffix oq
        let d : ValidRelativeURL u b relStr := .mk srStr oq hq rfl (.schemeRelFile hb_file hd)
        refine ⟨relStr, of, ⟨hf⟩, d, ?_, ?_⟩
        · have hsub : st2.ptr - 1 = st.ptr := by simp [st2]
          rw [hsub] at hdrop_s
          rw [← hdrop, hdrop_s, String.append_assoc]
        · have hres1 := hall_s hd
          rw [eval_frag_apply]
          dsimp only [evalRelativeURL]
          rw [hres1]
          cases hq <;> simp [d, st2, st1, hb_file, applyOptQuery, evalOptQuery, isSpecialScheme,
            huser, hpw, hport, hquery, hfrag]
      · let relStr := pathStr ++ optQuerySuffix oq
        let d : ValidRelativeURL u b relStr := .mk pathStr oq hq rfl (.pathAbs hd)
        refine ⟨relStr, of, ⟨hf⟩, d, ?_, ?_⟩
        · have hsub : st2.ptr - 1 = st.ptr := by simp [st2]
          rw [hsub] at hdrop_s
          rw [← hdrop, hdrop_s]
        · have hres1 := hall_s hd
          rw [eval_frag_apply]
          dsimp only [evalRelativeURL]
          simp only [hb_file, beq_self_eq_true, ↓reduceIte]
          rcases hd with ⟨⟨pbody', hps', hsegs'⟩, hnot2⟩
          have hp_eq : pbody' = pbody := by
            have := congrArg String.toList (hps'.symm.trans hps)
            simp [String.toList_append, show ("/" : String).toList = ['/'] from rfl] at this
            exact String.toList_inj.mp this
          subst hp_eq
          rw [hres1]
          cases hq <;>
            (simp [d, st2, st1, evalPathAbsoluteNonAuth, evalPathAbsolute, fileBaseDriveAppend,
              URLRecord.pathList, URLPath.segmentsList, hb_path, applyOptQuery, evalOptQuery,
              huser, hpw, hport, hquery, hfrag]
             cases startsWithWindowsDriveLetter pbody' <;> cases bsegs <;> simp)
    · by_cases hch_bs : ch = '\\'
      · exfalso
        subst hch_bs
        have hstep_full : parserStep u q true cs (some b) st =
            ((stepFile (some '\\') (cs.drop st.ptr) (some b) st).1,
             (stepFile (some '\\') (cs.drop st.ptr) (some b) st).2) := by
          unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
        have herr2 : (stepFile (some '\\') (cs.drop st.ptr) (some b) st).1.errs =
            st.errs ++ [.invalidReverseSolidus] := by
          simp [stepFile]
        rw [herr2] at herr1
        simp at herr1
      · by_cases hch_q : ch = '?'
        · subst hch_q
          let url2 : URLRecord :=
            { st.url with scheme := "file", host := b.host, path := b.path, query := b.query }
          let st1 : ParserMachineState :=
            { st with url := { url2 with query := some "" }, state := .query }
          have hstep : parserStep u q true cs (some b) st = (st1, .advance) := by
            unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
            simp [st1, url2, stepFile, hb_file]
          rw [parserLoop_advance_lt hstep hlt] at hloop
          let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
          have hle2 : st2.ptr ≤ cs.length := Nat.succ_le_of_lt hlt
          obtain ⟨qStr, of, ⟨hq⟩, ⟨hf⟩, hdrop2, hres2⟩ :=
            query_loop_complete (st := st2) hle2 rfl hbuf rfl hfrag hloop
          have hdrop2_eq : cs.drop st2.ptr = rem := by
            have hp2 : st2.ptr = st.ptr + 1 := rfl
            rw [hp2, hcs_cons, ← hpref_len, drop_succ_append_cons]
          rw [hdrop2_eq] at hdrop2
          let relStr := "" ++ optQuerySuffix (some qStr)
          let d : ValidRelativeURL u b relStr := .mk "" (some qStr) (.some hq) rfl (.pathRel hempty_rsl)
          refine ⟨relStr, of, ⟨hf⟩, d, ?_, ?_⟩
          · rw [hdrop2]
            simp [relStr, optQuerySuffix, String.append_assoc, String.toList_append,
              show ("?" : String).toList = ['?'] from rfl]
          · rw [eval_frag_apply]
            dsimp only [evalRelativeURL]
            rw [hres2]
            simp [d, st2, st1, url2, hb_file, evalOptQuery, URLRecord.isSpecial, isSpecialScheme,
              huser, hpw, hport, hfrag]
        · by_cases hch_h : ch = '#'
          · subst hch_h
            let url2 : URLRecord :=
              { st.url with scheme := "file", host := b.host, path := b.path, query := b.query }
            let st1 : ParserMachineState :=
              { st with url := { url2 with fragment := some "" }, state := .fragment }
            have hstep : parserStep u q true cs (some b) st = (st1, .advance) := by
              unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
              simp [st1, url2, stepFile, hb_file]
            rw [parserLoop_advance_lt hstep hlt] at hloop
            let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
            have hle2 : st2.ptr ≤ cs.length := Nat.succ_le_of_lt hlt
            obtain ⟨frag, ⟨hf⟩, hdrop2, hres2⟩ :=
              fragment_loop_complete (st := st2) hle2 rfl rfl hloop
            have hdrop2_eq : cs.drop st2.ptr = rem := by
              have hp2 : st2.ptr = st.ptr + 1 := rfl
              rw [hp2, hcs_cons, ← hpref_len, drop_succ_append_cons]
            rw [hdrop2_eq] at hdrop2
            let d : ValidRelativeURL u b "" := .mk "" none .none rfl (.pathRel hempty_rsl)
            refine ⟨"", some frag, ⟨.some hf⟩, d, ?_, ?_⟩
            · rw [hdrop2]
              simp [optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl]
            · rw [eval_frag_apply]
              dsimp only [evalRelativeURL]
              rw [hres2]
              simp [d, st2, st1, url2, applyOptFrag, hb_file, huser, hpw, hport]
          · by_cases hwd : startsWithWindowsDriveLetterChars (cs.drop st.ptr) = true
            · exfalso
              have hstep_full : parserStep u q true cs (some b) st =
                  ((stepFile (some ch) (cs.drop st.ptr) (some b) st).1,
                   (stepFile (some ch) (cs.drop st.ptr) (some b) st).2) := by
                unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
              obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
              have herr2 : (stepFile (some ch) (cs.drop st.ptr) (some b) st).1.errs =
                  st.errs ++ [.fileInvalidWindowsDriveLetter] := by
                simp [stepFile, hb_file, beq_false_of_ne hch_sl, beq_false_of_ne hch_bs,
                  beq_false_of_ne hch_q, beq_false_of_ne hch_h, hwd]
              rw [herr2] at herr1
              simp at herr1
            · have hwdf : startsWithWindowsDriveLetterChars (ch :: rem) = false := by
                rw [← hdrop]; exact Bool.eq_false_iff.mpr hwd
              let url3 : URLRecord :=
                { st.url with scheme := "file", host := b.host, path := b.path, query := none }
              let st1 : ParserMachineState := { st with url := url3.shortenPath, state := .path }
              have hstep : parserStep u q true cs (some b) st = (st1, .reconsume) := by
                unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons, drop_succ_append_cons]
                simp [st1, url3, stepFile, hb_file, hch_sl, hch_bs, hch_q, hch_h, hwdf]
              rw [parserLoop_reconsume hstep] at hloop
              let st2 : ParserMachineState := { st1 with ptr := st.ptr }
              have hpath_st2 : st2.url.path = .segments (URLRecord.shortenPathList "file" b.pathList) := by
                simp [st2, st1, url3, URLRecord.shortenPath, hb_path, URLRecord.pathList, URLPath.segmentsList]
              have hquery_st2 : st2.url.query = none := by
                simp [st2, st1, url3, URLRecord.shortenPath, hb_path]
              have hfrag_st2 : st2.url.fragment = none := by
                simp [st2, st1, url3, URLRecord.shortenPath, hb_path, hfrag]
              obtain ⟨segStr, oq, of, ⟨hsegs⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall_p⟩ :=
                path_loop_complete (st := st2) hle rfl hbuf hpath_st2 hquery_st2 hfrag_st2 hloop
              have hns_seg : !startsWithSlash segStr.toList = true := by
                cases hseg : segStr.toList with
                | nil => simp [startsWithSlash]
                | cons a tl =>
                  have h1 : cs.drop st.ptr = a :: (tl ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
                    simpa [String.append_assoc, String.toList_append, hseg] using hdrop_p
                  rw [hdrop] at h1; injection h1 with ha; subst ha
                  simp [startsWithSlash, hch_sl]
              have hnosch_seg : startsWithSchemeColon segStr.toList = false := by
                have hsb := startsWithSchemeColon_body_optQueryFrag (xs := segStr.toList) oq of
                rw [← String.toList_append, ← String.append_assoc] at hsb
                have hdp : cs.drop st.ptr = (segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList := hdrop_p
                rw [← hdp] at hsb
                rw [hnosch] at hsb
                exact hsb.symm
              have hne_seg : segStr ≠ "" := by
                intro he0; subst he0
                have hopt := optQueryFrag_head_ok (oq := oq) (of := of)
                have hoq : cs.drop st.ptr = (optQuerySuffix oq ++ optFragSuffix of).toList := by
                  simpa using hdrop_p
                rw [hdrop] at hoq
                rw [← hoq] at hopt
                rcases hopt with h | h
                · exact hch_q h
                · exact hch_h h
              let dr : ValidPathRelativeSchemeless segStr := .mk (.mk hsegs hns_seg) hnosch_seg
              let relStr := segStr ++ optQuerySuffix oq
              let d : ValidRelativeURL u b relStr := .mk segStr oq hq rfl (.pathRel dr)
              refine ⟨relStr, of, ⟨hf⟩, d, ?_, ?_⟩
              · rw [← hdrop, hdrop_p, String.append_assoc]
              · have hres1 := hall_p hsegs
                rw [eval_frag_apply]
                dsimp only [evalRelativeURL, d, dr]
                rw [beq_false_of_ne hne_seg]
                simp only [Bool.false_eq_true, ↓reduceIte, hb_file, beq_self_eq_true]
                rw [hres1]
                cases hq <;> simp [st2, st1, url3, URLRecord.shortenPath, hb_path,
                  URLRecord.isSpecial, isSpecialScheme, applyOptQuery, evalOptQuery, huser, hpw, hport, hfrag]

/-! ## Relative & Relative-Slash States (`stepRelativeSlash`, `stepRelative`) -/

private theorem relativeSlash_sound_schemeRelSpecial
    {u : UTS46} {q : QueryEncoder} {b : URLRecord}
    (hspec : isSpecialScheme b.scheme = true)
    {srStr : String} (d : ValidSchemeRelativeSpecial u srStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .relativeSlash) (herr : st.errs = [])
    (hptr : st.ptr = (pref ++ ['/']).length) (hbuf : st.buffer = "")
    (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hsch : st.url.scheme = b.scheme)
    (hport : st.url.port = none) (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) (some b) st =
      .ok (applyOptFrag
        (applyOptQuery q true
          { st.url with
              host := some (evalSchemeRelativeSpecial b.scheme d).1
              port := (evalSchemeRelativeSpecial b.scheme d).2.1
              path := .segments (evalSchemeRelativeSpecial b.scheme d).2.2 }
          oq) of, []) := by
  have hds := schemeRelativeSpecialTail_eq d
  have hcat : pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      (pref ++ ['/']) ++ '/' :: (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    conv => lhs; rw [hds]
    simp [String.append_assoc, String.toList_append]
  rw [hcat]
  have hsp : st.url.isSpecial = true := by simp [URLRecord.isSpecial, hsch, hspec]
  let st1 : ParserMachineState := { st with state := .specialAuthorityIgnoreSlashes }
  have hstep : parserStep u q true
      ((pref ++ ['/']) ++ '/' :: (schemeRelativeSpecialTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList)
      (some b) st = (st1, .advance) := by
    unfold parserStep; rw [hst, hptr, getElem?_append_cons]
    simp [st1, stepRelativeSlash, hsp, herr]
  rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
  rw [singleton_append_eq]
  have hsub := schemeRelativeSpecial_from_ignoreSlashes_sound (u := u) (q := q) (base := some b)
    d hq hf ((pref ++ ['/']) ++ ['/']) { st1 with ptr := st.ptr + 1 }
    rfl herr (by simp [hptr]) hbuf hins hat hsp (by simpa [st1] using hport)
    (by simpa [st1] using hpath) hquery hfrag
  simpa [st1, hsch] using hsub

private theorem relativeSlash_sound_schemeRel
    {u : UTS46} {q : QueryEncoder} {b : URLRecord}
    (hnonspec : isSpecialScheme b.scheme = false)
    {srStr : String} (d : ValidSchemeRelative srStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .relativeSlash) (herr : st.errs = [])
    (hptr : st.ptr = (pref ++ ['/']).length) (hbuf : st.buffer = "")
    (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hsch : st.url.scheme = b.scheme)
    (hport : st.url.port = none) (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) (some b) st =
      .ok (applyOptFrag
        (applyOptQuery q false
          { st.url with
              host := some (evalSchemeRelative b.scheme d).1
              port := (evalSchemeRelative b.scheme d).2.1
              path := .segments (evalSchemeRelative b.scheme d).2.2 }
          oq) of, []) := by
  have hds := schemeRelativeTail_eq d
  have hcat : pref ++ (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      (pref ++ ['/']) ++ '/' :: (schemeRelativeTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    conv => lhs; rw [hds]
    simp [String.append_assoc, String.toList_append]
  rw [hcat]
  have hns : st.url.isSpecial = false := by simp [URLRecord.isSpecial, hsch, hnonspec]
  let st1 : ParserMachineState := { st with state := .authority }
  have hstep : parserStep u q true
      ((pref ++ ['/']) ++ '/' :: (schemeRelativeTail d ++ optQuerySuffix oq ++ optFragSuffix of).toList)
      (some b) st = (st1, .advance) := by
    unfold parserStep; rw [hst, hptr, getElem?_append_cons]
    simp [st1, stepRelativeSlash, hns]
  rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
  rw [singleton_append_eq]
  have hsub := schemeRelative_from_authority_sound (u := u) (q := q) (base := some b)
    d hq hf ((pref ++ ['/']) ++ ['/']) { st1 with ptr := st.ptr + 1 }
    rfl herr (by simp [hptr]) hbuf hins hat hns (by simpa [st1] using hport)
    (by simpa [st1] using hpath) hquery hfrag
  simpa [st1, hsch] using hsub

private theorem relativeSlash_sound_pathAbs
    {u : UTS46} {q : QueryEncoder} {b : URLRecord}
    {pathStr : String} (d : ValidPathAbsoluteNonAuth pathStr)
    {oq of : Option String} (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .relativeSlash) (herr : st.errs = [])
    (hptr : st.ptr = (pref ++ ['/']).length) (hbuf : st.buffer = "")
    (hsch : st.url.scheme = b.scheme)
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none)
    (hfrag : st.url.fragment = none) :
    parserLoop u q true
        (pref ++ (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList) (some b) st =
      .ok (applyOptFrag
        (applyOptQuery q b.isSpecial
          { st.url with
              username := b.username
              password := b.password
              host := b.host
              port := b.port
              path := .segments (evalPathAbsoluteNonAuth b.scheme [] d) }
          oq) of, []) := by
  rcases d with ⟨⟨body, hps, hsegs⟩, hnot2⟩
  have hps_list : pathStr.toList = '/' :: body.toList := by
    simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
      congrArg String.toList hps
  have hcat : pref ++ (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList =
      (pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
    simp [String.append_assoc, String.toList_append, hps_list, List.append_assoc]
  rw [hcat]
  have hc_not_sl_bs : ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? ≠ some '/' ∧
      ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? ≠ some '\\' := by
    rw [hptr]
    cases hrem : (body ++ optQuerySuffix oq ++ optFragSuffix of).toList with
    | nil => simp
    | cons ch rem =>
      rw [getElem?_append_cons]
      have hch_ne_bs : ch ≠ '\\' := by
        have hmem : ch ∈ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by rw [hrem]; simp
        rw [String.toList_append, String.toList_append, List.mem_append, List.mem_append] at hmem
        rcases hmem with (h1 | h2) | h3
        · exact (validNonEmptySegs_no_q_hash_bs hsegs ch h1).2.2.1
        · exact (validOptQuery_no_hash_c0_tab_bs hq ch h2).2.2.2
        · exact (validOptFrag_no_c0_tab_bs hf ch h3).2.2
      refine ⟨?_, fun hce => by injection hce with h; exact hch_ne_bs h⟩
      intro hce; injection hce with h; subst h
      by_cases hbd0 : body.toList = []
      · have hoq : (optQuerySuffix oq ++ optFragSuffix of).toList = '/' :: rem := by
          simpa [String.append_assoc, String.toList_append, hbd0] using hrem
        have hok := optQueryFrag_head_ok (oq := oq) (of := of)
        rw [hoq] at hok; rcases hok with h | h <;> cases h
      · cases hbd : body.toList with
        | nil => exact absurd hbd hbd0
        | cons a tl =>
          have h1 : (body ++ optQuerySuffix oq ++ optFragSuffix of).toList = a :: (tl ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
            simp [String.append_assoc, String.toList_append, hbd]
          rw [h1] at hrem; injection hrem with ha; subst ha
          rw [hps_list, hbd] at hnot2; simp [startsWithDoubleSlash] at hnot2
  have hc_ne_sl : (((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? == some '/') = false := by
    cases hx : ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? with
    | none => rfl
    | some c =>
      by_cases hc : c = '/'
      · exfalso; apply hc_not_sl_bs.1; rw [hx, hc]
      · simp [hc]
  have hc_ne_bs : (((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? == some '\\') = false := by
    cases hx : ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)[st.ptr]? with
    | none => rfl
    | some c =>
      by_cases hc : c = '\\'
      · exfalso; apply hc_not_sl_bs.2; rw [hx, hc]
      · simp [hc]
  let st1 : ParserMachineState :=
    { st with
        url := { st.url with username := b.username, password := b.password, host := b.host, port := b.port }
        state := .path }
  have hstep : parserStep u q true
      ((pref ++ ['/']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)
      (some b) st = (st1, .reconsume) := by
    unfold parserStep; rw [hst]
    dsimp only [stepRelativeSlash]
    rw [hc_ne_sl, hc_ne_bs]
    simp [st1]
  rw [parserLoop_reconsume hstep]
  have hsub := path_segs_sound (u := u) (q := q) (base := some b) hsegs hq hf (pref ++ ['/'])
    { st1 with ptr := st.ptr } rfl herr hptr hbuf [] (by simp [st1, hpath]) hquery hfrag
  simpa [st1, URLRecord.isSpecial, hsch, evalPathAbsoluteNonAuth, evalPathAbsolute] using hsub

private theorem relativeSlash_complete
    {u : UTS46} {q : QueryEncoder} {b : URLRecord}
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .relativeSlash)
    (hptr_pos : 0 < st.ptr) (hprev : cs[st.ptr - 1]? = some '/')
    (hbuf : st.buffer = "") (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hsch : st.url.scheme = b.scheme)
    (hport : st.url.port = none) (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs (some b) st = .ok (res, [])) :
    (b.isSpecial = true ∧ ∃ (srStr : String) (oq of : Option String),
      Nonempty (ValidSchemeRelativeSpecial u srStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop (st.ptr - 1) = (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidSchemeRelativeSpecial u srStr),
        res = applyOptFrag
          (applyOptQuery q true
            { st.url with
                host := some (evalSchemeRelativeSpecial b.scheme d).1
                port := (evalSchemeRelativeSpecial b.scheme d).2.1
                path := .segments (evalSchemeRelativeSpecial b.scheme d).2.2 }
            oq) of) ∨
    (b.isSpecial = false ∧ ∃ (srStr : String) (oq of : Option String),
      Nonempty (ValidSchemeRelative srStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop (st.ptr - 1) = (srStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidSchemeRelative srStr),
        res = applyOptFrag
          (applyOptQuery q false
            { st.url with
                host := some (evalSchemeRelative b.scheme d).1
                port := (evalSchemeRelative b.scheme d).2.1
                path := .segments (evalSchemeRelative b.scheme d).2.2 }
            oq) of) ∨
    (∃ (pathStr : String) (oq of : Option String),
      Nonempty (ValidPathAbsoluteNonAuth pathStr) ∧
      Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
      cs.drop (st.ptr - 1) = (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
      ∀ (d : ValidPathAbsoluteNonAuth pathStr),
        res = applyOptFrag
          (applyOptQuery q b.isSpecial
            { st.url with
                username := b.username
                password := b.password
                host := b.host
                port := b.port
                path := .segments (evalPathAbsoluteNonAuth b.scheme [] d) }
            oq) of) := by
  have hprev_eq : cs.drop (st.ptr - 1) = '/' :: cs.drop st.ptr := by
    have hp1 : st.ptr = (st.ptr - 1) + 1 := by omega
    obtain ⟨p0, hp0_len, hp0_eq⟩ := slice_decompose (by omega : st.ptr - 1 ≤ cs.length)
    cases hd0 : cs.drop (st.ptr - 1) with
    | nil =>
      have hlen := congrArg List.length hp0_eq
      rw [hd0, List.length_append, List.length_nil, Nat.add_zero] at hlen
      have hnone : cs[st.ptr - 1]? = none := List.getElem?_eq_none (by omega)
      rw [hprev] at hnone; contradiction
    | cons a rem0 =>
      have hcons : cs = p0 ++ a :: rem0 := by rw [hp0_eq, hd0]
      have hget : cs[st.ptr - 1]? = some a := by rw [hcons, ← hp0_len, getElem?_append_cons]
      rw [hprev] at hget; injection hget with ha; subst ha
      have hds : cs.drop st.ptr = rem0 := by rw [hp1, hcons, ← hp0_len, drop_succ_append_cons]
      rw [hds]
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  have hsp_eq : st.url.isSpecial = b.isSpecial := by simp [URLRecord.isSpecial, hsch]
  have finish_path_abs : ∀ (c? : Option Char),
      (match c? with
       | none => cs.drop st.ptr = []
       | some ch => ∃ rem, cs.drop st.ptr = ch :: rem ∧ ch ≠ '/' ∧ (b.isSpecial = true → ch ≠ '\\')) →
      parserStep u q true cs (some b) st = stepRelativeSlash c? (some b) st →
      ∃ (pathStr : String) (oq of : Option String),
        Nonempty (ValidPathAbsoluteNonAuth pathStr) ∧
        Nonempty (ValidOptQuery oq) ∧ Nonempty (ValidOptFrag of) ∧
        cs.drop (st.ptr - 1) = (pathStr ++ optQuerySuffix oq ++ optFragSuffix of).toList ∧
        ∀ (d : ValidPathAbsoluteNonAuth pathStr),
          res = applyOptFrag
            (applyOptQuery q b.isSpecial
              { st.url with
                  username := b.username
                  password := b.password
                  host := b.host
                  port := b.port
                  path := .segments (evalPathAbsoluteNonAuth b.scheme [] d) }
              oq) of := by
    intro c? hc? hstep_eq
    have hc_not_sl : (c? == some '/') = false := by
      cases c? with | none => rfl | some ch => rcases hc? with ⟨_, _, h1, _⟩; simp [h1]
    have hc_not_sp : (st.url.isSpecial && (c? == some '/' || c? == some '\\')) = false := by
      cases hb_sp : b.isSpecial with
      | false => simp [hsp_eq, hb_sp]
      | true =>
        cases c? with
        | none => simp [hsp_eq, hb_sp]
        | some ch =>
          rcases hc? with ⟨_, _, h1, h2⟩
          simp [hsp_eq, hb_sp, h1, h2 hb_sp]
    unfold stepRelativeSlash at hstep_eq
    rw [hc_not_sp, hc_not_sl] at hstep_eq
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep_eq
    let st1 : ParserMachineState :=
      { st with
          url := { st.url with username := b.username, password := b.password, host := b.host, port := b.port }
          state := .path }
    have hstep1 : parserStep u q true cs (some b) st = (st1, .reconsume) := hstep_eq
    rw [parserLoop_reconsume hstep1] at hloop
    let st2 : ParserMachineState := { st1 with ptr := st.ptr }
    obtain ⟨segStr, oq, of, ⟨hsegs⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall_p⟩ :=
      path_loop_complete (st := st2) (initPath := []) hle rfl hbuf (by simp [st2, st1, hpath]) hquery hfrag hloop
    let hpathStr : ValidPathAbsolute ("/" ++ segStr) := .mk segStr rfl hsegs
    have hnot2 : !startsWithDoubleSlash ("/" ++ segStr).toList = true := by
      have hsl : ("/" ++ segStr).toList = '/' :: segStr.toList := by
        simp [String.toList_append, show ("/" : String).toList = ['/'] from rfl]
      rw [hsl]
      cases c? with
      | none =>
        rw [hc?] at hdrop_p
        have hlen := congrArg List.length hdrop_p.symm
        simp only [String.toList_append, List.length_append, List.length_nil, Nat.add_eq_zero_iff] at hlen
        have hseg0 : segStr = "" := String.toList_inj.mp (List.length_eq_zero_iff.mp hlen.1.1)
        subst hseg0; decide
      | some ch =>
        rcases hc? with ⟨rem, hdp, h1, _⟩
        cases hseg : segStr.toList with
        | nil => simp [startsWithDoubleSlash]
        | cons a tl =>
          have h1' : cs.drop st.ptr = a :: (tl ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
            simpa [String.append_assoc, String.toList_append, hseg] using hdrop_p
          rw [hdp] at h1'; injection h1' with ha; subst ha
          simp [startsWithDoubleSlash, h1]
    let dw : ValidPathAbsoluteNonAuth ("/" ++ segStr) := .mk hpathStr hnot2
    refine ⟨"/" ++ segStr, oq, of, ⟨dw⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
    · rw [hprev_eq, hdrop_p]
      simp [String.append_assoc, String.toList_append, show ("/" : String).toList = ['/'] from rfl]
    · intro d'
      rw [ValidPathAbsoluteNonAuth.unambiguous d' dw]
      simpa [dw, evalPathAbsoluteNonAuth, evalPathAbsolute, st2, st1, URLRecord.isSpecial, hsp_eq, hsch] using
        hall_p hsegs
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have hlen := congrArg List.length hcs_eq
      rw [hdrop] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    have hstep : parserStep u q true cs (some b) st = stepRelativeSlash none (some b) st := by
      unfold parserStep; rw [hst, hptr_eq, getElem?_length_none]
    exact Or.inr (Or.inr (finish_path_abs none hdrop hstep))
  | cons ch rem =>
    have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hch_sl : ch = '/'
    · subst hch_sl
      cases hb_sp : b.isSpecial with
      | true =>
        let st1 : ParserMachineState := { st with state := .specialAuthorityIgnoreSlashes }
        have hstep : parserStep u q true cs (some b) st = (st1, .advance) := by
          unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
          simp [st1, stepRelativeSlash, hsp_eq, hb_sp, errs_nil_of_loop_ok hloop]
        rw [parserLoop_advance_lt hstep hlt] at hloop
        let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
        have hle2 : st2.ptr ≤ cs.length := Nat.succ_le_of_lt hlt
        obtain ⟨srStr, tail, oq, of, hsr_eq, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop2, hall2⟩ :=
          schemeRelativeSpecial_from_ignoreSlashes_complete hle2 rfl hbuf hins hat
            (by simpa [st2, st1, hsp_eq] using hb_sp)
            (by simpa [st2, st1] using hport) (by simpa [st2, st1] using hpath) hquery hfrag hloop
        have hdrop2_eq : cs.drop st2.ptr = rem := by
          have hp2 : st2.ptr = st.ptr + 1 := rfl
          rw [hp2, hcs_cons, ← hpref_len, drop_succ_append_cons]
        rw [hdrop2_eq] at hdrop2
        refine Or.inl ⟨rfl, srStr, oq, of, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩
        · rw [hprev_eq, hdrop, hdrop2, hsr_eq]
          simp [String.append_assoc, String.toList_append, show ("//" : String).toList = ['/', '/'] from rfl]
        · intro d'; simpa [st2, st1, hsch] using hall2 d'
      | false =>
        let st1 : ParserMachineState := { st with state := .authority }
        have hstep : parserStep u q true cs (some b) st = (st1, .advance) := by
          unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
          simp [st1, stepRelativeSlash, hsp_eq, hb_sp]
        rw [parserLoop_advance_lt hstep hlt] at hloop
        let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
        have hle2 : st2.ptr ≤ cs.length := Nat.succ_le_of_lt hlt
        obtain ⟨srStr, tail, oq, of, hsr_eq, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop2, hall2⟩ :=
          schemeRelative_from_authority_complete hle2 rfl hbuf hins hat
            (by simpa [st2, st1, hsp_eq] using hb_sp)
            (by simpa [st2, st1] using hport) (by simpa [st2, st1] using hpath) hquery hfrag hloop
        have hdrop2_eq : cs.drop st2.ptr = rem := by
          have hp2 : st2.ptr = st.ptr + 1 := rfl
          rw [hp2, hcs_cons, ← hpref_len, drop_succ_append_cons]
        rw [hdrop2_eq] at hdrop2
        refine Or.inr (Or.inl ⟨rfl, srStr, oq, of, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, ?_, ?_⟩)
        · rw [hprev_eq, hdrop, hdrop2, hsr_eq]
          simp [String.append_assoc, String.toList_append, show ("//" : String).toList = ['/', '/'] from rfl]
        · intro d'; simpa [st2, st1, hsch] using hall2 d'
    · by_cases hbad_bs : b.isSpecial = true ∧ ch = '\\'
      · exfalso
        rcases hbad_bs with ⟨hb_sp, rfl⟩
        have hstep_full : parserStep u q true cs (some b) st =
            ((stepRelativeSlash (some '\\') (some b) st).1,
             (stepRelativeSlash (some '\\') (some b) st).2) := by
          unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
        have herr2 : (stepRelativeSlash (some '\\') (some b) st).1.errs =
            st.errs ++ [.invalidReverseSolidus] := by
          simp [stepRelativeSlash, hsp_eq, hb_sp]
        rw [herr2] at herr1
        simp at herr1
      · have hstep : parserStep u q true cs (some b) st = stepRelativeSlash (some ch) (some b) st := by
          unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        exact Or.inr (Or.inr (finish_path_abs (some ch) ⟨rem, hdrop, hch_sl, fun hs => fun h => hbad_bs ⟨hs, h⟩⟩ hstep))

private theorem relative_sound
    {u : UTS46} {q : QueryEncoder} {b : URLRecord}
    (hb_nonopaque : b.hasOpaquePath = false) (hb_nefile : b.scheme ≠ "file")
    {relStr : String} (d : ValidRelativeURL u b relStr) {of : Option String} (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .relative) (herr : st.errs = [])
    (hptr : st.ptr = pref.length) (hbuf : st.buffer = "")
    (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (huser : st.url.username = "") (hpw : st.url.password = "")
    (_hhost : st.url.host = none) (hport : st.url.port = none)
    (hpath : st.url.path = .segments []) (hquery : st.url.query = none)
    (hfrag : st.url.fragment = none) :
    parserLoop u q true (pref ++ (relStr ++ optFragSuffix of).toList) (some b) st =
      .ok (evalRelativeURLWithFragment q (.nonOpaqueBase hb_nonopaque relStr of hf rfl d), []) := by
  have hb_nonopaque' : ∃ bsegs, b.path = .segments bsegs := by
    cases hp : b.path with
    | segments bsegs => exact ⟨bsegs, rfl⟩
    | «opaque» _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp] at hb_nonopaque
  rcases hb_nonopaque' with ⟨bsegs, hb_path⟩
  have eval_frag_eq : ∀ {of' : Option String} (hf' : ValidOptFrag of')
      (hb_no : b.hasOpaquePath = false) {rStr : String} (d' : ValidRelativeURL u b rStr),
      evalRelativeURLWithFragment q (.nonOpaqueBase hb_no rStr of' hf' rfl d') =
        applyOptFrag (evalRelativeURL q d') of' := by
    intro of' hf' hb_no rStr d'
    dsimp only [evalRelativeURLWithFragment]
    cases hf' <;> rfl
  rcases d with ⟨body, oq, hq, hs_rel, hbody⟩
  conv => lhs; rw [hs_rel, String.append_assoc]
  cases hbody with
  | schemeRelSpecial hsp _ srs =>
    have hds := schemeRelativeSpecialTail_eq srs
    have hcat : pref ++ (body ++ (optQuerySuffix oq ++ optFragSuffix of)).toList =
        pref ++ '/' :: ('/' :: (schemeRelativeSpecialTail srs ++ optQuerySuffix oq ++ optFragSuffix of).toList) := by
      conv => lhs; rw [hds]
      simp [String.append_assoc, String.toList_append]
    rw [hcat]
    let st1 : ParserMachineState :=
      { st with url := { st.url with scheme := b.scheme }, state := .relativeSlash }
    have hstep : parserStep u q true
        (pref ++ '/' :: ('/' :: (schemeRelativeSpecialTail srs ++ optQuerySuffix oq ++ optFragSuffix of).toList))
        (some b) st = (st1, .advance) := by
      unfold parserStep; rw [hst, hptr, getElem?_append_cons]; rfl
    rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
    rw [singleton_append_eq]
    have hsub := relativeSlash_sound_schemeRelSpecial (q := q) hsp srs hq hf pref
      { st1 with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) hbuf hins hat rfl
      (by simp [st1, hport]) (by simp [st1, hpath]) hquery hfrag
    have hcat2 : (pref ++ ['/']) ++ ('/' :: (schemeRelativeSpecialTail srs ++ optQuerySuffix oq ++ optFragSuffix of).toList) =
        pref ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
      simpa [String.append_assoc, List.append_assoc] using hcat.symm
    rw [← hcat2] at hsub
    rw [hsub]
    congr 1
    rw [eval_frag_eq]
    dsimp only [evalRelativeURL]
    have heq_rec : { st1.url with
          host := some (evalSchemeRelativeSpecial b.scheme srs).1,
          port := (evalSchemeRelativeSpecial b.scheme srs).2.1,
          path := .segments (evalSchemeRelativeSpecial b.scheme srs).2.2 } =
        { scheme := b.scheme,
          host := some (evalSchemeRelativeSpecial b.scheme srs).1,
          port := (evalSchemeRelativeSpecial b.scheme srs).2.1,
          path := .segments (evalSchemeRelativeSpecial b.scheme srs).2.2 } := by
      cases hst_url : st.url; simp [hst_url] at huser hpw hquery hfrag
      simp [st1, hst_url, huser, hpw, hquery, hfrag]
    rw [heq_rec]
    cases hq <;> simp [applyOptQuery, evalOptQuery, hsp]
  | schemeRelFile hfile _ => exact absurd hfile hb_nefile
  | schemeRelOther hns sr =>
    have hds := schemeRelativeTail_eq sr
    have hcat : pref ++ (body ++ (optQuerySuffix oq ++ optFragSuffix of)).toList =
        pref ++ '/' :: ('/' :: (schemeRelativeTail sr ++ optQuerySuffix oq ++ optFragSuffix of).toList) := by
      conv => lhs; rw [hds]
      simp [String.append_assoc, String.toList_append]
    rw [hcat]
    let st1 : ParserMachineState :=
      { st with url := { st.url with scheme := b.scheme }, state := .relativeSlash }
    have hstep : parserStep u q true
        (pref ++ '/' :: ('/' :: (schemeRelativeTail sr ++ optQuerySuffix oq ++ optFragSuffix of).toList))
        (some b) st = (st1, .advance) := by
      unfold parserStep; rw [hst, hptr, getElem?_append_cons]; rfl
    rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
    rw [singleton_append_eq]
    have hsub := relativeSlash_sound_schemeRel (u := u) (q := q) hns sr hq hf pref
      { st1 with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) hbuf hins hat rfl
      (by simp [st1, hport]) (by simp [st1, hpath]) hquery hfrag
    have hcat2 : (pref ++ ['/']) ++ ('/' :: (schemeRelativeTail sr ++ optQuerySuffix oq ++ optFragSuffix of).toList) =
        pref ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
      simpa [String.append_assoc, List.append_assoc] using hcat.symm
    rw [← hcat2] at hsub
    rw [hsub]
    congr 1
    rw [eval_frag_eq]
    dsimp only [evalRelativeURL]
    have heq_rec : { st1.url with
          host := some (evalSchemeRelative b.scheme sr).1,
          port := (evalSchemeRelative b.scheme sr).2.1,
          path := .segments (evalSchemeRelative b.scheme sr).2.2 } =
        { scheme := b.scheme,
          host := some (evalSchemeRelative b.scheme sr).1,
          port := (evalSchemeRelative b.scheme sr).2.1,
          path := .segments (evalSchemeRelative b.scheme sr).2.2 } := by
      cases hst_url : st.url; simp [hst_url] at huser hpw hquery hfrag
      simp [st1, hst_url, huser, hpw, hquery, hfrag]
    rw [heq_rec]
    cases hq <;> simp [applyOptQuery, evalOptQuery, hns]
  | pathAbs dpa =>
    rcases dpa with ⟨⟨pbody, hps, hsegs⟩, hnot2⟩
    have hps_list : body.toList = '/' :: pbody.toList := by
      simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
        congrArg String.toList hps
    have hcat : pref ++ (body ++ (optQuerySuffix oq ++ optFragSuffix of)).toList =
        pref ++ '/' :: (pbody ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
      simp [String.append_assoc, String.toList_append, hps_list]
    rw [hcat]
    let st1 : ParserMachineState :=
      { st with url := { st.url with scheme := b.scheme }, state := .relativeSlash }
    have hstep : parserStep u q true
        (pref ++ '/' :: (pbody ++ optQuerySuffix oq ++ optFragSuffix of).toList)
        (some b) st = (st1, .advance) := by
      unfold parserStep; rw [hst, hptr, getElem?_append_cons]; rfl
    rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
    have hsub := relativeSlash_sound_pathAbs (u := u) (q := q) (b := b)
      (.mk (.mk pbody hps hsegs) hnot2) hq hf
      pref { st1 with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) hbuf rfl
      (by simp [st1, hpath]) hquery hfrag
    rw [String.append_assoc, hcat] at hsub
    rw [hsub]
    congr 1
    rw [eval_frag_eq]
    dsimp only [evalRelativeURL]
    have hne_bf : (b.scheme == "file") = false := beq_false_of_ne hb_nefile
    simp only [hne_bf, Bool.false_eq_true, ↓reduceIte]
    have heq_rec : { st1.url with
          username := b.username, password := b.password, host := b.host, port := b.port,
          path := .segments (evalPathAbsoluteNonAuth b.scheme [] (.mk (.mk pbody hps hsegs) hnot2)) } =
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port,
          path := .segments (evalPathSegs b.scheme [] hsegs) } := by
      cases hst_url : st.url; simp [hst_url] at hquery hfrag
      simp [st1, hst_url, hquery, hfrag, evalPathAbsoluteNonAuth, evalPathAbsolute]
    rw [heq_rec]
    cases hq <;> rfl
  | pathRel drel =>
    rcases drel with ⟨⟨hsegs, hns_sl⟩, _⟩
    let url1 : URLRecord := { st.url with scheme := b.scheme }
    let url2 : URLRecord :=
      { url1 with
          username := b.username, password := b.password, host := b.host,
          port := b.port, path := b.path, query := b.query }
    have hne_bf : (b.scheme == "file") = false := beq_false_of_ne hb_nefile
    by_cases he : body = ""
    · subst he
      have hzero : ("" ++ (optQuerySuffix oq ++ optFragSuffix of)).toList =
          (optQuerySuffix oq ++ optFragSuffix of).toList := by simp
      rw [hzero]
      cases hq with
      | @some qStr hq' =>
        have hq_list : (optQuerySuffix (some qStr) ++ optFragSuffix of).toList =
            '?' :: (qStr ++ optFragSuffix of).toList := by
          simp [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl]
        rw [hq_list]
        let st1 : ParserMachineState := { st with url := { url2 with query := some "" }, state := .query }
        have hstep : parserStep u q true (pref ++ '?' :: (qStr ++ optFragSuffix of).toList) (some b) st =
            (st1, .advance) := by
          unfold parserStep; rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
          simp [st1, url2, url1, stepRelative]
        rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
        rw [singleton_append_eq]
        have hsub := query_loop_sound (u := u) (q := q) (base := some b) hq' hf (pref ++ ['?'])
          { st1 with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) hbuf rfl hfrag
        rw [hsub]
        congr 1
        rw [eval_frag_eq]
        dsimp only [evalRelativeURL]
        cases hst_url : st.url
        simp [hst_url] at hfrag
        simp [st1, url2, url1, hne_bf, URLRecord.isSpecial, evalOptQuery, hst_url, hfrag]
      | none =>
        cases hf with
        | @some fStr hf' =>
          have hf_list : (optQuerySuffix none ++ optFragSuffix (some fStr)).toList = '#' :: fStr.toList := by
            simp [optQuerySuffix, optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl]
          rw [hf_list]
          let st1 : ParserMachineState := { st with url := { url2 with fragment := some "" }, state := .fragment }
          have hstep : parserStep u q true (pref ++ '#' :: fStr.toList) (some b) st = (st1, .advance) := by
            unfold parserStep; rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
            simp [st1, url2, url1, stepRelative]
          rw [parserLoop_advance_lt hstep (by rw [hptr]; exact append_length_lt_cons _ _ _)]
          rw [singleton_append_eq]
          have hsub := fragment_loop_sound (u := u) (q := q) (base := some b) hf' (pref ++ ['#'])
            { st1 with ptr := st.ptr + 1 } rfl herr (by simp [hptr]) rfl
          rw [hsub]
          congr 1
          dsimp only [evalRelativeURLWithFragment, evalRelativeURL]
          simp [st1, url2, url1, hne_bf]
        | none =>
          have hnil : (optQuerySuffix none ++ optFragSuffix none).toList = [] := rfl
          rw [hnil, List.append_nil]
          let st1 : ParserMachineState := { st with url := url2 }
          have hstep : parserStep u q true pref (some b) st = (st1, .advance) := by
            have hdl : pref.drop st.ptr = [] := by rw [hptr]; exact List.drop_length
            unfold parserStep; rw [hst, hptr, getElem?_length_none, ← hptr, hdl]
            simp [st1, url2, url1, stepRelative]
          rw [parserLoop_advance_eof hstep (by rw [hptr]; exact Nat.lt_irrefl _)]
          rw [eval_frag_eq]
          dsimp only [evalRelativeURL]
          simp [st1, url2, url1, hne_bf, applyOptFrag, hfrag, herr]
    · have hbd_ne : body.toList ≠ [] := fun h0 => he (String.toList_inj.mp (by simpa using h0))
      cases hb_cs : body.toList with
      | nil => exact absurd hb_cs hbd_ne
      | cons ch rem =>
        have hch_ne : ch ≠ '/' ∧ ch ≠ '\\' ∧ ch ≠ '?' ∧ ch ≠ '#' := by
          have hmem : ch ∈ body.toList := by rw [hb_cs]; simp
          have hprops := validNonEmptySegs_no_q_hash_bs hsegs ch hmem
          refine ⟨fun h => by rw [hb_cs, h] at hns_sl; simp [startsWithSlash] at hns_sl,
            hprops.2.2.1, hprops.1, hprops.2.1⟩
        have hcat : pref ++ (body ++ (optQuerySuffix oq ++ optFragSuffix of)).toList =
            pref ++ ch :: (rem ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
          simp [String.toList_append, hb_cs]
        let st1 : ParserMachineState :=
          { st with url := ({ url2 with query := none }).shortenPath, state := .path }
        have hstep : parserStep u q true
            (pref ++ (body ++ (optQuerySuffix oq ++ optFragSuffix of)).toList)
            (some b) st = (st1, .reconsume) := by
          rw [hcat]
          unfold parserStep; rw [hst, hptr, getElem?_append_cons]
          simp [st1, url2, url1, stepRelative, hch_ne.1, hch_ne.2.1, hch_ne.2.2.1, hch_ne.2.2.2]
        rw [parserLoop_reconsume hstep]
        have hpath_st1 : st1.url.path = .segments (URLRecord.shortenPathList b.scheme b.pathList) := by
          simp [st1, url2, url1, URLRecord.shortenPath, hb_path, URLRecord.pathList, URLPath.segmentsList]
        have hquery_st1 : st1.url.query = none := by
          simp [st1, url2, url1, URLRecord.shortenPath, hb_path]
        have hfrag_st1 : st1.url.fragment = none := by
          simp [st1, url2, url1, URLRecord.shortenPath, hb_path, hfrag]
        have hsub := path_segs_sound (u := u) (q := q) (base := some b) hsegs hq hf pref
          { st1 with ptr := st.ptr } rfl herr hptr hbuf
          (URLRecord.shortenPathList b.scheme b.pathList) hpath_st1 hquery_st1 hfrag_st1
        rw [String.append_assoc] at hsub
        rw [hsub]
        congr 1
        rw [eval_frag_eq]
        dsimp only [evalRelativeURL]
        have hbe_f : (body == "") = false := beq_false_of_ne he
        simp only [hbe_f, Bool.false_eq_true, ↓reduceIte, hne_bf]
        simp [st1, url2, url1, URLRecord.shortenPath, hb_path, URLRecord.isSpecial,
          applyOptQuery, evalOptQuery, hfrag]
        cases hq <;> rfl

private theorem relative_complete
    {u : UTS46} {q : QueryEncoder} {b : URLRecord}
    (hb_nonopaque : b.hasOpaquePath = false) (hb_nefile : b.scheme ≠ "file")
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .relative)
    (hnosch : startsWithSchemeColon (cs.drop st.ptr) = false)
    (hbuf : st.buffer = "") (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (huser : st.url.username = "") (hpw : st.url.password = "")
    (hport : st.url.port = none) (hpath : st.url.path = .segments [])
    (hquery : st.url.query = none) (hfrag : st.url.fragment = none)
    (hloop : parserLoop u q true cs (some b) st = .ok (res, [])) :
    ∃ (relStr : String) (of : Option String) (hf : Nonempty (ValidOptFrag of))
      (d : ValidRelativeURL u b relStr),
      cs.drop st.ptr = (relStr ++ optFragSuffix of).toList ∧
      res = evalRelativeURLWithFragment q (.nonOpaqueBase hb_nonopaque relStr of (Classical.choice hf) rfl d) := by
  have hb_nonopaque' : ∃ bsegs, b.path = .segments bsegs := by
    cases hp : b.path with
    | segments bsegs => exact ⟨bsegs, rfl⟩
    | «opaque» _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp] at hb_nonopaque
  rcases hb_nonopaque' with ⟨bsegs, hb_path⟩
  have eval_frag_apply : ∀ {of : Option String} (hf' : Nonempty (ValidOptFrag of))
      (hb_no : b.hasOpaquePath = false) {relStr : String} (d : ValidRelativeURL u b relStr),
      evalRelativeURLWithFragment q (.nonOpaqueBase hb_no relStr of (Classical.choice hf') rfl d) =
        applyOptFrag (evalRelativeURL q d) of := by
    intro of hf' hb_no relStr d
    dsimp only [evalRelativeURLWithFragment]
    cases (Classical.choice hf') <;> rfl
  obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
  have hempty_rel : ValidPathRelative "" := .mk (.single (.mk [] rfl rfl)) (by decide)
  have hempty_rsl : ValidPathRelativeSchemeless "" := .mk hempty_rel (by decide)
  let url1 : URLRecord := { st.url with scheme := b.scheme }
  let url2 : URLRecord :=
    { url1 with
        username := b.username, password := b.password, host := b.host,
        port := b.port, path := b.path, query := b.query }
  have hne_bf : (b.scheme == "file") = false := beq_false_of_ne hb_nefile
  cases hdrop : cs.drop st.ptr with
  | nil =>
    have hptr_eq : st.ptr = cs.length := by
      have hlen := congrArg List.length hcs_eq
      rw [hdrop] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen; omega
    let st1 : ParserMachineState := { st with url := url2 }
    have hstep : parserStep u q true cs (some b) st = (st1, .advance) := by
      unfold parserStep; rw [hst, hptr_eq, getElem?_length_none]
      simp [st1, url2, url1, stepRelative]
    rw [parserLoop_advance_eof hstep (by rw [hptr_eq]; exact Nat.lt_irrefl _)] at hloop
    injection hloop with hp
    have hres : res = url2 := (congrArg Prod.fst hp).symm
    let d : ValidRelativeURL u b "" := .mk "" none .none rfl (.pathRel hempty_rsl)
    refine ⟨"", none, ⟨.none⟩, d, by rfl, ?_⟩
    rw [eval_frag_apply]
    simp [hres, url2, url1, applyOptFrag, evalRelativeURL, d, hne_bf, hfrag]
  | cons ch rem =>
    have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
    have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
    by_cases hch_sl : ch = '/'
    · subst hch_sl
      let st1 : ParserMachineState := { st with url := url1, state := .relativeSlash }
      have hstep : parserStep u q true cs (some b) st = (st1, .advance) := by
        unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]; rfl
      rw [parserLoop_advance_lt hstep hlt] at hloop
      let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
      have hle2 : st2.ptr ≤ cs.length := Nat.succ_le_of_lt hlt
      have hprev : cs[st2.ptr - 1]? = some '/' := by
        have hp2 : st2.ptr - 1 = pref.length := by simp [st2, hpref_len]
        rw [hp2, hcs_cons]; exact getElem?_append_cons pref '/' rem
      rcases relativeSlash_complete (b := b) hle2 rfl (by simp [st2]) hprev hbuf hins hat rfl
          (by simp [st2, st1, url1, hport]) (by simp [st2, st1, url1, hpath]) hquery hfrag hloop with
        ⟨hb_sp, srStr, oq, of, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop_s, hall_s⟩ |
        ⟨⟨hb_ns, srStr, oq, of, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop_s, hall_s⟩ |
         ⟨pathStr, oq, of, ⟨hd⟩, ⟨hq⟩, ⟨hf⟩, hdrop_s, hall_s⟩⟩
      · let relStr := srStr ++ optQuerySuffix oq
        let d : ValidRelativeURL u b relStr := .mk srStr oq hq rfl (.schemeRelSpecial hb_sp hb_nefile hd)
        refine ⟨relStr, of, ⟨hf⟩, d, ?_, ?_⟩
        · have hsub : st2.ptr - 1 = st.ptr := by simp [st2]
          rw [hsub] at hdrop_s; rw [← hdrop, hdrop_s, String.append_assoc]
        · have hres1 := hall_s hd
          have hb_sp' : isSpecialScheme b.scheme = true := by
            simpa [URLRecord.isSpecial] using hb_sp
          rw [eval_frag_apply]
          dsimp only [evalRelativeURL]; rw [hres1]
          cases hq <;> simp [d, st2, st1, url1, applyOptQuery, evalOptQuery,
            hb_sp', huser, hpw, hquery, hfrag]
      · let relStr := srStr ++ optQuerySuffix oq
        let d : ValidRelativeURL u b relStr := .mk srStr oq hq rfl (.schemeRelOther hb_ns hd)
        refine ⟨relStr, of, ⟨hf⟩, d, ?_, ?_⟩
        · have hsub : st2.ptr - 1 = st.ptr := by simp [st2]
          rw [hsub] at hdrop_s; rw [← hdrop, hdrop_s, String.append_assoc]
        · have hres1 := hall_s hd
          have hb_ns' : isSpecialScheme b.scheme = false := by
            simpa [URLRecord.isSpecial] using hb_ns
          rw [eval_frag_apply]
          dsimp only [evalRelativeURL]; rw [hres1]
          cases hq <;> simp [d, st2, st1, url1, applyOptQuery, evalOptQuery,
            hb_ns', huser, hpw, hquery, hfrag]
      · let relStr := pathStr ++ optQuerySuffix oq
        let d : ValidRelativeURL u b relStr := .mk pathStr oq hq rfl (.pathAbs hd)
        refine ⟨relStr, of, ⟨hf⟩, d, ?_, ?_⟩
        · have hsub : st2.ptr - 1 = st.ptr := by simp [st2]
          rw [hsub] at hdrop_s; rw [← hdrop, hdrop_s, String.append_assoc]
        · have hres1 := hall_s hd
          rw [eval_frag_apply]
          dsimp only [evalRelativeURL]
          rcases hd with ⟨⟨pbody, hps, hsegs⟩, hnot2⟩
          rw [hres1]
          cases hq <;> simp [d, st2, st1, url1, hne_bf, applyOptQuery, evalOptQuery,
            evalPathAbsoluteNonAuth, evalPathAbsolute, URLRecord.isSpecial, hquery, hfrag]
    · by_cases hbad_bs : isSpecialScheme b.scheme = true ∧ ch = '\\'
      · exfalso
        rcases hbad_bs with ⟨hb_sp, rfl⟩
        have hstep_full : parserStep u q true cs (some b) st =
            ((stepRelative (some '\\') (some b) st).1,
             (stepRelative (some '\\') (some b) st).2) := by
          unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
        obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
        have herr2 : (stepRelative (some '\\') (some b) st).1.errs =
            st.errs ++ [.invalidReverseSolidus] := by
          simp [stepRelative, URLRecord.isSpecial, hb_sp]
        rw [herr2] at herr1
        simp at herr1
      · by_cases hch_q : ch = '?'
        · subst hch_q
          let st1 : ParserMachineState :=
            { st with url := { url2 with query := some "" }, state := .query }
          have hstep : parserStep u q true cs (some b) st = (st1, .advance) := by
            unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
            simp [st1, url2, url1, stepRelative]
          rw [parserLoop_advance_lt hstep hlt] at hloop
          let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
          have hle2 : st2.ptr ≤ cs.length := Nat.succ_le_of_lt hlt
          obtain ⟨qStr, of, ⟨hq⟩, ⟨hf⟩, hdrop2, hres2⟩ :=
            query_loop_complete (st := st2) hle2 rfl hbuf rfl hfrag hloop
          have hdrop2_eq : cs.drop st2.ptr = rem := by
            have hp2 : st2.ptr = st.ptr + 1 := rfl
            rw [hp2, hcs_cons, ← hpref_len, drop_succ_append_cons]
          rw [hdrop2_eq] at hdrop2
          let relStr := "" ++ optQuerySuffix (some qStr)
          let d : ValidRelativeURL u b relStr := .mk "" (some qStr) (.some hq) rfl (.pathRel hempty_rsl)
          refine ⟨relStr, of, ⟨hf⟩, d, ?_, ?_⟩
          · rw [hdrop2]
            simp [relStr, optQuerySuffix, String.append_assoc, String.toList_append,
              show ("?" : String).toList = ['?'] from rfl]
          · rw [eval_frag_apply]
            dsimp only [evalRelativeURL]
            rw [hres2]
            simp [d, st2, st1, url2, url1, hne_bf, evalOptQuery, URLRecord.isSpecial, hfrag]
        · by_cases hch_h : ch = '#'
          · subst hch_h
            let st1 : ParserMachineState :=
              { st with url := { url2 with fragment := some "" }, state := .fragment }
            have hstep : parserStep u q true cs (some b) st = (st1, .advance) := by
              unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
              simp [st1, url2, url1, stepRelative]
            rw [parserLoop_advance_lt hstep hlt] at hloop
            let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
            have hle2 : st2.ptr ≤ cs.length := Nat.succ_le_of_lt hlt
            obtain ⟨frag, ⟨hf⟩, hdrop2, hres2⟩ :=
              fragment_loop_complete (st := st2) hle2 rfl rfl hloop
            have hdrop2_eq : cs.drop st2.ptr = rem := by
              have hp2 : st2.ptr = st.ptr + 1 := rfl
              rw [hp2, hcs_cons, ← hpref_len, drop_succ_append_cons]
            rw [hdrop2_eq] at hdrop2
            let d : ValidRelativeURL u b "" := .mk "" none .none rfl (.pathRel hempty_rsl)
            refine ⟨"", some frag, ⟨.some hf⟩, d, ?_, ?_⟩
            · rw [hdrop2]
              simp [optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl]
            · rw [eval_frag_apply]
              dsimp only [evalRelativeURL]
              rw [hres2]
              simp [d, st2, st1, url2, url1, applyOptFrag, hne_bf]
          · let st1 : ParserMachineState :=
              { st with url := ({ url2 with query := none }).shortenPath, state := .path }
            have hstep : parserStep u q true cs (some b) st = (st1, .reconsume) := by
              unfold parserStep; rw [hst, hcs_cons, ← hpref_len, getElem?_append_cons]
              cases hb_sp : isSpecialScheme b.scheme with
              | false => simp [st1, url2, url1, stepRelative, URLRecord.isSpecial, hb_sp, hch_sl, hch_q, hch_h]
              | true =>
                have hne_bs : ch ≠ '\\' := fun h => hbad_bs ⟨hb_sp, h⟩
                simp [st1, url2, url1, stepRelative, URLRecord.isSpecial, hb_sp, hch_sl, hne_bs, hch_q, hch_h]
            rw [parserLoop_reconsume hstep] at hloop
            let st2 : ParserMachineState := { st1 with ptr := st.ptr }
            have hpath_st2 : st2.url.path = .segments (URLRecord.shortenPathList b.scheme b.pathList) := by
              simp [st2, st1, url2, url1, URLRecord.shortenPath, hb_path, URLRecord.pathList, URLPath.segmentsList]
            have hquery_st2 : st2.url.query = none := by
              simp [st2, st1, url2, url1, URLRecord.shortenPath, hb_path]
            have hfrag_st2 : st2.url.fragment = none := by
              simp [st2, st1, url2, url1, URLRecord.shortenPath, hb_path, hfrag]
            obtain ⟨segStr, oq, of, ⟨hsegs⟩, ⟨hq⟩, ⟨hf⟩, hdrop_p, hall_p⟩ :=
              path_loop_complete (st := st2) hle rfl hbuf hpath_st2 hquery_st2 hfrag_st2 hloop
            have hns_seg : !startsWithSlash segStr.toList = true := by
              cases hseg : segStr.toList with
              | nil => simp [startsWithSlash]
              | cons a tl =>
                have h1 : cs.drop st.ptr = a :: (tl ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
                  simpa [String.append_assoc, String.toList_append, hseg] using hdrop_p
                rw [hdrop] at h1; injection h1 with ha; subst ha
                simp [startsWithSlash, hch_sl]
            have hnosch_seg : startsWithSchemeColon segStr.toList = false := by
              have hsb := startsWithSchemeColon_body_optQueryFrag (xs := segStr.toList) oq of
              rw [← String.toList_append, ← String.append_assoc] at hsb
              have hdp : cs.drop st.ptr = (segStr ++ optQuerySuffix oq ++ optFragSuffix of).toList := hdrop_p
              rw [← hdp] at hsb
              rw [hnosch] at hsb
              exact hsb.symm
            have hne_seg : segStr ≠ "" := by
              intro he0; subst he0
              have hopt := optQueryFrag_head_ok (oq := oq) (of := of)
              have hoq : cs.drop st.ptr = (optQuerySuffix oq ++ optFragSuffix of).toList := by
                simpa using hdrop_p
              rw [hdrop] at hoq
              rw [← hoq] at hopt
              rcases hopt with h | h
              · exact hch_q h
              · exact hch_h h
            let dr : ValidPathRelativeSchemeless segStr := .mk (.mk hsegs hns_seg) hnosch_seg
            let relStr := segStr ++ optQuerySuffix oq
            let d : ValidRelativeURL u b relStr := .mk segStr oq hq rfl (.pathRel dr)
            refine ⟨relStr, of, ⟨hf⟩, d, ?_, ?_⟩
            · rw [← hdrop, hdrop_p, String.append_assoc]
            · have hres1 := hall_p hsegs
              rw [eval_frag_apply]
              dsimp only [evalRelativeURL, d, dr]
              rw [beq_false_of_ne hne_seg]
              simp only [Bool.false_eq_true, ↓reduceIte, hne_bf]
              rw [hres1]
              cases hq <;> simp [st2, st1, url2, url1, URLRecord.shortenPath, hb_path,
                URLRecord.isSpecial, applyOptQuery, evalOptQuery, hfrag]

/-! ## Group C: Top-Level `schemeStart`, `scheme`, `noScheme` & `basicURLParser_patched` Equivalence -/

private theorem validRelativeURLWithFragment_not_startsWithSchemeColon
    {u : UTS46} {b : URLRecord} {s : String} (d : ValidRelativeURLWithFragment u b s) :
    startsWithSchemeColon s.toList = false := by
  cases d with
  | opaqueBase _ frag hs _ =>
    have hsl : s.toList = '#' :: frag.toList := by
      simpa [String.toList_append, show ("#" : String).toList = ['#'] from rfl] using
        congrArg String.toList hs
    rw [hsl]
    simp [startsWithSchemeColon, show isAsciiAlpha '#' = false by decide]
  | nonOpaqueBase _ relStr of _ hs hrel =>
    rcases hrel with ⟨body, oq, _, hs_rel, hbody⟩
    have hsl : s.toList = body.toList ++ (optQuerySuffix oq ++ optFragSuffix of).toList := by
      have hs' : s = body ++ (optQuerySuffix oq ++ optFragSuffix of) := by
        rw [hs, hs_rel, String.append_assoc]
      rw [hs', String.toList_append]
    rw [hsl, startsWithSchemeColon_body_optQueryFrag]
    cases hbody with
    | pathAbs dpa =>
      have hsl1 := (validPathAbsoluteNonAuth_props dpa).1
      cases hbd : body.toList with
      | nil => simp [hbd, startsWithSlash] at hsl1
      | cons c _ =>
        have hc : c = '/' := by
          by_cases h : c = '/'
          · exact h
          · simp [hbd, startsWithSlash, h] at hsl1
        subst hc
        simp [startsWithSchemeColon, show isAsciiAlpha '/' = false by decide]
    | pathRel dpr => exact (validPathRelativeSchemeless_props dpr).2.1
    | schemeRelSpecial _ _ srs =>
      have hsl1 := startsWithSlash_of_doubleSlash (validSchemeRelativeSpecial_props srs).1
      cases hbd : body.toList with
      | nil => simp [hbd, startsWithSlash] at hsl1
      | cons c _ =>
        have hc : c = '/' := by
          by_cases h : c = '/'
          · exact h
          · simp [hbd, startsWithSlash, h] at hsl1
        subst hc
        simp [startsWithSchemeColon, show isAsciiAlpha '/' = false by decide]
    | schemeRelFile _ srf =>
      have hsl1 := startsWithSlash_of_doubleSlash (validSchemeRelativeFile_props srf).1
      cases hbd : body.toList with
      | nil => simp [hbd, startsWithSlash] at hsl1
      | cons c _ =>
        have hc : c = '/' := by
          by_cases h : c = '/'
          · exact h
          · simp [hbd, startsWithSlash, h] at hsl1
        subst hc
        simp [startsWithSchemeColon, show isAsciiAlpha '/' = false by decide]
    | schemeRelOther _ sr =>
      have hsl1 := startsWithSlash_of_doubleSlash (validSchemeRelative_props sr).1
      cases hbd : body.toList with
      | nil => simp [hbd, startsWithSlash] at hsl1
      | cons c _ =>
        have hc : c = '/' := by
          by_cases h : c = '/'
          · exact h
          · simp [hbd, startsWithSlash, h] at hsl1
        subst hc
        simp [startsWithSchemeColon, show isAsciiAlpha '/' = false by decide]

private theorem validURLDerivation_no_c0_tab
    {u : UTS46} {s : String} {base : Option URLRecord} (d : ValidURLDerivation u s base) :
    ∀ c ∈ s.toList, isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  cases d with
  | abs da =>
    rcases da with ⟨abs, of, hf, hs, habs⟩
    have ha := (validAbsoluteURL_props habs).2
    have hfp := validOptFrag_no_c0_tab_bs hf
    intro c hc
    have hsl : s.toList = abs.toList ++ (optFragSuffix of).toList := by rw [hs, String.toList_append]
    rw [hsl, List.mem_append] at hc
    rcases hc with hm | hm
    · exact ⟨(ha c hm).2.2.1, (ha c hm).2.2.2⟩
    · exact ⟨(hfp c hm).1, (hfp c hm).2.1⟩
  | rel dr =>
    cases dr with
    | opaqueBase _ frag hs hf =>
      have hfp := validURLUnitsSeg_no_c0_tab_hash_bs hf
      have hsl : s.toList = '#' :: frag.toList := by
        simpa [String.toList_append, show ("#" : String).toList = ['#'] from rfl] using
          congrArg String.toList hs
      intro c hc
      rw [hsl, List.mem_cons] at hc
      rcases hc with rfl | hm
      · decide
      · exact ⟨(hfp c hm).1, (hfp c hm).2.1⟩
    | nonOpaqueBase _ relStr of hf hs hrel =>
      have hr := validRelativeURL_props hrel
      have hfp := validOptFrag_no_c0_tab_bs hf
      have hsl : s.toList = relStr.toList ++ (optFragSuffix of).toList := by rw [hs, String.toList_append]
      intro c hc
      rw [hsl, List.mem_append] at hc
      rcases hc with hm | hm
      · exact ⟨(hr c hm).2.2.1, (hr c hm).2.2.2⟩
      · exact ⟨(hfp c hm).1, (hfp c hm).2.1⟩

private theorem startsWithSchemeColonLoop_of_schemeCont_stop
    (tl tail : List Char) (htl : tl.all isSchemeContChar = true)
    (hstop : match tail with | [] => True | ch :: _ => isSchemeContChar ch = false ∧ ch ≠ ':') :
    startsWithSchemeColonLoop (tl ++ tail) = false := by
  induction tl with
  | nil =>
    cases tail with
    | nil => rfl
    | cons ch _ =>
      have hne : (ch == ':') = false := beq_false_of_ne hstop.2
      simp [startsWithSchemeColonLoop, hne, hstop.1]
  | cons a ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at htl
    have hne_col : a ≠ ':' := by intro h; rw [h] at htl; exact absurd htl.1 (by decide)
    have hne : (a == ':') = false := beq_false_of_ne hne_col
    simp only [List.cons_append, startsWithSchemeColonLoop, hne, Bool.false_eq_true, ↓reduceIte,
      htl.1, Bool.true_and]
    exact ih htl.2

private theorem noScheme_sound
    {u : UTS46} {q : QueryEncoder} {b : URLRecord} (hb_inv : URLInvariant b)
    {s : String} (d : ValidRelativeURLWithFragment u b s)
    (st : ParserMachineState)
    (hst : st.state = .noScheme) (herr : st.errs = [])
    (hptr : st.ptr = 0) (hbuf : st.buffer = "")
    (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hurl : st.url = {}) :
    parserLoop u q true s.toList (some b) st = .ok (evalRelativeURLWithFragment q d, []) := by
  cases d with
  | opaqueBase hop frag hs hf =>
    have hsl : s.toList = '#' :: frag.toList := by
      simpa [String.toList_append, show ("#" : String).toList = ['#'] from rfl] using
        congrArg String.toList hs
    rw [hsl]
    let st1 : ParserMachineState :=
      { st with
          url := { st.url with scheme := b.scheme, path := b.path, query := b.query, fragment := some "" }
          state := .fragment }
    have hstep : parserStep u q true ('#' :: frag.toList) (some b) st = (st1, .advance) := by
      unfold parserStep
      rw [hst, hptr]
      simp [st1, stepNoScheme, hop]
    have hlt : st.ptr < ('#' :: frag.toList).length := by rw [hptr]; simp
    rw [parserLoop_advance_lt hstep hlt]
    have hptr1 : st.ptr + 1 = (['#'] : List Char).length := by simp [hptr]
    have hcat : '#' :: frag.toList = ['#'] ++ frag.toList := rfl
    rw [hcat]
    have hsub := fragment_loop_sound (u := u) (q := q) (base := some b) hf ['#']
      { st1 with ptr := st.ptr + 1 } rfl herr hptr1 rfl
    simpa [st1, hurl, evalRelativeURLWithFragment] using hsub
  | nonOpaqueBase hno relStr of hf hs hrel =>
    have hcat : s.toList = [] ++ (relStr ++ optFragSuffix of).toList := by
      rw [List.nil_append, hs, String.toList_append]
    rw [hcat]
    have hno_b : b.hasOpaquePath = false := hno
    by_cases hbf : b.scheme = "file"
    · let st1 : ParserMachineState := { st with state := .file }
      have hne_bf : (b.scheme != "file") = false := by simp [hbf]
      have hstep : parserStep u q true ([] ++ (relStr ++ optFragSuffix of).toList) (some b) st =
          (st1, .reconsume) := by
        unfold parserStep; rw [hst]
        simp [st1, stepNoScheme, hno_b, hne_bf]
      rw [parserLoop_reconsume hstep]
      have hsub := file_relative_sound (u := u) (q := q) hb_inv hbf hrel hf []
        { st1 with ptr := st.ptr }
        rfl herr (by simp [hptr]) hbuf
        (by simp [st1, hurl]) (by simp [st1, hurl]) (by simp [st1, hurl])
        (by simp [st1, hurl]) (by simp [st1, hurl]) (by simp [st1, hurl])
      cases hf <;> simpa [st1, evalRelativeURLWithFragment] using hsub
    · let st1 : ParserMachineState := { st with state := .relative }
      have hne_bf : (b.scheme != "file") = true := by simp [hbf]
      have hstep : parserStep u q true ([] ++ (relStr ++ optFragSuffix of).toList) (some b) st =
          (st1, .reconsume) := by
        unfold parserStep; rw [hst]
        simp [st1, stepNoScheme, hno_b, hne_bf]
      rw [parserLoop_reconsume hstep]
      have hsub := relative_sound (u := u) (q := q) hno_b hbf hrel hf []
        { st1 with ptr := st.ptr }
        rfl herr (by simp [hptr]) hbuf hins hat
        (by simp [st1, hurl]) (by simp [st1, hurl]) (by simp [st1, hurl])
        (by simp [st1, hurl]) (by simp [st1, hurl]) (by simp [st1, hurl]) (by simp [st1, hurl])
      cases hf <;> simpa [st1, evalRelativeURLWithFragment] using hsub

private theorem validRelURLWithFrag_cast {u : UTS46} {b : URLRecord} {s₁ s₂ : String}
    (q : QueryEncoder) (heq : s₁ = s₂) (d : ValidRelativeURLWithFragment u b s₁) :
    ∃ d' : ValidRelativeURLWithFragment u b s₂,
      evalRelativeURLWithFragment q d' = evalRelativeURLWithFragment q d := by
  subst heq; exact ⟨d, rfl⟩

private theorem noScheme_complete
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (hbase : ∀ b, base = some b → URLInvariant b)
    {cs : List Char} {st : ParserMachineState} {res : URLRecord}
    (hle : st.ptr ≤ cs.length) (hst : st.state = .noScheme)
    (hnosch : startsWithSchemeColon (cs.drop st.ptr) = false)
    (hbuf : st.buffer = "") (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hurl : st.url = {})
    (hloop : parserLoop u q true cs base st = .ok (res, [])) :
    ∃ (b : URLRecord) (d : ValidRelativeURLWithFragment u b (String.ofList (cs.drop st.ptr))),
      base = some b ∧ res = evalRelativeURLWithFragment q d := by
  have herr : st.errs = [] := errs_nil_of_loop_ok hloop
  cases hba : base with
  | none =>
    exfalso
    rw [hba] at hloop
    have hstep : parserStep u q true cs none st =
        ({ st with errs := st.errs ++ [.missingSchemeNonRelativeURL] }, .fail) := by
      simp [parserStep, hst, stepNoScheme]
    rw [parserLoop_fail hstep] at hloop
    contradiction
  | some b =>
    have hb_inv := hbase b hba
    rw [hba] at hloop
    by_cases hop : b.hasOpaquePath = true
    · cases hdrop : cs.drop st.ptr with
      | nil =>
        exfalso
        have hptr_eq : cs[st.ptr]? = none := by
          obtain ⟨pref, hpl, hce⟩ := slice_decompose hle
          have hlen := congrArg List.length hce
          rw [hdrop] at hlen; simp only [List.length_append, List.length_nil, Nat.add_zero] at hlen
          have hp : st.ptr = cs.length := by omega
          rw [hp]; exact getElem?_length_none cs
        have hstep_full : parserStep u q true cs (some b) st =
            ((stepNoScheme none (some b) st).1, (stepNoScheme none (some b) st).2) := by
          unfold parserStep; rw [hst, hptr_eq]
        obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
        have herr2 : (stepNoScheme none (some b) st).1.errs =
            st.errs ++ [.missingSchemeNonRelativeURL] := by
          simp [stepNoScheme, hop]
        rw [herr2] at herr1; simp at herr1
      | cons ch rem =>
        obtain ⟨pref, hpref_len, hcs_eq⟩ := slice_decompose hle
        have hcs_cons : cs = pref ++ ch :: rem := by rw [hcs_eq, hdrop]
        have hlt : st.ptr < cs.length := by rw [hcs_cons, ← hpref_len]; exact append_length_lt_cons _ _ _
        have hget : cs[st.ptr]? = some ch := by rw [hcs_cons, ← hpref_len]; exact getElem?_append_cons _ _ _
        by_cases hch : ch = '#'
        · subst hch
          let st1 : ParserMachineState :=
            { st with
                url := { st.url with scheme := b.scheme, path := b.path, query := b.query, fragment := some "" }
                state := .fragment }
          have hstep : parserStep u q true cs (some b) st = (st1, .advance) := by
            unfold parserStep; rw [hst, hget]
            simp [st1, stepNoScheme, hop]
          rw [parserLoop_advance_lt hstep hlt] at hloop
          let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
          have hle2 : st2.ptr ≤ cs.length := Nat.succ_le_of_lt hlt
          obtain ⟨frag, ⟨hf⟩, hdrop2, hres2⟩ :=
            fragment_loop_complete (st := st2) hle2 rfl rfl hloop
          have hdrop2_eq : cs.drop st2.ptr = rem := by
            have hp2 : st2.ptr = st.ptr + 1 := rfl
            rw [hp2, hcs_cons, ← hpref_len, drop_succ_append_cons]
          rw [hdrop2_eq] at hdrop2
          have hs_eq : String.ofList ('#' :: rem) = "#" ++ frag := by
            apply String.toList_inj.mp
            rw [String.toList_ofList, hdrop2, String.toList_append,
              show ("#" : String).toList = ['#'] from rfl]
            rfl
          let d0 : ValidRelativeURLWithFragment u b (String.ofList ('#' :: rem)) :=
            .opaqueBase hop frag hs_eq hf
          refine ⟨b, d0, rfl, ?_⟩
          rw [hres2]
          dsimp only [evalRelativeURLWithFragment, d0, st2, st1]
          simp [hurl]
        · exfalso
          have hstep_full : parserStep u q true cs (some b) st =
              ((stepNoScheme (some ch) (some b) st).1, (stepNoScheme (some ch) (some b) st).2) := by
            unfold parserStep; rw [hst, hget]
          obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
          have hne_c : ((some ch : Option Char) != some '#') = true := by simp [hch]
          have herr2 : (stepNoScheme (some ch) (some b) st).1.errs =
              st.errs ++ [.missingSchemeNonRelativeURL] := by
            simp [stepNoScheme, hop, hne_c]
          rw [herr2] at herr1; simp at herr1
    · have hno : b.hasOpaquePath = false := Bool.eq_false_iff.mpr hop
      by_cases hbf : b.scheme = "file"
      · let st1 : ParserMachineState := { st with state := .file }
        have hne_bf : (b.scheme != "file") = false := by simp [hbf]
        have hstep : parserStep u q true cs (some b) st = (st1, .reconsume) := by
          unfold parserStep; rw [hst]; simp [st1, stepNoScheme, hno, hne_bf]
        rw [parserLoop_reconsume hstep] at hloop
        let st2 : ParserMachineState := { st1 with ptr := st.ptr }
        obtain ⟨relStr, of, hf, d_rel, hdrop_r, hres_r⟩ :=
          file_relative_complete hb_inv hbf (st := st2) hle rfl hnosch hbuf
            (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl])
            (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) hloop
        have hs_eq : String.ofList (cs.drop st.ptr) = relStr ++ optFragSuffix of := by
          apply String.toList_inj.mp
          rw [String.toList_ofList, hdrop_r, String.toList_append]
        obtain ⟨d', hd'⟩ := validRelURLWithFrag_cast q hs_eq.symm
          (.nonOpaqueBase hno relStr of (Classical.choice hf) rfl d_rel)
        exact ⟨b, d', rfl, by rw [hd']; exact hres_r⟩
      · let st1 : ParserMachineState := { st with state := .relative }
        have hne_bf : (b.scheme != "file") = true := by simp [hbf]
        have hstep : parserStep u q true cs (some b) st = (st1, .reconsume) := by
          unfold parserStep; rw [hst]; simp [st1, stepNoScheme, hno, hne_bf]
        rw [parserLoop_reconsume hstep] at hloop
        let st2 : ParserMachineState := { st1 with ptr := st.ptr }
        obtain ⟨relStr, of, hf, d_rel, hdrop_r, hres_r⟩ :=
          relative_complete hno hbf (st := st2) hle rfl hnosch hbuf hins hat
            (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl])
            (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) hloop
        have hs_eq : String.ofList (cs.drop st.ptr) = relStr ++ optFragSuffix of := by
          apply String.toList_inj.mp
          rw [String.toList_ofList, hdrop_r, String.toList_append]
        obtain ⟨d', hd'⟩ := validRelURLWithFrag_cast q hs_eq.symm
          (.nonOpaqueBase hno relStr of (Classical.choice hf) rfl d_rel)
        exact ⟨b, d', rfl, by rw [hd']; exact hres_r⟩

private theorem scheme_chars_advance
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (pref0 schHead schTail rest : List Char)
    (htail : schTail.all isSchemeContChar = true)
    (st : ParserMachineState)
    (hst : st.state = .scheme) (herr : st.errs = [])
    (hptr : st.ptr = (pref0 ++ schHead).length)
    (hbuf : st.buffer = asciiLowercase (String.ofList schHead)) :
    parserLoop u q true ((pref0 ++ schHead) ++ schTail ++ rest) base st =
      parserLoop u q true ((pref0 ++ schHead ++ schTail) ++ rest) base
        { st with
            ptr := (pref0 ++ schHead ++ schTail).length
            buffer := asciiLowercase (String.ofList (schHead ++ schTail)) } := by
  induction schTail generalizing pref0 schHead st with
  | nil =>
    cases st
    simp only [List.append_nil] at hptr hbuf ⊢
    simp [← hptr, ← hbuf]
  | cons ch tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at htail
    have hcat : (pref0 ++ schHead) ++ (ch :: tl) ++ rest =
        (pref0 ++ schHead) ++ ch :: (tl ++ rest) := by
      simp [List.append_assoc]
    let st1 : ParserMachineState :=
      { st with buffer := st.buffer ++ String.singleton (asciiLowerChar ch) }
    have hstep : parserStep u q true ((pref0 ++ schHead) ++ (ch :: tl) ++ rest) base st =
        (st1, .advance) := by
      rw [hcat]; unfold parserStep; rw [hst, hptr, getElem?_append_cons]
      simp [st1, stepScheme, htail.1]
    have hlt : st.ptr < ((pref0 ++ schHead) ++ (ch :: tl) ++ rest).length := by
      rw [hcat, hptr]; exact append_length_lt_cons _ _ _
    rw [parserLoop_advance_lt hstep hlt]
    have hcat2 : (pref0 ++ schHead) ++ (ch :: tl) ++ rest =
        ((pref0 ++ (schHead ++ [ch])) ++ tl ++ rest) := by
      simp [List.append_assoc]
    have hptr1 : st.ptr + 1 = (pref0 ++ (schHead ++ [ch])).length := by
      rw [hptr]; simp [List.length_append, Nat.add_assoc]
    have hbuf1 : st1.buffer = asciiLowercase (String.ofList (schHead ++ [ch])) := by
      have hsing : String.singleton (asciiLowerChar ch) = String.ofList [asciiLowerChar ch] :=
        String.toList_inj.mp (by simp)
      apply String.toList_inj.mp
      simp only [st1, hbuf, hsing, asciiLowercase, String.toList_append, String.toList_ofList,
        List.map_append, List.map_cons, List.map_nil]
    rw [hcat2]
    have ih' := ih pref0 (schHead ++ [ch]) htail.2 { st1 with ptr := st.ptr + 1 }
      (by simp [st1, hst]) herr hptr1 hbuf1
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih'

private theorem scheme_colon_dispatch_sound
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    {sch body : String} {oq of : Option String}
    (hsch : isURLSchemeString sch = true)
    (hbody : ValidAbsoluteBody u (asciiLowercase sch) body)
    (hq : ValidOptQuery oq) (hf : ValidOptFrag of)
    (pref : List Char) (st : ParserMachineState)
    (hst : st.state = .scheme) (herr : st.errs = [])
    (hptr : st.ptr = (pref ++ sch.toList).length)
    (hbuf : st.buffer = asciiLowercase sch)
    (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hurl : st.url = {}) :
    parserLoop u q true
        ((pref ++ sch.toList) ++ ':' :: (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)
        base st =
      .ok (evalAbsoluteURLWithFragment q
        (.mk (sch ++ ":" ++ body ++ optQuerySuffix oq) of hf rfl
          (.mk sch body oq hq rfl hsch hbody)), []) := by
  let ls := asciiLowercase sch
  let rem := (body ++ optQuerySuffix oq ++ optFragSuffix of).toList
  have hnot_cont : isSchemeContChar ':' = false := by decide
  have hlt : st.ptr < ((pref ++ sch.toList) ++ ':' :: rem).length := by
    rw [hptr]; exact append_length_lt_cons _ _ _
  have eval_abs_frag_eq : ∀ {of' : Option String} (hf' : ValidOptFrag of')
      {absStr : String} (da : ValidAbsoluteURL u absStr),
      evalAbsoluteURLWithFragment q (.mk absStr of' hf' rfl da) =
        applyOptFrag (evalAbsoluteURL q da) of' := by
    intro of' hf' absStr da
    dsimp only [evalAbsoluteURLWithFragment]
    cases hf' <;> rfl
  cases hbody with
  | file hfile srf =>
    have hfile_b : (st.buffer == "file") = true := by simp [hbuf, hfile]
    have hsp_file : isSpecialScheme "file" = true := by decide
    have hds : startsWithDoubleSlash rem = true := by
      have hds0 := (validSchemeRelativeFile_props srf).1
      cases hbd : body.toList with
      | nil => simp [hbd, startsWithDoubleSlash] at hds0
      | cons a r1 =>
        cases r1 with
        | nil => simp [hbd, startsWithDoubleSlash] at hds0
        | cons b r2 =>
          have hds_ab : startsWithDoubleSlash (a :: b :: r2) = true := by simpa [hbd] using hds0
          have ha : a = '/' := by
            by_cases h : a = '/'
            · exact h
            · simp [startsWithDoubleSlash, h] at hds_ab
          have hb : b = '/' := by
            by_cases h : b = '/'
            · exact h
            · subst ha; simp [startsWithDoubleSlash, h] at hds_ab
          subst ha hb
          have hrem : rem = '/' :: '/' :: (r2 ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
            simp [rem, String.toList_append, hbd]
          rw [hrem]; rfl
    let st1 : ParserMachineState :=
      { st with url := { st.url with scheme := st.buffer }, buffer := "", state := .file }
    have hstep : parserStep u q true ((pref ++ sch.toList) ++ ':' :: rem) base st =
        (st1, .advance) := by
      unfold parserStep; rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
      simp [st1, stepScheme, hnot_cont, hfile_b, hds]
    rw [parserLoop_advance_lt hstep hlt]
    rw [singleton_append_eq]
    have hptr1 : st.ptr + 1 = ((pref ++ sch.toList) ++ [':']).length := by
      rw [hptr]; simp [List.length_append, Nat.add_assoc]
    have hsub := file_schemeRel_sound (u := u) (q := q) (base := base) srf hq hf
      ((pref ++ sch.toList) ++ [':']) { st1 with ptr := st.ptr + 1 }
      rfl herr hptr1 rfl (by simp [st1, hurl]) (by simp [st1, hurl]) (by simp [st1, hurl])
    rw [hsub]
    congr 1
    rw [eval_abs_frag_eq]
    dsimp only [evalAbsoluteURL, evalAbsoluteBody]
    cases hq <;> simp [st1, hurl, hfile, applyOptQuery, evalOptQuery, hsp_file]
  | specialNonFile hspec hnefile srs =>
    have hnf_b : (st.buffer == "file") = false := beq_false_of_ne (by rw [hbuf]; exact hnefile)
    have hsp_b : isSpecialScheme st.buffer = true := by rw [hbuf]; exact hspec
    let st1 : ParserMachineState :=
      if base.any (·.scheme == st.buffer) then
        { st with url := { st.url with scheme := st.buffer }, buffer := "", state := .specialRelativeOrAuthority }
      else
        { st with url := { st.url with scheme := st.buffer }, buffer := "", state := .specialAuthoritySlashes }
    have hstep : parserStep u q true ((pref ++ sch.toList) ++ ':' :: rem) base st =
        (st1, .advance) := by
      unfold parserStep; rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
      cases base with
      | none => simp [st1, stepScheme, hnot_cont, hnf_b, URLRecord.isSpecial, hsp_b]
      | some b =>
        by_cases hbm : b.scheme == st.buffer
        · simp [st1, stepScheme, hnot_cont, hnf_b, URLRecord.isSpecial, hsp_b, hbm]
        · simp [st1, stepScheme, hnot_cont, hnf_b, URLRecord.isSpecial, hsp_b, hbm]
    rw [parserLoop_advance_lt hstep hlt]
    rw [singleton_append_eq]
    have hptr1 : st.ptr + 1 = ((pref ++ sch.toList) ++ [':']).length := by
      rw [hptr]; simp [List.length_append, Nat.add_assoc]
    by_cases hcond : base.any (·.scheme == st.buffer) = true
    · have hst1 : st1 = { st with url := { st.url with scheme := st.buffer }, buffer := "", state := .specialRelativeOrAuthority } := by
        simp [st1, hcond]
      have hsub := specialRelativeOrAuthority_sound (u := u) (q := q) (base := base) srs hq hf
        ((pref ++ sch.toList) ++ [':']) { st1 with ptr := st.ptr + 1 }
        (by rw [hst1]) (by rw [hst1]; exact herr) hptr1 (by rw [hst1])
        (by rw [hst1]; exact hins) (by rw [hst1]; exact hat)
        (by rw [hst1]; simp [URLRecord.isSpecial, hsp_b])
        (by rw [hst1]; simp [hurl]) (by rw [hst1]; simp [hurl])
        (by rw [hst1]; simp [hurl]) (by rw [hst1]; simp [hurl])
      rw [hsub]
      congr 1
      rw [eval_abs_frag_eq]
      dsimp only [evalAbsoluteURL, evalAbsoluteBody]
      cases hq <;> simp [hst1, hurl, hbuf, applyOptQuery, evalOptQuery, hspec]
    · have hcond_f : base.any (·.scheme == st.buffer) = false := Bool.eq_false_iff.mpr hcond
      have hst1 : st1 = { st with url := { st.url with scheme := st.buffer }, buffer := "", state := .specialAuthoritySlashes } := by
        simp [st1, hcond_f]
      have hsub := specialAuthoritySlashes_sound (u := u) (q := q) (base := base) srs hq hf
        ((pref ++ sch.toList) ++ [':']) { st1 with ptr := st.ptr + 1 }
        (by rw [hst1]) (by rw [hst1]; exact herr) hptr1 (by rw [hst1])
        (by rw [hst1]; exact hins) (by rw [hst1]; exact hat)
        (by rw [hst1]; simp [URLRecord.isSpecial, hsp_b])
        (by rw [hst1]; simp [hurl]) (by rw [hst1]; simp [hurl])
        (by rw [hst1]; simp [hurl]) (by rw [hst1]; simp [hurl])
      rw [hsub]
      congr 1
      rw [eval_abs_frag_eq]
      dsimp only [evalAbsoluteURL, evalAbsoluteBody]
      cases hq <;> simp [hst1, hurl, hbuf, applyOptQuery, evalOptQuery, hspec]
  | nonSpecSchemeRel hnonspec sr =>
    have hnf_b : (st.buffer == "file") = false := by
      apply beq_false_of_ne; intro he
      rw [he] at hbuf
      rw [← hbuf] at hnonspec
      exact absurd hnonspec (by decide)
    have hns_b : isSpecialScheme st.buffer = false := by rw [hbuf]; exact hnonspec
    have hsl_body : startsWithSlash body.toList = true :=
      startsWithSlash_of_doubleSlash (validSchemeRelative_props sr).1
    cases hbd : body.toList with
    | nil => simp [hbd, startsWithSlash] at hsl_body
    | cons a r1 =>
      have ha : a = '/' := by
        by_cases h : a = '/'
        · exact h
        · simp [hbd, startsWithSlash, h] at hsl_body
      subst ha
      have hrem : rem = '/' :: (r1 ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
        simp [rem, String.toList_append, hbd]
      have hsw : startsWithSlash rem = true := by rw [hrem]; simp [startsWithSlash]
      let st1 : ParserMachineState :=
        { st with url := { st.url with scheme := st.buffer }, buffer := "", state := .pathOrAuthority }
      have hstep : parserStep u q true ((pref ++ sch.toList) ++ ':' :: rem) base st =
          (st1, .skipOne) := by
        unfold parserStep; rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
        cases base <;> simp [st1, stepScheme, hnot_cont, hnf_b, URLRecord.isSpecial, hns_b, hsw]
      have hlt1 : st.ptr + 1 < ((pref ++ sch.toList) ++ ':' :: rem).length := by
        rw [hrem, hptr]; simp [List.length_append, Nat.add_assoc]; omega
      rw [parserLoop_skipOne_lt hstep hlt1]
      have hcat2 : (pref ++ sch.toList) ++ ':' :: rem =
          ((pref ++ sch.toList) ++ [':']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
        rw [hrem]; simp [String.append_assoc, String.toList_append, hbd]
      rw [hcat2]
      have hptr2 : st.ptr + 2 = (((pref ++ sch.toList) ++ [':']) ++ ['/']).length := by
        rw [hptr]; simp [List.length_append, Nat.add_assoc]
      have hsub := pathOrAuthority_sound_schemeRel (u := u) (q := q) (base := base) sr hq hf
        ((pref ++ sch.toList) ++ [':']) { st1 with ptr := st.ptr + 2 }
        rfl herr hptr2 rfl hins hat
        (by simp [st1, URLRecord.isSpecial, hns_b])
        (by simp [st1, hurl]) (by simp [st1, hurl]) (by simp [st1, hurl]) (by simp [st1, hurl])
      rw [hsub]
      congr 1
      rw [eval_abs_frag_eq]
      dsimp only [evalAbsoluteURL, evalAbsoluteBody]
      cases hq <;> simp [st1, hurl, hbuf, applyOptQuery, evalOptQuery, hnonspec]
  | nonSpecPathAbs hnonspec dpa =>
    have hnf_b : (st.buffer == "file") = false := by
      apply beq_false_of_ne; intro he
      rw [he] at hbuf
      rw [← hbuf] at hnonspec
      exact absurd hnonspec (by decide)
    have hns_b : isSpecialScheme st.buffer = false := by rw [hbuf]; exact hnonspec
    have hsl_body : startsWithSlash body.toList = true := (validPathAbsoluteNonAuth_props dpa).1
    cases hbd : body.toList with
    | nil => simp [hbd, startsWithSlash] at hsl_body
    | cons a r1 =>
      have ha : a = '/' := by
        by_cases h : a = '/'
        · exact h
        · simp [hbd, startsWithSlash, h] at hsl_body
      subst ha
      have hrem : rem = '/' :: (r1 ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
        simp [rem, String.toList_append, hbd]
      have hsw : startsWithSlash rem = true := by rw [hrem]; simp [startsWithSlash]
      let st1 : ParserMachineState :=
        { st with url := { st.url with scheme := st.buffer }, buffer := "", state := .pathOrAuthority }
      have hstep : parserStep u q true ((pref ++ sch.toList) ++ ':' :: rem) base st =
          (st1, .skipOne) := by
        unfold parserStep; rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
        cases base <;> simp [st1, stepScheme, hnot_cont, hnf_b, URLRecord.isSpecial, hns_b, hsw]
      have hlt1 : st.ptr + 1 < ((pref ++ sch.toList) ++ ':' :: rem).length := by
        rw [hrem, hptr]; simp [List.length_append, Nat.add_assoc]; omega
      rw [parserLoop_skipOne_lt hstep hlt1]
      have hcat2 : (pref ++ sch.toList) ++ ':' :: rem =
          ((pref ++ sch.toList) ++ [':']) ++ (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
        rw [hrem]; simp [String.append_assoc, String.toList_append, hbd]
      rw [hcat2]
      have hptr2 : st.ptr + 2 = (((pref ++ sch.toList) ++ [':']) ++ ['/']).length := by
        rw [hptr]; simp [List.length_append, Nat.add_assoc]
      have hsub := pathOrAuthority_sound_pathAbs (u := u) (q := q) (base := base) dpa hq hf
        ((pref ++ sch.toList) ++ [':']) { st1 with ptr := st.ptr + 2 }
        rfl herr hptr2 rfl
        (by simp [st1, URLRecord.isSpecial, hns_b])
        (by simp [st1, hurl]) (by simp [st1, hurl]) (by simp [st1, hurl])
      rw [hsub]
      congr 1
      rw [eval_abs_frag_eq]
      dsimp only [evalAbsoluteURL, evalAbsoluteBody]
      cases hq <;> simp [st1, hurl, hbuf, applyOptQuery, evalOptQuery, hnonspec]
  | nonSpecOpaque hnonspec dop =>
    have hnf_b : (st.buffer == "file") = false := by
      apply beq_false_of_ne; intro he
      rw [he] at hbuf
      rw [← hbuf] at hnonspec
      exact absurd hnonspec (by decide)
    have hns_b : isSpecialScheme st.buffer = false := by rw [hbuf]; exact hnonspec
    have hsw : startsWithSlash rem = false := by
      have hns_bd : startsWithSlash body.toList = false := by
        cases dop with | mk _ h => simpa using h
      cases hbd : body.toList with
      | nil =>
        have hhd := optQueryFrag_head_ok (oq := oq) (of := of)
        have hrem : rem = (optQuerySuffix oq ++ optFragSuffix of).toList := by
          simp [rem, String.toList_append, hbd]
        rw [hrem]
        cases hl : (optQuerySuffix oq ++ optFragSuffix of).toList with
        | nil => simp [startsWithSlash]
        | cons c _ =>
          rw [hl] at hhd
          have hnc : c ≠ '/' := by rcases hhd with rfl | rfl <;> decide
          simp [startsWithSlash, hnc]
      | cons a r1 =>
        have hna : a ≠ '/' := by
          by_cases h : a = '/'
          · subst h; rw [hbd] at hns_bd; simp [startsWithSlash] at hns_bd
          · exact h
        have hrem : rem = a :: (r1 ++ (optQuerySuffix oq ++ optFragSuffix of).toList) := by
          simp [rem, String.toList_append, hbd]
        rw [hrem]; simp [startsWithSlash, hna]
    let st1 : ParserMachineState :=
      { st with url := { st.url with scheme := st.buffer, path := URLPath.opaque "" }, buffer := "", state := .opaquePath }
    have hstep : parserStep u q true ((pref ++ sch.toList) ++ ':' :: rem) base st =
        (st1, .advance) := by
      unfold parserStep; rw [hst, hptr, getElem?_append_cons, drop_succ_append_cons]
      cases base <;> simp [st1, stepScheme, hnot_cont, hnf_b, URLRecord.isSpecial, hns_b, hsw]
    rw [parserLoop_advance_lt hstep hlt]
    rw [singleton_append_eq]
    have hptr1 : st.ptr + 1 = ((pref ++ sch.toList) ++ [':']).length := by
      rw [hptr]; simp [List.length_append, Nat.add_assoc]
    have hsub := opaquePath_loop_sound (u := u) (q := q) (base := base) dop hq hf
      ((pref ++ sch.toList) ++ [':']) { st1 with ptr := st.ptr + 1 }
      rfl herr hptr1 rfl (by simp [st1]) (by simp [st1, hurl]) (by simp [st1, hurl])
    rw [hsub]
    congr 1
    rw [eval_abs_frag_eq]
    dsimp only [evalAbsoluteURL, evalAbsoluteBody]
    cases hq <;> simp [st1, hurl, hbuf, URLRecord.isSpecial, applyOptQuery, evalOptQuery, hnonspec]

private theorem scheme_to_noScheme_of_not_startsWithSchemeColon
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (schHead rem : List Char)
    (c0 : Char) (tl0 : List Char) (hhead : schHead = c0 :: tl0)
    (ha0 : isAsciiAlpha c0 = true) (htl0 : tl0.all isSchemeContChar = true)
    (hnosch : startsWithSchemeColon (schHead ++ rem) = false)
    (st : ParserMachineState)
    (hst : st.state = .scheme) (herr : st.errs = [])
    (hptr : st.ptr = schHead.length)
    (hbuf : st.buffer = asciiLowercase (String.ofList schHead)) :
    parserLoop u q true (schHead ++ rem) base st =
      parserLoop u q true (schHead ++ rem) base
        { st with ptr := 0, buffer := "", state := .noScheme } := by
  induction rem generalizing schHead tl0 st with
  | nil =>
    have hptr_eq : st.ptr = (schHead ++ []).length := by rw [hptr]; simp
    let st1 : ParserMachineState := { st with buffer := "", state := .noScheme }
    have hstep : parserStep u q true (schHead ++ []) base st = (st1, .resetToStart) := by
      unfold parserStep; rw [hst, hptr_eq, getElem?_length_none]
      simp [st1, stepScheme]
    rw [parserLoop_resetToStart hstep]
  | cons ch tl ih =>
    by_cases hcont : isSchemeContChar ch = true
    · let st1 : ParserMachineState :=
        { st with buffer := st.buffer ++ String.singleton (asciiLowerChar ch) }
      have hstep : parserStep u q true (schHead ++ ch :: tl) base st = (st1, .advance) := by
        unfold parserStep; rw [hst, hptr, getElem?_append_cons]
        simp [st1, stepScheme, hcont]
      have hlt : st.ptr < (schHead ++ ch :: tl).length := by
        rw [hptr]; exact append_length_lt_cons _ _ _
      rw [parserLoop_advance_lt hstep hlt]
      have hcat : schHead ++ ch :: tl = (schHead ++ [ch]) ++ tl := by simp [List.append_assoc]
      have hptr1 : st.ptr + 1 = (schHead ++ [ch]).length := by rw [hptr]; simp
      have hbuf1 : st1.buffer = asciiLowercase (String.ofList (schHead ++ [ch])) := by
        have hsing : String.singleton (asciiLowerChar ch) = String.ofList [asciiLowerChar ch] :=
          String.toList_inj.mp (by simp)
        apply String.toList_inj.mp
        simp only [st1, hbuf, hsing, asciiLowercase, String.toList_append, String.toList_ofList,
          List.map_append, List.map_cons, List.map_nil]
      have hhead1 : schHead ++ [ch] = c0 :: (tl0 ++ [ch]) := by rw [hhead]; simp
      have htl1 : (tl0 ++ [ch]).all isSchemeContChar = true := by simp [htl0, hcont]
      have hnosch1 : startsWithSchemeColon ((schHead ++ [ch]) ++ tl) = false := by
        rw [← hcat]; exact hnosch
      rw [hcat]
      have ih' := ih (schHead ++ [ch]) (tl0 ++ [ch]) hhead1 htl1 hnosch1
        { st1 with ptr := st.ptr + 1 } (by simp [st1, hst]) herr hptr1 hbuf1
      simpa only [← hcat] using ih'
    · by_cases hcol : ch = ':'
      · exfalso
        subst hcol
        have hsch : isURLSchemeString (String.ofList schHead) = true := by
          simp [isURLSchemeString, hhead, ha0, htl0]
        have ht := startsWithSchemeColon_scheme_prefix (String.ofList schHead) hsch tl
        rw [String.toList_ofList] at ht
        rw [ht] at hnosch; contradiction
      · have hcf : isSchemeContChar ch = false := Bool.eq_false_iff.mpr hcont
        have hbf : (ch == ':') = false := beq_false_of_ne hcol
        let st1 : ParserMachineState := { st with buffer := "", state := .noScheme }
        have hstep : parserStep u q true (schHead ++ ch :: tl) base st = (st1, .resetToStart) := by
          unfold parserStep; rw [hst, hptr, getElem?_append_cons]
          simp [st1, stepScheme, hcf, hbf]
        rw [parserLoop_resetToStart hstep]

private theorem validURLDerivation_cast {u : UTS46} (q : QueryEncoder) {base : Option URLRecord}
    {s₁ s₂ : String} (heq : s₁ = s₂) (d : ValidURLDerivation u s₁ base) :
    ∃ d' : ValidURLDerivation u s₂ base, evalURLGrammar q d' = evalURLGrammar q d := by
  subst heq; exact ⟨d, rfl⟩

private theorem scheme_loop_complete
    {u : UTS46} {q : QueryEncoder} {base : Option URLRecord}
    (hbase : ∀ b, base = some b → URLInvariant b)
    (schHead rem : List Char)
    (c0 : Char) (tl0 : List Char) (hhead : schHead = c0 :: tl0)
    (ha0 : isAsciiAlpha c0 = true) (htl0 : tl0.all isSchemeContChar = true)
    (st : ParserMachineState) {res : URLRecord}
    (hst : st.state = .scheme) (hptr : st.ptr = schHead.length)
    (hbuf : st.buffer = asciiLowercase (String.ofList schHead))
    (hins : st.insideBrackets = false) (hat : st.atSignSeen = false)
    (hpw : st.passwordTokenSeen = false) (hurl : st.url = {})
    (hloop : parserLoop u q true (schHead ++ rem) base st = .ok (res, [])) :
    ∃ d : ValidURLDerivation u (String.ofList (schHead ++ rem)) base,
      evalURLGrammar q d = res := by
  induction rem generalizing schHead tl0 st with
  | nil =>
    have herr : st.errs = [] := errs_nil_of_loop_ok hloop
    have hptr_eq : st.ptr = (schHead ++ []).length := by rw [hptr]; simp
    let st1 : ParserMachineState := { st with buffer := "", state := .noScheme }
    have hstep : parserStep u q true (schHead ++ []) base st = (st1, .resetToStart) := by
      unfold parserStep; rw [hst, hptr_eq, getElem?_length_none]
      simp [st1, stepScheme]
    rw [parserLoop_resetToStart hstep] at hloop
    let st2 : ParserMachineState := { st1 with ptr := 0 }
    have hnosch : startsWithSchemeColon (schHead ++ []) = false := by
      rw [hhead, List.cons_append]
      simp only [startsWithSchemeColon, ha0, Bool.true_and]
      exact startsWithSchemeColonLoop_of_schemeCont_stop tl0 [] htl0 trivial
    obtain ⟨b, d_rel, hba, hres⟩ :=
      noScheme_complete hbase (st := st2) (Nat.zero_le _) rfl (by simpa [st2] using hnosch)
        rfl hins hat (by simp [st2, st1, hurl]) hloop
    subst hba
    obtain ⟨d', hd'⟩ := validURLDerivation_cast q (congrArg String.ofList (by simp : List.drop 0 (schHead ++ []) = schHead ++ [])) (.rel d_rel)
    exact ⟨d', hd'.trans (by simpa [evalURLGrammar] using hres.symm)⟩
  | cons ch tl ih =>
    have herr : st.errs = [] := errs_nil_of_loop_ok hloop
    by_cases hcont : isSchemeContChar ch = true
    · let st1 : ParserMachineState :=
        { st with buffer := st.buffer ++ String.singleton (asciiLowerChar ch) }
      have hstep : parserStep u q true (schHead ++ ch :: tl) base st = (st1, .advance) := by
        unfold parserStep; rw [hst, hptr, getElem?_append_cons]
        simp [st1, stepScheme, hcont]
      have hlt : st.ptr < (schHead ++ ch :: tl).length := by
        rw [hptr]; exact append_length_lt_cons _ _ _
      rw [parserLoop_advance_lt hstep hlt] at hloop
      have hcat : schHead ++ ch :: tl = (schHead ++ [ch]) ++ tl := by simp [List.append_assoc]
      have hptr1 : st.ptr + 1 = (schHead ++ [ch]).length := by rw [hptr]; simp
      have hbuf1 : st1.buffer = asciiLowercase (String.ofList (schHead ++ [ch])) := by
        have hsing : String.singleton (asciiLowerChar ch) = String.ofList [asciiLowerChar ch] :=
          String.toList_inj.mp (by simp)
        apply String.toList_inj.mp
        simp only [st1, hbuf, hsing, asciiLowercase, String.toList_append, String.toList_ofList,
          List.map_append, List.map_cons, List.map_nil]
      have hhead1 : schHead ++ [ch] = c0 :: (tl0 ++ [ch]) := by rw [hhead]; simp
      have htl1 : (tl0 ++ [ch]).all isSchemeContChar = true := by simp [htl0, hcont]
      rw [hcat] at hloop
      obtain ⟨d, hres⟩ := ih (schHead ++ [ch]) (tl0 ++ [ch]) hhead1 htl1
        { st1 with ptr := st.ptr + 1 } (by simp [st1, hst]) hptr1 hbuf1 hins hat hpw hurl hloop
      obtain ⟨d', hd'⟩ := validURLDerivation_cast q (congrArg String.ofList hcat.symm) d
      exact ⟨d', hd'.trans hres⟩
    · by_cases hcol : ch = ':'
      · subst hcol
        let sch := String.ofList schHead
        let ls := asciiLowercase sch
        have hsch : isURLSchemeString sch = true := by
          simp [sch, isURLSchemeString, hhead, ha0, htl0]
        have hle_cs : st.ptr ≤ (schHead ++ ':' :: tl).length := by
          rw [hptr]; simp [List.length_append]
        have hlt_cs : st.ptr < (schHead ++ ':' :: tl).length := by
          rw [hptr]; exact append_length_lt_cons _ _ _
        have hget : (schHead ++ ':' :: tl)[st.ptr]? = some ':' := by
          rw [hptr]; exact getElem?_append_cons _ _ _
        have hrem_drop : (schHead ++ ':' :: tl).drop (st.ptr + 1) = tl := by
          rw [hptr, drop_succ_append_cons]
        have hnot_cont : isSchemeContChar ':' = false := by decide
        by_cases hfile : ls = "file"
        · have hbf : (st.buffer == "file") = true := by simp [hbuf, sch, ls, hfile]
          have hsp_file : isSpecialScheme "file" = true := by decide
          by_cases hds : startsWithDoubleSlash tl = true
          · let st1 : ParserMachineState :=
              { st with url := { st.url with scheme := st.buffer }, buffer := "", state := .file }
            have hstep : parserStep u q true (schHead ++ ':' :: tl) base st = (st1, .advance) := by
              unfold parserStep; rw [hst, hget, hrem_drop]
              simp [st1, stepScheme, hnot_cont, hbf, hds]
            rw [parserLoop_advance_lt hstep hlt_cs] at hloop
            let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
            have hle2 : st2.ptr ≤ (schHead ++ ':' :: tl).length := Nat.succ_le_of_lt hlt_cs
            have hdrop2 : (schHead ++ ':' :: tl).drop st2.ptr = tl := hrem_drop
            obtain ⟨srStr, oq, of, ⟨srf⟩, ⟨hq⟩, ⟨hf⟩, hdrop_s, hall_s⟩ :=
              file_schemeRel_complete hle2 rfl (by rw [hdrop2]; exact hds) rfl
                (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) hloop
            rw [hdrop2] at hdrop_s
            have hs_eq : String.ofList (schHead ++ ':' :: tl) =
                (sch ++ ":" ++ srStr ++ optQuerySuffix oq) ++ optFragSuffix of := by
              apply String.toList_inj.mp
              rw [String.toList_ofList, hdrop_s]
              simp [sch, String.append_assoc, String.toList_append,
                show (":" : String).toList = [':'] from rfl]
            let d_abs : ValidAbsoluteURL u (sch ++ ":" ++ srStr ++ optQuerySuffix oq) :=
              .mk sch srStr oq hq rfl hsch (.file hfile srf)
            let d : ValidURLDerivation u (String.ofList (schHead ++ ':' :: tl)) base :=
              .abs (.mk _ of hf hs_eq d_abs)
            refine ⟨d, ?_⟩
            dsimp only [evalURLGrammar, d, d_abs, evalAbsoluteURLWithFragment, evalAbsoluteURL, evalAbsoluteBody]
            rw [hall_s srf]
            cases hf <;> cases hq <;>
              simp [st2, st1, hurl, ls, hfile, applyOptFrag, applyOptQuery, evalOptQuery, hsp_file]
          · exfalso
            have hds_f : startsWithDoubleSlash tl = false := Bool.eq_false_iff.mpr hds
            have hstep_full : parserStep u q true (schHead ++ ':' :: tl) base st =
                ((stepScheme (some ':') tl base st).1, (stepScheme (some ':') tl base st).2) := by
              unfold parserStep; rw [hst, hget, hrem_drop]
            obtain ⟨_, herr1⟩ := step_errs_nil_of_loop_ok hstep_full hloop
            have herr2 : (stepScheme (some ':') tl base st).1.errs =
                st.errs ++ [.specialSchemeMissingFollowingSolidus] := by
              simp [stepScheme, hnot_cont, hbf, hds_f]
            rw [herr2] at herr1; simp at herr1
        · have hbf : (st.buffer == "file") = false := beq_false_of_ne (by simpa [hbuf, sch, ls] using hfile)
          by_cases hsp : isSpecialScheme ls = true
          · have hsp_b : isSpecialScheme st.buffer = true := by simpa [hbuf, sch, ls] using hsp
            by_cases hcond : base.any (·.scheme == ls) = true
            · have hcond_b : (isSpecialScheme st.buffer && base.any (·.scheme == st.buffer)) = true := by
                rw [hsp_b, Bool.true_and, hbuf]
                simpa [ls, sch] using hcond
              let st1 : ParserMachineState :=
                { st with url := { st.url with scheme := st.buffer }, buffer := "", state := .specialRelativeOrAuthority }
              have hstep : parserStep u q true (schHead ++ ':' :: tl) base st = (st1, .advance) := by
                unfold parserStep; rw [hst, hget, hrem_drop]
                cases hba : base with
                | none => simp [hba] at hcond
                | some b =>
                  have hbm : (b.scheme == st.buffer) = true := by simpa [hba, hbuf, sch, ls] using hcond
                  simp [st1, stepScheme, hnot_cont, hbf, URLRecord.isSpecial, hsp_b, hbm]
              rw [parserLoop_advance_lt hstep hlt_cs] at hloop
              let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
              have hle2 : st2.ptr ≤ (schHead ++ ':' :: tl).length := Nat.succ_le_of_lt hlt_cs
              obtain ⟨srStr, oq, of, ⟨srs⟩, ⟨hq⟩, ⟨hf⟩, hdrop_s, hall_s⟩ :=
                specialRelativeOrAuthority_complete hle2 rfl rfl hins hat
                  (by simp [st2, st1, URLRecord.isSpecial, hsp_b])
                  (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl])
                  (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) hloop
              rw [show (schHead ++ ':' :: tl).drop st2.ptr = tl from hrem_drop] at hdrop_s
              have hs_eq : String.ofList (schHead ++ ':' :: tl) =
                  (sch ++ ":" ++ srStr ++ optQuerySuffix oq) ++ optFragSuffix of := by
                apply String.toList_inj.mp
                rw [String.toList_ofList, hdrop_s]
                simp [sch, String.append_assoc, String.toList_append,
                  show (":" : String).toList = [':'] from rfl]
              let d_abs : ValidAbsoluteURL u (sch ++ ":" ++ srStr ++ optQuerySuffix oq) :=
                .mk sch srStr oq hq rfl hsch (.specialNonFile hsp hfile srs)
              let d : ValidURLDerivation u (String.ofList (schHead ++ ':' :: tl)) base :=
                .abs (.mk _ of hf hs_eq d_abs)
              refine ⟨d, ?_⟩
              dsimp only [evalURLGrammar, d, d_abs, evalAbsoluteURLWithFragment, evalAbsoluteURL, evalAbsoluteBody]
              rw [hall_s srs]
              cases hf <;> cases hq <;>
                simp [st2, st1, hurl, hbuf, sch, ls, applyOptFrag, applyOptQuery, evalOptQuery, hsp]
            · let st1 : ParserMachineState :=
                { st with url := { st.url with scheme := st.buffer }, buffer := "", state := .specialAuthoritySlashes }
              have hstep : parserStep u q true (schHead ++ ':' :: tl) base st = (st1, .advance) := by
                unfold parserStep; rw [hst, hget, hrem_drop]
                cases hba : base with
                | none => simp [st1, stepScheme, hnot_cont, hbf, URLRecord.isSpecial, hsp_b]
                | some b =>
                  have hbm : (b.scheme == st.buffer) = false := by
                    apply Bool.eq_false_iff.mpr; intro h1
                    apply hcond; simpa [hba, hbuf, sch, ls] using h1
                  simp [st1, stepScheme, hnot_cont, hbf, URLRecord.isSpecial, hsp_b, hbm]
              rw [parserLoop_advance_lt hstep hlt_cs] at hloop
              let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
              have hle2 : st2.ptr ≤ (schHead ++ ':' :: tl).length := Nat.succ_le_of_lt hlt_cs
              obtain ⟨srStr, oq, of, ⟨srs⟩, ⟨hq⟩, ⟨hf⟩, hdrop_s, hall_s⟩ :=
                specialAuthoritySlashes_complete hle2 rfl rfl hins hat
                  (by simp [st2, st1, URLRecord.isSpecial, hsp_b])
                  (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl])
                  (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) hloop
              rw [show (schHead ++ ':' :: tl).drop st2.ptr = tl from hrem_drop] at hdrop_s
              have hs_eq : String.ofList (schHead ++ ':' :: tl) =
                  (sch ++ ":" ++ srStr ++ optQuerySuffix oq) ++ optFragSuffix of := by
                apply String.toList_inj.mp
                rw [String.toList_ofList, hdrop_s]
                simp [sch, String.append_assoc, String.toList_append,
                  show (":" : String).toList = [':'] from rfl]
              let d_abs : ValidAbsoluteURL u (sch ++ ":" ++ srStr ++ optQuerySuffix oq) :=
                .mk sch srStr oq hq rfl hsch (.specialNonFile hsp hfile srs)
              let d : ValidURLDerivation u (String.ofList (schHead ++ ':' :: tl)) base :=
                .abs (.mk _ of hf hs_eq d_abs)
              refine ⟨d, ?_⟩
              dsimp only [evalURLGrammar, d, d_abs, evalAbsoluteURLWithFragment, evalAbsoluteURL, evalAbsoluteBody]
              rw [hall_s srs]
              cases hf <;> cases hq <;>
                simp [st2, st1, hurl, hbuf, sch, ls, applyOptFrag, applyOptQuery, evalOptQuery, hsp]
          · have hns : isSpecialScheme ls = false := Bool.eq_false_iff.mpr hsp
            have hns_b : isSpecialScheme st.buffer = false := by simpa [hbuf, sch, ls] using hns
            by_cases hsw : startsWithSlash tl = true
            · cases tl with
              | nil => simp [startsWithSlash] at hsw
              | cons c2 tl2 =>
                have hc2 : c2 = '/' := by
                  by_cases h : c2 = '/'
                  · exact h
                  · simp [startsWithSlash, h] at hsw
                subst hc2
                let st1 : ParserMachineState :=
                  { st with url := { st.url with scheme := st.buffer }, buffer := "", state := .pathOrAuthority }
                have hstep : parserStep u q true (schHead ++ ':' :: '/' :: tl2) base st =
                    (st1, .skipOne) := by
                  unfold parserStep; rw [hst, hget, hrem_drop]
                  cases base <;> simp [st1, stepScheme, hnot_cont, hbf, URLRecord.isSpecial, hns_b, startsWithSlash]
                have hlt1 : st.ptr + 1 < (schHead ++ ':' :: '/' :: tl2).length := by
                  rw [hptr]; simp [List.length_append, Nat.add_assoc]
                rw [parserLoop_skipOne_lt hstep hlt1] at hloop
                let st2 : ParserMachineState := { st1 with ptr := st.ptr + 2 }
                have hle2 : st2.ptr ≤ (schHead ++ ':' :: '/' :: tl2).length := Nat.succ_le_of_lt hlt1
                have hptr_pos : 0 < st2.ptr := by simp [st2]
                have hprev : (schHead ++ ':' :: '/' :: tl2)[st2.ptr - 1]? = some '/' := by
                  have hp2 : st2.ptr - 1 = (schHead ++ [':']).length := by simp [st2, hptr]
                  have hcat_p : schHead ++ ':' :: '/' :: tl2 = (schHead ++ [':']) ++ '/' :: tl2 := by
                    simp [List.append_assoc]
                  rw [hp2, hcat_p]; exact getElem?_append_cons _ _ _
                have hdrop2 : (schHead ++ ':' :: '/' :: tl2).drop (st2.ptr - 1) = '/' :: tl2 := by
                  have hp2 : st2.ptr - 1 = (schHead ++ [':']).length := by simp [st2, hptr]
                  have hcat_p : schHead ++ ':' :: '/' :: tl2 = (schHead ++ [':']) ++ '/' :: tl2 := by
                    simp [List.append_assoc]
                  rw [hp2, hcat_p, drop_append_length]
                rcases pathOrAuthority_complete hle2 rfl hptr_pos hprev rfl hins hat
                    (by simp [st2, st1, URLRecord.isSpecial, hns_b])
                    (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl])
                    (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) hloop with
                  ⟨srStr, oq, of, ⟨sr⟩, ⟨hq⟩, ⟨hf⟩, hdrop_s, hall_s⟩ |
                  ⟨pathStr, oq, of, ⟨dpa⟩, ⟨hq⟩, ⟨hf⟩, hdrop_s, hall_s⟩
                · rw [hdrop2] at hdrop_s
                  have hs_eq : String.ofList (schHead ++ ':' :: '/' :: tl2) =
                      (sch ++ ":" ++ srStr ++ optQuerySuffix oq) ++ optFragSuffix of := by
                    apply String.toList_inj.mp
                    rw [String.toList_ofList, hdrop_s]
                    simp [sch, String.append_assoc, String.toList_append,
                      show (":" : String).toList = [':'] from rfl]
                  let d_abs : ValidAbsoluteURL u (sch ++ ":" ++ srStr ++ optQuerySuffix oq) :=
                    .mk sch srStr oq hq rfl hsch (.nonSpecSchemeRel hns sr)
                  let d : ValidURLDerivation u (String.ofList (schHead ++ ':' :: '/' :: tl2)) base :=
                    .abs (.mk _ of hf hs_eq d_abs)
                  refine ⟨d, ?_⟩
                  dsimp only [evalURLGrammar, d, d_abs, evalAbsoluteURLWithFragment, evalAbsoluteURL, evalAbsoluteBody]
                  rw [hall_s sr]
                  cases hf <;> cases hq <;>
                    simp [st2, st1, hurl, hbuf, sch, ls, applyOptFrag, applyOptQuery, evalOptQuery, hns]
                · rw [hdrop2] at hdrop_s
                  have hs_eq : String.ofList (schHead ++ ':' :: '/' :: tl2) =
                      (sch ++ ":" ++ pathStr ++ optQuerySuffix oq) ++ optFragSuffix of := by
                    apply String.toList_inj.mp
                    rw [String.toList_ofList, hdrop_s]
                    simp [sch, String.append_assoc, String.toList_append,
                      show (":" : String).toList = [':'] from rfl]
                  let d_abs : ValidAbsoluteURL u (sch ++ ":" ++ pathStr ++ optQuerySuffix oq) :=
                    .mk sch pathStr oq hq rfl hsch (.nonSpecPathAbs hns dpa)
                  let d : ValidURLDerivation u (String.ofList (schHead ++ ':' :: '/' :: tl2)) base :=
                    .abs (.mk _ of hf hs_eq d_abs)
                  refine ⟨d, ?_⟩
                  dsimp only [evalURLGrammar, d, d_abs, evalAbsoluteURLWithFragment, evalAbsoluteURL, evalAbsoluteBody]
                  rw [hall_s dpa]
                  cases hf <;> cases hq <;>
                    simp [st2, st1, hurl, hbuf, sch, ls, applyOptFrag, applyOptQuery, evalOptQuery, hns]
            · have hsw_f : startsWithSlash tl = false := Bool.eq_false_iff.mpr hsw
              let st1 : ParserMachineState :=
                { st with url := { st.url with scheme := st.buffer, path := URLPath.opaque "" }, buffer := "", state := .opaquePath }
              have hstep : parserStep u q true (schHead ++ ':' :: tl) base st = (st1, .advance) := by
                unfold parserStep; rw [hst, hget, hrem_drop]
                cases base <;> simp [st1, stepScheme, hnot_cont, hbf, URLRecord.isSpecial, hns_b, hsw_f]
              rw [parserLoop_advance_lt hstep hlt_cs] at hloop
              let st2 : ParserMachineState := { st1 with ptr := st.ptr + 1 }
              have hle2 : st2.ptr ≤ (schHead ++ ':' :: tl).length := Nat.succ_le_of_lt hlt_cs
              have hdrop2 : (schHead ++ ':' :: tl).drop st2.ptr = tl := hrem_drop
              obtain ⟨opStr, oq, of, ⟨dop⟩, ⟨hq⟩, ⟨hf⟩, hdrop_s, hres_s⟩ :=
                opaquePath_loop_complete hle2 rfl rfl (by simp [st2, st1])
                  (by simp [st2, st1, hurl]) (by simp [st2, st1, hurl]) (by rw [hdrop2]; exact hsw_f) hloop
              rw [hdrop2] at hdrop_s
              have hs_eq : String.ofList (schHead ++ ':' :: tl) =
                  (sch ++ ":" ++ opStr ++ optQuerySuffix oq) ++ optFragSuffix of := by
                apply String.toList_inj.mp
                rw [String.toList_ofList, hdrop_s]
                simp [sch, String.append_assoc, String.toList_append,
                  show (":" : String).toList = [':'] from rfl]
              let d_abs : ValidAbsoluteURL u (sch ++ ":" ++ opStr ++ optQuerySuffix oq) :=
                .mk sch opStr oq hq rfl hsch (.nonSpecOpaque hns dop)
              let d : ValidURLDerivation u (String.ofList (schHead ++ ':' :: tl)) base :=
                .abs (.mk _ of hf hs_eq d_abs)
              refine ⟨d, ?_⟩
              dsimp only [evalURLGrammar, d, d_abs, evalAbsoluteURLWithFragment, evalAbsoluteURL, evalAbsoluteBody]
              rw [hres_s]
              cases hf <;> cases hq <;>
                simp [st2, st1, hurl, hbuf, sch, ls, URLRecord.isSpecial, applyOptFrag,
                  applyOptQuery, evalOptQuery, hns]
      · have hcf : isSchemeContChar ch = false := Bool.eq_false_iff.mpr hcont
        have hbf : (ch == ':') = false := beq_false_of_ne hcol
        let st1 : ParserMachineState := { st with buffer := "", state := .noScheme }
        have hstep : parserStep u q true (schHead ++ ch :: tl) base st = (st1, .resetToStart) := by
          unfold parserStep; rw [hst, hptr, getElem?_append_cons]
          simp [st1, stepScheme, hcf, hbf]
        rw [parserLoop_resetToStart hstep] at hloop
        let st2 : ParserMachineState := { st1 with ptr := 0 }
        have hnosch : startsWithSchemeColon (schHead ++ ch :: tl) = false := by
          rw [hhead, List.cons_append]
          simp only [startsWithSchemeColon, ha0, Bool.true_and]
          exact startsWithSchemeColonLoop_of_schemeCont_stop tl0 (ch :: tl) htl0 ⟨hcf, hcol⟩
        obtain ⟨b, d_rel, hba, hres⟩ :=
          noScheme_complete hbase (st := st2) (Nat.zero_le _) rfl (by simp [st2, hnosch])
            rfl hins hat (by simp [st2, st1, hurl]) hloop
        subst hba
        obtain ⟨d', hd'⟩ := validURLDerivation_cast q
          (congrArg String.ofList (by simp : (schHead ++ ch :: tl).drop 0 = schHead ++ ch :: tl)) (.rel d_rel)
        exact ⟨d', hd'.trans (by simpa [evalURLGrammar] using hres.symm)⟩

private theorem urlSchemeString_cons {sch : String} (h : isURLSchemeString sch = true) :
    ∃ c0 tl0, sch.toList = c0 :: tl0 ∧ isAsciiAlpha c0 = true ∧ tl0.all isSchemeContChar = true := by
  unfold isURLSchemeString at h
  cases hcs : sch.toList with
  | nil => simp [hcs] at h
  | cons c0 tl0 =>
    rw [hcs] at h; simp only [Bool.and_eq_true] at h
    exact ⟨c0, tl0, rfl, h.1, h.2⟩

/-- Soundness and semantic component alignment: every valid patched URL derivation parses with
    zero validation errors to its exact semantic `evalURLGrammar q d` record. -/
theorem basicURLParser_patched_sound
    {u : UTS46} {q : QueryEncoder} {s : String} {base : Option URLRecord}
    (hbase : ∀ b, base = some b → URLInvariant b)
    (d : ValidURLDerivation u s base) :
    basicURLParser_patched u q s base = .ok (evalURLGrammar q d, []) := by
  have hpre : preprocessURLInput s = (s.toList, []) :=
    preprocessURLInput_zero_errs_forward (validURLDerivation_no_c0_tab d)
  unfold basicURLParser_patched basicURLParserCore
  rw [hpre]
  dsimp only
  cases d with
  | abs da =>
    rcases da with ⟨abs, of, hf, hs_abs, ⟨sch, body, oq, hq, hs_body, hsch, hbody⟩⟩
    obtain ⟨c0, tl0, hsch_cs, hc0, htl0⟩ := urlSchemeString_cons hsch
    have hcs_eq : s.toList = c0 :: (tl0 ++ ':' :: (body ++ optQuerySuffix oq ++ optFragSuffix of).toList) := by
      have hs' : s = sch ++ ":" ++ (body ++ optQuerySuffix oq ++ optFragSuffix of) := by
        simp [hs_abs, hs_body, String.append_assoc]
      rw [hs']
      simp [String.toList_append, hsch_cs, show (":" : String).toList = [':'] from rfl]
    rw [hcs_eq]
    let st0 : ParserMachineState := { errs := [] }
    let st1 : ParserMachineState := { st0 with buffer := String.singleton (asciiLowerChar c0), state := .scheme }
    have hstep0 : parserStep u q true
        (c0 :: (tl0 ++ ':' :: (body ++ optQuerySuffix oq ++ optFragSuffix of).toList)) base st0 =
        (st1, .advance) := by
      unfold parserStep
      simp [st0, st1, stepSchemeStart, hc0]
    rw [parserLoop_advance_lt hstep0 (by simp [st0])]
    have hcat1 : c0 :: (tl0 ++ ':' :: (body ++ optQuerySuffix oq ++ optFragSuffix of).toList) =
        ([] ++ [c0]) ++ tl0 ++ ':' :: (body ++ optQuerySuffix oq ++ optFragSuffix of).toList := by
      simp [List.append_assoc]
    rw [hcat1]
    have hbuf1 : st1.buffer = asciiLowercase (String.ofList [c0]) := by
      have hsing : String.singleton (asciiLowerChar c0) = String.ofList [asciiLowerChar c0] :=
        String.toList_inj.mp (by simp)
      apply String.toList_inj.mp
      simp only [st1, hsing, asciiLowercase, String.toList_ofList, List.map_cons, List.map_nil]
    have hadv := scheme_chars_advance (u := u) (q := q) (base := base) [] [c0] tl0
      (':' :: (body ++ optQuerySuffix oq ++ optFragSuffix of).toList) htl0 { st1 with ptr := 1 }
      rfl rfl rfl hbuf1
    rw [hadv]
    have hpref_sch : [] ++ [c0] ++ tl0 = [] ++ sch.toList := by rw [hsch_cs]; simp
    have hbuf2 : asciiLowercase (String.ofList ([c0] ++ tl0)) = asciiLowercase sch := by
      have hcs0 : [c0] ++ tl0 = sch.toList := by simp [hsch_cs]
      rw [hcs0, String.ofList_toList]
    have hdisp := scheme_colon_dispatch_sound (u := u) (q := q) (base := base) hsch hbody hq hf []
      { st1 with ptr := ([] ++ sch.toList).length, buffer := asciiLowercase sch }
      rfl rfl rfl rfl rfl rfl rfl
    rw [hpref_sch, hbuf2]
    cases hf <;> simpa [st1, st0, evalURLGrammar, evalAbsoluteURLWithFragment, evalAbsoluteURL] using hdisp
  | rel dr =>
    rename_i b
    have hb_inv : URLInvariant b := hbase b rfl
    have hnosch := validRelativeURLWithFragment_not_startsWithSchemeColon dr
    let st0 : ParserMachineState := { errs := [] }
    cases hcs : s.toList with
    | nil =>
      let st1 : ParserMachineState := { st0 with state := .noScheme }
      have hstep : parserStep u q true [] (some b) st0 = (st1, .reconsume) := by
        unfold parserStep; simp [st0, st1, stepSchemeStart]
      rw [parserLoop_reconsume hstep]
      have hsub := noScheme_sound (q := q) hb_inv dr { st1 with ptr := 0 } rfl rfl rfl rfl rfl rfl rfl
      rw [hcs] at hsub
      simpa [evalURLGrammar] using hsub
    | cons c0 rem =>
      by_cases ha0 : isAsciiAlpha c0 = true
      · let st1 : ParserMachineState :=
          { st0 with buffer := String.singleton (asciiLowerChar c0), state := .scheme }
        have hstep0 : parserStep u q true (c0 :: rem) (some b) st0 = (st1, .advance) := by
          unfold parserStep; simp [st0, st1, stepSchemeStart, ha0]
        rw [parserLoop_advance_lt hstep0 (by simp [st0])]
        have hcat : c0 :: rem = [c0] ++ rem := rfl
        have hbuf1 : st1.buffer = asciiLowercase (String.ofList [c0]) := by
          have hsing : String.singleton (asciiLowerChar c0) = String.ofList [asciiLowerChar c0] :=
            String.toList_inj.mp (by simp)
          apply String.toList_inj.mp
          simp only [st1, hsing, asciiLowercase, String.toList_ofList, List.map_cons, List.map_nil]
        rw [hcat]
        have hnosch' : startsWithSchemeColon ([c0] ++ rem) = false := by
          rw [← hcat, ← hcs]; exact hnosch
        have hback := scheme_to_noScheme_of_not_startsWithSchemeColon (u := u) (q := q) (base := some b)
          [c0] rem c0 [] rfl ha0 rfl hnosch' { st1 with ptr := 1 } rfl rfl rfl hbuf1
        rw [hback]
        have hsub := noScheme_sound (q := q) hb_inv dr { state := .noScheme, ptr := 0, buffer := "", errs := [] }
          rfl rfl rfl rfl rfl rfl rfl
        rw [hcs] at hsub
        simpa [st1, st0, evalURLGrammar] using hsub
      · have haf : isAsciiAlpha c0 = false := Bool.eq_false_iff.mpr ha0
        let st1 : ParserMachineState := { st0 with state := .noScheme }
        have hstep0 : parserStep u q true (c0 :: rem) (some b) st0 = (st1, .reconsume) := by
          unfold parserStep; simp [st0, st1, stepSchemeStart, haf]
        rw [parserLoop_reconsume hstep0]
        have hsub := noScheme_sound (q := q) hb_inv dr { st1 with ptr := 0 } rfl rfl rfl rfl rfl rfl rfl
        rw [hcs] at hsub
        simpa [st1, st0, evalURLGrammar] using hsub

/-- Completeness: every zero-error execution of `basicURLParser_patched` from a valid base
    comes from an explicit derivation in `ValidURLDerivation` evaluating to `res`. -/
theorem basicURLParser_patched_complete
    {u : UTS46} {q : QueryEncoder} {s : String} {base : Option URLRecord} {res : URLRecord}
    (hbase : ∀ b, base = some b → URLInvariant b)
    (hok : basicURLParser_patched u q s base = .ok (res, [])) :
    ∃ d : ValidURLDerivation u s base, evalURLGrammar q d = res := by
  unfold basicURLParser_patched basicURLParserCore at hok
  dsimp only at hok
  have herr_pre : (preprocessURLInput s).2 = [] := by
    obtain ⟨extra, he⟩ := parserLoop_errs_prefix hok
    exact (List.append_eq_nil_iff.mp he.symm).1
  have hpre_eq : preprocessURLInput s = (s.toList, []) := by
    cases hp : preprocessURLInput s with
    | mk cs errs =>
      rw [hp] at herr_pre
      dsimp only at herr_pre
      subst herr_pre
      have hcs := preprocessURLInput_zero_errs_backward hp
      rw [hcs]
  rw [hpre_eq] at hok
  dsimp only at hok
  let st0 : ParserMachineState := { errs := [] }
  cases hcs : s.toList with
  | nil =>
    let st1 : ParserMachineState := { st0 with state := .noScheme }
    have hstep : parserStep u q true [] base st0 = (st1, .reconsume) := by
      unfold parserStep; simp [st0, st1, stepSchemeStart]
    rw [hcs, parserLoop_reconsume hstep] at hok
    obtain ⟨b, d_rel, hba, hres⟩ :=
      noScheme_complete hbase (st := { st1 with ptr := 0 }) (Nat.zero_le _) rfl
        (by simp [startsWithSchemeColon]) rfl rfl rfl rfl hok
    subst hba
    have hs_eq : String.ofList (([] : List Char).drop 0) = s := by
      apply String.toList_inj.mp; rw [List.drop_zero, String.toList_ofList, hcs]
    obtain ⟨d', hd'⟩ := validURLDerivation_cast q hs_eq (.rel d_rel)
    exact ⟨d', hd'.trans (by simpa [evalURLGrammar] using hres.symm)⟩
  | cons c0 rem =>
    by_cases ha0 : isAsciiAlpha c0 = true
    · let st1 : ParserMachineState :=
        { st0 with buffer := String.singleton (asciiLowerChar c0), state := .scheme }
      have hstep : parserStep u q true (c0 :: rem) base st0 = (st1, .advance) := by
        unfold parserStep; simp [st0, st1, stepSchemeStart, ha0]
      rw [hcs, parserLoop_advance_lt hstep (by simp [st0])] at hok
      have hbuf1 : st1.buffer = asciiLowercase (String.ofList [c0]) := by
        have hsing : String.singleton (asciiLowerChar c0) = String.ofList [asciiLowerChar c0] :=
          String.toList_inj.mp (by simp)
        apply String.toList_inj.mp
        simp only [st1, hsing, asciiLowercase, String.toList_ofList, List.map_cons, List.map_nil]
      have hcat : c0 :: rem = [c0] ++ rem := rfl
      rw [hcat] at hok
      obtain ⟨d, hres⟩ := scheme_loop_complete hbase [c0] rem c0 [] rfl ha0 rfl
        { st1 with ptr := 1 } rfl rfl hbuf1 rfl rfl rfl rfl hok
      have hs_eq : String.ofList ([c0] ++ rem) = s := by
        apply String.toList_inj.mp; rw [String.toList_ofList, ← hcat, hcs]
      obtain ⟨d', hd'⟩ := validURLDerivation_cast q hs_eq d
      exact ⟨d', hd'.trans hres⟩
    · have haf : isAsciiAlpha c0 = false := Bool.eq_false_iff.mpr ha0
      let st1 : ParserMachineState := { st0 with state := .noScheme }
      have hstep : parserStep u q true (c0 :: rem) base st0 = (st1, .reconsume) := by
        unfold parserStep; simp [st0, st1, stepSchemeStart, haf]
      rw [hcs, parserLoop_reconsume hstep] at hok
      have hnosch : startsWithSchemeColon ((c0 :: rem).drop 0) = false := by
        simp [startsWithSchemeColon, haf]
      obtain ⟨b, d_rel, hba, hres⟩ :=
        noScheme_complete hbase (st := { st1 with ptr := 0 }) (Nat.zero_le _) rfl
          hnosch rfl rfl rfl rfl hok
      subst hba
      have hs_eq : String.ofList ((c0 :: rem).drop 0) = s := by
        apply String.toList_inj.mp; rw [List.drop_zero, String.toList_ofList, hcs]
      obtain ⟨d', hd'⟩ := validURLDerivation_cast q hs_eq (.rel d_rel)
      exact ⟨d', hd'.trans (by simpa [evalURLGrammar] using hres.symm)⟩

/-- Full iff characterization: zero-error execution of `basicURLParser_patched` agrees 1:1
    with `ValidURLDerivation` + `evalURLGrammar`. -/
theorem basicURLParser_patched_zero_errors_iff
    {u : UTS46} {q : QueryEncoder} {s : String} {base : Option URLRecord} {res : URLRecord}
    (hbase : ∀ b, base = some b → URLInvariant b) :
    basicURLParser_patched u q s base = .ok (res, []) ↔
      ∃ d : ValidURLDerivation u s base, evalURLGrammar q d = res :=
  ⟨basicURLParser_patched_complete hbase, fun ⟨d, hd⟩ => hd ▸ basicURLParser_patched_sound hbase d⟩

/-- Unambiguity of `ValidURLDerivation` restated at the top level. -/
theorem basicURLParser_patched_unique_derivation
    {u : UTS46} {s : String} {base : Option URLRecord}
    (d₁ d₂ : ValidURLDerivation u s base) : d₁ = d₂ :=
  ValidURLDerivation.unambiguous d₁ d₂

end URL



