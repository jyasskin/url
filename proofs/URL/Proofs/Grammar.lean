import URL.Spec.Grammar
import URL.Proofs.HostEquiv
import URL.Proofs.Parser

/-!
# URL Grammar Proofs (`URL/Proofs/Grammar.lean`)
-/

namespace URL

theorem startsWithSlash_of_doubleSlash {cs : List Char}
    (h : startsWithDoubleSlash cs = true) : startsWithSlash cs = true := by
  cases cs with
  | nil => simp [startsWithDoubleSlash] at h
  | cons a tl =>
    cases tl with
    | nil => simp [startsWithDoubleSlash] at h
    | cons b _ =>
      by_cases ha : a = '/'
      · subst ha; simp [startsWithSlash]
      · simp [startsWithDoubleSlash, ha] at h

private theorem list_dropLast_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl2 =>
      simp [List.dropLast]

private theorem list_getLast?_append_ne_nil {α : Type} (l r : List α) (hr : r ≠ []) :
    (l ++ r).getLast? = r.getLast? := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hxs : xs with
    | nil =>
      cases r with
      | nil => exact absurd rfl hr
      | cons y ys => simp [List.getLast?_cons_cons]
    | cons _ _ =>
      have ih' := ih
      simp only [hxs] at ih'
      simp only [List.cons_append, List.getLast?_cons_cons]
      exact ih'

private theorem isAsciiHexDigit_of_isAsciiDigit {c : Char} (h : isAsciiDigit c = true) :
    isAsciiHexDigit c = true := by
  simp [isAsciiHexDigit, h]


theorem startsWithSchemeColonLoop_schemeCont (tail rest : List Char)
    (htl : tail.all isSchemeContChar = true) :
    startsWithSchemeColonLoop (tail ++ ':' :: rest) = true := by
  induction tail with
  | nil => simp [startsWithSchemeColonLoop]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at htl
    by_cases hcol : c = ':'
    · subst hcol; simp [startsWithSchemeColonLoop]
    · have hne : (c == ':') = false := beq_false_of_ne hcol
      simp only [List.cons_append, startsWithSchemeColonLoop, hne, Bool.false_eq_true, ↓reduceIte,
        htl.1, Bool.true_and]
      exact ih htl.2

theorem startsWithSchemeColon_scheme_prefix (sch : String)
    (hsch : isURLSchemeString sch = true) (rest : List Char) :
    startsWithSchemeColon (sch.toList ++ ':' :: rest) = true := by
  unfold isURLSchemeString at hsch
  cases hcs : sch.toList with
  | nil => simp [hcs] at hsch
  | cons c cs =>
    rw [hcs] at hsch
    simp only [Bool.and_eq_true] at hsch
    simp only [List.cons_append, startsWithSchemeColon, hsch.1, Bool.true_and]
    exact startsWithSchemeColonLoop_schemeCont cs rest hsch.2

private theorem startsWithSchemeColonLoop_append_stop {x : Char}
    (hx_cont : isSchemeContChar x = false) (hx_col : x ≠ ':') (a b : List Char) :
    startsWithSchemeColonLoop (a ++ x :: b) = startsWithSchemeColonLoop a := by
  induction a with
  | nil =>
    have hbeq : (x == ':') = false := beq_false_of_ne hx_col
    simp [startsWithSchemeColonLoop, hx_cont, hbeq]
  | cons c tl ih =>
    by_cases hcol : c = ':'
    · subst hcol; simp [startsWithSchemeColonLoop]
    · have hbeq : (c == ':') = false := beq_false_of_ne hcol
      simp only [List.cons_append, startsWithSchemeColonLoop, hbeq, Bool.false_eq_true, ↓reduceIte, ih]

theorem startsWithSchemeColon_append_stop {x : Char}
    (hx_alpha : isAsciiAlpha x = false) (hx_cont : isSchemeContChar x = false)
    (hx_col : x ≠ ':') (a b : List Char) :
    startsWithSchemeColon (a ++ x :: b) = startsWithSchemeColon a := by
  cases a with
  | nil => simp [startsWithSchemeColon, hx_alpha]
  | cons c tl =>
    simp only [List.cons_append, startsWithSchemeColon,
      startsWithSchemeColonLoop_append_stop hx_cont hx_col]

theorem startsWithSchemeColon_append_hash (a b : List Char) :
    startsWithSchemeColon (a ++ '#' :: b) = startsWithSchemeColon a :=
  startsWithSchemeColon_append_stop (by decide) (by decide) (by decide) a b

theorem startsWithSchemeColon_append_q (a b : List Char) :
    startsWithSchemeColon (a ++ '?' :: b) = startsWithSchemeColon a :=
  startsWithSchemeColon_append_stop (by decide) (by decide) (by decide) a b

theorem startsWithWindowsDriveLetterChars_append_stop {x : Char}
    (hx : x = '?' ∨ x = '#') (cs tl : List Char) :
    startsWithWindowsDriveLetterChars (cs ++ x :: tl) =
      startsWithWindowsDriveLetterChars cs := by
  have hx_colon : (x == ':') = false := by rcases hx with rfl | rfl <;> decide
  have hx_pipe : (x == '|') = false := by rcases hx with rfl | rfl <;> decide
  have hx_alpha : isAsciiAlpha x = false := by rcases hx with rfl | rfl <;> decide
  have hx_term : (x == '/' || x == '\\' || x == '?' || x == '#') = true := by
    rcases hx with rfl | rfl <;> decide
  cases cs with
  | nil =>
    cases tl with
    | nil => simp [startsWithWindowsDriveLetterChars]
    | cons head tail =>
      cases tail <;> simp [startsWithWindowsDriveLetterChars, hx_alpha]
  | cons a r1 =>
    cases r1 with
    | nil =>
      cases tl with
      | nil => simp [startsWithWindowsDriveLetterChars, hx_colon, hx_pipe]
      | cons _ _ => simp [startsWithWindowsDriveLetterChars, hx_colon, hx_pipe]
    | cons b r2 =>
      cases r2 with
      | nil => simp [startsWithWindowsDriveLetterChars, hx_term]
      | cons _ _ => simp [startsWithWindowsDriveLetterChars]


theorem ValidURLUnitsSeg.unambiguous {excl : Char → Bool} {s : String}
    (d₁ d₂ : ValidURLUnitsSeg excl s) : d₁ = d₂ := by
  cases d₁ with
  | mk u1 hs1 hv1 =>
    cases d₂ with
    | mk u2 hs2 hv2 =>
      have hflat : URLUnit.flatten u1 = URLUnit.flatten u2 := by
        simpa [URLUnit.toString] using congrArg String.toList (hs1.symm.trans hs2)
      have hu : u1 = u2 := validURLUnits_flatten_inj hv1 hv2 hflat
      subst hu
      rfl

theorem validURLUnitsSeg_no_c0_tab_hash_bs {excl : Char → Bool} {s : String}
    (d : ValidURLUnitsSeg excl s) :
    ∀ c ∈ s.toList, isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false ∧ c ≠ '#' ∧ c ≠ '\\' := by
  rcases d with ⟨us, hs, hv⟩
  have h := validURLUnits_isAscii_no_c0_tab_hash_backslash hv
  have hsl : s.toList = URLUnit.flatten us := by
    simpa [URLUnit.toString] using congrArg String.toList hs
  rw [hsl]
  exact h

theorem validURLUnitsSeg_not_mem_excluded {excl : Char → Bool} {s : String}
    (d : ValidURLUnitsSeg excl s) {x : Char}
    (hnohex : ∀ d, isAsciiHexDigit d = true → excl d = false)
    (hexcl : excl x = true) :
    x ∉ s.toList := by
  rcases d with ⟨us, hs, hv⟩
  have hsl : s.toList = URLUnit.flatten us := by
    simpa [URLUnit.toString] using congrArg String.toList hs
  rw [hsl]
  exact validURLUnits_not_mem_excluded hnohex hv hexcl


theorem validPathSeg_props {s : String} (d : ValidPathSeg s) :
    '/' ∉ s.toList ∧ '?' ∉ s.toList ∧
    (∀ c ∈ s.toList, isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false ∧ c ≠ '#' ∧ c ≠ '\\') :=
  ⟨validURLUnitsSeg_not_mem_excluded d (fun c hc => by
     have h1 : isAsciiHexDigit '/' = false := by decide
     have h2 : isAsciiHexDigit '?' = false := by decide
     cases h : c == '/' || c == '?' with
     | false => rfl
     | true =>
       simp only [Bool.or_eq_true, beq_iff_eq] at h
       rcases h with rfl | rfl
       · rw [hc] at h1; contradiction
       · rw [hc] at h2; contradiction) (by decide),
   validURLUnitsSeg_not_mem_excluded d (fun c hc => by
     have h1 : isAsciiHexDigit '/' = false := by decide
     have h2 : isAsciiHexDigit '?' = false := by decide
     cases h : c == '/' || c == '?' with
     | false => rfl
     | true =>
       simp only [Bool.or_eq_true, beq_iff_eq] at h
       rcases h with rfl | rfl
       · rw [hc] at h1; contradiction
       · rw [hc] at h2; contradiction) (by decide),
   validURLUnitsSeg_no_c0_tab_hash_bs d⟩


theorem ValidOpaquePathURL.unambiguous {s : String} (d₁ d₂ : ValidOpaquePathURL s) : d₁ = d₂ := by
  cases d₁ with
  | mk u1 _ =>
    cases d₂ with
    | mk u2 _ => rw [ValidURLUnitsSeg.unambiguous u1 u2]

theorem validOpaquePathURL_props {s : String} (d : ValidOpaquePathURL s) :
    '?' ∉ s.toList ∧
    (∀ c ∈ s.toList, isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false ∧ c ≠ '#' ∧ c ≠ '\\') := by
  rcases d with ⟨u, _⟩
  exact ⟨validURLUnitsSeg_not_mem_excluded u (fun c hc => by
      cases h : c == '?' with
      | false => rfl
      | true =>
        simp only [beq_iff_eq] at h; subst h
        exact absurd hc (by decide)) (by decide),
    validURLUnitsSeg_no_c0_tab_hash_bs u⟩


theorem ValidPort.unambiguous {s : String} (d₁ d₂ : ValidPort s) : d₁ = d₂ := by
  cases d₁ with
  | empty =>
    cases d₂ with
    | empty => rfl
    | digits hne _ _ => exact absurd rfl hne
  | digits hne1 _ _ =>
    cases d₂ with
    | empty => exact absurd rfl hne1
    | digits _ _ _ => rfl

theorem validPort_props {s : String} (d : ValidPort s) :
    ∀ c ∈ s.toList, isAsciiDigit c = true := by
  cases d with
  | empty => simp
  | digits _ hdig _ => exact List.all_eq_true.mp hdig

private theorem digit_safe_props {c : Char} (hd : isAsciiDigit c = true) :
    c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ ':' ∧ c ≠ '@' ∧ c ≠ ']' ∧
    isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  have hc_le : c.toNat ≤ 127 := by
    have ha := isAsciiChar_of_isAsciiDigit hd
    simp only [isAsciiChar, decide_eq_true_eq] at ha; exact ha
  have htbl : (List.range 128).all (fun n =>
      let ch := Char.ofNat n
      !isAsciiDigit ch ||
        (ch != '/' && ch != '?' && ch != '#' && ch != '\\' && ch != ':' && ch != '@' &&
          ch != ']' && !isC0OrSpace ch && !isAsciiTabOrNewline ch)) = true := by
    decide
  have ht := List.all_eq_true.mp htbl c.toNat (List.mem_range.mpr (Nat.lt_succ_of_le hc_le))
  have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
  rw [hch] at ht
  simp only [hd, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne] at ht
  exact ⟨ht.1.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.1.2, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2,
    ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩

/-! ## Shared List-Decomposition Unambiguity Helpers -/

theorem append_sep_inj_of_not_mem {a₁ b₁ a₂ b₂ : List Char} {sep : Char}
    (ha₁ : sep ∉ a₁) (ha₂ : sep ∉ a₂)
    (heq : a₁ ++ sep :: b₁ = a₂ ++ sep :: b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | cons c₂ rest₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exfalso
      exact ha₂ (heq.1 ▸ by simp)
  | cons c₁ rest₁ ih =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exfalso
      exact ha₁ (heq.1.symm ▸ by simp)
    | cons c₂ rest₂ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have hsub := ih (fun h => ha₁ (by simp [h])) (fun h => ha₂ (by simp [h])) htail
      exact ⟨congrArg (List.cons c₁) hsub.1, hsub.2⟩

theorem append_sep_inj_right_of_not_mem {a₁ b₁ a₂ b₂ : List Char} {sep : Char}
    (hb₁ : sep ∉ b₁) (hb₂ : sep ∉ b₂)
    (heq : a₁ ++ sep :: b₁ = a₂ ++ sep :: b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have heq' : (a₁ ++ [sep]) ++ b₁ = (a₂ ++ [sep]) ++ b₂ := by
    simpa [List.append_assoc] using heq
  have hrev := congrArg List.reverse heq'
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at hrev
  have hb₁' : sep ∉ b₁.reverse := fun h => hb₁ (List.mem_reverse.mp h)
  have hb₂' : sep ∉ b₂.reverse := fun h => hb₂ (List.mem_reverse.mp h)
  have hpair := append_sep_inj_of_not_mem hb₁' hb₂' hrev
  have h1 := congrArg List.reverse hpair.1
  have h2 := congrArg List.reverse hpair.2
  simp only [List.reverse_reverse] at h1 h2
  exact ⟨h2, h1⟩

theorem append_sep_contra_of_not_mem {a₁ b₁ s₂ : List Char} {sep : Char}
    (hs₂ : sep ∉ s₂) (heq : a₁ ++ sep :: b₁ = s₂) : False := by
  subst heq
  exact hs₂ (by simp)


theorem ValidNonEmptySegs.unambiguous {s : String} (d₁ d₂ : ValidNonEmptySegs s) : d₁ = d₂ := by
  induction d₁ with
  | @single s seg₁ =>
    cases d₂ with
    | single seg₂ =>
      rw [ValidURLUnitsSeg.unambiguous seg₁ seg₂]
    | cons p₂ rest₂ hs₂ _ _ =>
      exfalso
      have hns := (validPathSeg_props seg₁).1
      have hcon : p₂.toList ++ '/' :: rest₂.toList = s.toList := by
        simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
          congrArg String.toList hs₂.symm
      exact append_sep_contra_of_not_mem hns hcon
  | cons p₁ rest₁ hs₁ hseg₁ _ ih =>
    cases d₂ with
    | single seg₂ =>
      exfalso
      have hns := (validPathSeg_props seg₂).1
      exact append_sep_contra_of_not_mem hns (by
        simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
          congrArg String.toList hs₁.symm)
    | cons p₂ rest₂ hs₂ hseg₂ hrest₂ =>
      have heq : p₁.toList ++ '/' :: rest₁.toList = p₂.toList ++ '/' :: rest₂.toList := by
        have := congrArg String.toList (hs₁.symm.trans hs₂)
        simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      obtain ⟨hp_list, hr_list⟩ := append_sep_inj_of_not_mem
        (validPathSeg_props hseg₁).1 (validPathSeg_props hseg₂).1 heq
      have hp : p₁ = p₂ := String.toList_inj.mp hp_list
      have hr : rest₁ = rest₂ := String.toList_inj.mp hr_list
      subst hp; subst hr
      rw [ValidURLUnitsSeg.unambiguous hseg₁ hseg₂, ih hrest₂]


theorem validNonEmptySegs_no_q_hash_bs {s : String} (d : ValidNonEmptySegs s) :
    ∀ c ∈ s.toList, c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  induction d with
  | single seg =>
    have hp := validPathSeg_props seg
    intro c hc
    have h4 := hp.2.2 c hc
    exact ⟨fun h => hp.2.1 (h ▸ hc), h4.2.2.1, h4.2.2.2, h4.1, h4.2.1⟩
  | @cons s p rest hs hseg _ ih =>
    have hp := validPathSeg_props hseg
    intro c hc
    have hsl : s.toList = p.toList ++ '/' :: rest.toList := by
      simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using congrArg String.toList hs
    rw [hsl, List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | hc
    · have h4 := hp.2.2 c hc
      exact ⟨fun h => hp.2.1 (h ▸ hc), h4.2.2.1, h4.2.2.2, h4.1, h4.2.1⟩
    · decide
    · exact ih c hc


theorem ValidPathAbsolute.unambiguous {s : String} (d₁ d₂ : ValidPathAbsolute s) : d₁ = d₂ := by
  cases d₁ with
  | mk b1 hs1 h1 =>
    cases d₂ with
    | mk b2 hs2 h2 =>
      have hlist : ('/' :: b1.toList) = ('/' :: b2.toList) := by
        simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using
          congrArg String.toList (hs1.symm.trans hs2)
      injection hlist with _ htail
      have hb : b1 = b2 := String.toList_inj.mp htail
      subst hb
      rw [ValidNonEmptySegs.unambiguous h1 h2]

theorem validPathAbsolute_props {s : String} (d : ValidPathAbsolute s) :
    startsWithSlash s.toList = true ∧
    ∀ c ∈ s.toList, c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  rcases d with ⟨body, hs, hsegs⟩
  have hsl : s.toList = '/' :: body.toList := by
    simpa [String.toList_append, show ("/" : String).toList = ['/'] from rfl] using congrArg String.toList hs
  refine ⟨by simp [startsWithSlash, hsl], ?_⟩
  intro c hc
  rw [hsl, List.mem_cons] at hc
  rcases hc with rfl | hmem
  · decide
  · exact validNonEmptySegs_no_q_hash_bs hsegs c hmem


theorem ValidPathAbsoluteNonAuth.unambiguous {s : String} (d₁ d₂ : ValidPathAbsoluteNonAuth s) :
    d₁ = d₂ := by
  cases d₁ with
  | mk a1 _ =>
    cases d₂ with
    | mk a2 _ => rw [ValidPathAbsolute.unambiguous a1 a2]

theorem validPathAbsoluteNonAuth_props {s : String} (d : ValidPathAbsoluteNonAuth s) :
    startsWithSlash s.toList = true ∧ !startsWithDoubleSlash s.toList = true ∧
    ∀ c ∈ s.toList, c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  rcases d with ⟨abs, hnot2⟩
  obtain ⟨hsl, hch⟩ := validPathAbsolute_props abs
  exact ⟨hsl, hnot2, hch⟩


theorem ValidPathRelative.unambiguous {s : String} (d₁ d₂ : ValidPathRelative s) : d₁ = d₂ := by
  cases d₁ with
  | mk s1 _ =>
    cases d₂ with
    | mk s2 _ => rw [ValidNonEmptySegs.unambiguous s1 s2]


theorem ValidPathRelativeSchemeless.unambiguous {s : String} (d₁ d₂ : ValidPathRelativeSchemeless s) :
    d₁ = d₂ := by
  cases d₁ with
  | mk r1 _ =>
    cases d₂ with
    | mk r2 _ => rw [ValidPathRelative.unambiguous r1 r2]

theorem validPathRelativeSchemeless_props {s : String} (d : ValidPathRelativeSchemeless s) :
    !startsWithSlash s.toList = true ∧ startsWithSchemeColon s.toList = false ∧
    ∀ c ∈ s.toList, c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  rcases d with ⟨⟨segs, hns⟩, hnosch⟩
  exact ⟨hns, hnosch, validNonEmptySegs_no_q_hash_bs segs⟩

/-! ## IPv6 & Host Character Properties (`HostParser` -> `Grammar` / `Equiv`) -/

private theorem takeUpTo4Hex_chars {cs : List Char} {val len : Nat}
    {v l : Nat} {rest : List Char}
    (h : takeUpTo4Hex cs val len = (v, l, rest)) :
    ∃ consumed, cs = consumed ++ rest ∧ ∀ c ∈ consumed, isAsciiHexDigit c = true := by
  unfold takeUpTo4Hex at h
  split at h
  · cases cs with
    | nil =>
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨_, _, hrest⟩
      rw [← hrest]
      exact ⟨[], rfl, fun _ hm => by simp at hm⟩
    | cons c tl =>
      dsimp only at h
      split at h
      · rename_i hdig
        obtain ⟨consumed, hsp, hcons⟩ := takeUpTo4Hex_chars h
        refine ⟨c :: consumed, ?_, ?_⟩
        · simp [hsp]
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hm
          · exact hdig
          · exact hcons x hm
      · simp only [Prod.mk.injEq] at h
        rcases h with ⟨_, _, hrest⟩
        rw [← hrest]
        exact ⟨[], rfl, fun _ hm => by simp at hm⟩
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨_, _, hrest⟩
    rw [← hrest]
    exact ⟨[], rfl, fun _ hm => by simp at hm⟩
termination_by 4 - len

private theorem consumeIPv4InIPv6Octet_chars {piece? : Option Nat} {cs : List Char}
    {v : Nat} {rest : List Char}
    (h : consumeIPv4InIPv6Octet piece? cs = .ok (v, rest)) :
    ∃ consumed, cs = consumed ++ rest ∧ ∀ c ∈ consumed, isAsciiDigit c = true := by
  induction cs generalizing piece? with
  | nil =>
    unfold consumeIPv4InIPv6Octet at h
    cases piece? with
    | none => simp at h
    | some _ =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, hrest⟩
      rw [← hrest]
      exact ⟨[], rfl, fun _ hm => by simp at hm⟩
  | cons c tl ih =>
    unfold consumeIPv4InIPv6Octet at h
    by_cases hdig : isAsciiDigit c = true
    · simp only [hdig, ↓reduceIte] at h
      have finish : ∀ pieceNext, consumeIPv4InIPv6Octet pieceNext tl = .ok (v, rest) →
          ∃ consumed, c :: tl = consumed ++ rest ∧ ∀ x ∈ consumed, isAsciiDigit x = true := by
        intro pieceNext hrec
        obtain ⟨consumed, hsp, hcons⟩ := ih hrec
        refine ⟨c :: consumed, by simp [hsp], fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hm
        · exact hdig
        · exact hcons x hm
      split at h
      · exact finish _ h
      · contradiction
      · split at h
        · contradiction
        · exact finish _ h
    · have hdig_f : isAsciiDigit c = false := Bool.eq_false_iff.mpr hdig
      simp only [hdig_f, Bool.false_eq_true, ↓reduceIte] at h
      cases piece? with
      | none => simp at h
      | some _ =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, hrest⟩
        rw [← hrest]
        exact ⟨[], rfl, fun _ hm => by simp at hm⟩

private theorem parseIPv4InIPv6Loop_chars {seen : Nat} {cs : List Char} {octets : List Nat}
    {hi lo : Nat} (h : parseIPv4InIPv6Loop seen cs octets = .ok (hi, lo)) :
    ∀ c ∈ cs, isAsciiDigit c = true ∨ c = '.' := by
  unfold parseIPv4InIPv6Loop at h
  cases hcs : cs with
  | nil => intro _ hm; simp at hm
  | cons c rest =>
    rw [hcs] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i hdot
        have hc_dot : c = '.' := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hdot
          exact hdot.1
        cases hc : consumeIPv4InIPv6Octet none rest with
        | error _ => rw [hc] at h; contradiction
        | ok pair =>
          rw [hc] at h
          obtain ⟨consumed, hsp, hcons⟩ := consumeIPv4InIPv6Octet_chars hc
          have htail := parseIPv4InIPv6Loop_chars h
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hm
          · exact Or.inr hc_dot
          · rw [hsp, List.mem_append] at hm
            rcases hm with hm1 | hm2
            · exact Or.inl (hcons x hm1)
            · exact htail x hm2
      · contradiction
    · cases hc : consumeIPv4InIPv6Octet none (c :: rest) with
      | error _ => rw [hc] at h; contradiction
      | ok pair =>
        rw [hc] at h
        obtain ⟨consumed, hsp, hcons⟩ := consumeIPv4InIPv6Octet_chars hc
        have htail := parseIPv4InIPv6Loop_chars h
        intro x hx
        have hx' : x ∈ c :: rest := hx
        rw [hsp, List.mem_append] at hx'
        rcases hx' with hm1 | hm2
        · exact Or.inl (hcons x hm1)
        · exact htail x hm2
termination_by 4 - seen
decreasing_by
  all_goals
    simp_wf
    first | omega | (simp_all; omega)

private theorem ipv6Loop_chars {cs : List Char} {addr : List Nat} {pieceIdx : Nat}
    {compress : Option Nat} {errs : List ValidationError}
    {addr' : List Nat} {pIdx' : Nat} {comp' : Option Nat} {errs' : List ValidationError}
    (h : ipv6Loop cs addr pieceIdx compress errs = .ok ((addr', pIdx', comp'), errs')) :
    ∀ c ∈ cs, isAsciiHexDigit c = true ∨ c = ':' ∨ c = '.' := by
  unfold ipv6Loop at h
  cases hcs : cs with
  | nil => intro _ hm; simp at hm
  | cons c rest0 =>
    rw [hcs] at h
    dsimp only at h
    split at h
    · contradiction
    · split at h
      · rename_i hcol
        have hcc : c = ':' := by simpa [beq_iff_eq] using hcol
        split at h
        · contradiction
        · have ih := ipv6Loop_chars h
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hm
          · exact Or.inr (Or.inl hcc)
          · exact ih x hm
      · have hprops := takeUpTo4Hex_props (c :: rest0) 0 0 (by decide)
        cases htk : takeUpTo4Hex (c :: rest0) 0 0 with
        | mk v pair =>
          rcases pair with ⟨l, rem⟩
          obtain ⟨consumed, hsp, hcons⟩ := takeUpTo4Hex_chars htk
          have hrem_eq : (takeUpTo4Hex (c :: rest0) 0 0).2.2 = rem := by rw [htk]
          split at h
          · rename_i tl hrest
            rw [hrem_eq] at hrest
            subst hrest
            split at h
            · contradiction
            · split at h
              · contradiction
              · cases hp4 : parseIPv4InIPv6Loop 0 (c :: rest0) [] with
                | error _ => rw [hp4] at h; contradiction
                | ok _ =>
                  intro x hx
                  rcases parseIPv4InIPv6Loop_chars hp4 x hx with hd | hdot
                  · exact Or.inl (isAsciiHexDigit_of_isAsciiDigit hd)
                  · exact Or.inr (Or.inr hdot)
          · rename_i afterColon hrest
            rw [hrem_eq] at hrest
            subst hrest
            have hlt_ac : afterColon.length < (c :: rest0).length := by
              have hlen_rest := hprops.2.2.2
              rw [hrem_eq] at hlen_rest
              simp only [List.length_cons] at hlen_rest ⊢
              omega
            split at h
            · contradiction
            · have ih := ipv6Loop_chars h
              intro x hx
              have hx' : x ∈ c :: rest0 := hx
              rw [hsp, List.mem_append, List.mem_cons] at hx'
              rcases hx' with hm1 | rfl | hm2
              · exact Or.inl (hcons x hm1)
              · exact Or.inr (Or.inl rfl)
              · exact ih x hm2
          · rename_i hrest
            rw [hrem_eq] at hrest
            subst hrest
            rw [List.append_nil] at hsp
            intro x hx
            have hx' : x ∈ c :: rest0 := hx
            rw [hsp] at hx'
            exact Or.inl (hcons x hx')
          · contradiction
termination_by cs.length
decreasing_by
  all_goals
    simp_wf
    first
    | (subst hcs; simp only [List.length_cons]; omega)
    | (subst hcs; exact hlt_ac)

theorem ipv6Parser_ok_chars {inp : String} {pieces : List Nat} {errs : List ValidationError}
    (h : ipv6Parser inp = .ok (pieces, errs)) :
    ∀ c ∈ inp.toList, isAsciiHexDigit c = true ∨ c = ':' ∨ c = '.' := by
  unfold ipv6Parser at h
  dsimp only at h
  cases hinit : ipv6Init inp.toList with
  | error _ => rw [hinit] at h; contradiction
  | ok initVal =>
    rcases initVal with ⟨cs, pIdx0, comp0⟩
    simp only [hinit] at h
    cases hloop : ipv6Loop cs (List.replicate 8 0) pIdx0 comp0 [] with
    | error _ => rw [hloop] at h; contradiction
    | ok pair =>
      rcases pair with ⟨⟨addr', pIdx', comp'⟩, errs'⟩
      have hchars := ipv6Loop_chars hloop
      unfold ipv6Init at hinit
      cases hls : inp.toList with
      | nil => simp
      | cons c rest =>
        rw [hls] at hinit
        by_cases hcol : c = ':'
        · subst hcol
          simp only [beq_self_eq_true, ↓reduceIte] at hinit
          cases rest with
          | nil => simp at hinit
          | cons c2 rest' =>
            by_cases hc2 : c2 = ':'
            · subst hc2
              simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hinit
              have hcs_eq : rest' = cs := hinit.1
              subst hcs_eq
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | rfl | hm
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inl rfl)
              · exact hchars x hm
            · have hc2f : (c2 == ':') = false := beq_false_of_ne hc2
              simp [hc2f] at hinit
        · have hcf : (c == ':') = false := beq_false_of_ne hcol
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hinit
          have hcs_eq : c :: rest = cs := hinit.1
          rw [← hcs_eq] at hchars
          exact hchars

theorem validIPv6_chars {inner : String} (hv6 : ValidIPv6 inner) :
    ∀ c ∈ inner.toList, isAsciiHexDigit c = true ∨ c = ':' ∨ c = '.' :=
  ipv6Parser_ok_chars (ipv6Parser_zero_errors_sound hv6)

private theorem hex_colon_dot_safe {c : Char}
    (h : isAsciiHexDigit c = true ∨ c = ':' ∨ c = '.') :
    c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '@' ∧ c ≠ '[' ∧ c ≠ ']' ∧
    isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  rcases h with hhex | rfl | rfl
  · have hc_le : c.toNat ≤ 127 := by
      have ha := isAsciiChar_of_isAsciiHexDigit hhex
      simp only [isAsciiChar, decide_eq_true_eq] at ha; exact ha
    have htbl : (List.range 128).all (fun n =>
        let ch := Char.ofNat n
        !isAsciiHexDigit ch ||
          (ch != '/' && ch != '?' && ch != '#' && ch != '\\' && ch != '@' &&
            ch != '[' && ch != ']' && !isC0OrSpace ch && !isAsciiTabOrNewline ch)) = true := by
      decide
    have ht := List.all_eq_true.mp htbl c.toNat (List.mem_range.mpr (Nat.lt_succ_of_le hc_le))
    have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
    rw [hch] at ht
    simp only [hhex, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      bne_iff_ne] at ht
    exact ⟨ht.1.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.1.2, ht.1.1.1.1.1.1.2,
      ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
  · decide
  · decide

theorem validHostDerivation_props {u : UTS46} {h : String}
    (d : ValidHostDerivation u h) :
    h ≠ "" ∧ '/' ∉ h.toList ∧ '?' ∉ h.toList ∧ '#' ∉ h.toList ∧
    '\\' ∉ h.toList ∧ '@' ∉ h.toList ∧
    (∀ c ∈ h.toList, isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false) := by
  cases d with
  | domain r hto _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; subst h0; exact absurd hto (by rw [u.strict_empty]; simp)
    · intro hm; exact absurd (u.strict_no_delimiters hto '/' hm) (by decide)
    · intro hm; exact absurd (u.strict_no_delimiters hto '?' hm) (by decide)
    · intro hm; exact absurd (u.strict_no_delimiters hto '#' hm) (by decide)
    · intro hm; exact absurd (u.strict_no_delimiters hto '\\' hm) (by decide)
    · intro hm; exact absurd (u.strict_no_delimiters hto '@' hm) (by decide)
    · intro c hc
      refine ⟨?_, ?_⟩
      · cases hcs : isC0OrSpace c with
        | false => rfl
        | true => exact absurd (u.strict_no_delimiters hto c hc) (by rw [isURLHostDelimiter_of_isC0OrSpace hcs]; simp)
      · cases htn : isAsciiTabOrNewline c with
        | false => rfl
        | true => exact absurd (u.strict_no_delimiters hto c hc) (by rw [isURLHostDelimiter_of_tabNewline htn]; simp)
  | ipv4 hv4 =>
    have ha := isValidIPv4String_all_digits_or_dot hv4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; subst h0; revert hv4; unfold IsValidIPv4String isValidIPv4String; decide
    · intro hm
      rcases ha '/' hm with hd | hc
      · exact absurd hd (by decide)
      · cases hc
    · intro hm
      rcases ha '?' hm with hd | hc
      · exact absurd hd (by decide)
      · cases hc
    · intro hm
      rcases ha '#' hm with hd | hc
      · exact absurd hd (by decide)
      · cases hc
    · intro hm
      rcases ha '\\' hm with hd | hc
      · exact absurd hd (by decide)
      · cases hc
    · intro hm
      rcases ha '@' hm with hd | hc
      · exact absurd hd (by decide)
      · cases hc
    · intro c hc; rcases ha c hc with hd | hc'
      · exact ⟨(digit_safe_props hd).2.2.2.2.2.2.2.1, (digit_safe_props hd).2.2.2.2.2.2.2.2⟩
      · subst hc'; decide
  | ipv6 inner hs hv6 =>
    have hchars := validIPv6_chars hv6
    have hl : h.toList = '[' :: inner.toList ++ [']'] := by
      rw [hs]
      simp [String.toList_append, show ("[" : String).toList = ['['] from rfl,
        show ("]" : String).toList = [']'] from rfl]
    have hall : ∀ c ∈ h.toList, c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '@' ∧
        isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
      intro c hc
      rw [hl, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hc
      rcases hc with rfl | hmem | rfl
      · decide
      · have hs := hex_colon_dot_safe (hchars c hmem)
        exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
      · decide
    refine ⟨?_, fun hm => (hall '/' hm).1 rfl, fun hm => (hall '?' hm).2.1 rfl,
        fun hm => (hall '#' hm).2.2.1 rfl, fun hm => (hall '\\' hm).2.2.2.1 rfl,
        fun hm => (hall '@' hm).2.2.2.2.1 rfl, fun c hc => ⟨(hall c hc).2.2.2.2.2.1, (hall c hc).2.2.2.2.2.2⟩⟩
    · intro h0; rw [h0] at hl; simp at hl

theorem validHostDerivation_getLast_if_colon {u : UTS46} {h : String}
    (d : ValidHostDerivation u h) (hcol : ':' ∈ h.toList) : h.toList.getLast? = some ']' := by
  cases d with
  | domain r hto _ => exact absurd (u.strict_no_delimiters hto ':' hcol) (by decide)
  | ipv4 hv4 =>
    exfalso
    rcases isValidIPv4String_all_digits_or_dot hv4 ':' hcol with hd | hc
    · exact absurd hd (by decide)
    · cases hc
  | ipv6 inner hs _ =>
    have hl : h.toList = ('[' :: inner.toList) ++ [']'] := by
      rw [hs]
      simp [String.toList_append, show ("[" : String).toList = ['['] from rfl,
        show ("]" : String).toList = [']'] from rfl]
    rw [hl, list_getLast?_append_ne_nil _ [']'] (by simp)]
    rfl


private theorem colon_port_last_ne_rbracket (h2 : String) {p2 : String} (hp : ValidPort p2) :
    (h2.toList ++ ':' :: p2.toList).getLast? ≠ some ']' := by
  cases hp with
  | empty =>
    have hnl : ("" : String).toList = [] := rfl
    rw [hnl, list_getLast?_append_ne_nil h2.toList [':'] (by simp)]
    simp
  | digits hne hdig _ =>
    have hp_ne : p2.toList ≠ [] := fun h0 => hne (String.toList_inj.mp h0)
    have hcons_ne : ':' :: p2.toList ≠ [] := by simp
    rw [list_getLast?_append_ne_nil h2.toList (':' :: p2.toList) hcons_ne]
    cases hpl : p2.toList with
    | nil => contradiction
    | cons d tl =>
      have hlast : (':' :: d :: tl).getLast? = (d :: tl).getLast? := by
        simp [List.getLast?_cons_cons]
      rw [hlast]
      intro heq
      have hmem : ']' ∈ d :: tl := List.mem_of_getLast? heq
      rw [← hpl] at hmem
      have hd_dig := List.all_eq_true.mp hdig ']' hmem
      exact (digit_safe_props hd_dig).2.2.2.2.2.2.1 rfl

theorem ValidHostAndPort.unambiguous {u : UTS46} {s : String}
    (d₁ d₂ : ValidHostAndPort u s) : d₁ = d₂ := by
  cases d₁ with
  | hostOnly hd1 =>
    cases d₂ with
    | hostOnly hd2 => rw [ValidHostDerivation.unambiguous hd1 hd2]
    | hostPort h2 p2 hs2 hd2 hp2 =>
      exfalso
      have hs_eq : s.toList = h2.toList ++ ':' :: p2.toList := by
        simpa [String.toList_append, show (":" : String).toList = [':'] from rfl] using
          congrArg String.toList hs2
      have hcol : ':' ∈ s.toList := by rw [hs_eq]; simp
      have hlast := validHostDerivation_getLast_if_colon hd1 hcol
      rw [hs_eq] at hlast
      exact colon_port_last_ne_rbracket h2 hp2 hlast
  | hostPort h1 p1 hs1 hd1 hp1 =>
    cases d₂ with
    | hostOnly hd2 =>
      exfalso
      have hs_eq : s.toList = h1.toList ++ ':' :: p1.toList := by
        simpa [String.toList_append, show (":" : String).toList = [':'] from rfl] using
          congrArg String.toList hs1
      have hcol : ':' ∈ s.toList := by rw [hs_eq]; simp
      have hlast := validHostDerivation_getLast_if_colon hd2 hcol
      rw [hs_eq] at hlast
      exact colon_port_last_ne_rbracket h1 hp1 hlast
    | hostPort h2 p2 hs2 hd2 hp2 =>
      have hs_eq : h1.toList ++ ':' :: p1.toList = h2.toList ++ ':' :: p2.toList := by
        have := congrArg String.toList (hs1.symm.trans hs2)
        simpa [String.toList_append, show (":" : String).toList = [':'] from rfl] using this
      have hnp1 : ':' ∉ p1.toList := fun hm =>
        (digit_safe_props (validPort_props hp1 ':' hm)).2.2.2.2.1 rfl
      have hnp2 : ':' ∉ p2.toList := fun hm =>
        (digit_safe_props (validPort_props hp2 ':' hm)).2.2.2.2.1 rfl
      obtain ⟨hl, hr⟩ := append_sep_inj_right_of_not_mem hnp1 hnp2 hs_eq
      have hh : h1 = h2 := String.toList_inj.mp hl
      have hp : p1 = p2 := String.toList_inj.mp hr
      subst hh; subst hp
      rw [ValidHostDerivation.unambiguous hd1 hd2, ValidPort.unambiguous hp1 hp2]

theorem validHostAndPort_props {u : UTS46} {s : String} (d : ValidHostAndPort u s) :
    s ≠ "" ∧ '/' ∉ s.toList ∧ '?' ∉ s.toList ∧ '#' ∉ s.toList ∧
    '\\' ∉ s.toList ∧ '@' ∉ s.toList ∧
    (∀ c ∈ s.toList, isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false) := by
  cases d with
  | hostOnly hd => exact validHostDerivation_props hd
  | hostPort h p hs hd hp =>
    have hh := validHostDerivation_props hd
    have hps := validPort_props hp
    have hsl : s.toList = h.toList ++ ':' :: p.toList := by
      simpa [String.toList_append, show (":" : String).toList = [':'] from rfl] using congrArg String.toList hs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; rw [h0] at hsl; simp at hsl
    · rw [hsl]; simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hh.2.1, by decide, fun hm => (digit_safe_props (hps '/' hm)).1 rfl⟩
    · rw [hsl]; simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hh.2.2.1, by decide, fun hm => (digit_safe_props (hps '?' hm)).2.1 rfl⟩
    · rw [hsl]; simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hh.2.2.2.1, by decide, fun hm => (digit_safe_props (hps '#' hm)).2.2.1 rfl⟩
    · rw [hsl]; simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hh.2.2.2.2.1, by decide, fun hm => (digit_safe_props (hps '\\' hm)).2.2.2.1 rfl⟩
    · rw [hsl]; simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hh.2.2.2.2.2.1, by decide, fun hm => (digit_safe_props (hps '@' hm)).2.2.2.2.2.1 rfl⟩
    · intro c hc; rw [hsl, List.mem_append, List.mem_cons] at hc
      rcases hc with hm | rfl | hm
      · exact hh.2.2.2.2.2.2 c hm
      · decide
      · have hd := digit_safe_props (hps c hm)
        exact ⟨hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2⟩


theorem validOpaqueHostDerivation_props {s : String} (d : ValidOpaqueHostDerivation s) :
    s ≠ "" ∧ '/' ∉ s.toList ∧ '?' ∉ s.toList ∧ '#' ∉ s.toList ∧
    '\\' ∉ s.toList ∧ '@' ∉ s.toList ∧ '[' ∉ s.toList ∧ ']' ∉ s.toList ∧ ':' ∉ s.toList ∧
    (∀ c ∈ s.toList, isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false) := by
  rcases d with ⟨us, hs, hne, hv⟩
  have hsl : s.toList = URLUnit.flatten us := by
    simpa [URLUnit.toString] using congrArg String.toList hs
  have hnohex : ∀ c, isAsciiHexDigit c = true → isForbiddenHostCodePoint c = false := by
    intro c hc
    have ha := isAsciiChar_of_isAsciiHexDigit hc
    have hc_le : c.toNat ≤ 127 := by simpa [isAsciiChar, decide_eq_true_eq] using ha
    have htbl : (List.range 128).all (fun n =>
        let ch := Char.ofNat n
        !isAsciiHexDigit ch || !isForbiddenHostCodePoint ch) = true := by decide
    have ht := List.all_eq_true.mp htbl c.toNat (List.mem_range.mpr (Nat.lt_succ_of_le hc_le))
    have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
    rw [hch] at ht
    simpa [hc] using ht
  have hex : ∀ x, isForbiddenHostCodePoint x = true → x ∉ s.toList := by
    intro x hfh
    rw [hsl]
    exact validURLUnits_not_mem_excluded hnohex hv hfh
  have hs_ne : s ≠ "" := by
    intro h0
    rw [h0] at hsl
    cases us with
    | nil => exact hne rfl
    | cons u _ =>
      cases u <;> simp [URLUnit.flatten, URLUnit.toChars] at hsl
  have hc0 := validURLUnits_isAscii_no_c0_tab_hash_backslash hv
  rw [← hsl] at hc0
  refine ⟨hs_ne,
    hex '/' (by decide),
    hex '?' (by decide),
    hex '#' (by decide),
    hex '\\' (by decide),
    hex '@' (by decide),
    hex '[' (by decide),
    hex ']' (by decide),
    hex ':' (by decide),
    fun c hc => ⟨(hc0 c hc).1, (hc0 c hc).2.1⟩⟩

theorem ValidOpaqueHostOrIPv6.unambiguous {s : String} (d₁ d₂ : ValidOpaqueHostOrIPv6 s) :
    d₁ = d₂ := by
  cases d₁ with
  | «opaque» d1 =>
    cases d₂ with
    | «opaque» d2 => rw [ValidOpaqueHostDerivation.unambiguous d1 d2]
    | ipv6 inner2 hs2 _ =>
      exfalso
      have hnb := (validOpaqueHostDerivation_props d1).2.2.2.2.2.2.1
      have hmem : '[' ∈ ("[" ++ inner2 ++ "]").toList := by
        simp [String.toList_append, show ("[" : String).toList = ['['] from rfl]
      rw [← hs2] at hmem
      exact hnb hmem
  | ipv6 inner1 hs1 hv1 =>
    cases d₂ with
    | «opaque» d2 =>
      exfalso
      have hnb := (validOpaqueHostDerivation_props d2).2.2.2.2.2.2.1
      have hmem : '[' ∈ ("[" ++ inner1 ++ "]").toList := by
        simp [String.toList_append, show ("[" : String).toList = ['['] from rfl]
      rw [← hs1] at hmem
      exact hnb hmem
    | ipv6 inner2 hs2 hv2 =>
      have hlist : ('[' :: inner1.toList) ++ [']'] = ('[' :: inner2.toList) ++ [']'] := by
        have := congrArg String.toList (hs1.symm.trans hs2)
        simpa [String.toList_append, show ("[" : String).toList = ['['] from rfl,
          show ("]" : String).toList = [']'] from rfl] using this
      have hd := congrArg List.dropLast hlist
      rw [list_dropLast_append_singleton, list_dropLast_append_singleton] at hd
      simp only [List.cons.injEq, true_and] at hd
      have hi : inner1 = inner2 := String.toList_inj.mp hd
      subst hi
      rw [ValidIPv6.unambiguous hv1 hv2]

theorem validOpaqueHostOrIPv6_props {s : String} (d : ValidOpaqueHostOrIPv6 s) :
    s ≠ "" ∧ '/' ∉ s.toList ∧ '?' ∉ s.toList ∧ '#' ∉ s.toList ∧
    '\\' ∉ s.toList ∧ '@' ∉ s.toList ∧
    (∀ c ∈ s.toList, isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false) := by
  cases d with
  | «opaque» d =>
    have hp := validOpaqueHostDerivation_props d
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2⟩
  | ipv6 inner hs hv6 =>
    have hchars := validIPv6_chars hv6
    have hl : s.toList = '[' :: inner.toList ++ [']'] := by
      rw [hs]
      simp [String.toList_append, show ("[" : String).toList = ['['] from rfl,
        show ("]" : String).toList = [']'] from rfl]
    have hall : ∀ c ∈ s.toList, c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '@' ∧
        isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
      intro c hc
      rw [hl, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hc
      rcases hc with rfl | hmem | rfl
      · decide
      · have hs := hex_colon_dot_safe (hchars c hmem)
        exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
      · decide
    refine ⟨?_, fun hm => (hall '/' hm).1 rfl, fun hm => (hall '?' hm).2.1 rfl,
        fun hm => (hall '#' hm).2.2.1 rfl, fun hm => (hall '\\' hm).2.2.2.1 rfl,
        fun hm => (hall '@' hm).2.2.2.2.1 rfl, fun c hc => ⟨(hall c hc).2.2.2.2.2.1, (hall c hc).2.2.2.2.2.2⟩⟩
    · intro h0; rw [h0] at hl; simp at hl

theorem validOpaqueHostOrIPv6_getLast_if_colon {s : String} (d : ValidOpaqueHostOrIPv6 s)
    (hcol : ':' ∈ s.toList) : s.toList.getLast? = some ']' := by
  cases d with
  | «opaque» d => exact absurd hcol (validOpaqueHostDerivation_props d).2.2.2.2.2.2.2.2.1
  | ipv6 inner hs _ =>
    have hl : s.toList = ('[' :: inner.toList) ++ [']'] := by
      rw [hs]
      simp [String.toList_append, show ("[" : String).toList = ['['] from rfl,
        show ("]" : String).toList = [']'] from rfl]
    rw [hl, list_getLast?_append_ne_nil _ [']'] (by simp)]
    rfl


theorem ValidOpaqueHostAndPort.unambiguous {s : String}
    (d₁ d₂ : ValidOpaqueHostAndPort s) : d₁ = d₂ := by
  cases d₁ with
  | empty =>
    cases d₂ with
    | empty => rfl
    | hostOnly hd2 => exact absurd rfl (validOpaqueHostOrIPv6_props hd2).1
    | hostPort h2 p2 hs2 _ _ =>
      exfalso
      have := congrArg String.toList hs2
      simp [String.toList_append] at this
  | hostOnly hd1 =>
    cases d₂ with
    | empty => exact absurd rfl (validOpaqueHostOrIPv6_props hd1).1
    | hostOnly hd2 => rw [ValidOpaqueHostOrIPv6.unambiguous hd1 hd2]
    | hostPort h2 p2 hs2 hd2 hp2 =>
      exfalso
      have hs_eq : s.toList = h2.toList ++ ':' :: p2.toList := by
        simpa [String.toList_append, show (":" : String).toList = [':'] from rfl] using
          congrArg String.toList hs2
      have hcol : ':' ∈ s.toList := by rw [hs_eq]; simp
      have hlast := validOpaqueHostOrIPv6_getLast_if_colon hd1 hcol
      rw [hs_eq] at hlast
      exact colon_port_last_ne_rbracket h2 hp2 hlast
  | hostPort h1 p1 hs1 hd1 hp1 =>
    cases d₂ with
    | empty =>
      exfalso
      have := congrArg String.toList hs1
      simp [String.toList_append] at this
    | hostOnly hd2 =>
      exfalso
      have hs_eq : s.toList = h1.toList ++ ':' :: p1.toList := by
        simpa [String.toList_append, show (":" : String).toList = [':'] from rfl] using
          congrArg String.toList hs1
      have hcol : ':' ∈ s.toList := by rw [hs_eq]; simp
      have hlast := validOpaqueHostOrIPv6_getLast_if_colon hd2 hcol
      rw [hs_eq] at hlast
      exact colon_port_last_ne_rbracket h1 hp1 hlast
    | hostPort h2 p2 hs2 hd2 hp2 =>
      have hs_eq : h1.toList ++ ':' :: p1.toList = h2.toList ++ ':' :: p2.toList := by
        have := congrArg String.toList (hs1.symm.trans hs2)
        simpa [String.toList_append, show (":" : String).toList = [':'] from rfl] using this
      have hnp1 : ':' ∉ p1.toList := fun hm =>
        (digit_safe_props (validPort_props hp1 ':' hm)).2.2.2.2.1 rfl
      have hnp2 : ':' ∉ p2.toList := fun hm =>
        (digit_safe_props (validPort_props hp2 ':' hm)).2.2.2.2.1 rfl
      obtain ⟨hl, hr⟩ := append_sep_inj_right_of_not_mem hnp1 hnp2 hs_eq
      have hh : h1 = h2 := String.toList_inj.mp hl
      have hp : p1 = p2 := String.toList_inj.mp hr
      subst hh; subst hp
      rw [ValidOpaqueHostOrIPv6.unambiguous hd1 hd2, ValidPort.unambiguous hp1 hp2]

theorem validOpaqueHostAndPort_props {s : String} (d : ValidOpaqueHostAndPort s) :
    '/' ∉ s.toList ∧ '?' ∉ s.toList ∧ '#' ∉ s.toList ∧
    '\\' ∉ s.toList ∧ '@' ∉ s.toList ∧
    (∀ c ∈ s.toList, isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false) := by
  cases d with
  | empty => simp
  | hostOnly hd => exact (validOpaqueHostOrIPv6_props hd).2
  | hostPort h p hs hd hp =>
    have hh := validOpaqueHostOrIPv6_props hd
    have hps := validPort_props hp
    have hsl : s.toList = h.toList ++ ':' :: p.toList := by
      simpa [String.toList_append, show (":" : String).toList = [':'] from rfl] using congrArg String.toList hs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsl]; simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hh.2.1, by decide, fun hm => (digit_safe_props (hps '/' hm)).1 rfl⟩
    · rw [hsl]; simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hh.2.2.1, by decide, fun hm => (digit_safe_props (hps '?' hm)).2.1 rfl⟩
    · rw [hsl]; simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hh.2.2.2.1, by decide, fun hm => (digit_safe_props (hps '#' hm)).2.2.1 rfl⟩
    · rw [hsl]; simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hh.2.2.2.2.1, by decide, fun hm => (digit_safe_props (hps '\\' hm)).2.2.2.1 rfl⟩
    · rw [hsl]; simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨hh.2.2.2.2.2.1, by decide, fun hm => (digit_safe_props (hps '@' hm)).2.2.2.2.2.1 rfl⟩
    · intro c hc; rw [hsl, List.mem_append, List.mem_cons] at hc
      rcases hc with hm | rfl | hm
      · exact hh.2.2.2.2.2.2 c hm
      · decide
      · have hd := digit_safe_props (hps c hm)
        exact ⟨hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2⟩


theorem ValidSchemeRelativeSpecial.unambiguous {u : UTS46} {s : String}
    (d₁ d₂ : ValidSchemeRelativeSpecial u s) : d₁ = d₂ := by
  have strip_ds : ∀ {a b : String}, "//" ++ a = "//" ++ b → a = b := by
    intro a b h
    have hlist := congrArg String.toList h
    have hds : ("//" : String).toList = ['/', '/'] := rfl
    simp only [String.toList_append, hds, List.cons_append, List.nil_append, List.cons.injEq,
      true_and] at hlist
    exact String.toList_inj.mp hlist
  cases d₁ with
  | noPath hp1 hs1 hhp1 =>
    cases d₂ with
    | noPath hp2 hs2 hhp2 =>
      have hp : hp1 = hp2 := strip_ds (hs1.symm.trans hs2)
      subst hp; rw [ValidHostAndPort.unambiguous hhp1 hhp2]
    | withPath hp2 path2 hs2 _ hpa2 =>
      exfalso
      have hs2' : s = "//" ++ (hp2 ++ path2) := by rw [hs2, String.append_assoc]
      have htail := strip_ds (hs1.symm.trans hs2')
      rcases hpa2 with ⟨body2, hp2_eq, _⟩
      have hcon : hp2.toList ++ '/' :: body2.toList = hp1.toList := by
        have := congrArg String.toList htail.symm
        simpa [hp2_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      exact append_sep_contra_of_not_mem (validHostAndPort_props hhp1).2.1 hcon
  | withPath hp1 path1 hs1 hhp1 hpa1 =>
    cases d₂ with
    | noPath hp2 hs2 hhp2 =>
      exfalso
      have hs1' : s = "//" ++ (hp1 ++ path1) := by rw [hs1, String.append_assoc]
      have htail := strip_ds (hs2.symm.trans hs1')
      rcases hpa1 with ⟨body1, hp1_eq, _⟩
      have hcon : hp1.toList ++ '/' :: body1.toList = hp2.toList := by
        have := congrArg String.toList htail.symm
        simpa [hp1_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      exact append_sep_contra_of_not_mem (validHostAndPort_props hhp2).2.1 hcon
    | withPath hp2 path2 hs2 hhp2 hpa2 =>
      have hs1' : s = "//" ++ (hp1 ++ path1) := by rw [hs1, String.append_assoc]
      have hs2' : s = "//" ++ (hp2 ++ path2) := by rw [hs2, String.append_assoc]
      have htail := strip_ds (hs1'.symm.trans hs2')
      rcases hpa1 with ⟨body1, hp1_eq, hsegs1⟩
      rcases hpa2 with ⟨body2, hp2_eq, hsegs2⟩
      have hconcat : hp1.toList ++ '/' :: body1.toList = hp2.toList ++ '/' :: body2.toList := by
        have := congrArg String.toList htail
        simpa [hp1_eq, hp2_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      obtain ⟨hhp_l, hbd_l⟩ := append_sep_inj_of_not_mem
        (validHostAndPort_props hhp1).2.1 (validHostAndPort_props hhp2).2.1 hconcat
      have hhp_eq : hp1 = hp2 := String.toList_inj.mp hhp_l
      have hbd_eq : body1 = body2 := String.toList_inj.mp hbd_l
      subst hhp_eq; subst hbd_eq
      have hpath_eq : path1 = path2 := hp1_eq.trans hp2_eq.symm
      subst hpath_eq
      rw [ValidHostAndPort.unambiguous hhp1 hhp2, ValidNonEmptySegs.unambiguous hsegs1 hsegs2]

theorem validSchemeRelativeSpecial_props {u : UTS46} {s : String}
    (d : ValidSchemeRelativeSpecial u s) :
    startsWithDoubleSlash s.toList = true ∧
    ∀ c ∈ s.toList, c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  have hds_str : ("//" : String).toList = ['/', '/'] := rfl
  cases d with
  | noPath hpStr hs hhp =>
    have hp := validHostAndPort_props hhp
    have hsl : s.toList = '/' :: '/' :: hpStr.toList := by
      simpa [String.toList_append, hds_str] using congrArg String.toList hs
    refine ⟨by simp [startsWithDoubleSlash, hsl], fun c hc => ?_⟩
    rw [hsl, List.mem_cons, List.mem_cons] at hc
    rcases hc with rfl | rfl | hm
    · decide
    · decide
    · exact ⟨fun h => hp.2.2.1 (h ▸ hm), fun h => hp.2.2.2.1 (h ▸ hm),
        fun h => hp.2.2.2.2.1 (h ▸ hm), (hp.2.2.2.2.2.2 c hm).1, (hp.2.2.2.2.2.2 c hm).2⟩
  | withPath hpStr pathStr hs hhp hpa =>
    have hp := validHostAndPort_props hhp
    have hpp := (validPathAbsolute_props hpa).2
    have hsl : s.toList = '/' :: '/' :: (hpStr.toList ++ pathStr.toList) := by
      simpa [String.toList_append, hds_str] using congrArg String.toList hs
    refine ⟨by simp [startsWithDoubleSlash, hsl], fun c hc => ?_⟩
    rw [hsl, List.mem_cons, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | hm1 | hm2
    · decide
    · decide
    · exact ⟨fun h => hp.2.2.1 (h ▸ hm1), fun h => hp.2.2.2.1 (h ▸ hm1),
        fun h => hp.2.2.2.2.1 (h ▸ hm1), (hp.2.2.2.2.2.2 c hm1).1, (hp.2.2.2.2.2.2 c hm1).2⟩
    · exact hpp c hm2


theorem ValidSchemeRelative.unambiguous {s : String} (d₁ d₂ : ValidSchemeRelative s) : d₁ = d₂ := by
  have strip_ds : ∀ {a b : String}, "//" ++ a = "//" ++ b → a = b := by
    intro a b h
    have hlist := congrArg String.toList h
    have hds : ("//" : String).toList = ['/', '/'] := rfl
    simp only [String.toList_append, hds, List.cons_append, List.nil_append, List.cons.injEq,
      true_and] at hlist
    exact String.toList_inj.mp hlist
  cases d₁ with
  | noPath hp1 hs1 hhp1 =>
    cases d₂ with
    | noPath hp2 hs2 hhp2 =>
      have hp : hp1 = hp2 := strip_ds (hs1.symm.trans hs2)
      subst hp; rw [ValidOpaqueHostAndPort.unambiguous hhp1 hhp2]
    | withPath hp2 path2 hs2 _ hpa2 =>
      exfalso
      have hs2' : s = "//" ++ (hp2 ++ path2) := by rw [hs2, String.append_assoc]
      have htail := strip_ds (hs1.symm.trans hs2')
      rcases hpa2 with ⟨body2, hp2_eq, _⟩
      have hcon : hp2.toList ++ '/' :: body2.toList = hp1.toList := by
        have := congrArg String.toList htail.symm
        simpa [hp2_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      exact append_sep_contra_of_not_mem (validOpaqueHostAndPort_props hhp1).1 hcon
  | withPath hp1 path1 hs1 hhp1 hpa1 =>
    cases d₂ with
    | noPath hp2 hs2 hhp2 =>
      exfalso
      have hs1' : s = "//" ++ (hp1 ++ path1) := by rw [hs1, String.append_assoc]
      have htail := strip_ds (hs2.symm.trans hs1')
      rcases hpa1 with ⟨body1, hp1_eq, _⟩
      have hcon : hp1.toList ++ '/' :: body1.toList = hp2.toList := by
        have := congrArg String.toList htail.symm
        simpa [hp1_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      exact append_sep_contra_of_not_mem (validOpaqueHostAndPort_props hhp2).1 hcon
    | withPath hp2 path2 hs2 hhp2 hpa2 =>
      have hs1' : s = "//" ++ (hp1 ++ path1) := by rw [hs1, String.append_assoc]
      have hs2' : s = "//" ++ (hp2 ++ path2) := by rw [hs2, String.append_assoc]
      have htail := strip_ds (hs1'.symm.trans hs2')
      rcases hpa1 with ⟨body1, hp1_eq, hsegs1⟩
      rcases hpa2 with ⟨body2, hp2_eq, hsegs2⟩
      have hconcat : hp1.toList ++ '/' :: body1.toList = hp2.toList ++ '/' :: body2.toList := by
        have := congrArg String.toList htail
        simpa [hp1_eq, hp2_eq, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      obtain ⟨hhp_l, hbd_l⟩ := append_sep_inj_of_not_mem
        (validOpaqueHostAndPort_props hhp1).1 (validOpaqueHostAndPort_props hhp2).1 hconcat
      have hhp_eq : hp1 = hp2 := String.toList_inj.mp hhp_l
      have hbd_eq : body1 = body2 := String.toList_inj.mp hbd_l
      subst hhp_eq; subst hbd_eq
      have hpath_eq : path1 = path2 := hp1_eq.trans hp2_eq.symm
      subst hpath_eq
      rw [ValidOpaqueHostAndPort.unambiguous hhp1 hhp2, ValidNonEmptySegs.unambiguous hsegs1 hsegs2]

theorem validSchemeRelative_props {s : String} (d : ValidSchemeRelative s) :
    startsWithDoubleSlash s.toList = true ∧
    ∀ c ∈ s.toList, c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  have hds_str : ("//" : String).toList = ['/', '/'] := rfl
  cases d with
  | noPath hpStr hs hhp =>
    have hp := validOpaqueHostAndPort_props hhp
    have hsl : s.toList = '/' :: '/' :: hpStr.toList := by
      simpa [String.toList_append, hds_str] using congrArg String.toList hs
    refine ⟨by simp [startsWithDoubleSlash, hsl], fun c hc => ?_⟩
    rw [hsl, List.mem_cons, List.mem_cons] at hc
    rcases hc with rfl | rfl | hm
    · decide
    · decide
    · exact ⟨fun h => hp.2.1 (h ▸ hm), fun h => hp.2.2.1 (h ▸ hm),
        fun h => hp.2.2.2.1 (h ▸ hm), (hp.2.2.2.2.2 c hm).1, (hp.2.2.2.2.2 c hm).2⟩
  | withPath hpStr pathStr hs hhp hpa =>
    have hp := validOpaqueHostAndPort_props hhp
    have hpp := (validPathAbsolute_props hpa).2
    have hsl : s.toList = '/' :: '/' :: (hpStr.toList ++ pathStr.toList) := by
      simpa [String.toList_append, hds_str] using congrArg String.toList hs
    refine ⟨by simp [startsWithDoubleSlash, hsl], fun c hc => ?_⟩
    rw [hsl, List.mem_cons, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | hm1 | hm2
    · decide
    · decide
    · exact ⟨fun h => hp.2.1 (h ▸ hm1), fun h => hp.2.2.1 (h ▸ hm1),
        fun h => hp.2.2.2.1 (h ▸ hm1), (hp.2.2.2.2.2 c hm1).1, (hp.2.2.2.2.2 c hm1).2⟩
    · exact hpp c hm2


theorem ValidSchemeRelativeFile.unambiguous {u : UTS46} {s : String}
    (d₁ d₂ : ValidSchemeRelativeFile u s) : d₁ = d₂ := by
  have strip_ds : ∀ {a b : String}, "//" ++ a = "//" ++ b → a = b := by
    intro a b h
    have hlist := congrArg String.toList h
    have hds : ("//" : String).toList = ['/', '/'] := rfl
    simp only [String.toList_append, hds, List.cons_append, List.nil_append, List.cons.injEq,
      true_and] at hlist
    exact String.toList_inj.mp hlist
  have h_empty_contra : ∀ {a : String}, a ≠ "" → ("//" : String) = "//" ++ a → False := by
    intro a hne h
    have h1 : ("//" : String) = "//" ++ "" := rfl
    exact hne (strip_ds (h1.symm.trans h)).symm
  cases d₁ with
  | empty =>
    cases d₂ with
    | empty => rfl
    | hostOnly h2 hs2 hd2 =>
      exact absurd hs2 (h_empty_contra (validHostDerivation_props hd2).1)
    | hostAndPath h2 path2 hs2 hd2 _ =>
      have hassoc : "//" ++ h2 ++ path2 = "//" ++ (h2 ++ path2) := String.append_assoc
      have hs2' : ("//" : String) = "//" ++ (h2 ++ path2) := hs2.trans hassoc
      exact absurd hs2'
        (h_empty_contra (fun h => (validHostDerivation_props hd2).1 (String.append_eq_empty_iff.mp h).1))
    | pathOnly path2 hs2 hpa2 =>
      rcases hpa2 with ⟨b2, hp2, _⟩
      have hs2' : ("//" : String) = "//" ++ ("/" ++ b2) := hs2.trans (by rw [hp2])
      exact absurd hs2'
        (h_empty_contra (fun h => by have := congrArg String.toList h; simp [String.toList_append] at this))
  | hostOnly h1 hs1 hd1 =>
    cases d₂ with
    | empty =>
      exact absurd hs1 (h_empty_contra (validHostDerivation_props hd1).1)
    | hostOnly h2 hs2 hd2 =>
      have heq := strip_ds (hs1.symm.trans hs2)
      subst heq; rw [ValidHostDerivation.unambiguous hd1 hd2]
    | hostAndPath h2 path2 hs2 _ hpa2 =>
      exfalso
      have hassoc : "//" ++ h2 ++ path2 = "//" ++ (h2 ++ path2) := String.append_assoc
      have hs2' : s = "//" ++ (h2 ++ path2) := hs2.trans hassoc
      have heq := strip_ds (hs1.symm.trans hs2')
      rcases hpa2 with ⟨b2, hp2, _⟩
      have hcon : h2.toList ++ '/' :: b2.toList = h1.toList := by
        have := congrArg String.toList heq.symm
        simpa [hp2, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      exact append_sep_contra_of_not_mem (validHostDerivation_props hd1).2.1 hcon
    | pathOnly path2 hs2 hpa2 =>
      exfalso
      have heq := strip_ds (hs1.symm.trans hs2)
      rcases hpa2 with ⟨b2, hp2, _⟩
      have hcon : [] ++ '/' :: b2.toList = h1.toList := by
        have := congrArg String.toList heq.symm
        simpa [hp2, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      exact append_sep_contra_of_not_mem (validHostDerivation_props hd1).2.1 hcon
  | hostAndPath h1 path1 hs1 hd1 hpa1 =>
    cases d₂ with
    | empty =>
      have hassoc : "//" ++ h1 ++ path1 = "//" ++ (h1 ++ path1) := String.append_assoc
      have hs1' : ("//" : String) = "//" ++ (h1 ++ path1) := hs1.trans hassoc
      exact absurd hs1'
        (h_empty_contra (fun h => (validHostDerivation_props hd1).1 (String.append_eq_empty_iff.mp h).1))
    | hostOnly h2 hs2 hd2 =>
      exfalso
      have hassoc : "//" ++ h1 ++ path1 = "//" ++ (h1 ++ path1) := String.append_assoc
      have hs1' : s = "//" ++ (h1 ++ path1) := hs1.trans hassoc
      have heq := strip_ds (hs2.symm.trans hs1')
      rcases hpa1 with ⟨b1, hp1, _⟩
      have hcon : h1.toList ++ '/' :: b1.toList = h2.toList := by
        have := congrArg String.toList heq.symm
        simpa [hp1, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      exact append_sep_contra_of_not_mem (validHostDerivation_props hd2).2.1 hcon
    | hostAndPath h2 path2 hs2 hd2 hpa2 =>
      have hassoc1 : "//" ++ h1 ++ path1 = "//" ++ (h1 ++ path1) := String.append_assoc
      have hassoc2 : "//" ++ h2 ++ path2 = "//" ++ (h2 ++ path2) := String.append_assoc
      have hs1' : s = "//" ++ (h1 ++ path1) := hs1.trans hassoc1
      have hs2' : s = "//" ++ (h2 ++ path2) := hs2.trans hassoc2
      have heq := strip_ds (hs1'.symm.trans hs2')
      rcases hpa1 with ⟨b1, hp1, hsegs1⟩
      rcases hpa2 with ⟨b2, hp2, hsegs2⟩
      have hconcat : h1.toList ++ '/' :: b1.toList = h2.toList ++ '/' :: b2.toList := by
        have := congrArg String.toList heq
        simpa [hp1, hp2, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      obtain ⟨hl, hr⟩ := append_sep_inj_of_not_mem
        (validHostDerivation_props hd1).2.1 (validHostDerivation_props hd2).2.1 hconcat
      have hh : h1 = h2 := String.toList_inj.mp hl
      have hb : b1 = b2 := String.toList_inj.mp hr
      subst hh; subst hb
      have hp_eq : path1 = path2 := hp1.trans hp2.symm
      subst hp_eq
      rw [ValidHostDerivation.unambiguous hd1 hd2, ValidNonEmptySegs.unambiguous hsegs1 hsegs2]
    | pathOnly path2 hs2 hpa2 =>
      exfalso
      have hassoc : "//" ++ h1 ++ path1 = "//" ++ (h1 ++ path1) := String.append_assoc
      have hs1' : s = "//" ++ (h1 ++ path1) := hs1.trans hassoc
      have heq := strip_ds (hs1'.symm.trans hs2)
      rcases hpa1 with ⟨b1, hp1, _⟩
      rcases hpa2 with ⟨b2, hp2, _⟩
      have hconcat : h1.toList ++ '/' :: b1.toList = [] ++ '/' :: b2.toList := by
        have := congrArg String.toList heq
        simpa [hp1, hp2, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      obtain ⟨hl, _⟩ := append_sep_inj_of_not_mem
        (validHostDerivation_props hd1).2.1 (by simp) hconcat
      exact (validHostDerivation_props hd1).1 (String.toList_inj.mp hl)
  | pathOnly path1 hs1 hpa1 =>
    cases d₂ with
    | empty =>
      rcases hpa1 with ⟨b1, hp1, _⟩
      have hs1' : ("//" : String) = "//" ++ ("/" ++ b1) := hs1.trans (by rw [hp1])
      exact absurd hs1'
        (h_empty_contra (fun h => by have := congrArg String.toList h; simp [String.toList_append] at this))
    | hostOnly h2 hs2 hd2 =>
      exfalso
      have heq := strip_ds (hs2.symm.trans hs1)
      rcases hpa1 with ⟨b1, hp1, _⟩
      have hcon : [] ++ '/' :: b1.toList = h2.toList := by
        have := congrArg String.toList heq.symm
        simpa [hp1, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      exact append_sep_contra_of_not_mem (validHostDerivation_props hd2).2.1 hcon
    | hostAndPath h2 path2 hs2 hd2 hpa2 =>
      exfalso
      have hs2' : s = "//" ++ (h2 ++ path2) := by rw [hs2, String.append_assoc]
      have heq := strip_ds (hs1.symm.trans hs2')
      rcases hpa1 with ⟨b1, hp1, _⟩
      rcases hpa2 with ⟨b2, hp2, _⟩
      have hconcat : [] ++ '/' :: b1.toList = h2.toList ++ '/' :: b2.toList := by
        have := congrArg String.toList heq
        simpa [hp1, hp2, String.toList_append, show ("/" : String).toList = ['/'] from rfl] using this
      obtain ⟨hl, _⟩ := append_sep_inj_of_not_mem
        (by simp) (validHostDerivation_props hd2).2.1 hconcat
      exact (validHostDerivation_props hd2).1 (String.toList_inj.mp hl.symm)
    | pathOnly path2 hs2 hpa2 =>
      have heq := strip_ds (hs1.symm.trans hs2)
      subst heq
      rw [ValidPathAbsolute.unambiguous hpa1 hpa2]

theorem validSchemeRelativeFile_props {u : UTS46} {s : String}
    (d : ValidSchemeRelativeFile u s) :
    startsWithDoubleSlash s.toList = true ∧
    ∀ c ∈ s.toList, c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  have hds_str : ("//" : String).toList = ['/', '/'] := rfl
  cases d with
  | empty => exact ⟨by decide, by decide⟩
  | hostOnly h hs hd =>
    have hh := validHostDerivation_props hd
    have hsl : s.toList = '/' :: '/' :: h.toList := by
      simpa [String.toList_append, hds_str] using congrArg String.toList hs
    refine ⟨by simp [startsWithDoubleSlash, hsl], fun c hc => ?_⟩
    rw [hsl, List.mem_cons, List.mem_cons] at hc
    rcases hc with rfl | rfl | hm
    · decide
    · decide
    · exact ⟨fun he => hh.2.2.1 (he ▸ hm), fun he => hh.2.2.2.1 (he ▸ hm),
        fun he => hh.2.2.2.2.1 (he ▸ hm), (hh.2.2.2.2.2.2 c hm).1, (hh.2.2.2.2.2.2 c hm).2⟩
  | hostAndPath h pathStr hs hd hpa =>
    have hh := validHostDerivation_props hd
    have hpp := (validPathAbsolute_props hpa).2
    have hsl : s.toList = '/' :: '/' :: (h.toList ++ pathStr.toList) := by
      simpa [String.toList_append, hds_str] using congrArg String.toList hs
    refine ⟨by simp [startsWithDoubleSlash, hsl], fun c hc => ?_⟩
    rw [hsl, List.mem_cons, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | hm1 | hm2
    · decide
    · decide
    · exact ⟨fun he => hh.2.2.1 (he ▸ hm1), fun he => hh.2.2.2.1 (he ▸ hm1),
        fun he => hh.2.2.2.2.1 (he ▸ hm1), (hh.2.2.2.2.2.2 c hm1).1, (hh.2.2.2.2.2.2 c hm1).2⟩
    · exact hpp c hm2
  | pathOnly pathStr hs hpa =>
    have hpp := (validPathAbsolute_props hpa).2
    have hsl : s.toList = '/' :: '/' :: pathStr.toList := by
      simpa [String.toList_append, hds_str] using congrArg String.toList hs
    refine ⟨by simp [startsWithDoubleSlash, hsl], fun c hc => ?_⟩
    rw [hsl, List.mem_cons, List.mem_cons] at hc
    rcases hc with rfl | rfl | hm
    · decide
    · decide
    · exact hpp c hm


theorem ValidOptQuery.unambiguous {oq : Option String} (d₁ d₂ : ValidOptQuery oq) : d₁ = d₂ := by
  cases d₁ with
  | none => cases d₂; rfl
  | some h1 => cases d₂ with | some h2 => rw [ValidURLUnitsSeg.unambiguous h1 h2]

theorem validOptQuery_no_hash_c0_tab_bs {oq : Option String} (d : ValidOptQuery oq) :
    ∀ c ∈ (optQuerySuffix oq).toList,
      isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false ∧ c ≠ '#' ∧ c ≠ '\\' := by
  cases d with
  | none => simp [optQuerySuffix]
  | @some q hq =>
    have hp := validURLUnitsSeg_no_c0_tab_hash_bs hq
    intro c hc
    have hsl : (optQuerySuffix (Option.some q)).toList = '?' :: q.toList := by
      simp [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl]
    rw [hsl, List.mem_cons] at hc
    rcases hc with rfl | hm
    · decide
    · exact hp c hm


theorem ValidOptFrag.unambiguous {of : Option String} (d₁ d₂ : ValidOptFrag of) : d₁ = d₂ := by
  cases d₁ with
  | none => cases d₂; rfl
  | some h1 => cases d₂ with | some h2 => rw [ValidURLUnitsSeg.unambiguous h1 h2]

theorem validOptFrag_no_c0_tab_bs {of : Option String} (d : ValidOptFrag of) :
    ∀ c ∈ (optFragSuffix of).toList,
      isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false ∧ c ≠ '\\' := by
  cases d with
  | none => simp [optFragSuffix]
  | @some f hf =>
    have hp := validURLUnitsSeg_no_c0_tab_hash_bs hf
    intro c hc
    have hsl : (optFragSuffix (Option.some f)).toList = '#' :: f.toList := by
      simp [optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl]
    rw [hsl, List.mem_cons] at hc
    rcases hc with rfl | hm
    · decide
    · exact ⟨(hp c hm).1, (hp c hm).2.1, (hp c hm).2.2.2⟩

private theorem optQuerySuffix_inj_of_not_mem {a₁ a₂ : String} {s₁ s₂ : Option String}
    (ha₁ : '?' ∉ a₁.toList) (ha₂ : '?' ∉ a₂.toList)
    (heq : a₁ ++ optQuerySuffix s₁ = a₂ ++ optQuerySuffix s₂) :
    a₁ = a₂ ∧ s₁ = s₂ := by
  have heql := congrArg String.toList heq
  rw [String.toList_append, String.toList_append] at heql
  cases s₁ with
  | none =>
    cases s₂ with
    | none =>
      have hs := String.toList_inj.mp (by simpa [optQuerySuffix] using heql)
      exact ⟨hs, rfl⟩
    | some x2 =>
      exfalso
      have hcon : a₂.toList ++ '?' :: x2.toList = a₁.toList := by
        simpa [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl] using heql.symm
      exact append_sep_contra_of_not_mem ha₁ hcon
  | some x1 =>
    cases s₂ with
    | none =>
      exfalso
      have hcon : a₁.toList ++ '?' :: x1.toList = a₂.toList := by
        simpa [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl] using heql
      exact append_sep_contra_of_not_mem ha₂ hcon
    | some x2 =>
      have hconcat : a₁.toList ++ '?' :: x1.toList = a₂.toList ++ '?' :: x2.toList := by
        simpa [optQuerySuffix, String.toList_append, show ("?" : String).toList = ['?'] from rfl] using heql
      obtain ⟨hl, hr⟩ := append_sep_inj_of_not_mem ha₁ ha₂ hconcat
      exact ⟨String.toList_inj.mp hl, congrArg some (String.toList_inj.mp hr)⟩

private theorem optFragSuffix_inj_of_not_mem {a₁ a₂ : String} {s₁ s₂ : Option String}
    (ha₁ : '#' ∉ a₁.toList) (ha₂ : '#' ∉ a₂.toList)
    (heq : a₁ ++ optFragSuffix s₁ = a₂ ++ optFragSuffix s₂) :
    a₁ = a₂ ∧ s₁ = s₂ := by
  have heql := congrArg String.toList heq
  rw [String.toList_append, String.toList_append] at heql
  cases s₁ with
  | none =>
    cases s₂ with
    | none =>
      have hs := String.toList_inj.mp (by simpa [optFragSuffix] using heql)
      exact ⟨hs, rfl⟩
    | some x2 =>
      exfalso
      have hcon : a₂.toList ++ '#' :: x2.toList = a₁.toList := by
        simpa [optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl] using heql.symm
      exact append_sep_contra_of_not_mem ha₁ hcon
  | some x1 =>
    cases s₂ with
    | none =>
      exfalso
      have hcon : a₁.toList ++ '#' :: x1.toList = a₂.toList := by
        simpa [optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl] using heql
      exact append_sep_contra_of_not_mem ha₂ hcon
    | some x2 =>
      have hconcat : a₁.toList ++ '#' :: x1.toList = a₂.toList ++ '#' :: x2.toList := by
        simpa [optFragSuffix, String.toList_append, show ("#" : String).toList = ['#'] from rfl] using heql
      obtain ⟨hl, hr⟩ := append_sep_inj_of_not_mem ha₁ ha₂ hconcat
      exact ⟨String.toList_inj.mp hl, congrArg some (String.toList_inj.mp hr)⟩


theorem ValidAbsoluteBody.unambiguous {u : UTS46} {ls s : String}
    (d₁ d₂ : ValidAbsoluteBody u ls s) : d₁ = d₂ := by
  have hfile_spec : isSpecialScheme "file" = true := by decide
  cases d₁ with
  | specialNonFile hsp1 hnf1 d1 =>
    cases d₂ with
    | specialNonFile _ _ d2 => rw [ValidSchemeRelativeSpecial.unambiguous d1 d2]
    | file hf2 _ => exact absurd hf2 hnf1
    | nonSpecSchemeRel hns2 _ => rw [hsp1] at hns2; contradiction
    | nonSpecPathAbs hns2 _ => rw [hsp1] at hns2; contradiction
    | nonSpecOpaque hns2 _ => rw [hsp1] at hns2; contradiction
  | file hf1 d1 =>
    cases d₂ with
    | specialNonFile _ hnf2 _ => exact absurd hf1 hnf2
    | file _ d2 => rw [ValidSchemeRelativeFile.unambiguous d1 d2]
    | nonSpecSchemeRel hns2 _ => rw [hf1, hfile_spec] at hns2; contradiction
    | nonSpecPathAbs hns2 _ => rw [hf1, hfile_spec] at hns2; contradiction
    | nonSpecOpaque hns2 _ => rw [hf1, hfile_spec] at hns2; contradiction
  | nonSpecSchemeRel hns1 d1 =>
    cases d₂ with
    | specialNonFile hsp2 _ _ => rw [hsp2] at hns1; contradiction
    | file hf2 _ => rw [hf2, hfile_spec] at hns1; contradiction
    | nonSpecSchemeRel _ d2 => rw [ValidSchemeRelative.unambiguous d1 d2]
    | nonSpecPathAbs _ d2 =>
      exact absurd (validSchemeRelative_props d1).1
        (by simpa using (validPathAbsoluteNonAuth_props d2).2.1)
    | nonSpecOpaque _ d2 =>
      exfalso
      have h1 := startsWithSlash_of_doubleSlash (validSchemeRelative_props d1).1
      rcases d2 with ⟨_, hns⟩
      simp [h1] at hns
  | nonSpecPathAbs hns1 d1 =>
    cases d₂ with
    | specialNonFile hsp2 _ _ => rw [hsp2] at hns1; contradiction
    | file hf2 _ => rw [hf2, hfile_spec] at hns1; contradiction
    | nonSpecSchemeRel _ d2 =>
      exact absurd (validSchemeRelative_props d2).1
        (by simpa using (validPathAbsoluteNonAuth_props d1).2.1)
    | nonSpecPathAbs _ d2 => rw [ValidPathAbsoluteNonAuth.unambiguous d1 d2]
    | nonSpecOpaque _ d2 =>
      exfalso
      have h1 := (validPathAbsoluteNonAuth_props d1).1
      rcases d2 with ⟨_, hns⟩
      simp [h1] at hns
  | nonSpecOpaque hns1 d1 =>
    cases d₂ with
    | specialNonFile hsp2 _ _ => rw [hsp2] at hns1; contradiction
    | file hf2 _ => rw [hf2, hfile_spec] at hns1; contradiction
    | nonSpecSchemeRel _ d2 =>
      exfalso
      have h2 := startsWithSlash_of_doubleSlash (validSchemeRelative_props d2).1
      rcases d1 with ⟨_, hns⟩
      simp [h2] at hns
    | nonSpecPathAbs _ d2 =>
      exfalso
      have h2 := (validPathAbsoluteNonAuth_props d2).1
      rcases d1 with ⟨_, hns⟩
      simp [h2] at hns
    | nonSpecOpaque _ d2 => rw [ValidOpaquePathURL.unambiguous d1 d2]

theorem validAbsoluteBody_props {u : UTS46} {ls s : String} (d : ValidAbsoluteBody u ls s) :
    '?' ∉ s.toList ∧
    ∀ c ∈ s.toList, c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  have to_pair : (∀ c ∈ s.toList, c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false) →
      '?' ∉ s.toList ∧ ∀ c ∈ s.toList, c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false :=
    fun h => ⟨fun hm => (h '?' hm).1 rfl, fun c hc => (h c hc).2⟩
  cases d with
  | specialNonFile _ _ d => exact to_pair (validSchemeRelativeSpecial_props d).2
  | file _ d => exact to_pair (validSchemeRelativeFile_props d).2
  | nonSpecSchemeRel _ d => exact to_pair (validSchemeRelative_props d).2
  | nonSpecPathAbs _ d => exact to_pair (validPathAbsoluteNonAuth_props d).2.2
  | nonSpecOpaque _ d =>
    have hp := validOpaquePathURL_props d
    exact ⟨hp.1, fun c hc => ⟨(hp.2 c hc).2.2.1, (hp.2 c hc).2.2.2, (hp.2 c hc).1, (hp.2 c hc).2.1⟩⟩


private theorem scheme_no_colon_q_hash_bs {sch : String} (h : isURLSchemeString sch = true) :
    sch ≠ "" ∧ (∀ c ∈ sch.toList, c ≠ ':' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧
      isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false) ∧
    (∃ c tl, sch.toList = c :: tl ∧ isAsciiAlpha c = true) := by
  unfold isURLSchemeString at h
  cases hcs : sch.toList with
  | nil => simp [hcs] at h
  | cons c0 tl0 =>
    rw [hcs] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have check_alpha : ∀ c, isAsciiAlpha c = true →
        c ≠ ':' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
      intro c ha
      have hle : c.toNat ≤ 127 := by
        have ha' := isAsciiChar_of_isAsciiAlpha ha
        simp only [isAsciiChar, decide_eq_true_eq] at ha'; exact ha'
      have htbl : (List.range 128).all (fun n =>
          let ch := Char.ofNat n
          !isAsciiAlpha ch ||
            (ch != ':' && ch != '?' && ch != '#' && ch != '\\' && !isC0OrSpace ch && !isAsciiTabOrNewline ch)) = true := by
        decide
      have ht := List.all_eq_true.mp htbl c.toNat (List.mem_range.mpr (Nat.lt_succ_of_le hle))
      have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
      rw [hch] at ht
      simp only [ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at ht
      exact ⟨ht.1.1.1.1.1, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
    have check_cont : ∀ c, isSchemeContChar c = true →
        c ≠ ':' ∧ c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
      intro c hc
      have hle : c.toNat ≤ 127 := by
        have ha' := isAsciiChar_of_isSchemeContChar hc
        simp only [isAsciiChar, decide_eq_true_eq] at ha'; exact ha'
      have htbl : (List.range 128).all (fun n =>
          let ch := Char.ofNat n
          !isSchemeContChar ch ||
            (ch != ':' && ch != '?' && ch != '#' && ch != '\\' && !isC0OrSpace ch && !isAsciiTabOrNewline ch)) = true := by
        decide
      have ht := List.all_eq_true.mp htbl c.toNat (List.mem_range.mpr (Nat.lt_succ_of_le hle))
      have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
      rw [hch] at ht
      simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at ht
      exact ⟨ht.1.1.1.1.1, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
    refine ⟨fun h0 => by rw [h0] at hcs; simp at hcs, fun c hc => ?_, ⟨c0, tl0, rfl, h.1⟩⟩
    rw [List.mem_cons] at hc
    rcases hc with rfl | hm
    · exact check_alpha c h.1
    · exact check_cont c (h.2 c hm)

theorem ValidAbsoluteURL.unambiguous {u : UTS46} {s : String}
    (d₁ d₂ : ValidAbsoluteURL u s) : d₁ = d₂ := by
  cases d₁ with
  | mk sch1 body1 oq1 hq1 hs1 hsch1 hbody1 =>
    cases d₂ with
    | mk sch2 body2 oq2 hq2 hs2 hsch2 hbody2 =>
      have hs1' : s = sch1 ++ ":" ++ (body1 ++ optQuerySuffix oq1) := by rw [hs1, String.append_assoc]
      have hs2' : s = sch2 ++ ":" ++ (body2 ++ optQuerySuffix oq2) := by rw [hs2, String.append_assoc]
      have hconcat : sch1.toList ++ ':' :: (body1 ++ optQuerySuffix oq1).toList =
          sch2.toList ++ ':' :: (body2 ++ optQuerySuffix oq2).toList := by
        have := congrArg String.toList (hs1'.symm.trans hs2')
        simpa [String.toList_append, show (":" : String).toList = [':'] from rfl] using this
      have hnc1 : ':' ∉ sch1.toList := fun hm =>
        ((scheme_no_colon_q_hash_bs hsch1).2.1 ':' hm).1 rfl
      have hnc2 : ':' ∉ sch2.toList := fun hm =>
        ((scheme_no_colon_q_hash_bs hsch2).2.1 ':' hm).1 rfl
      obtain ⟨hl_sch, hr_rest⟩ := append_sep_inj_of_not_mem hnc1 hnc2 hconcat
      have hsch_eq : sch1 = sch2 := String.toList_inj.mp hl_sch
      subst hsch_eq
      have htail_str : body1 ++ optQuerySuffix oq1 = body2 ++ optQuerySuffix oq2 :=
        String.toList_inj.mp hr_rest
      obtain ⟨hbd_eq, hoq_eq⟩ := optQuerySuffix_inj_of_not_mem
        (validAbsoluteBody_props hbody1).1 (validAbsoluteBody_props hbody2).1 htail_str
      subst hbd_eq; subst hoq_eq
      rw [ValidOptQuery.unambiguous hq1 hq2, ValidAbsoluteBody.unambiguous hbody1 hbody2]

theorem validAbsoluteURL_props {u : UTS46} {s : String} (d : ValidAbsoluteURL u s) :
    (∃ c tl, s.toList = c :: tl ∧ isAsciiAlpha c = true) ∧
    ∀ c ∈ s.toList, c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  rcases d with ⟨sch, body, oq, hq, hs, hsch, hbody⟩
  obtain ⟨_, hsch_props, ⟨c0, tl0, hsch_cs, hc0⟩⟩ := scheme_no_colon_q_hash_bs hsch
  have hbd_props := (validAbsoluteBody_props hbody).2
  have hq_props := validOptQuery_no_hash_c0_tab_bs hq
  have hsl : s.toList = (sch.toList ++ [':'] ++ body.toList) ++ (optQuerySuffix oq).toList := by
    rw [hs]; simp [String.toList_append, show (":" : String).toList = [':'] from rfl]
  refine ⟨?_, ?_⟩
  · refine ⟨c0, tl0 ++ ':' :: (body.toList ++ (optQuerySuffix oq).toList), ?_, hc0⟩
    rw [hsl, hsch_cs]
    simp [List.append_assoc]
  · intro c hc
    rw [hsl, List.mem_append, List.mem_append, List.mem_append, List.mem_singleton] at hc
    rcases hc with ((hm | rfl) | hm) | hm
    · exact (hsch_props c hm).2.2
    · decide
    · exact hbd_props c hm
    · have hp := hq_props c hm
      exact ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩

theorem ValidAbsoluteURLWithFragment.unambiguous {u : UTS46} {s : String}
    (d₁ d₂ : ValidAbsoluteURLWithFragment u s) : d₁ = d₂ := by
  cases d₁ with
  | mk abs1 of1 hf1 hs1 habs1 =>
    cases d₂ with
    | mk abs2 of2 hf2 hs2 habs2 =>
      have hnh1 : '#' ∉ abs1.toList := fun hm => ((validAbsoluteURL_props habs1).2 '#' hm).1 rfl
      have hnh2 : '#' ∉ abs2.toList := fun hm => ((validAbsoluteURL_props habs2).2 '#' hm).1 rfl
      obtain ⟨habs_eq, hof_eq⟩ := optFragSuffix_inj_of_not_mem hnh1 hnh2 (hs1.symm.trans hs2)
      subst habs_eq; subst hof_eq
      rw [ValidOptFrag.unambiguous hf1 hf2, ValidAbsoluteURL.unambiguous habs1 habs2]


theorem ValidRelativeBody.unambiguous {u : UTS46} {b : URLRecord} {s : String}
    (d₁ d₂ : ValidRelativeBody u b s) : d₁ = d₂ := by
  have hfile_spec : isSpecialScheme "file" = true := by decide
  cases d₁ with
  | pathAbs d1 =>
    cases d₂ with
    | pathAbs d2 => rw [ValidPathAbsoluteNonAuth.unambiguous d1 d2]
    | pathRel d2 =>
      exact absurd (validPathAbsoluteNonAuth_props d1).1
        (by simpa using (validPathRelativeSchemeless_props d2).1)
    | schemeRelSpecial _ _ d2 =>
      exact absurd (validSchemeRelativeSpecial_props d2).1
        (by simpa using (validPathAbsoluteNonAuth_props d1).2.1)
    | schemeRelFile _ d2 =>
      exact absurd (validSchemeRelativeFile_props d2).1
        (by simpa using (validPathAbsoluteNonAuth_props d1).2.1)
    | schemeRelOther _ d2 =>
      exact absurd (validSchemeRelative_props d2).1
        (by simpa using (validPathAbsoluteNonAuth_props d1).2.1)
  | pathRel d1 =>
    cases d₂ with
    | pathAbs d2 =>
      exact absurd (validPathAbsoluteNonAuth_props d2).1
        (by simpa using (validPathRelativeSchemeless_props d1).1)
    | pathRel d2 => rw [ValidPathRelativeSchemeless.unambiguous d1 d2]
    | schemeRelSpecial _ _ d2 =>
      have h2 := startsWithSlash_of_doubleSlash (validSchemeRelativeSpecial_props d2).1
      exact absurd h2 (by simpa using (validPathRelativeSchemeless_props d1).1)
    | schemeRelFile _ d2 =>
      have h2 := startsWithSlash_of_doubleSlash (validSchemeRelativeFile_props d2).1
      exact absurd h2 (by simpa using (validPathRelativeSchemeless_props d1).1)
    | schemeRelOther _ d2 =>
      have h2 := startsWithSlash_of_doubleSlash (validSchemeRelative_props d2).1
      exact absurd h2 (by simpa using (validPathRelativeSchemeless_props d1).1)
  | schemeRelSpecial hsp1 hnf1 d1 =>
    cases d₂ with
    | pathAbs d2 =>
      exact absurd (validSchemeRelativeSpecial_props d1).1
        (by simpa using (validPathAbsoluteNonAuth_props d2).2.1)
    | pathRel d2 =>
      have h1 := startsWithSlash_of_doubleSlash (validSchemeRelativeSpecial_props d1).1
      exact absurd h1 (by simpa using (validPathRelativeSchemeless_props d2).1)
    | schemeRelSpecial _ _ d2 => rw [ValidSchemeRelativeSpecial.unambiguous d1 d2]
    | schemeRelFile hf2 _ => exact absurd hf2 hnf1
    | schemeRelOther hns2 _ => rw [hsp1] at hns2; contradiction
  | schemeRelFile hf1 d1 =>
    cases d₂ with
    | pathAbs d2 =>
      exact absurd (validSchemeRelativeFile_props d1).1
        (by simpa using (validPathAbsoluteNonAuth_props d2).2.1)
    | pathRel d2 =>
      have h1 := startsWithSlash_of_doubleSlash (validSchemeRelativeFile_props d1).1
      exact absurd h1 (by simpa using (validPathRelativeSchemeless_props d2).1)
    | schemeRelSpecial _ hnf2 _ => exact absurd hf1 hnf2
    | schemeRelFile _ d2 => rw [ValidSchemeRelativeFile.unambiguous d1 d2]
    | schemeRelOther hns2 _ => rw [hf1, hfile_spec] at hns2; contradiction
  | schemeRelOther hns1 d1 =>
    cases d₂ with
    | pathAbs d2 =>
      exact absurd (validSchemeRelative_props d1).1
        (by simpa using (validPathAbsoluteNonAuth_props d2).2.1)
    | pathRel d2 =>
      have h1 := startsWithSlash_of_doubleSlash (validSchemeRelative_props d1).1
      exact absurd h1 (by simpa using (validPathRelativeSchemeless_props d2).1)
    | schemeRelSpecial hsp2 _ _ => rw [hsp2] at hns1; contradiction
    | schemeRelFile hf2 _ => rw [hf2, hfile_spec] at hns1; contradiction
    | schemeRelOther _ d2 => rw [ValidSchemeRelative.unambiguous d1 d2]

theorem validRelativeBody_props {u : UTS46} {b : URLRecord} {s : String}
    (d : ValidRelativeBody u b s) :
    '?' ∉ s.toList ∧
    ∀ c ∈ s.toList, c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  have to_pair : (∀ c ∈ s.toList, c ≠ '?' ∧ c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false) →
      '?' ∉ s.toList ∧ ∀ c ∈ s.toList, c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false :=
    fun h => ⟨fun hm => (h '?' hm).1 rfl, fun c hc => (h c hc).2⟩
  cases d with
  | pathAbs d => exact to_pair (validPathAbsoluteNonAuth_props d).2.2
  | pathRel d => exact to_pair (validPathRelativeSchemeless_props d).2.2
  | schemeRelSpecial _ _ d => exact to_pair (validSchemeRelativeSpecial_props d).2
  | schemeRelFile _ d => exact to_pair (validSchemeRelativeFile_props d).2
  | schemeRelOther _ d => exact to_pair (validSchemeRelative_props d).2


theorem ValidRelativeURL.unambiguous {u : UTS46} {b : URLRecord} {s : String}
    (d₁ d₂ : ValidRelativeURL u b s) : d₁ = d₂ := by
  cases d₁ with
  | mk body1 oq1 hq1 hs1 hbody1 =>
    cases d₂ with
    | mk body2 oq2 hq2 hs2 hbody2 =>
      obtain ⟨hbd_eq, hoq_eq⟩ := optQuerySuffix_inj_of_not_mem
        (validRelativeBody_props hbody1).1 (validRelativeBody_props hbody2).1 (hs1.symm.trans hs2)
      subst hbd_eq; subst hoq_eq
      rw [ValidOptQuery.unambiguous hq1 hq2, ValidRelativeBody.unambiguous hbody1 hbody2]


theorem validRelativeURL_props {u : UTS46} {b : URLRecord} {s : String}
    (d : ValidRelativeURL u b s) :
    ∀ c ∈ s.toList, c ≠ '#' ∧ c ≠ '\\' ∧ isC0OrSpace c = false ∧ isAsciiTabOrNewline c = false := by
  rcases d with ⟨body, oq, hq, hs, hbody⟩
  have hbd := (validRelativeBody_props hbody).2
  have hqp := validOptQuery_no_hash_c0_tab_bs hq
  have hsl : s.toList = body.toList ++ (optQuerySuffix oq).toList := by
    rw [hs, String.toList_append]
  intro c hc
  rw [hsl, List.mem_append] at hc
  rcases hc with hm | hm
  · exact hbd c hm
  · have hp := hqp c hm
    exact ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩


theorem ValidRelativeURLWithFragment.unambiguous {u : UTS46} {b : URLRecord} {s : String}
    (d₁ d₂ : ValidRelativeURLWithFragment u b s) : d₁ = d₂ := by
  cases d₁ with
  | opaqueBase ho1 frag1 hs1 hf1 =>
    cases d₂ with
    | opaqueBase _ frag2 hs2 hf2 =>
      have hlist : ('#' :: frag1.toList) = ('#' :: frag2.toList) := by
        simpa [String.toList_append, show ("#" : String).toList = ['#'] from rfl] using
          congrArg String.toList (hs1.symm.trans hs2)
      injection hlist with _ htail
      have hfq : frag1 = frag2 := String.toList_inj.mp htail
      subst hfq
      rw [ValidURLUnitsSeg.unambiguous hf1 hf2]
    | nonOpaqueBase hno2 _ _ _ _ _ => rw [ho1] at hno2; contradiction
  | nonOpaqueBase hno1 rel1 of1 hf1 hs1 hrel1 =>
    cases d₂ with
    | opaqueBase ho2 _ _ _ => rw [ho2] at hno1; contradiction
    | nonOpaqueBase _ rel2 of2 hf2 hs2 hrel2 =>
      have hnh1 : '#' ∉ rel1.toList := fun hm => (validRelativeURL_props hrel1 '#' hm).1 rfl
      have hnh2 : '#' ∉ rel2.toList := fun hm => (validRelativeURL_props hrel2 '#' hm).1 rfl
      obtain ⟨hrel_eq, hof_eq⟩ := optFragSuffix_inj_of_not_mem hnh1 hnh2 (hs1.symm.trans hs2)
      subst hrel_eq; subst hof_eq
      rw [ValidOptFrag.unambiguous hf1 hf2, ValidRelativeURL.unambiguous hrel1 hrel2]


private theorem abs_rel_disjoint {u : UTS46} {b : URLRecord} {s : String}
    (da : ValidAbsoluteURLWithFragment u s) (dr : ValidRelativeURLWithFragment u b s) : False := by
  rcases da with ⟨abs, ofa, hfa, hsa, habs⟩
  have hsa_props := validAbsoluteURL_props habs
  cases dr with
  | opaqueBase _ frag hs_r _ =>
    have hlist := congrArg String.toList (hsa.symm.trans hs_r)
    obtain ⟨c0, tl0, hca, ha0⟩ := hsa_props.1
    rw [String.toList_append, hca] at hlist
    have hsharp : ("#" ++ frag).toList = '#' :: frag.toList := by
      simp [String.toList_append, show ("#" : String).toList = ['#'] from rfl]
    rw [hsharp] at hlist
    simp only [List.cons_append, List.cons.injEq] at hlist
    rcases hlist with ⟨rfl, _⟩
    exact absurd ha0 (by decide)
  | nonOpaqueBase _ relStr ofr hfr hsr hrel =>
    have hnh1 : '#' ∉ abs.toList := fun hm => (hsa_props.2 '#' hm).1 rfl
    have hnh2 : '#' ∉ relStr.toList := fun hm => (validRelativeURL_props hrel '#' hm).1 rfl
    obtain ⟨h_eq, _⟩ := optFragSuffix_inj_of_not_mem hnh1 hnh2 (hsa.symm.trans hsr)
    subst h_eq
    rcases habs with ⟨sch, body, oq, hq, hs_abs, hsch, hbody⟩
    rcases hrel with ⟨relBody, oqr, hqr, hs_rel, hrelBody⟩
    have hq1 := (validAbsoluteBody_props hbody).1
    have hq2 := (validRelativeBody_props hrelBody).1
    have hsch_nq : '?' ∉ sch.toList := fun hm => ((scheme_no_colon_q_hash_bs hsch).2.1 '?' hm).2.1 rfl
    have hprefix_nq : '?' ∉ (sch ++ ":" ++ body).toList := by
      rw [String.toList_append, String.toList_append, List.mem_append, List.mem_append]
      intro hm
      rcases hm with (h1 | h2) | h3
      · exact hsch_nq h1
      · have hcol : (":" : String).toList = [':'] := rfl
        rw [hcol, List.mem_singleton] at h2; cases h2
      · exact hq1 h3
    obtain ⟨hbody_eq, _⟩ := optQuerySuffix_inj_of_not_mem hprefix_nq hq2 (hs_abs.symm.trans hs_rel)
    have hsl : (sch ++ ":" ++ body).toList = sch.toList ++ ':' :: body.toList := by
      simp [String.toList_append, show (":" : String).toList = [':'] from rfl]
    have hstarts_sch : startsWithSchemeColon relBody.toList = true := by
      rw [← hbody_eq, hsl]
      exact startsWithSchemeColon_scheme_prefix sch hsch body.toList
    have hnot_slash : startsWithSlash relBody.toList = false := by
      have hsch_head : startsWithSlash (sch ++ ":" ++ body).toList = false := by
        obtain ⟨c0, tl0, hcs0, hc0⟩ := (scheme_no_colon_q_hash_bs hsch).2.2
        have : (sch ++ ":" ++ body).toList = c0 :: (tl0 ++ ':' :: body.toList) := by
          rw [hsl, hcs0, List.cons_append]
        rw [this]
        have hne_sl : c0 ≠ '/' := fun h => by subst h; exact absurd hc0 (by decide)
        simp [startsWithSlash, hne_sl]
      rw [← hbody_eq]; exact hsch_head
    cases hrelBody with
    | pathAbs d =>
      have := (validPathAbsoluteNonAuth_props d).1
      rw [hnot_slash] at this; contradiction
    | pathRel d =>
      have hns := (validPathRelativeSchemeless_props d).2.1
      rw [hstarts_sch] at hns; contradiction
    | schemeRelSpecial _ _ d =>
      have := startsWithSlash_of_doubleSlash (validSchemeRelativeSpecial_props d).1
      rw [hnot_slash] at this; contradiction
    | schemeRelFile _ d =>
      have := startsWithSlash_of_doubleSlash (validSchemeRelativeFile_props d).1
      rw [hnot_slash] at this; contradiction
    | schemeRelOther _ d =>
      have := startsWithSlash_of_doubleSlash (validSchemeRelative_props d).1
      rw [hnot_slash] at this; contradiction

theorem ValidURLDerivation.unambiguous {u : UTS46} {s : String} {base : Option URLRecord}
    (d₁ d₂ : ValidURLDerivation u s base) : d₁ = d₂ := by
  cases d₁ with
  | abs da1 =>
    cases d₂ with
    | abs da2 => rw [ValidAbsoluteURLWithFragment.unambiguous da1 da2]
    | rel dr2 => exact False.elim (abs_rel_disjoint da1 dr2)
  | rel dr1 =>
    cases d₂ with
    | abs da2 => exact False.elim (abs_rel_disjoint da2 dr1)
    | rel dr2 => rw [ValidRelativeURLWithFragment.unambiguous dr1 dr2]

end URL
