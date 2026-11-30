import URL.Spec.HostParser
import URL.Proofs.UTS46

/-!
# Host Parser Proofs (`URL/Proofs/HostParser.lean`)
-/

namespace URL

theorem domainParser_strict_zero_errors (u : UTS46) (domain r : String) :
    domainParser u domain true = .ok (r, []) ↔ u.toASCII domain true = some r := by
  unfold domainParser
  cases h : u.toASCII domain true with
  | none => simp
  | some s =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq,
      and_true, Option.some.injEq]

theorem domainParser_relaxed_zero_errors (u : UTS46) (domain r : String) :
    domainParser u domain false = .ok (r, []) ↔ u.toASCII domain true = some r := by
  unfold domainParser
  cases hstrict : u.toASCII domain true with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    cases (if isAsciiString domain = true then some (asciiLowercase domain) else u.toASCII domain false) with
    | none => simp
    | some result =>
      dsimp only
      by_cases he : result == ""
      · simp [he]
      · by_cases hf : result.toList.any isForbiddenDomainCodePoint
        · simp [he, hf]
        · simp [he, hf]
  | some sr =>
    obtain ⟨hne, _, hnoforb⟩ := u.strict_valid hstrict
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    have hnot_empty : (sr == "") = false := beq_false_of_ne hne
    have hno_forb : sr.toList.any isForbiddenDomainCodePoint = false := by
      rw [List.any_eq_false]
      intro c hc
      simp [hnoforb c hc]
    by_cases ha : isAsciiString domain = true
    · have hlow := u.strict_ascii_eq_lower ha hstrict
      simp only [ha, ↓reduceIte, ← hlow, hnot_empty, Bool.false_eq_true, hno_forb,
        Except.ok.injEq, Prod.mk.injEq, and_true, Option.some.injEq]
    · have hna : isAsciiString domain = false := Bool.eq_false_iff.mpr ha
      have hrel := u.strict_implies_relaxed hna hstrict
      simp only [hna, Bool.false_eq_true, ↓reduceIte, hrel, hnot_empty, hno_forb,
        Except.ok.injEq, Prod.mk.injEq, and_true, Option.some.injEq]

theorem domainParser_ok_props {u : UTS46} {domain : String} {beStrict : Bool}
    {r : String} {errs : List ValidationError}
    (h : domainParser u domain beStrict = .ok (r, errs))
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true) :
    r ≠ "" ∧ isAsciiString r = true ∧ ∀ c ∈ r.toList, isForbiddenDomainCodePoint c = false := by
  unfold domainParser at h
  by_cases hbs : beStrict = true
  · subst hbs
    dsimp only at h
    cases hs : u.toASCII domain true with
    | none => simp [hs] at h
    | some sr =>
      simp only [hs, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact u.strict_valid hs
  · have hbf : beStrict = false := Bool.eq_false_iff.mpr hbs
    subst hbf
    dsimp only at h
    cases hres : (if isAsciiString domain = true then some (asciiLowercase domain) else u.toASCII domain false) with
    | none => simp [hres] at h
    | some result =>
      simp only [hres] at h
      by_cases hemp : result == ""
      · simp [hemp] at h
      · have hne : result ≠ "" := fun heq => hemp (by simp [heq])
        have hemp_f : (result == "") = false := beq_false_of_ne hne
        simp only [hemp_f, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hfb : result.toList.any isForbiddenDomainCodePoint = true
        · simp [hfb] at h
        · have hfbf : result.toList.any isForbiddenDomainCodePoint = false :=
            Bool.eq_false_iff.mpr hfb
          simp only [hfbf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          have hascii : isAsciiString result = true := by
            by_cases ha : isAsciiString domain = true
            · simp only [ha, ↓reduceIte, Option.some.injEq] at hres
              rw [← hres]
              exact isAsciiString_asciiLowercase ha
            · have hna : isAsciiString domain = false := Bool.eq_false_iff.mpr ha
              simp only [hna, Bool.false_eq_true, ↓reduceIte] at hres
              exact hToASCIIAscii domain result hres
          have hnof : ∀ c ∈ result.toList, isForbiddenDomainCodePoint c = false := by
            intro c hc
            rw [List.any_eq_false] at hfbf
            exact Bool.eq_false_iff.mpr (hfbf c hc)
          exact ⟨hne, hascii, hnof⟩


private theorem isShortestDecimalOctet_cons_ne0 {c : Char} (hc : c ≠ '0') (rest : List Char) :
    isShortestDecimalOctet (String.ofList (c :: rest)) =
      ((c :: rest).all isAsciiDigit && decide (parseDecimalDigits (c :: rest) ≤ 255)) := by
  unfold isShortestDecimalOctet
  rw [String.toList_ofList]
  cases rest <;> simp [hc]

theorem parseIPv4Number_shortest_eq {p : String} (h : isShortestDecimalOctet p = true) :
    parseIPv4Number p = some (parseDecimalDigits p.toList, false) := by
  unfold parseIPv4Number
  cases hm : p.toList with
  | nil =>
    unfold isShortestDecimalOctet at h
    rw [hm] at h; simp at h
  | cons c rest =>
    have hp_eq : p = String.ofList (c :: rest) := String.toList_inj.mp (by rw [hm, String.toList_ofList])
    rw [hp_eq] at h
    cases rest with
    | nil =>
      by_cases hc0 : c = '0'
      · subst hc0
        have h0dig : isAsciiDigit '0' = true := by decide
        simp [h0dig, parseDecimalDigits]
      · rw [isShortestDecimalOctet_cons_ne0 hc0 []] at h
        simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
        simp [h.1]
    | cons d r2 =>
      by_cases hc0 : c = '0'
      · subst hc0
        unfold isShortestDecimalOctet at h
        rw [String.toList_ofList] at h
        simp at h
      · rw [isShortestDecimalOctet_cons_ne0 hc0 (d :: r2)] at h
        simp only [Bool.and_eq_true] at h
        have hc0_b : (c == '0') = false := beq_false_of_ne hc0
        simp [hc0_b, h.1]

theorem parseIPv4Number_decimal_iff {p : String} :
    (∃ n, parseIPv4Number p = some (n, false) ∧ n ≤ 255) ↔ isShortestDecimalOctet p = true := by
  constructor
  · rintro ⟨n, hp, hle⟩
    unfold parseIPv4Number at hp
    cases hm : p.toList with
    | nil => rw [hm] at hp; simp at hp
    | cons c rest =>
      have hp_eq : p = String.ofList (c :: rest) := String.toList_inj.mp (by rw [hm, String.toList_ofList])
      rw [hm] at hp
      cases rest with
      | nil =>
        dsimp only at hp
        by_cases hdig : isAsciiDigit c = true
        · simp only [hdig, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at hp
          subst hp
          rw [hp_eq]
          by_cases hc0 : c = '0'
          · subst hc0; rfl
          · rw [isShortestDecimalOctet_cons_ne0 hc0 []]
            simp [hdig, hle]
        · have hdig_f : isAsciiDigit c = false := Bool.eq_false_iff.mpr hdig
          simp [hdig_f] at hp
      | cons d r2 =>
        dsimp only at hp
        by_cases hc0 : c = '0'
        · subst hc0
          simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte] at hp
          split at hp
          · split at hp <;> first | simp at hp | (split at hp <;> simp at hp)
          · split at hp <;> simp at hp
        · have hc0_b : (c == '0') = false := beq_false_of_ne hc0
          simp only [hc0_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases hdig : (c :: d :: r2).all isAsciiDigit = true
          · simp only [hdig, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at hp
            subst hp
            rw [hp_eq, isShortestDecimalOctet_cons_ne0 hc0 (d :: r2)]
            simp [hdig, hle]
          · have hdig_f : (c :: d :: r2).all isAsciiDigit = false := Bool.eq_false_iff.mpr hdig
            simp [hdig_f] at hp
  · intro hs
    exact ⟨parseDecimalDigits p.toList, parseIPv4Number_shortest_eq hs,
      (isShortestDecimalOctet_nonempty_digits hs).2.2.1⟩


theorem endsInNumber_of_isValidIPv4String {s : String} (h : IsValidIPv4String s) :
    endsInNumber s = true := by
  unfold IsValidIPv4String isValidIPv4String at h
  cases hsp : strSplitOnChar '.' s with
  | nil => exact absurd hsp (strSplitOnChar_nonempty '.' s)
  | cons p1 r1 =>
    cases r1 with
    | nil => simp [hsp] at h
    | cons p2 r2 =>
      cases r2 with
      | nil => simp [hsp] at h
      | cons p3 r3 =>
        cases r3 with
        | nil => simp [hsp] at h
        | cons p4 r4 =>
          cases r4 with
          | cons _ _ => simp [hsp] at h
          | nil =>
            rw [hsp] at h
            simp only [Bool.and_eq_true] at h
            obtain ⟨hp4_ne, hp4_dig, _, _⟩ := isShortestDecimalOctet_nonempty_digits h.2
            have hs_ne : s ≠ "" := by
              intro heq
              have he : strSplitOnChar '.' "" = [""] := by decide
              rw [heq, he] at hsp
              simp at hsp
            have hne_b : (s == "") = false := beq_false_of_ne hs_ne
            unfold endsInNumber
            simp [hne_b, hsp, hp4_ne, hp4_dig]


private def evalTailIPv4 (init : List Nat) (last counter : Nat) : Nat :=
  match init with
  | [] => last
  | n :: rest => n * 256 ^ (3 - counter) + evalTailIPv4 rest last (counter + 1)

private theorem assembleIPv4_eq (init : List Nat) (acc last counter : Nat) :
    assembleIPv4 init (acc + last) counter = acc + evalTailIPv4 init last counter := by
  induction init generalizing acc counter with
  | nil => simp [assembleIPv4, evalTailIPv4]
  | cons n rest ih =>
    simp only [assembleIPv4, evalTailIPv4]
    have hassoc : acc + last + n * 256 ^ (3 - counter) = (acc + n * 256 ^ (3 - counter)) + last := by
      omega
    rw [hassoc, ih (acc + n * 256 ^ (3 - counter)) (counter + 1)]
    omega

private theorem evalTailIPv4_lt (init : List Nat) (last counter : Nat)
    (hle : ∀ n ∈ init, n ≤ 255)
    (hcnt : counter + init.length ≤ 3)
    (hlast : last < 256 ^ (4 - (counter + init.length))) :
    evalTailIPv4 init last counter < 256 ^ (4 - counter) := by
  induction init generalizing counter with
  | nil =>
    simpa [evalTailIPv4] using hlast
  | cons n rest ih =>
    simp only [List.length_cons] at hcnt hlast
    have hn : n ≤ 255 := hle n List.mem_cons_self
    have hle_rest : ∀ m ∈ rest, m ≤ 255 := fun m hm => hle m (List.mem_cons_of_mem n hm)
    have hlast' : last < 256 ^ (4 - (counter + 1 + rest.length)) := by
      have hexp : 4 - (counter + 1 + rest.length) = 4 - (counter + (rest.length + 1)) := by omega
      rw [hexp]; exact hlast
    have ih' := ih (counter + 1) hle_rest (by omega) hlast'
    simp only [evalTailIPv4]
    have hpow_eq : 4 - counter = (3 - counter) + 1 := by omega
    have hsub_eq : 4 - (counter + 1) = 3 - counter := by omega
    rw [hsub_eq] at ih'
    rw [hpow_eq, Nat.pow_succ]
    have hmul : n * 256 ^ (3 - counter) ≤ 255 * 256 ^ (3 - counter) :=
      Nat.mul_le_mul_right _ hn
    omega


private theorem parseIPv4Parts_length {parts : List String} {errs : List ValidationError}
    {nums : List Nat} {errs' : List ValidationError}
    (h : parseIPv4Parts parts errs = .ok (nums, errs')) :
    nums.length = parts.length := by
  induction parts generalizing errs nums errs' with
  | nil =>
    simp only [parseIPv4Parts, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; rfl
  | cons p ps ih =>
    unfold parseIPv4Parts at h
    cases hnum : parseIPv4Number p with
    | none => rw [hnum] at h; contradiction
    | some res =>
      rcases res with ⟨val, nonDec⟩
      simp only [hnum] at h
      cases hrec : parseIPv4Parts ps (if nonDec = true then errs ++ [.ipv4NonDecimalPart] else errs) with
      | error _ => rw [hrec] at h; contradiction
      | ok pair =>
        rw [hrec] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        simp [ih hrec]

private theorem parseIPv4Parts_errs_nonempty {parts : List String} {e₀ : List ValidationError}
    {nums : List Nat} {e' : List ValidationError}
    (he0 : e₀ ≠ []) (h : parseIPv4Parts parts e₀ = .ok (nums, e')) : e' ≠ [] := by
  induction parts generalizing e₀ nums e' with
  | nil =>
    simp only [parseIPv4Parts, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact he0
  | cons x xs ih =>
    unfold parseIPv4Parts at h
    cases hx : parseIPv4Number x with
    | none => rw [hx] at h; contradiction
    | some res =>
      rcases res with ⟨val, nonDec⟩
      simp only [hx] at h
      let e1 := if nonDec = true then e₀ ++ [.ipv4NonDecimalPart] else e₀
      have he1 : e1 ≠ [] := by
        dsimp [e1]; split <;> simp [he0]
      cases hrec : parseIPv4Parts xs e1 with
      | error _ => rw [hrec] at h; contradiction
      | ok pair =>
        rw [hrec] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ih he1 (by simpa [← h.2] using hrec)

private theorem parseIPv4Parts_zero_errors {parts : List String} {nums : List Nat}
    (h : parseIPv4Parts parts [] = .ok (nums, [])) :
    parts.length = nums.length ∧
    ∀ i (h1 : i < parts.length) (h2 : i < nums.length),
      parseIPv4Number parts[i] = some (nums[i], false) := by
  induction parts generalizing nums with
  | nil =>
    simp only [parseIPv4Parts, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨rfl, fun i hi _ => by simp at hi⟩
  | cons p ps ih =>
    unfold parseIPv4Parts at h
    cases hnum : parseIPv4Number p with
    | none => rw [hnum] at h; contradiction
    | some res =>
      rcases res with ⟨val, nonDec⟩
      simp only [hnum] at h
      cases nonDec with
      | true =>
        simp only [↓reduceIte, List.nil_append] at h
        cases hrec : parseIPv4Parts ps [.ipv4NonDecimalPart] with
        | error _ => rw [hrec] at h; contradiction
        | ok pair =>
          rcases pair with ⟨nums', errs'⟩
          simp only [hrec, Except.ok.injEq, Prod.mk.injEq] at h
          exact absurd h.2 (parseIPv4Parts_errs_nonempty (by simp) hrec)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hrec : parseIPv4Parts ps [] with
        | error _ => rw [hrec] at h; contradiction
        | ok pair =>
          rcases pair with ⟨nums', errs'⟩
          simp only [hrec, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hlen, hget⟩ := ih hrec
          refine ⟨by simp [hlen], ?_⟩
          intro i h1 h2
          cases i with
          | zero => exact hnum
          | succ j => exact hget j (by simpa using h1) (by simpa using h2)


private theorem ipv4ParserBody_errs_nonempty {parts : List String} {errs1 : List ValidationError}
    {addr : Nat} {errs' : List ValidationError}
    (he : errs1 ≠ []) (h : ipv4ParserBody parts errs1 = .ok (addr, errs')) : errs' ≠ [] := by
  unfold ipv4ParserBody at h
  cases hpars : parseIPv4Parts parts errs1 with
  | error _ => rw [hpars] at h; contradiction
  | ok pair =>
    rcases pair with ⟨numbers, errs2⟩
    simp only [hpars] at h
    have herr2 := parseIPv4Parts_errs_nonempty he hpars
    by_cases hdrop : numbers.dropLast.any (fun n => n > 255) = true
    · simp [hdrop] at h
    · have hdrop_f : numbers.dropLast.any (fun n => n > 255) = false := Bool.eq_false_iff.mpr hdrop
      simp only [hdrop_f, Bool.false_eq_true, ↓reduceIte] at h
      cases hlast : numbers.getLast? with
      | none => simp [hlast] at h
      | some last =>
        simp only [hlast] at h
        by_cases hge : last ≥ 256 ^ (5 - numbers.length)
        · simp [hge] at h
        · simp only [hge, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          split <;> simp [herr2]

theorem ipv4Parser_ok_bound {inp : String} {addr : Nat} {errs : List ValidationError}
    (h : ipv4Parser inp = .ok (addr, errs)) : addr < 2 ^ 32 := by
  unfold ipv4Parser at h
  by_cases hgt4 : (ipv4NormParts inp).length > 4
  · simp [hgt4] at h
  · simp only [hgt4, ↓reduceIte] at h
    have hparts_le4 : (ipv4NormParts inp).length ≤ 4 := by omega
    unfold ipv4ParserBody at h
    cases hpars : parseIPv4Parts (ipv4NormParts inp) (ipv4NormErrs inp) with
    | error _ => rw [hpars] at h; contradiction
    | ok pair =>
      rcases pair with ⟨numbers, errs2⟩
      simp only [hpars] at h
      have hlen := parseIPv4Parts_length hpars
      have hnum_le4 : numbers.length ≤ 4 := by omega
      by_cases hdrop : numbers.dropLast.any (fun n => n > 255) = true
      · simp [hdrop] at h
      · have hdrop_f : numbers.dropLast.any (fun n => n > 255) = false := Bool.eq_false_iff.mpr hdrop
        simp only [hdrop_f, Bool.false_eq_true, ↓reduceIte] at h
        cases hlast : numbers.getLast? with
        | none => simp [hlast] at h
        | some last =>
          simp only [hlast] at h
          by_cases hge : last ≥ 256 ^ (5 - numbers.length)
          · simp [hge] at h
          · simp only [hge, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            have hne_num : numbers ≠ [] := by
              intro hnil; rw [hnil] at hlast; contradiction
            have hdrop_len : numbers.dropLast.length + 1 = numbers.length := by
              cases numbers with
              | nil => exact absurd rfl hne_num
              | cons _ _ => simp
            have hcnt : 0 + numbers.dropLast.length ≤ 3 := by omega
            have hinit_le255 : ∀ n ∈ numbers.dropLast, n ≤ 255 := by
              intro n hn
              rw [List.any_eq_false] at hdrop_f
              have hfalse := hdrop_f n hn
              simp only [decide_eq_true_eq] at hfalse
              omega
            have hlast_lt' : last < 256 ^ (4 - (0 + numbers.dropLast.length)) := by
              have hexp : 4 - (0 + numbers.dropLast.length) = 5 - numbers.length := by omega
              rw [hexp]; omega
            have hev := evalTailIPv4_lt numbers.dropLast last 0 hinit_le255 hcnt hlast_lt'
            have hasm : assembleIPv4 numbers.dropLast last 0 = evalTailIPv4 numbers.dropLast last 0 := by
              simpa using assembleIPv4_eq numbers.dropLast 0 last 0
            rw [hasm]
            have h232 : (256 : Nat) ^ (4 - 0) = 2 ^ 32 := by decide
            omega

private theorem parseIPv4Parts_four {p1 p2 p3 p4 : String} {n1 n2 n3 n4 : Nat}
    (h1 : parseIPv4Number p1 = some (n1, false))
    (h2 : parseIPv4Number p2 = some (n2, false))
    (h3 : parseIPv4Number p3 = some (n3, false))
    (h4 : parseIPv4Number p4 = some (n4, false)) :
    parseIPv4Parts [p1, p2, p3, p4] [] = .ok ([n1, n2, n3, n4], []) := by
  simp [parseIPv4Parts, h1, h2, h3, h4]

private theorem ipv4ParserBody_four_ok {p1 p2 p3 p4 : String} {n1 n2 n3 n4 : Nat}
    (h1 : parseIPv4Number p1 = some (n1, false))
    (h2 : parseIPv4Number p2 = some (n2, false))
    (h3 : parseIPv4Number p3 = some (n3, false))
    (h4 : parseIPv4Number p4 = some (n4, false))
    (hl1 : n1 ≤ 255) (hl2 : n2 ≤ 255) (hl3 : n3 ≤ 255) (hl4 : n4 ≤ 255) :
    ipv4ParserBody [p1, p2, p3, p4] [] = .ok (evalIPv4Octets n1 n2 n3 n4, []) := by
  unfold ipv4ParserBody
  rw [parseIPv4Parts_four h1 h2 h3 h4]
  have hnot1 : ¬(n1 > 255) := by omega
  have hnot2 : ¬(n2 > 255) := by omega
  have hnot3 : ¬(n3 > 255) := by omega
  have hnot4 : ¬(n4 > 255) := by omega
  have hge : ¬(n4 ≥ 256 ^ (5 - ([n1, n2, n3, n4] : List Nat).length)) := by
    simp; omega
  simp only [List.any_cons, List.any_nil, List.dropLast, hnot1, hnot2, hnot3, hnot4,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    List.getLast?_cons_cons, List.getLast?_singleton, hge,
    Except.ok.injEq, Prod.mk.injEq, and_true, assembleIPv4, evalIPv4Octets]
  omega

theorem ipv4Parser_zero_errors_iff {inp : String} {addr : Nat} :
    ipv4Parser inp = .ok (addr, []) ↔ IsValidIPv4String inp ∧ addr = evalIPv4String inp := by
  constructor
  · intro h
    unfold ipv4Parser at h
    by_cases hgt4 : (ipv4NormParts inp).length > 4
    · simp [hgt4] at h
    · simp only [hgt4, ↓reduceIte] at h
      have herr1_nil : ipv4NormErrs inp = [] := by
        by_cases he : ipv4NormErrs inp = []
        · exact he
        · exact absurd rfl (ipv4ParserBody_errs_nonempty he h)
      have hno_empty : ((strSplitOnChar '.' inp).getLast? == some "") = false := by
        cases hemp : ((strSplitOnChar '.' inp).getLast? == some "") with
        | false => rfl
        | true =>
          exfalso
          have hne : ipv4NormErrs inp ≠ [] := by
            unfold ipv4NormErrs
            simp only [hemp, ↓reduceIte]
            split <;> simp
          exact hne herr1_nil
      have hnot_lt4 : ¬((ipv4NormParts inp).length < 4) := by
        intro hlt
        have hne : ipv4NormErrs inp ≠ [] := by
          unfold ipv4NormErrs
          simp [hlt]
        exact hne herr1_nil
      have hparts_eq : ipv4NormParts inp = strSplitOnChar '.' inp := by
        unfold ipv4NormParts
        simp [hno_empty]
      rw [hparts_eq, herr1_nil] at h
      rw [hparts_eq] at hgt4 hnot_lt4
      have hlen4 : (strSplitOnChar '.' inp).length = 4 := by omega
      unfold ipv4ParserBody at h
      cases hpars : parseIPv4Parts (strSplitOnChar '.' inp) [] with
      | error _ => rw [hpars] at h; contradiction
      | ok pair =>
        rcases pair with ⟨numbers, errs2⟩
        simp only [hpars] at h
        have herr2_nil : errs2 = [] := by
          by_cases he : errs2 = []
          · exact he
          · exfalso
            by_cases hdrop : numbers.dropLast.any (fun n => n > 255) = true
            · simp [hdrop] at h
            · have hdrop_f : numbers.dropLast.any (fun n => n > 255) = false := Bool.eq_false_iff.mpr hdrop
              simp only [hdrop_f, Bool.false_eq_true, ↓reduceIte] at h
              cases hlast : numbers.getLast? with
              | none => simp [hlast] at h
              | some last =>
                simp only [hlast] at h
                by_cases hge : last ≥ 256 ^ (5 - numbers.length)
                · simp [hge] at h
                · simp only [hge, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  have : (if numbers.any (fun n => n > 255) = true then errs2 ++ [.ipv4OutOfRangePart] else errs2) ≠ [] := by
                    split <;> simp [he]
                  exact this h.2
        subst herr2_nil
        have hno_oor : numbers.any (fun n => n > 255) = false := by
          cases hany : numbers.any (fun n => n > 255) with
          | false => rfl
          | true =>
            exfalso
            simp only [hany, ↓reduceIte] at h
            by_cases hdrop : numbers.dropLast.any (fun n => n > 255) = true
            · simp [hdrop] at h
            · have hdrop_f : numbers.dropLast.any (fun n => n > 255) = false := Bool.eq_false_iff.mpr hdrop
              simp only [hdrop_f, Bool.false_eq_true, ↓reduceIte] at h
              cases hlast : numbers.getLast? with
              | none => simp [hlast] at h
              | some last =>
                simp only [hlast] at h
                by_cases hge : last ≥ 256 ^ (5 - numbers.length)
                · simp [hge] at h
                · have hge' : ¬(256 ^ (5 - numbers.length) ≤ last) := by omega
                  simp [hge'] at h
        simp only [hno_oor, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, hget⟩ := parseIPv4Parts_zero_errors hpars
        cases hsp : strSplitOnChar '.' inp with
        | nil => exact absurd hsp (strSplitOnChar_nonempty '.' inp)
        | cons p1 r1 =>
          cases r1 with
          | nil => simp [hsp] at hlen4
          | cons p2 r2 =>
            cases r2 with
            | nil => simp [hsp] at hlen4
            | cons p3 r3 =>
              cases r3 with
              | nil => simp [hsp] at hlen4
              | cons p4 r4 =>
                cases r4 with
                | cons _ _ => simp [hsp] at hlen4
                | nil =>
                  have hnum_len : numbers.length = 4 := by
                    have hl := parseIPv4Parts_length hpars
                    rw [hsp] at hl; simp at hl; exact hl
                  cases numbers with
                  | nil => simp at hnum_len
                  | cons n1 nr1 =>
                    cases nr1 with
                    | nil => simp at hnum_len
                    | cons n2 nr2 =>
                      cases nr2 with
                      | nil => simp at hnum_len
                      | cons n3 nr3 =>
                        cases nr3 with
                        | nil => simp at hnum_len
                        | cons n4 nr4 =>
                          cases nr4 with
                          | cons _ _ => simp at hnum_len
                          | nil =>
                            have hall_le : n1 ≤ 255 ∧ n2 ≤ 255 ∧ n3 ≤ 255 ∧ n4 ≤ 255 := by
                              rw [List.any_eq_false] at hno_oor
                              refine ⟨?_, ?_, ?_, ?_⟩
                              · have := hno_oor n1 (by simp); simp at this; omega
                              · have := hno_oor n2 (by simp); simp at this; omega
                              · have := hno_oor n3 (by simp); simp at this; omega
                              · have := hno_oor n4 (by simp); simp at this; omega
                            have hp1 : parseIPv4Number p1 = some (n1, false) := by
                              simpa [hsp] using hget 0 (by simp [hsp]) (by simp)
                            have hp2 : parseIPv4Number p2 = some (n2, false) := by
                              simpa [hsp] using hget 1 (by simp [hsp]) (by simp)
                            have hp3 : parseIPv4Number p3 = some (n3, false) := by
                              simpa [hsp] using hget 2 (by simp [hsp]) (by simp)
                            have hp4 : parseIPv4Number p4 = some (n4, false) := by
                              simpa [hsp] using hget 3 (by simp [hsp]) (by simp)
                            have hs1 : isShortestDecimalOctet p1 = true :=
                              parseIPv4Number_decimal_iff.mp ⟨n1, hp1, hall_le.1⟩
                            have hs2 : isShortestDecimalOctet p2 = true :=
                              parseIPv4Number_decimal_iff.mp ⟨n2, hp2, hall_le.2.1⟩
                            have hs3 : isShortestDecimalOctet p3 = true :=
                              parseIPv4Number_decimal_iff.mp ⟨n3, hp3, hall_le.2.2.1⟩
                            have hs4 : isShortestDecimalOctet p4 = true :=
                              parseIPv4Number_decimal_iff.mp ⟨n4, hp4, hall_le.2.2.2⟩
                            have he1 := parseIPv4Number_shortest_eq hs1
                            have he2 := parseIPv4Number_shortest_eq hs2
                            have he3 := parseIPv4Number_shortest_eq hs3
                            have he4 := parseIPv4Number_shortest_eq hs4
                            rw [hp1] at he1; rw [hp2] at he2; rw [hp3] at he3; rw [hp4] at he4
                            simp only [Option.some.injEq, Prod.mk.injEq, and_true] at he1 he2 he3 he4
                            have hvalid : IsValidIPv4String inp := by
                              simp [IsValidIPv4String, isValidIPv4String, hsp, hs1, hs2, hs3, hs4]
                            have had : addr = evalIPv4Octets n1 n2 n3 n4 := by
                              have hge_f : ¬(n4 ≥ 256 ^ (5 - ([n1, n2, n3, n4] : List Nat).length)) := by
                                simp; omega
                              have hn1 : ¬(n1 > 255) := by omega
                              have hn2 : ¬(n2 > 255) := by omega
                              have hn3 : ¬(n3 > 255) := by omega
                              simp only [List.dropLast, List.any_cons, List.any_nil,
                                hn1, hn2, hn3, decide_false, Bool.or_false, ↓reduceIte,
                                List.getLast?_cons_cons, List.getLast?_singleton, hge_f] at h
                              injection h with hok
                              have hsum : assembleIPv4 [n1, n2, n3] n4 0 = addr := congrArg Prod.fst hok
                              simp only [assembleIPv4] at hsum
                              unfold evalIPv4Octets
                              omega
                            refine ⟨hvalid, ?_⟩
                            unfold evalIPv4String
                            rw [hsp]
                            simpa [he1, he2, he3, he4] using had
  · rintro ⟨hvalid, rfl⟩
    unfold IsValidIPv4String isValidIPv4String at hvalid
    cases hsp : strSplitOnChar '.' inp with
    | nil => exact absurd hsp (strSplitOnChar_nonempty '.' inp)
    | cons p1 r1 =>
      cases r1 with
      | nil => simp [hsp] at hvalid
      | cons p2 r2 =>
        cases r2 with
        | nil => simp [hsp] at hvalid
        | cons p3 r3 =>
          cases r3 with
          | nil => simp [hsp] at hvalid
          | cons p4 r4 =>
            cases r4 with
            | cons _ _ => simp [hsp] at hvalid
            | nil =>
              rw [hsp] at hvalid
              simp only [Bool.and_eq_true] at hvalid
              have hs1 := hvalid.1.1.1
              have hs2 := hvalid.1.1.2
              have hs3 := hvalid.1.2
              have hs4 := hvalid.2
              obtain ⟨hp4_ne, _, _, _⟩ := isShortestDecimalOctet_nonempty_digits hs4
              have hl1 := (isShortestDecimalOctet_nonempty_digits hs1).2.2.1
              have hl2 := (isShortestDecimalOctet_nonempty_digits hs2).2.2.1
              have hl3 := (isShortestDecimalOctet_nonempty_digits hs3).2.2.1
              have hl4 := (isShortestDecimalOctet_nonempty_digits hs4).2.2.1
              have he1 := parseIPv4Number_shortest_eq hs1
              have he2 := parseIPv4Number_shortest_eq hs2
              have he3 := parseIPv4Number_shortest_eq hs3
              have he4 := parseIPv4Number_shortest_eq hs4
              have hparts_eq : ipv4NormParts inp = [p1, p2, p3, p4] := by
                unfold ipv4NormParts
                simp [hsp, hp4_ne]
              have herrs_eq : ipv4NormErrs inp = [] := by
                unfold ipv4NormErrs
                simp [hsp, hp4_ne, hparts_eq]
              have hlen_gt4 : ¬([p1, p2, p3, p4].length > 4) := by simp
              unfold ipv4Parser evalIPv4String
              simp only [hparts_eq, herrs_eq, hlen_gt4, ↓reduceIte, hsp]
              exact ipv4ParserBody_four_ok he1 he2 he3 he4 hl1 hl2 hl3 hl4


private theorem takeUpTo4Hex_val_upper {cs : List Char} {val len v l : Nat} {rest : List Char}
    (h : takeUpTo4Hex cs val len = (v, l, rest))
    (hlen : len ≤ 4) (hval : val < 16 ^ len) :
    v < 16 ^ l := by
  unfold takeUpTo4Hex at h
  split at h
  · cases cs with
    | nil =>
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩; exact hval
    | cons c rest0 =>
      dsimp only at h
      split at h
      · have hdig : hexDigitVal c < 16 := by
          by_cases ha : c.toNat ≤ 127
          · have htbl : (List.range 128).all (fun n => decide (hexDigitVal (Char.ofNat n) < 16)) = true := by
              decide
            have hmem : c.toNat ∈ List.range 128 := List.mem_range.mpr (Nat.lt_succ_of_le ha)
            have h := List.all_eq_true.mp htbl c.toNat hmem
            have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
            simpa [hch] using h
          · unfold hexDigitVal
            have hf1 : ('0' ≤ c && c ≤ '9') = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              right; change ¬(c.toNat ≤ '9'.toNat); have : ('9' : Char).toNat = 57 := rfl; omega
            have hf2 : ('A' ≤ c && c ≤ 'F') = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              right; change ¬(c.toNat ≤ 'F'.toNat); have : ('F' : Char).toNat = 70 := rfl; omega
            have hf3 : ('a' ≤ c && c ≤ 'f') = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              right; change ¬(c.toNat ≤ 'f'.toNat); have : ('f' : Char).toNat = 102 := rfl; omega
            simp [hf1, hf2, hf3]
        have hstep : val * 16 + hexDigitVal c < 16 ^ (len + 1) := by
          rw [Nat.pow_succ]
          omega
        exact takeUpTo4Hex_val_upper h (by omega) hstep
      · simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, _⟩; exact hval
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, _⟩; exact hval
termination_by 4 - len


private theorem consumeIPv4InIPv6Octet_bound {piece? : Option Nat} {cs : List Char}
    {v : Nat} {rest : List Char}
    (hp : ∀ p, piece? = some p → p ≤ 255)
    (h : consumeIPv4InIPv6Octet piece? cs = .ok (v, rest)) :
    v ≤ 255 := by
  induction cs generalizing piece? with
  | nil =>
    unfold consumeIPv4InIPv6Octet at h
    cases piece? with
    | none => simp at h
    | some p =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hp p rfl
  | cons c tl ih =>
    unfold consumeIPv4InIPv6Octet at h
    by_cases hdig : isAsciiDigit c = true
    · simp only [hdig, ↓reduceIte] at h
      have hnum : c.toNat - '0'.toNat ≤ 9 := by
        simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig
        have h9 : ('9' : Char).toNat = 57 := rfl
        have h0 : ('0' : Char).toNat = 48 := rfl
        have hle : c.toNat ≤ 57 := hdig.2
        have hge : 48 ≤ c.toNat := hdig.1
        omega
      cases piece? with
      | none =>
        exact ih (fun _ hsome => by injection hsome with hq; subst hq; omega) h
      | some p =>
        cases p with
        | zero => simp at h
        | succ p' =>
          have hzero : ('0' : Char).toNat = 48 := rfl
          rw [hzero] at h
          by_cases hgt : (p' + 1) * 10 + (c.toNat - 48) > 255
          · simp [hgt] at h
          · simp only [hgt, ↓reduceIte] at h
            exact ih (fun _ hsome => by injection hsome with hq; subst hq; omega) h
    · have hdig_f : isAsciiDigit c = false := Bool.eq_false_iff.mpr hdig
      simp only [hdig_f, Bool.false_eq_true, ↓reduceIte] at h
      cases piece? with
      | none => simp at h
      | some p =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact hp p rfl


private theorem parseIPv4InIPv6Loop_bound {seen : Nat} {cs : List Char}
    {octets : List Nat} {hi lo : Nat}
    (hoct : ∀ x ∈ octets, x ≤ 255)
    (h : parseIPv4InIPv6Loop seen cs octets = .ok (hi, lo)) :
    hi < 65536 ∧ lo < 65536 := by
  unfold parseIPv4InIPv6Loop at h
  cases cs with
  | nil =>
    dsimp only at h
    split at h
    · cases octets with
      | nil => simp at h
      | cons a r1 => cases r1 with
        | nil => simp at h
        | cons b r2 => cases r2 with
          | nil => simp at h
          | cons c r3 => cases r3 with
            | nil => simp at h
            | cons d r4 => cases r4 with
              | cons _ _ => simp at h
              | nil =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have ha : a ≤ 255 := hoct a (by simp)
                have hb : b ≤ 255 := hoct b (by simp)
                have hc : c ≤ 255 := hoct c (by simp)
                have hd : d ≤ 255 := hoct d (by simp)
                omega
    · contradiction
  | cons c rest =>
    dsimp only at h
    split at h
    · split at h
      · cases hc : consumeIPv4InIPv6Octet none rest with
        | error _ => simp [hc] at h
        | ok pair =>
          simp only [hc] at h
          have hv := consumeIPv4InIPv6Octet_bound (fun _ hp => by simp at hp) hc
          exact parseIPv4InIPv6Loop_bound (fun x hx => by
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hoct x hx
            · exact hv) h
      · contradiction
    · cases hc : consumeIPv4InIPv6Octet none (c :: rest) with
      | error _ => simp [hc] at h
      | ok pair =>
        simp only [hc] at h
        have hv := consumeIPv4InIPv6Octet_bound (fun _ hp => by simp at hp) hc
        exact parseIPv4InIPv6Loop_bound (fun x hx => by
          simp only [List.mem_singleton] at hx
          subst hx; exact hv) h
termination_by 4 - seen
decreasing_by
  all_goals
    simp_wf
    first | omega | (simp_all; omega)


private theorem listSwap_length {α : Type} (xs : List α) (i j : Nat) :
    (listSwap xs i j).length = xs.length := by
  unfold listSwap
  split <;> simp

private theorem mem_set_or {α : Type} (xs : List α) (k : Nat) (v x : α)
    (h : x ∈ xs.set k v) : x ∈ xs ∨ x = v := by
  induction xs generalizing k with
  | nil => simp [List.set] at h
  | cons a tl ih =>
    cases k with
    | zero =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | htl
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem a htl)
    | succ k' =>
      simp only [List.set, List.mem_cons] at h
      rcases h with rfl | htl
      · exact Or.inl List.mem_cons_self
      · rcases ih k' htl with ha | hb
        · exact Or.inl (List.mem_cons_of_mem a ha)
        · exact Or.inr hb

private theorem listSwap_mem {α : Type} {xs : List α} {i j : Nat} {x : α}
    (h : x ∈ listSwap xs i j) : x ∈ xs := by
  unfold listSwap at h
  cases hi : xs[i]? with
  | none => simpa [hi] using h
  | some vi =>
    cases hj : xs[j]? with
    | none => simpa [hi, hj] using h
    | some vj =>
      simp only [hi, hj] at h
      have hvi : vi ∈ xs := List.mem_of_getElem? hi
      have hvj : vj ∈ xs := List.mem_of_getElem? hj
      rcases mem_set_or (xs.set i vj) j vi x h with h1 | rfl
      · rcases mem_set_or xs i vj x h1 with h2 | rfl
        · exact h2
        · exact hvj
      · exact hvi


private theorem ipv6CompressSwapGo_props (compress : Nat) (a : List Nat) (pIdx swaps : Nat)
    (hlen : a.length = 8) (hbound : ∀ x ∈ a, x < 65536) :
    (ipv6CompressSwapGo compress a pIdx swaps).length = 8 ∧
    ∀ x ∈ ipv6CompressSwapGo compress a pIdx swaps, x < 65536 := by
  induction swaps generalizing a pIdx with
  | zero =>
    unfold ipv6CompressSwapGo
    simp only [Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hlen, hbound⟩
  | succ s ih =>
    unfold ipv6CompressSwapGo
    by_cases hp : pIdx != 0
    · simp only [hp, Nat.zero_lt_succ, decide_true, Bool.and_true, ↓reduceIte,
        Nat.add_sub_cancel]
      apply ih
      · rw [listSwap_length]; exact hlen
      · intro x hx; exact hbound x (listSwap_mem hx)
    · simp [hp]; exact ⟨hlen, hbound⟩


private theorem ipv6Loop_ok_props {cs : List Char} {addr : List Nat} {pieceIdx : Nat}
    {compress : Option Nat} {errs : List ValidationError}
    {addr' : List Nat} {pIdx' : Nat} {comp' : Option Nat} {errs' : List ValidationError}
    (hlen : addr.length = 8) (hbound : ∀ x ∈ addr, x < 65536)
    (h : ipv6Loop cs addr pieceIdx compress errs = .ok ((addr', pIdx', comp'), errs')) :
    addr'.length = 8 ∧ ∀ x ∈ addr', x < 65536 := by
  unfold ipv6Loop at h
  cases hcs : cs with
  | nil =>
    rw [hcs] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, _, _⟩, _⟩
    exact ⟨hlen, hbound⟩
  | cons c rest0 =>
    rw [hcs] at h
    dsimp only at h
    by_cases hp8 : pieceIdx == 8
    · simp [hp8] at h
    · simp only [hp8, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcol : c == ':'
      · simp only [hcol, ↓reduceIte] at h
        by_cases hcomp : compress.isSome = true
        · simp [hcomp] at h
        · have hcomp_f : compress.isSome = false := Bool.eq_false_iff.mpr hcomp
          simp only [hcomp_f, Bool.false_eq_true, ↓reduceIte] at h
          exact ipv6Loop_ok_props hlen hbound h
      · simp only [hcol, Bool.false_eq_true, ↓reduceIte] at h
        have hprops := takeUpTo4Hex_props (c :: rest0) 0 0 (by decide)
        have hval_lt : (takeUpTo4Hex (c :: rest0) 0 0).1 < 16 ^ (takeUpTo4Hex (c :: rest0) 0 0).2.1 := by
          rcases htk : takeUpTo4Hex (c :: rest0) 0 0 with ⟨v, l, r⟩
          exact takeUpTo4Hex_val_upper htk (by decide) (by decide)
        have hlen_le : (takeUpTo4Hex (c :: rest0) 0 0).2.1 ≤ 4 := hprops.1
        have hval65 : (takeUpTo4Hex (c :: rest0) 0 0).1 < 65536 := by
          have h16 : 16 ^ (takeUpTo4Hex (c :: rest0) 0 0).2.1 ≤ 65536 :=
            Nat.pow_le_pow_right (by decide) hlen_le
          omega
        split at h
        · split at h
          · contradiction
          · split at h
            · contradiction
            · cases hp4 : parseIPv4InIPv6Loop 0 (c :: rest0) [] with
              | error _ => rw [hp4] at h; contradiction
              | ok hl =>
                simp only [hp4, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨⟨rfl, _, _⟩, _⟩
                obtain ⟨hhi, hlo⟩ := parseIPv4InIPv6Loop_bound (fun _ hx => by simp at hx) hp4
                refine ⟨by simp [hlen], fun x hx => ?_⟩
                rcases mem_set_or (addr.set pieceIdx hl.1) (pieceIdx + 1) hl.2 x hx with hx1 | rfl
                · rcases mem_set_or addr pieceIdx hl.1 x hx1 with hx2 | rfl
                  · exact hbound x hx2
                  · exact hhi
                · exact hlo
        · rename_i afterColon hrest
          split at h
          · contradiction
          · have hlt_ac : afterColon.length < (c :: rest0).length := by
              have hlen_rest := hprops.2.2.2
              rw [hrest] at hlen_rest
              simp only [List.length_cons] at hlen_rest ⊢
              omega
            apply ipv6Loop_ok_props (by simp [hlen]) _ h
            intro x hx
            rcases mem_set_or addr pieceIdx (takeUpTo4Hex (c :: rest0) 0 0).1 x hx with hx' | rfl
            · exact hbound x hx'
            · exact hval65
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, _, _⟩, _⟩
          refine ⟨by simp [hlen], fun x hx => ?_⟩
          rcases mem_set_or addr pieceIdx (takeUpTo4Hex (c :: rest0) 0 0).1 x hx with hx' | rfl
          · exact hbound x hx'
          · exact hval65
        · contradiction
termination_by cs.length
decreasing_by
  all_goals simp_wf
  · subst hcs; simp only [List.length_cons]; omega
  · subst hcs; exact hlt_ac


theorem ipv6Parser_ok_props {inp : String} {addr : List Nat} {errs : List ValidationError}
    (h : ipv6Parser inp = .ok (addr, errs)) :
    addr.length = 8 ∧ ∀ x ∈ addr, x < 65536 := by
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
      simp only [hloop] at h
      have h0len : (List.replicate 8 0).length = 8 := by simp
      have h0bnd : ∀ x ∈ List.replicate 8 0, x < 65536 := by
        intro x hx; simp only [List.mem_replicate] at hx; omega
      obtain ⟨hlen', hbnd'⟩ := ipv6Loop_ok_props h0len h0bnd hloop
      cases comp' with
      | some comp =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact ipv6CompressSwapGo_props comp addr' 7 (pIdx' - comp) hlen' hbnd'
      | none =>
        dsimp only at h
        by_cases hne8 : (pIdx' != 8) = true
        · simp [hne8] at h
        · have hne8f : (pIdx' != 8) = false := Bool.eq_false_iff.mpr hne8
          simp only [hne8f, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact ⟨hlen', hbnd'⟩


private theorem hasLonePercent_cons_ne {c : Char} (hc : c ≠ '%') (rest : List Char) :
    hasLonePercent (c :: rest) = hasLonePercent rest := by
  have hne : (c == '%') = false := beq_false_of_ne hc
  simp [hasLonePercent, hne]

private theorem hasLonePercent_cons_pct (h1 h2 : Char) (rest : List Char) :
    hasLonePercent ('%' :: h1 :: h2 :: rest) =
      (!(isAsciiHexDigit h1 && isAsciiHexDigit h2) || hasLonePercent (h1 :: h2 :: rest)) :=
  rfl

private theorem isURLUnits_forbiddenHost_of_valid {cs : List Char}
    (hforb : ∀ c ∈ cs, isForbiddenHostCodePoint c = false)
    (hcp : ∀ c ∈ cs, isURLCodePoint c = true ∨ c = '%')
    (hlone : hasLonePercent cs = false) :
    isURLUnits isForbiddenHostCodePoint cs = true := by
  match cs with
  | [] => simp [isURLUnits]
  | c :: rest =>
    by_cases hpct : c = '%'
    · subst hpct
      cases rest with
      | nil => simp [hasLonePercent] at hlone
      | cons h1 r1 =>
        cases r1 with
        | nil => simp [hasLonePercent] at hlone
        | cons h2 r2 =>
          rw [hasLonePercent_cons_pct] at hlone
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hlone
          have hh1 := hlone.1.1
          have hh2 := hlone.1.2
          have hne1 : h1 ≠ '%' := fun heq => by subst heq; revert hh1; decide
          have hne2 : h2 ≠ '%' := fun heq => by subst heq; revert hh2; decide
          have hl2 : hasLonePercent r2 = false := by
            have htl := hlone.2
            rw [hasLonePercent_cons_ne hne1, hasLonePercent_cons_ne hne2] at htl
            exact htl
          have hpct_nf : isForbiddenHostCodePoint '%' = false := by decide
          have hsub : isURLUnits isForbiddenHostCodePoint r2 = true :=
            isURLUnits_forbiddenHost_of_valid
              (fun x hx => hforb x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
              (fun x hx => hcp x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
              hl2
          simp [isURLUnits, hpct_nf, hh1, hh2, hsub]
    · have hne_pct : (c == '%') = false := beq_false_of_ne hpct
      have hurl : isURLCodePoint c = true := by
        rcases hcp c List.mem_cons_self with hc | rfl
        · exact hc
        · exact absurd rfl hpct
      have hnf := hforb c List.mem_cons_self
      rw [hasLonePercent_cons_ne hpct] at hlone
      have hsub := isURLUnits_forbiddenHost_of_valid
        (fun x hx => hforb x (List.mem_cons_of_mem c hx))
        (fun x hx => hcp x (List.mem_cons_of_mem c hx))
        hlone
      unfold isURLUnits
      simp [hne_pct, hurl, hnf, hsub]
termination_by cs.length

private theorem valid_of_isURLUnits_forbiddenHost {cs : List Char}
    (hu : isURLUnits isForbiddenHostCodePoint cs = true) :
    (∀ c ∈ cs, isForbiddenHostCodePoint c = false) ∧
    (∀ c ∈ cs, isURLCodePoint c = true ∨ c = '%') ∧
    hasLonePercent cs = false := by
  obtain ⟨us, hv, hflat⟩ := isURLUnits_iff_exists.mp hu
  have hflat' := hflat
  rw [← hflat']
  clear hflat hflat'
  induction us with
  | nil => simp [URLUnit.flatten, hasLonePercent]
  | cons u rest ih =>
    simp only [ValidURLUnits, List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨ih1, ih2, ih3⟩ := ih hv.2
    cases u with
    | char c =>
      have hv1 := hv.1
      simp only [URLUnit.Valid, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hv1
      have hne_pct : c ≠ '%' := hv1.1.2
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [URLUnit.flatten, List.flatMap_cons, URLUnit.toChars, List.cons_append,
          List.nil_append, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hv1.2
        · exact ih1 x hx
      · intro x hx
        simp only [URLUnit.flatten, List.flatMap_cons, URLUnit.toChars, List.cons_append,
          List.nil_append, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inl hv1.1.1
        · exact ih2 x hx
      · simp only [URLUnit.flatten, List.flatMap_cons, URLUnit.toChars, List.cons_append,
          List.nil_append]
        rw [hasLonePercent_cons_ne hne_pct]
        exact ih3
    | pct h1 h2 =>
      have hv1 := hv.1
      simp only [URLUnit.Valid, Bool.and_eq_true, Bool.not_eq_true'] at hv1
      have hh1 := hv1.1.2
      have hh2 := hv1.2
      have hhex_props : ∀ {d : Char}, isAsciiHexDigit d = true →
          isForbiddenHostCodePoint d = false ∧ isURLCodePoint d = true ∧ d ≠ '%' := by
        intro d hd
        refine ⟨?_, ?_, ?_⟩
        · have ha := isAsciiChar_of_isAsciiHexDigit hd
          have hle : d.toNat ≤ 127 := of_decide_eq_true (by simpa [isAsciiChar] using ha)
          have hmem : d.toNat ∈ List.range 128 := List.mem_range.mpr (Nat.lt_succ_of_le hle)
          have htbl : (List.range 128).all (fun n => !isAsciiHexDigit (Char.ofNat n) || !isForbiddenHostCodePoint (Char.ofNat n)) = true := by
            decide
          have hall := List.all_eq_true.mp htbl d.toNat hmem
          have hch : Char.ofNat d.toNat = d := Char.toNat_inj.mp (char_ofNat_toNat_eq d.valid)
          simpa [hch, hd] using hall
        · have ha := isAsciiChar_of_isAsciiHexDigit hd
          have hle : d.toNat ≤ 127 := of_decide_eq_true (by simpa [isAsciiChar] using ha)
          have hmem : d.toNat ∈ List.range 128 := List.mem_range.mpr (Nat.lt_succ_of_le hle)
          have htbl : (List.range 128).all (fun n => !isAsciiHexDigit (Char.ofNat n) || isURLCodePoint (Char.ofNat n)) = true := by
            decide
          have hall := List.all_eq_true.mp htbl d.toNat hmem
          have hch : Char.ofNat d.toNat = d := Char.toNat_inj.mp (char_ofNat_toNat_eq d.valid)
          simpa [hch, hd] using hall
        · intro heq; subst heq; revert hd; decide
      obtain ⟨h1f, h1u, h1p⟩ := hhex_props hh1
      obtain ⟨h2f, h2u, h2p⟩ := hhex_props hh2
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [URLUnit.flatten, List.flatMap_cons, URLUnit.toChars, List.cons_append,
          List.nil_append, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact hv1.1.1
        · exact h1f
        · exact h2f
        · exact ih1 x hx
      · intro x hx
        simp only [URLUnit.flatten, List.flatMap_cons, URLUnit.toChars, List.cons_append,
          List.nil_append, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact Or.inr rfl
        · exact Or.inl h1u
        · exact Or.inl h2u
        · exact ih2 x hx
      · simp only [URLUnit.flatten, List.flatMap_cons, URLUnit.toChars, List.cons_append,
          List.nil_append]
        rw [hasLonePercent_cons_pct, hh1, hh2]
        simp only [Bool.and_true, Bool.not_true, Bool.false_or]
        rw [hasLonePercent_cons_ne h1p, hasLonePercent_cons_ne h2p]
        exact ih3


theorem opaqueHostParser_ok_props {inp : String} {h : Host} {errs : List ValidationError}
    (hok : opaqueHostParser inp = .ok (h, errs)) :
    (h = .empty ∧ inp = "") ∨
    (∃ s, h = .opaque s ∧ s ≠ "" ∧ isAsciiString s = true ∧
      ∀ c ∈ s.toList, isForbiddenHostCodePoint c = false) := by
  unfold opaqueHostParser at hok
  dsimp only at hok
  split at hok
  · contradiction
  · rename_i hnoforb
    have hnf_all : ∀ c ∈ inp.toList, isForbiddenHostCodePoint c = false := by
      intro c hc
      have hfa := Bool.eq_false_iff.mpr hnoforb
      rw [List.any_eq_false] at hfa
      exact Bool.eq_false_iff.mpr (hfa c hc)
    split at hok
    · rename_i hemp
      simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, _⟩
      left
      refine ⟨rfl, ?_⟩
      by_cases hinp : inp = ""
      · exact hinp
      · exfalso
        have hne := utf8PercentEncode_nonempty hinp inC0ControlEncodeSet
        exact hne (beq_iff_eq.mp hemp)
    · rename_i hne_emp
      simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, _⟩
      right
      refine ⟨utf8PercentEncode inp inC0ControlEncodeSet, rfl, ?_, ?_, ?_⟩
      · exact fun heq => hne_emp (by simp [heq])
      · exact utf8PercentEncode_isAscii (fun b hb => inC0ControlEncodeSet_gt_7E hb) inp
      · intro c hc
        have htable : (List.range 16).all (fun n =>
            !isForbiddenHostCodePoint (upperHexDigit n)) = true := by
          decide
        have hhex_nf : ∀ n : Nat, isForbiddenHostCodePoint (upperHexDigit n) = false := by
          intro n
          have hmem : n % 16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt n (by decide))
          have h := List.all_eq_true.mp htable (n % 16) hmem
          have hm : upperHexDigit n = upperHexDigit (n % 16) := by unfold upperHexDigit; simp
          rw [hm]; simpa using h
        have hpct_nf : isForbiddenHostCodePoint '%' = false := by decide
        simp only [utf8PercentEncode, String.toList_ofList] at hc
        suffices hsuff : ∀ cs : List Char,
            (∀ x ∈ cs, isForbiddenHostCodePoint x = false) →
            ∀ y ∈ percentEncodeBytes inC0ControlEncodeSet (utf8EncodeChars cs),
              isForbiddenHostCodePoint y = false by
          exact hsuff inp.toList hnf_all c hc
        intro cs hcs y hy
        simp only [utf8EncodeChars, percentEncodeBytes, List.mem_flatMap] at hy
        rcases hy with ⟨b, hb, hyb⟩
        rcases hb with ⟨x, hx, hbx⟩
        split at hyb
        · simp only [percentEncodeByteChars, List.mem_cons, List.not_mem_nil, or_false] at hyb
          rcases hyb with rfl | rfl | rfl
          · exact hpct_nf
          · exact hhex_nf _
          · exact hhex_nf _
        · rename_i hnot
          simp only [List.mem_singleton] at hyb
          subst hyb
          have hle7e : b.toNat ≤ 0x7E := by
            by_cases hgt : b > 0x7E
            · exact absurd (inC0ControlEncodeSet_gt_7E hgt) hnot
            · change ¬(b.toNat > 0x7E) at hgt; omega
          rcases utf8EncodeChar_spec x with ⟨hx_le, hxeq⟩ | ⟨hx_gt, _⟩
          · rw [hxeq, List.mem_singleton] at hbx
            subst hbx
            have hto : (UInt8.ofNat x.toNat).toNat = x.toNat := by simp; omega
            have hch : Char.ofNat (UInt8.ofNat x.toNat).toNat = x :=
              Char.toNat_inj.mp (by rw [hto]; exact char_ofNat_toNat_eq x.valid)
            rw [hch]
            exact hcs x hx
          · have h80 := utf8EncodeChar_nonascii_ge_80 hx_gt b hbx
            have h128 : (0x80 : UInt8).toNat = 128 := rfl
            have hge : (0x80 : UInt8).toNat ≤ b.toNat := h80
            omega

theorem opaqueHostParser_zero_errors_iff {inp : String} {h : Host} :
    opaqueHostParser inp = .ok (h, []) ↔
      isURLUnits isForbiddenHostCodePoint inp.toList = true ∧
      h = if inp == "" then .empty else .opaque (utf8PercentEncode inp inC0ControlEncodeSet) := by
  unfold opaqueHostParser
  by_cases hfb : inp.toList.any isForbiddenHostCodePoint = true
  · constructor
    · intro hok; simp [hfb] at hok
    · rintro ⟨hu, _⟩
      obtain ⟨hforb, _, _⟩ := valid_of_isURLUnits_forbiddenHost hu
      rw [List.any_eq_true] at hfb
      rcases hfb with ⟨c, hc, hf⟩
      rw [hforb c hc] at hf; contradiction
  · have hfb_f : inp.toList.any isForbiddenHostCodePoint = false := Bool.eq_false_iff.mpr hfb
    have hfb_all : ∀ c ∈ inp.toList, isForbiddenHostCodePoint c = false := by
      rw [List.any_eq_false] at hfb_f
      intro c hc; exact Bool.eq_false_iff.mpr (hfb_f c hc)
    simp only [hfb_f, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hok
      have herr1_nil : inp.toList.any (fun c => !isURLCodePoint c && c != '%') = false := by
        cases h1 : inp.toList.any (fun c => !isURLCodePoint c && c != '%') with
        | false => rfl
        | true =>
          exfalso
          simp only [h1, ↓reduceIte] at hok
          cases h2 : hasLonePercent inp.toList <;>
            by_cases hemp : utf8PercentEncode inp inC0ControlEncodeSet == "" <;>
            simp [h2, hemp] at hok
      have herr2_nil : hasLonePercent inp.toList = false := by
        cases h2 : hasLonePercent inp.toList with
        | false => rfl
        | true =>
          exfalso
          simp only [herr1_nil, Bool.false_eq_true, ↓reduceIte, h2] at hok
          by_cases hemp : utf8PercentEncode inp inC0ControlEncodeSet == "" <;> simp [hemp] at hok
      have hcp_all : ∀ c ∈ inp.toList, isURLCodePoint c = true ∨ c = '%' := by
        rw [List.any_eq_false] at herr1_nil
        intro c hc
        have hn := herr1_nil c hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hn
        by_cases hp : c = '%'
        · exact Or.inr hp
        · left
          cases hu : isURLCodePoint c with
          | true => rfl
          | false => exact absurd ⟨hu, hp⟩ hn
      have hu := isURLUnits_forbiddenHost_of_valid hfb_all hcp_all herr2_nil
      refine ⟨hu, ?_⟩
      simp only [herr1_nil, herr2_nil, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hemp : inp = ""
      · subst hemp
        have henc : utf8PercentEncode "" inC0ControlEncodeSet = "" := by
          apply String.toList_inj.mp
          simp [utf8PercentEncode, utf8EncodeString, utf8EncodeChars, percentEncodeBytes]
        simp only [henc, beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
        simpa using hok.1.symm
      · have henc_ne := utf8PercentEncode_nonempty hemp inC0ControlEncodeSet
        have henc_b : (utf8PercentEncode inp inC0ControlEncodeSet == "") = false :=
          beq_false_of_ne henc_ne
        have hinp_b : (inp == "") = false := beq_false_of_ne hemp
        simp only [henc_b, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq,
          Prod.mk.injEq] at hok
        simp only [hinp_b, Bool.false_eq_true, ↓reduceIte]
        exact hok.1.symm
    · rintro ⟨hu, rfl⟩
      obtain ⟨_, hcp, hlone⟩ := valid_of_isURLUnits_forbiddenHost hu
      have herr1 : inp.toList.any (fun c => !isURLCodePoint c && c != '%') = false := by
        rw [List.any_eq_false]
        intro c hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
        intro ⟨hnu, hnp⟩
        rcases hcp c hc with h1 | h2
        · rw [h1] at hnu; contradiction
        · exact hnp h2
      simp only [herr1, hlone, Bool.false_eq_true, ↓reduceIte]
      by_cases hemp : inp = ""
      · subst hemp
        have henc : utf8PercentEncode "" inC0ControlEncodeSet = "" := by
          apply String.toList_inj.mp
          simp [utf8PercentEncode, utf8EncodeString, utf8EncodeChars, percentEncodeBytes]
        simp [henc]
      · have henc_ne := utf8PercentEncode_nonempty hemp inC0ControlEncodeSet
        have henc_b : (utf8PercentEncode inp inC0ControlEncodeSet == "") = false :=
          beq_false_of_ne henc_ne
        have hinp_b : (inp == "") = false := beq_false_of_ne hemp
        simp [henc_b, hinp_b]

theorem opaqueHostParser_zero_errors_empty :
    opaqueHostParser "" = .ok (.empty, []) := by
  apply opaqueHostParser_zero_errors_iff.mpr
  refine ⟨by simp [isURLUnits], ?_⟩
  simp

theorem opaqueHostParser_zero_errors_nonempty {inp s : String} (hne : inp ≠ "") :
    opaqueHostParser inp = .ok (.opaque s, []) ↔
      isURLUnits isForbiddenHostCodePoint inp.toList = true ∧
      s = utf8PercentEncode inp inC0ControlEncodeSet := by
  rw [opaqueHostParser_zero_errors_iff]
  have hinp_b : (inp == "") = false := beq_false_of_ne hne
  simp only [hinp_b, Bool.false_eq_true, ↓reduceIte, Host.opaque.injEq, eq_comm]


private theorem hostParserNonBracket_ok_props {u : UTS46} {chk : Bool} {inp : String}
    {isOpaque : Bool} {h : Host} {errs : List ValidationError}
    (hok : hostParserNonBracket u chk inp isOpaque = .ok (h, errs))
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true) :
    Host.IsValidProps h := by
  unfold hostParserNonBracket at hok
  by_cases hop : isOpaque = true
  · subst hop
    simp only [↓reduceIte] at hok
    rcases opaqueHostParser_ok_props hok with ⟨rfl, _⟩ | ⟨s, rfl, hs⟩
    · trivial
    · exact hs
  · have hopf : isOpaque = false := Bool.eq_false_iff.mpr hop
    simp only [hopf, Bool.false_eq_true, ↓reduceIte] at hok
    cases hdom : domainParser u (utf8DecodeWithoutBOM (percentDecodeString inp)) false with
    | error _ => rw [hdom] at hok; contradiction
    | ok pair =>
      rcases pair with ⟨ad, de⟩
      simp only [hdom] at hok
      by_cases hend : endsInNumber ad = true
      · simp only [hend, ↓reduceIte] at hok
        cases hv4 : ipv4Parser ad with
        | error _ => rw [hv4] at hok; contradiction
        | ok p4 =>
          simp only [hv4, Except.ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, _⟩
          exact ipv4Parser_ok_bound hv4
      · have hendf : endsInNumber ad = false := Bool.eq_false_iff.mpr hend
        simp only [hendf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, _⟩
        obtain ⟨hne, ha, hnf⟩ := domainParser_ok_props hdom hToASCIIAscii
        exact ⟨hne, ha, hnf, hendf⟩

theorem hostParserCore_ok_props {u : UTS46} {chk : Bool} {inp : String} {isOpaque : Bool}
    {h : Host} {errs : List ValidationError}
    (hok : hostParserCore u chk inp isOpaque = .ok (h, errs))
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true) :
    Host.IsValidProps h := by
  unfold hostParserCore at hok
  cases hlist : inp.toList with
  | nil =>
    simp only [hlist] at hok
    exact hostParserNonBracket_ok_props hok hToASCIIAscii
  | cons c rest =>
    simp only [hlist] at hok
    by_cases hbr : c == '['
    · simp only [hbr, ↓reduceIte] at hok
      by_cases hclose : rest.getLast? != some ']'
      · simp [hclose] at hok
      · simp only [hclose, Bool.false_eq_true, ↓reduceIte] at hok
        cases hv6 : ipv6Parser (String.ofList rest.dropLast) with
        | error _ => rw [hv6] at hok; contradiction
        | ok p6 =>
          simp only [hv6, Except.ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, _⟩
          exact ipv6Parser_ok_props hv6
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hok
      exact hostParserNonBracket_ok_props hok hToASCIIAscii

end URL
