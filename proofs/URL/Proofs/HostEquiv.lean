import URL.Proofs.HostGrammar

/-!
# Host Grammar Equivalence (`url.bs` lines 1024-1500)

Proves soundness, semantic component alignment, completeness, and unambiguity between
the host grammar (`ValidHostDerivation`, `ValidOpaqueHostDerivation`) and the patched host
parser (`hostParser_patched`):
- `ipv6Parser_zero_errors_sound` / `ipv6Parser_zero_errors_complete`
- `hostParser_patched_sound` / `hostParser_patched_complete` / `hostParser_patched_zero_errors_iff`
- `opaqueHostParser_sound` / `opaqueHostParser_complete` / `hostParser_patched_opaque_empty`
-/

namespace URL

/-! ## Helpers for list slicing and `ipv6CompressSwap` -/

/-- Set a contiguous slice of elements starting at `idx`. -/
def setSlice (a : List Nat) (idx : Nat) : List Nat → List Nat
  | [] => a
  | x :: xs => setSlice (a.set idx x) (idx + 1) xs

theorem setSlice_append (a : List Nat) (idx : Nat) (xs ys : List Nat) :
    setSlice a idx (xs ++ ys) = setSlice (setSlice a idx xs) (idx + xs.length) ys := by
  induction xs generalizing a idx with
  | nil => simp [setSlice]
  | cons x tl ih =>
    simp only [List.cons_append, setSlice, List.length_cons]
    rw [ih (a.set idx x) (idx + 1)]
    have heq : idx + 1 + tl.length = idx + (tl.length + 1) := by omega
    rw [heq]

private theorem list_set_append_cons {α : Type} (pre tl : List α) (x v : α) :
    (pre ++ x :: tl).set pre.length v = pre ++ v :: tl := by
  induction pre with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, List.length_cons, List.set_cons_succ]
    exact congrArg (a :: ·) ih

private theorem list_getElem?_append_cons {α : Type} (pre tl : List α) (x : α) :
    (pre ++ x :: tl)[pre.length]? = some x := by
  induction pre with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, List.length_cons, List.getElem?_cons_succ]
    exact ih

private theorem list_set_self_of_getElem? {α : Type} (xs : List α) (i : Nat) (v : α)
    (h : xs[i]? = some v) : xs.set i v = xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; rfl
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ]
      exact congrArg (a :: ·) (ih k h)

private theorem listSwap_eq_self {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    listSwap xs i i = xs := by
  unfold listSwap
  cases hxi : xs[i]? with
  | none =>
    exfalso
    have : xs[i]? = some xs[i] := List.getElem?_eq_getElem h
    rw [hxi] at this; contradiction
  | some vi =>
    simp [list_set_self_of_getElem? xs i vi hxi]

private theorem listSwap_middle {α : Type} (a z b : List α) (x y : α) :
    listSwap (a ++ [x] ++ z ++ [y] ++ b) (a.length + 1 + z.length) a.length =
      a ++ [y] ++ z ++ [x] ++ b := by
  unfold listSwap
  have h1 : (a ++ [x] ++ z ++ [y] ++ b) = (a ++ x :: z) ++ y :: b := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hlen1 : (a ++ x :: z).length = a.length + 1 + z.length := by
    simp; omega
  have hget_i : (a ++ [x] ++ z ++ [y] ++ b)[a.length + 1 + z.length]? = some y := by
    rw [h1, ← hlen1]
    exact list_getElem?_append_cons (a ++ x :: z) b y
  have h2 : (a ++ [x] ++ z ++ [y] ++ b) = a ++ x :: (z ++ y :: b) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hget_j : (a ++ [x] ++ z ++ [y] ++ b)[a.length]? = some x := by
    rw [h2]
    exact list_getElem?_append_cons a (z ++ y :: b) x
  simp only [hget_i, hget_j]
  have hset1 : (a ++ [x] ++ z ++ [y] ++ b).set (a.length + 1 + z.length) x =
      a ++ x :: (z ++ x :: b) := by
    rw [h1, ← hlen1, list_set_append_cons]
    simp [List.append_assoc]
  rw [hset1, list_set_append_cons]
  simp [List.append_assoc]

private theorem list_take_succ_eq_append {α : Type} (k : Nat) (xs : List α) (h : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]] := by
  induction xs generalizing k with
  | nil => simp at h
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' < t.length := by simpa using h
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (a :: ·) (ih k' hk')

private theorem list_replicate_succ_append {α : Type} (n : Nat) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => simp
  | succ k ih =>
    conv => lhs; rw [List.replicate_succ, ih]
    rw [← List.cons_append, ← List.replicate_succ]

theorem setSlice_replicate_prefix (pre vals : List Nat) (k : Nat) (h : vals.length ≤ k) :
    setSlice (pre ++ List.replicate k 0) pre.length vals =
      pre ++ vals ++ List.replicate (k - vals.length) 0 := by
  induction vals generalizing pre k with
  | nil => simp [setSlice]
  | cons v vs ih =>
    cases k with
    | zero => simp at h
    | succ k' =>
      have hk : vs.length ≤ k' := by simpa using h
      simp only [setSlice, List.length_cons]
      rw [List.replicate_succ, list_set_append_cons]
      have hre : pre ++ v :: List.replicate k' 0 = (pre ++ [v]) ++ List.replicate k' 0 := by
        simp [List.append_assoc]
      rw [hre]
      have ih' := ih (pre ++ [v]) k' hk
      simp only [List.length_append, List.length_cons, List.length_nil] at ih'
      rw [ih']
      simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_sub_add_right]

theorem ipv6CompressSwapGo_spec (lhs rhs : List Nat) (hlen : lhs.length + rhs.length ≤ 7)
    (s : Nat) (hs : s ≤ rhs.length) :
    let z := 7 - lhs.length - rhs.length
    let a := lhs ++ [0] ++ rhs.take s ++ List.replicate z 0 ++ rhs.drop s
    ipv6CompressSwapGo (lhs.length + 1) a (7 + s - rhs.length) s =
      lhs ++ List.replicate (8 - lhs.length - rhs.length) 0 ++ rhs := by
  induction s with
  | zero =>
    intro z a
    unfold ipv6CompressSwapGo
    simp only [Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hrep : [0] ++ List.replicate (7 - lhs.length - rhs.length) 0 =
        List.replicate (8 - lhs.length - rhs.length) 0 := by
      have h8 : 8 - lhs.length - rhs.length = (7 - lhs.length - rhs.length) + 1 := by omega
      rw [h8, List.replicate_succ]
      simp
    simp only [a, z, List.take_zero, List.drop_zero, List.append_nil]
    rw [List.append_assoc lhs [0], hrep]
  | succ k ih =>
    intro z a
    have hk : k ≤ rhs.length := by omega
    have hpIdx_pos : 7 + (k + 1) - rhs.length ≠ 0 := by omega
    have hpIdx_bne : ((7 + (k + 1) - rhs.length) != 0) = true := bne_iff_ne.mpr hpIdx_pos
    unfold ipv6CompressSwapGo
    simp only [hpIdx_bne, Nat.zero_lt_succ, decide_true, Bool.and_true, ↓reduceIte,
      Nat.add_sub_cancel]
    have hsub : 7 + (k + 1) - rhs.length - 1 = 7 + k - rhs.length := by omega
    rw [hsub]
    have hlen_rhs_lt : k < rhs.length := by omega
    have htake : rhs.take (k + 1) = rhs.take k ++ [rhs[k]] := list_take_succ_eq_append k rhs hlen_rhs_lt
    have hdrop : rhs.drop k = rhs[k] :: rhs.drop (k + 1) := List.drop_eq_getElem_cons hlen_rhs_lt
    by_cases hseven : lhs.length + rhs.length = 7
    · have hz0 : z = 0 := by simp only [z]; omega
      have hj_eq_p : lhs.length + 1 + (k + 1) - 1 = 7 + (k + 1) - rhs.length := by omega
      have hlen_a : a.length = 8 := by
        simp only [a, z, List.length_append, List.length_cons, List.length_nil, List.length_take,
          List.length_replicate, List.length_drop]
        omega
      have hp_lt : 7 + (k + 1) - rhs.length < a.length := by rw [hlen_a]; omega
      rw [hj_eq_p, listSwap_eq_self a (7 + (k + 1) - rhs.length) hp_lt]
      have ha_eq : a = lhs ++ [0] ++ rhs.take k ++ List.replicate z 0 ++ rhs.drop k := by
        simp only [a, hz0, List.replicate_zero, List.append_nil]
        rw [htake, hdrop]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [ha_eq]
      exact ih hk
    · have hz_pos : z ≥ 1 := by simp only [z]; omega
      have hz_eq : List.replicate z 0 = List.replicate (z - 1) 0 ++ [0] := by
        have hz1 : z = (z - 1) + 1 := by omega
        calc
          List.replicate z 0 = List.replicate ((z - 1) + 1) 0 := by rw [← hz1]
          _ = List.replicate (z - 1) 0 ++ [0] := list_replicate_succ_append (z - 1) 0
      have ha_mid : a =
          (lhs ++ [0] ++ rhs.take k) ++ [rhs[k]] ++ List.replicate (z - 1) 0 ++ [0] ++ rhs.drop (k + 1) := by
        simp only [a]
        rw [htake, hz_eq]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hpref_len : (lhs ++ [0] ++ rhs.take k).length = lhs.length + 1 + k := by
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_take]
        omega
      have hj_eq : lhs.length + 1 + (k + 1) - 1 = (lhs ++ [0] ++ rhs.take k).length := by
        rw [hpref_len]; omega
      have hp_eq : 7 + (k + 1) - rhs.length =
          (lhs ++ [0] ++ rhs.take k).length + 1 + (List.replicate (z - 1) 0).length := by
        rw [hpref_len, List.length_replicate]
        simp only [z]; omega
      have hswap : listSwap a (7 + (k + 1) - rhs.length) (lhs.length + 1 + (k + 1) - 1) =
          lhs ++ [0] ++ rhs.take k ++ List.replicate z 0 ++ rhs.drop k := by
        have hz_cons : 0 :: List.replicate (z - 1) 0 = List.replicate z 0 := by
          have hz1 : z = (z - 1) + 1 := by omega
          conv => rhs; rw [hz1, List.replicate_succ]
        have hmid : 0 :: (List.replicate (z - 1) 0 ++ (rhs[k] :: rhs.drop (k + 1))) =
            List.replicate z 0 ++ (rhs[k] :: rhs.drop (k + 1)) := by
          rw [← List.cons_append, hz_cons]
        rw [ha_mid, hp_eq, hj_eq, listSwap_middle, hdrop]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [hmid]
      rw [hswap]
      exact ih hk

theorem ipv6CompressSwap_spec (lhs rhs : List Nat) (hlen : lhs.length + rhs.length ≤ 7) :
    let addr := lhs ++ [0] ++ rhs ++ List.replicate (7 - lhs.length - rhs.length) 0
    ipv6CompressSwap addr (lhs.length + 1) (lhs.length + 1 + rhs.length) =
      lhs ++ List.replicate (8 - lhs.length - rhs.length) 0 ++ rhs := by
  intro addr
  unfold ipv6CompressSwap
  have hsub : lhs.length + 1 + rhs.length - (lhs.length + 1) = rhs.length := by omega
  rw [hsub]
  have hspec := ipv6CompressSwapGo_spec lhs rhs hlen rhs.length (Nat.le_refl _)
  simp only [List.take_length, List.drop_length, List.append_nil] at hspec
  have hp7 : 7 + rhs.length - rhs.length = 7 := by omega
  rw [hp7] at hspec
  exact hspec

/-! ## Hex piece tokenization (`takeUpTo4Hex`) -/

private theorem takeUpTo4Hex_of_chars_aux (cs : List Char) (acc len : Nat) (tail : List Char)
    (hhex : ∀ c ∈ cs, isAsciiHexDigit c = true) (hlen : len + cs.length ≤ 4)
    (htail : tail = [] ∨ ∃ c' cs', tail = c' :: cs' ∧ isAsciiHexDigit c' = false) :
    takeUpTo4Hex (cs ++ tail) acc len =
      (cs.foldl (fun a c => a * 16 + hexDigitVal c) acc, len + cs.length, tail) := by
  induction cs generalizing acc len with
  | nil =>
    simp only [List.nil_append, List.foldl_nil]
    unfold takeUpTo4Hex
    by_cases hlt : len < 4
    · simp only [hlt, ↓reduceDIte]
      rcases htail with rfl | ⟨c', cs', rfl, hc'⟩
      · rfl
      · simp [hc']
    · simp [hlt]
  | cons c rest ih =>
    have hc : isAsciiHexDigit c = true := hhex c (by simp)
    have hrest : ∀ x ∈ rest, isAsciiHexDigit x = true := fun x hx => hhex x (by simp [hx])
    have hlt : len < 4 := by simp only [List.length_cons] at hlen; omega
    unfold takeUpTo4Hex
    simp only [hlt, ↓reduceDIte, List.cons_append, hc, ↓reduceIte]
    have hlen' : (len + 1) + rest.length ≤ 4 := by simp only [List.length_cons] at hlen; omega
    have ih' := ih (acc * 16 + hexDigitVal c) (len + 1) hrest hlen'
    simp only [List.length_cons, List.foldl_cons]
    have heq : len + 1 + rest.length = len + (rest.length + 1) := by omega
    rw [ih', heq]

theorem takeUpTo4Hex_of_piece {p : String} (hp : isValidIPv6Piece p = true) (tail : List Char)
    (htail : tail = [] ∨ ∃ c' cs', tail = c' :: cs' ∧ isAsciiHexDigit c' = false) :
    takeUpTo4Hex (p.toList ++ tail) 0 0 =
      (parseHexDigits p.toList, p.toList.length, tail) := by
  obtain ⟨_, _, hlen, hhex, _, _⟩ := isValidIPv6Piece_props hp
  have h := takeUpTo4Hex_of_chars_aux p.toList 0 0 tail hhex (by omega) htail
  simpa [parseHexDigits] using h

private theorem takeUpTo4Hex_to_chars_aux (cs : List Char) (acc len val l : Nat) (rest : List Char)
    (hlen : len ≤ 4) (h : takeUpTo4Hex cs acc len = (val, l, rest)) :
    ∃ pfx : List Char, cs = pfx ++ rest ∧ pfx.length + len = l ∧
      val = pfx.foldl (fun a c => a * 16 + hexDigitVal c) acc ∧
      (∀ c ∈ pfx, isAsciiHexDigit c = true) ∧ l ≤ 4 := by
  unfold takeUpTo4Hex at h
  by_cases hlt : len < 4
  · simp only [hlt, ↓reduceDIte] at h
    cases cs with
    | nil =>
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨[], rfl, by simp, rfl, fun _ hm => by simp at hm, hlen⟩
    | cons c tl =>
      by_cases hc : isAsciiHexDigit c = true
      · simp only [hc, ↓reduceIte] at h
        obtain ⟨pfx, hp_eq, hp_len, hval, hp_hex, hl4⟩ :=
          takeUpTo4Hex_to_chars_aux tl (acc * 16 + hexDigitVal c) (len + 1) val l rest (by omega) h
        refine ⟨c :: pfx, by simp [hp_eq], by simp only [List.length_cons]; omega,
          by simpa using hval, ?_, hl4⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hc
        · exact hp_hex x hx'
      · have hcf : isAsciiHexDigit c = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[], rfl, by simp, rfl, fun _ hm => by simp at hm, hlen⟩
  · simp only [hlt, ↓reduceDIte, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨[], rfl, by simp, rfl, fun _ hm => by simp at hm, hlen⟩
termination_by cs.length

theorem takeUpTo4Hex_to_piece {cs : List Char} {val len : Nat} {rest : List Char}
    (h : takeUpTo4Hex cs 0 0 = (val, len, rest))
    (hlen1 : len ≥ 1) (hnz : ¬ (len > 1 ∧ val < 16 ^ (len - 1))) :
    ∃ p : String, cs = p.toList ++ rest ∧ isValidIPv6Piece p = true ∧
      parseHexDigits p.toList = val ∧ p.toList.length = len := by
  obtain ⟨pfx, hp_eq, hp_len, hval, hp_hex, hl4⟩ :=
    takeUpTo4Hex_to_chars_aux cs 0 0 val len rest (by omega) h
  have hp_len' : pfx.length = len := by omega
  have hval' : val = parseHexDigits pfx := by simpa [parseHexDigits] using hval
  refine ⟨String.ofList pfx, by simpa [String.toList_ofList] using hp_eq, ?_,
    by simpa [String.toList_ofList] using hval'.symm, by simpa [String.toList_ofList] using hp_len'⟩
  unfold isValidIPv6Piece
  rw [String.toList_ofList]
  cases hpfx : pfx with
  | nil => rw [hpfx] at hp_len'; simp at hp_len'; omega
  | cons c tl =>
    cases tl with
    | nil => exact hp_hex c (by simp [hpfx])
    | cons d tl2 =>
      have hc_ne : c ≠ '0' := by
        intro hc0
        subst hc0
        have hlt_pow : parseHexDigits (d :: tl2) < 16 ^ (d :: tl2).length :=
          parseHexDigits_lt_pow (fun x hx => hp_hex x (by simp [hpfx, hx]))
        have h0_eq : parseHexDigits ('0' :: d :: tl2) = parseHexDigits (d :: tl2) := by
          unfold parseHexDigits
          rw [List.foldl_cons]
          have h0v : hexDigitVal '0' = 0 := by decide
          simp [h0v]
        rw [hpfx] at hval' hp_len'
        rw [h0_eq] at hval'
        have hlen_gt1 : len > 1 := by simp only [List.length_cons] at hp_len'; omega
        have hsub : len - 1 = (d :: tl2).length := by rw [List.length_cons] at hp_len'; omega
        rw [hsub] at hnz
        exact hnz ⟨hlen_gt1, hval' ▸ hlt_pow⟩
      have hc_bne : (c != '0') = true := bne_iff_ne.mpr hc_ne
      have htl2_len : tl2.length ≤ 2 := by
        rw [hpfx, List.length_cons, List.length_cons] at hp_len'; omega
      have hall : (c :: d :: tl2).all isAsciiHexDigit = true := by
        rw [List.all_eq_true]
        intro x hx
        exact hp_hex x (by simp [hpfx, hx])
      simp [hc_bne, htl2_len, hall]

/-! ## `splitOnChar` join/split helpers & `parseIPv4InIPv6Loop` equivalence -/

/-- Inverse of `splitOnChar`: join non-empty list of segments with separator `sep`. -/
def joinWithChar (sep : Char) : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: y :: rest => x ++ sep :: joinWithChar sep (y :: rest)

theorem joinWithChar_splitOnChar (sep : Char) (cs : List Char) :
    joinWithChar sep (splitOnChar sep cs) = cs := by
  induction cs with
  | nil => simp [splitOnChar, joinWithChar]
  | cons c rest ih =>
    unfold splitOnChar
    by_cases hc : c = sep
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hs : splitOnChar c rest with
      | nil => exact absurd hs (splitOnChar_nonempty c rest)
      | cons y ys =>
        rw [hs] at ih
        simp [joinWithChar, ih]
    · have hne : (c == sep) = false := beq_false_of_ne hc
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hs : splitOnChar sep rest with
      | nil => exact absurd hs (splitOnChar_nonempty sep rest)
      | cons y ys =>
        rw [hs] at ih
        cases ys with
        | nil => simp [joinWithChar] at ih ⊢; exact ih
        | cons z zs =>
          simp only [joinWithChar] at ih ⊢
          simp [ih]

private theorem splitOnChar_of_not_mem (sep : Char) (p : List Char) (hns : sep ∉ p) :
    splitOnChar sep p = [p] := by
  induction p with
  | nil => rfl
  | cons c tl ih =>
    have hc : c ≠ sep := fun h => hns (h ▸ by simp)
    have htl : sep ∉ tl := fun h => hns (by simp [h])
    have hne : (c == sep) = false := beq_false_of_ne hc
    unfold splitOnChar
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [ih htl]

private theorem splitOnChar_append_sep (sep : Char) (p tail : List Char) (hns : sep ∉ p) :
    splitOnChar sep (p ++ sep :: tail) = p :: splitOnChar sep tail := by
  induction p with
  | nil => simp [splitOnChar]
  | cons c tl ih =>
    have hc : c ≠ sep := fun h => hns (h ▸ by simp)
    have htl : sep ∉ tl := fun h => hns (by simp [h])
    have hne : (c == sep) = false := beq_false_of_ne hc
    conv => lhs; unfold splitOnChar
    simp only [List.cons_append, hne, Bool.false_eq_true, ↓reduceIte]
    rw [ih htl]

theorem splitOnChar_joinWithChar (sep : Char) :
    ∀ (parts : List (List Char)), parts ≠ [] → (∀ seg ∈ parts, sep ∉ seg) →
      splitOnChar sep (joinWithChar sep parts) = parts
  | [], hne, _ => absurd rfl hne
  | [p], _, hall => splitOnChar_of_not_mem sep p (hall p (by simp))
  | p :: q :: rest, _, hall => by
    have hp_ns : sep ∉ p := hall p (by simp)
    have hqr_ne : q :: rest ≠ [] := by simp
    have hqr_ns : ∀ seg ∈ q :: rest, sep ∉ seg := fun seg hs => hall seg (by simp [hs])
    simp only [joinWithChar]
    rw [splitOnChar_append_sep sep p _ hp_ns, splitOnChar_joinWithChar sep (q :: rest) hqr_ne hqr_ns]

private theorem foldl_decimal_mono (acc : Nat) (cs : List Char) :
    acc ≤ cs.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) acc := by
  induction cs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons c tl ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

private theorem consumeIPv4InIPv6Octet_some_aux (acc : Nat) (cs tail : List Char)
    (hacc : acc ≥ 1)
    (hdig : ∀ x ∈ cs, isAsciiDigit x = true)
    (hle : cs.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) acc ≤ 255)
    (htail : tail = [] ∨ ∃ c' cs', tail = c' :: cs' ∧ isAsciiDigit c' = false) :
    consumeIPv4InIPv6Octet (some acc) (cs ++ tail) =
      .ok (cs.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) acc, tail) := by
  induction cs generalizing acc with
  | nil =>
    simp only [List.nil_append, List.foldl_nil]
    unfold consumeIPv4InIPv6Octet
    rcases htail with rfl | ⟨c', cs', rfl, hc'⟩
    · rfl
    · simp [hc']
  | cons c tl ih =>
    have hc : isAsciiDigit c = true := hdig c (by simp)
    have htl : ∀ x ∈ tl, isAsciiDigit x = true := fun x hx => hdig x (by simp [hx])
    have ha_pos : ∃ p', acc = p' + 1 := ⟨acc - 1, by omega⟩
    rcases ha_pos with ⟨p', rfl⟩
    unfold consumeIPv4InIPv6Octet
    simp only [List.cons_append, hc, ↓reduceIte]
    have hstep_le : (p' + 1) * 10 + (c.toNat - '0'.toNat) ≤
        tl.foldl (fun a x => a * 10 + (x.toNat - '0'.toNat)) ((p' + 1) * 10 + (c.toNat - '0'.toNat)) :=
      foldl_decimal_mono _ _
    simp only [List.foldl_cons] at hle
    have hnot_gt : ¬ ((p' + 1) * 10 + (c.toNat - '0'.toNat) > 255) := by omega
    simp only [hnot_gt, ↓reduceIte]
    exact ih ((p' + 1) * 10 + (c.toNat - '0'.toNat)) (by omega) htl hle

private theorem consumeIPv4InIPv6Octet_of_shortest {p : String} (hp : isShortestDecimalOctet p = true)
    (tail : List Char)
    (htail : tail = [] ∨ ∃ c' cs', tail = c' :: cs' ∧ isAsciiDigit c' = false) :
    consumeIPv4InIPv6Octet none (p.toList ++ tail) = .ok (parseDecimalDigits p.toList, tail) := by
  obtain ⟨hne, hdig, hle, hnz⟩ := isShortestDecimalOctet_nonempty_digits hp
  cases hcs : p.toList with
  | nil => exact absurd (String.toList_inj.mp hcs) hne
  | cons c tl =>
    rw [hcs] at hdig hle hnz
    have hc : isAsciiDigit c = true := by simp at hdig; exact hdig.1
    by_cases hc0 : c = '0'
    · subst hc0
      cases tl with
      | nil =>
        unfold consumeIPv4InIPv6Octet
        simp only [List.cons_append, List.nil_append, hc, ↓reduceIte]
        have hsub : ('0' : Char).toNat - ('0' : Char).toNat = 0 := by omega
        rw [hsub]
        unfold consumeIPv4InIPv6Octet
        rcases htail with rfl | ⟨c', cs', rfl, hc'⟩
        · simp [parseDecimalDigits]
        · simp [hc', parseDecimalDigits]
      | cons d ds => simp at hnz
    · have hnum_ge : c.toNat - '0'.toNat ≥ 1 := by
        simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
        have hge : ('0' : Char).toNat ≤ c.toNat := hc.1
        have hcne : c.toNat ≠ ('0' : Char).toNat := fun h => hc0 (Char.toNat_inj.mp h)
        omega
      unfold consumeIPv4InIPv6Octet
      simp only [List.cons_append, hc, ↓reduceIte]
      have hdig_tl : ∀ x ∈ tl, isAsciiDigit x = true := by
        simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at hdig
        exact hdig.2
      have hle' : tl.foldl (fun a x => a * 10 + (x.toNat - '0'.toNat)) (c.toNat - '0'.toNat) ≤ 255 := by
        simpa [parseDecimalDigits, List.foldl_cons] using hle
      simpa [parseDecimalDigits, List.foldl_cons] using
        consumeIPv4InIPv6Octet_some_aux (c.toNat - '0'.toNat) tl tail hnum_ge hdig_tl hle' htail

private theorem consumeIPv4InIPv6Octet_some_le_to_digits {acc : Nat} {cs : List Char} {v : Nat}
    {rest : List Char} (hacc : 1 ≤ acc) (hacc_le : acc ≤ 255)
    (h : consumeIPv4InIPv6Octet (some acc) cs = .ok (v, rest)) :
    ∃ digits : List Char, cs = digits ++ rest ∧
      (∀ x ∈ digits, isAsciiDigit x = true) ∧
      v = digits.foldl (fun a x => a * 10 + (x.toNat - '0'.toNat)) acc ∧
      v ≤ 255 ∧ (rest = [] ∨ ∃ c' cs', rest = c' :: cs' ∧ isAsciiDigit c' = false) := by
  induction cs generalizing acc with
  | nil =>
    unfold consumeIPv4InIPv6Octet at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], rfl, fun _ hm => by simp at hm, rfl, hacc_le, Or.inl rfl⟩
  | cons c tl ih =>
    unfold consumeIPv4InIPv6Octet at h
    by_cases hdig : isAsciiDigit c = true
    · simp only [hdig, ↓reduceIte] at h
      have hpos : ∃ p', acc = p' + 1 := ⟨acc - 1, by omega⟩
      rcases hpos with ⟨p', rfl⟩
      have hzero : ('0' : Char).toNat = 48 := rfl
      rw [hzero] at h
      by_cases hgt : (p' + 1) * 10 + (c.toNat - 48) > 255
      · simp [hgt] at h
      · simp only [hgt, ↓reduceIte] at h
        obtain ⟨digits, hcs, hd, hv, hle, hrest⟩ :=
          ih (by omega) (by omega) h
        refine ⟨c :: digits, by simp [hcs], ?_, ?_, hle, hrest⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hdig
          · exact hd x hx'
        · simpa [List.foldl_cons, hzero] using hv
    · have hdig_f : isAsciiDigit c = false := Bool.eq_false_iff.mpr hdig
      simp only [hdig_f, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], rfl, fun _ hm => by simp at hm, rfl, hacc_le,
        Or.inr ⟨c, tl, rfl, hdig_f⟩⟩

private theorem consumeIPv4InIPv6Octet_to_shortest {cs : List Char} {v : Nat} {rest : List Char}
    (h : consumeIPv4InIPv6Octet none cs = .ok (v, rest)) :
    ∃ p : String, cs = p.toList ++ rest ∧ isShortestDecimalOctet p = true ∧
      v = parseDecimalDigits p.toList ∧
      (rest = [] ∨ ∃ c' cs', rest = c' :: cs' ∧ isAsciiDigit c' = false) := by
  cases cs with
  | nil => simp [consumeIPv4InIPv6Octet] at h
  | cons c tl =>
    unfold consumeIPv4InIPv6Octet at h
    by_cases hdig : isAsciiDigit c = true
    · simp only [hdig, ↓reduceIte] at h
      by_cases hc0 : c = '0'
      · subst hc0
        have hsub : ('0' : Char).toNat - ('0' : Char).toNat = 0 := by omega
        rw [hsub] at h
        cases tl with
        | nil =>
          simp only [consumeIPv4InIPv6Octet, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨"0", rfl, by decide, by decide, Or.inl rfl⟩
        | cons d ds =>
          unfold consumeIPv4InIPv6Octet at h
          by_cases hd : isAsciiDigit d = true
          · simp [hd] at h
          · have hdf : isAsciiDigit d = false := Bool.eq_false_iff.mpr hd
            simp only [hdf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨"0", rfl, by decide, by decide, Or.inr ⟨d, ds, rfl, hdf⟩⟩
      · have hnum1 : 1 ≤ c.toNat - '0'.toNat := by
          have hcne : c.toNat ≠ ('0' : Char).toNat := fun he => hc0 (Char.toNat_inj.mp he)
          simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig
          have h0 : ('0' : Char).toNat ≤ c.toNat := hdig.1
          omega
        have hnum9 : c.toNat - '0'.toNat ≤ 9 := by
          simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig
          have h9c : c.toNat ≤ ('9' : Char).toNat := hdig.2
          have h0c : ('0' : Char).toNat ≤ c.toNat := hdig.1
          have h9 : ('9' : Char).toNat = 57 := rfl
          have h0 : ('0' : Char).toNat = 48 := rfl
          omega
        obtain ⟨digits, htl, hd, hv, hle, hrest⟩ :=
          consumeIPv4InIPv6Octet_some_le_to_digits hnum1 (by omega) h
        refine ⟨String.ofList (c :: digits), by simpa [String.toList_ofList] using htl, ?_,
          by simpa [String.toList_ofList, parseDecimalDigits, List.foldl_cons] using hv, hrest⟩
        unfold isShortestDecimalOctet
        rw [String.toList_ofList]
        have hall : (c :: digits).all isAsciiDigit = true := by
          simp only [List.all_cons, hdig, Bool.true_and, List.all_eq_true]
          exact hd
        have hle_val : parseDecimalDigits (c :: digits) ≤ 255 := by
          unfold parseDecimalDigits
          dsimp only
          rw [← hv]
          exact hle
        cases hd_eq : digits with
        | nil => simp [hc0]; exact ⟨hdig, by simpa [hd_eq] using hle_val⟩
        | cons _ _ =>
          rw [hd_eq] at hall hle_val
          simp [hc0, hall, hle_val]
    · simp [hdig] at h

private theorem parseIPv4InIPv6Loop_step0 {cs rem : List Char} {c : Char} {rest : List Char} {v : Nat}
    (hcs : cs = c :: rest) (hc : consumeIPv4InIPv6Octet none cs = .ok (v, rem)) :
    parseIPv4InIPv6Loop 0 cs [] = parseIPv4InIPv6Loop 1 rem [v] := by
  rw [hcs]; conv => lhs; unfold parseIPv4InIPv6Loop; simp [← hcs, hc]

private theorem parseIPv4InIPv6Loop_step_dot {seen : Nat} {rest rem : List Char}
    {octets : List Nat} {v : Nat}
    (h1 : seen > 0) (h2 : seen < 4) (hc : consumeIPv4InIPv6Octet none rest = .ok (v, rem)) :
    parseIPv4InIPv6Loop seen ('.' :: rest) octets =
      parseIPv4InIPv6Loop (seen + 1) rem (octets ++ [v]) := by
  conv => lhs; unfold parseIPv4InIPv6Loop; simp [h1, h2, hc]

private theorem parseIPv4InIPv6Loop_done4 (a b c d : Nat) :
    parseIPv4InIPv6Loop 4 [] [a, b, c, d] = .ok (a * 256 + b, c * 256 + d) := by
  unfold parseIPv4InIPv6Loop; simp

theorem parseIPv4InIPv6Loop_eq_isValidIPv4String {s : String} {hi16 lo16 : Nat} :
    parseIPv4InIPv6Loop 0 s.toList [] = .ok (hi16, lo16) ↔
      IsValidIPv4String s ∧ hi16 = evalIPv4String s / 65536 ∧ lo16 = evalIPv4String s % 65536 := by
  constructor
  · intro h
    cases hcs0 : s.toList with
    | nil =>
      rw [hcs0] at h
      simp [parseIPv4InIPv6Loop] at h
    | cons c0 rest0 =>
      rw [hcs0] at h
      unfold parseIPv4InIPv6Loop at h
      cases hc1 : consumeIPv4InIPv6Octet none (c0 :: rest0) with
      | error _ => rw [hc1] at h; contradiction
      | ok p1res =>
        rcases p1res with ⟨n1, r1⟩
        simp only [hc1] at h
        obtain ⟨p1, hp1_eq, hs1, hn1, _⟩ := consumeIPv4InIPv6Octet_to_shortest hc1
        cases r1 with
        | nil => simp [parseIPv4InIPv6Loop] at h
        | cons d1 tl1 =>
          unfold parseIPv4InIPv6Loop at h
          by_cases hd1 : d1 = '.'
          · subst hd1
            simp only [beq_self_eq_true, Nat.zero_lt_succ, Nat.lt_succ_self, decide_true] at h
            cases hc2 : consumeIPv4InIPv6Octet none tl1 with
            | error _ => rw [hc2] at h; contradiction
            | ok p2res =>
              rcases p2res with ⟨n2, r2⟩
              simp only [hc2] at h
              obtain ⟨p2, hp2_eq, hs2, hn2, _⟩ := consumeIPv4InIPv6Octet_to_shortest hc2
              cases r2 with
              | nil => simp [parseIPv4InIPv6Loop] at h
              | cons d2 tl2 =>
                unfold parseIPv4InIPv6Loop at h
                by_cases hd2 : d2 = '.'
                · subst hd2
                  simp only [beq_self_eq_true, Nat.zero_lt_succ] at h
                  cases hc3 : consumeIPv4InIPv6Octet none tl2 with
                  | error _ => rw [hc3] at h; contradiction
                  | ok p3res =>
                    rcases p3res with ⟨n3, r3⟩
                    simp only [hc3] at h
                    obtain ⟨p3, hp3_eq, hs3, hn3, _⟩ := consumeIPv4InIPv6Octet_to_shortest hc3
                    cases r3 with
                    | nil => simp [parseIPv4InIPv6Loop] at h
                    | cons d3 tl3 =>
                      unfold parseIPv4InIPv6Loop at h
                      by_cases hd3 : d3 = '.'
                      · subst hd3
                        simp only [beq_self_eq_true, Nat.zero_lt_succ] at h
                        cases hc4 : consumeIPv4InIPv6Octet none tl3 with
                        | error _ => rw [hc4] at h; contradiction
                        | ok p4res =>
                          rcases p4res with ⟨n4, r4⟩
                          simp only [hc4] at h
                          obtain ⟨p4, hp4_eq, hs4, hn4, _⟩ := consumeIPv4InIPv6Octet_to_shortest hc4
                          cases r4 with
                          | cons x xs =>
                            unfold parseIPv4InIPv6Loop at h
                            simp at h
                          | nil =>
                            unfold parseIPv4InIPv6Loop at h
                            simp only [beq_self_eq_true, ↓reduceIte] at h
                            rcases h with ⟨rfl, rfl⟩
                            have hjoined : s.toList = joinWithChar '.' [p1.toList, p2.toList, p3.toList, p4.toList] := by
                              rw [hcs0, hp1_eq, hp2_eq, hp3_eq, hp4_eq]
                              simp [joinWithChar]
                            have hno_dot : ∀ seg ∈ [p1.toList, p2.toList, p3.toList, p4.toList], '.' ∉ seg := by
                              have hd_not_dot : ∀ p : String, isShortestDecimalOctet p = true → '.' ∉ p.toList := by
                                intro p hp hmem
                                have hdg := (isShortestDecimalOctet_nonempty_digits hp).2.1
                                rw [List.all_eq_true] at hdg
                                have := hdg '.' hmem
                                have hf : isAsciiDigit '.' = false := by decide
                                rw [hf] at this; contradiction
                              intro seg hmem
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                              rcases hmem with rfl | rfl | rfl | rfl
                              · exact hd_not_dot _ hs1
                              · exact hd_not_dot _ hs2
                              · exact hd_not_dot _ hs3
                              · exact hd_not_dot _ hs4
                            have hsp : strSplitOnChar '.' s = [p1, p2, p3, p4] := by
                              unfold strSplitOnChar
                              rw [hjoined, splitOnChar_joinWithChar '.' _ (by simp) hno_dot]
                              simp [String.ofList_toList]
                            have hvalid : IsValidIPv4String s := by
                              unfold IsValidIPv4String isValidIPv4String
                              rw [hsp]
                              simp [hs1, hs2, hs3, hs4]
                            have hn1_le := (isShortestDecimalOctet_nonempty_digits hs1).2.2.1
                            have hn2_le := (isShortestDecimalOctet_nonempty_digits hs2).2.2.1
                            have hn3_le := (isShortestDecimalOctet_nonempty_digits hs3).2.2.1
                            have hn4_le := (isShortestDecimalOctet_nonempty_digits hs4).2.2.1
                            have heval : evalIPv4String s = evalIPv4Octets n1 n2 n3 n4 := by
                              unfold evalIPv4String
                              rw [hsp, hn1, hn2, hn3, hn4]
                            rw [heval]
                            unfold evalIPv4Octets
                            refine ⟨hvalid, by omega, by omega⟩
                      · simp [hd3] at h
                · simp [hd2] at h
          · simp [hd1] at h
  · rintro ⟨hvalid, rfl, rfl⟩
    unfold IsValidIPv4String isValidIPv4String at hvalid
    cases hsp : strSplitOnChar '.' s with
    | nil => rw [hsp] at hvalid; contradiction
    | cons p1 r1 => cases r1 with
      | nil => rw [hsp] at hvalid; contradiction
      | cons p2 r2 => cases r2 with
        | nil => rw [hsp] at hvalid; contradiction
        | cons p3 r3 => cases r3 with
          | nil => rw [hsp] at hvalid; contradiction
          | cons p4 r4 => cases r4 with
            | cons _ _ => rw [hsp] at hvalid; contradiction
            | nil =>
              rw [hsp] at hvalid
              simp only [Bool.and_eq_true] at hvalid
              rcases hvalid with ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩
              have hne1 := (isShortestDecimalOctet_nonempty_digits hs1).1
              have hjoined : s.toList = p1.toList ++ '.' :: (p2.toList ++ '.' :: (p3.toList ++ '.' :: p4.toList)) := by
                have hj := (joinWithChar_splitOnChar '.' s.toList).symm
                have hsp_raw : splitOnChar '.' s.toList = [p1.toList, p2.toList, p3.toList, p4.toList] := by
                  unfold strSplitOnChar at hsp
                  have hm := congrArg (List.map String.toList) hsp
                  simpa [List.map_map, Function.comp_def, String.toList_ofList] using hm
                rw [hsp_raw] at hj
                simpa [joinWithChar] using hj
              have hdot_nd : isAsciiDigit '.' = false := by decide
              have hc1 := consumeIPv4InIPv6Octet_of_shortest hs1
                ('.' :: (p2.toList ++ '.' :: (p3.toList ++ '.' :: p4.toList))) (Or.inr ⟨'.', _, rfl, hdot_nd⟩)
              have hc2 := consumeIPv4InIPv6Octet_of_shortest hs2
                ('.' :: (p3.toList ++ '.' :: p4.toList)) (Or.inr ⟨'.', _, rfl, hdot_nd⟩)
              have hc3 := consumeIPv4InIPv6Octet_of_shortest hs3
                ('.' :: p4.toList) (Or.inr ⟨'.', _, rfl, hdot_nd⟩)
              have hc4 := consumeIPv4InIPv6Octet_of_shortest hs4 [] (Or.inl rfl)
              have hle1 := (isShortestDecimalOctet_nonempty_digits hs1).2.2.1
              have hle2 := (isShortestDecimalOctet_nonempty_digits hs2).2.2.1
              have hle3 := (isShortestDecimalOctet_nonempty_digits hs3).2.2.1
              have hle4 := (isShortestDecimalOctet_nonempty_digits hs4).2.2.1
              have hcons : ∃ c0 tl0, s.toList = c0 :: tl0 := by
                cases hcs : s.toList with
                | nil =>
                  have hs0 : s = "" := String.toList_inj.mp hcs
                  exact absurd hs0 (by
                    intro h0; rw [h0] at hjoined
                    cases h1 : p1.toList with
                    | nil => exact hne1 (String.toList_inj.mp h1)
                    | cons a as => rw [h1] at hjoined; simp at hjoined)
                | cons c0 tl0 => exact ⟨c0, tl0, rfl⟩
              rcases hcons with ⟨c0, tl0, hcs⟩
              rw [hcs]
              have hc1' : consumeIPv4InIPv6Octet none (c0 :: tl0) =
                  .ok (parseDecimalDigits p1.toList, '.' :: (p2.toList ++ '.' :: (p3.toList ++ '.' :: p4.toList))) := by
                rw [← hcs, hjoined]; exact hc1
              simp only [List.append_nil] at hc4
              rw [parseIPv4InIPv6Loop_step0 rfl hc1']
              rw [parseIPv4InIPv6Loop_step_dot (by decide) (by decide) hc2]
              rw [parseIPv4InIPv6Loop_step_dot (by decide) (by decide) hc3]
              rw [parseIPv4InIPv6Loop_step_dot (by decide) (by decide) hc4]
              rw [show (1 + 1 + 1 + 1 : Nat) = 4 from rfl]
              simp only [List.cons_append, List.nil_append]
              rw [parseIPv4InIPv6Loop_done4]
              have heval : evalIPv4String s = evalIPv4Octets
                  (parseDecimalDigits p1.toList) (parseDecimalDigits p2.toList)
                  (parseDecimalDigits p3.toList) (parseDecimalDigits p4.toList) := by
                unfold evalIPv4String; rw [hsp]
              rw [heval]
              unfold evalIPv4Octets
              simp only [Except.ok.injEq, Prod.mk.injEq]
              constructor <;> omega

theorem takeUpTo4Hex_of_isValidIPv4String {s : String} (h : IsValidIPv4String s) :
    (takeUpTo4Hex s.toList 0 0).2.1 ≥ 1 ∧ ∃ rest, (takeUpTo4Hex s.toList 0 0).2.2 = '.' :: rest := by
  unfold IsValidIPv4String isValidIPv4String at h
  cases hsp : strSplitOnChar '.' s with
  | nil => rw [hsp] at h; contradiction
  | cons p1 r1 => cases r1 with
    | nil => rw [hsp] at h; contradiction
    | cons p2 r2 => cases r2 with
      | nil => rw [hsp] at h; contradiction
      | cons p3 r3 => cases r3 with
        | nil => rw [hsp] at h; contradiction
        | cons p4 r4 => cases r4 with
          | cons _ _ => rw [hsp] at h; contradiction
          | nil =>
            rw [hsp] at h
            simp only [Bool.and_eq_true] at h
            have hs1 := h.1.1.1
            obtain ⟨hne1, hdig1, hle1, hnz1⟩ := isShortestDecimalOctet_nonempty_digits hs1
            have hp1_len : 1 ≤ p1.toList.length ∧ p1.toList.length ≤ 3 := by
              have hge1 : 1 ≤ p1.toList.length := by
                cases hcs : p1.toList with
                | nil => exact absurd (String.toList_inj.mp hcs) hne1
                | cons _ _ => simp
              have hle3 : p1.toList.length ≤ 3 := by
                by_cases hgt : p1.toList.length ≥ 4
                · exfalso
                  cases hpcs : p1.toList with
                  | nil => rw [hpcs] at hgt; simp at hgt
                  | cons c0 tl0 =>
                    rw [hpcs] at hgt hdig1 hle1 hnz1
                    by_cases hc0 : c0 = '0'
                    · subst hc0
                      cases tl0 with
                      | nil => simp at hgt
                      | cons _ _ => simp at hnz1
                    · have hdig_c0 : isAsciiDigit c0 = true := by simp at hdig1; exact hdig1.1
                      have hnum1 : 1 ≤ c0.toNat - '0'.toNat := by
                        have hcne : c0.toNat ≠ ('0' : Char).toNat := fun he => hc0 (Char.toNat_inj.mp he)
                        simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig_c0
                        have h0c : ('0' : Char).toNat ≤ c0.toNat := hdig_c0.1
                        omega
                      have foldl_ten : ∀ (acc : Nat) (ds : List Char),
                          acc * 10 ^ ds.length ≤ ds.foldl (fun a x => a * 10 + (x.toNat - '0'.toNat)) acc := by
                        intro acc ds
                        induction ds generalizing acc with
                        | nil => simp
                        | cons d rem ihd =>
                          simp only [List.foldl_cons, List.length_cons, Nat.pow_succ']
                          have ih' := ihd (acc * 10 + (d.toNat - '0'.toNat))
                          have hm : acc * (10 * 10 ^ rem.length) ≤ (acc * 10 + (d.toNat - '0'.toNat)) * 10 ^ rem.length := by
                            rw [← Nat.mul_assoc]
                            exact Nat.mul_le_mul_right _ (by omega)
                          exact Nat.le_trans hm ih'
                      unfold parseDecimalDigits at hle1
                      dsimp only at hle1
                      have hfold := foldl_ten (c0.toNat - '0'.toNat) tl0
                      have hpow : 10 ^ 3 ≤ 10 ^ tl0.length := Nat.pow_le_pow_right (by decide) (by simp at hgt; omega)
                      have hmul : 10 ^ tl0.length ≤ (c0.toNat - '0'.toNat) * 10 ^ tl0.length := by
                        simpa using Nat.mul_le_mul_right (10 ^ tl0.length) hnum1
                      have h3 : (10 : Nat) ^ 3 = 1000 := by decide
                      omega
                · omega
              exact ⟨hge1, hle3⟩
            have hhex1 : ∀ c ∈ p1.toList, isAsciiHexDigit c = true := by
              rw [List.all_eq_true] at hdig1
              intro c hc
              have hd := hdig1 c hc
              simp [isAsciiHexDigit, hd]
            have hjoined : s.toList = p1.toList ++ '.' :: (p2.toList ++ '.' :: (p3.toList ++ '.' :: p4.toList)) := by
              have hj := (joinWithChar_splitOnChar '.' s.toList).symm
              have hsp_raw : splitOnChar '.' s.toList = [p1.toList, p2.toList, p3.toList, p4.toList] := by
                unfold strSplitOnChar at hsp
                have hm := congrArg (List.map String.toList) hsp
                simpa [List.map_map, Function.comp_def, String.toList_ofList] using hm
              rw [hsp_raw] at hj
              simpa [joinWithChar] using hj
            have hdot_nh : isAsciiHexDigit '.' = false := by decide
            have htk := takeUpTo4Hex_of_chars_aux p1.toList 0 0
              ('.' :: (p2.toList ++ '.' :: (p3.toList ++ '.' :: p4.toList)))
              hhex1 (by omega) (Or.inr ⟨'.', _, rfl, hdot_nh⟩)
            rw [← hjoined] at htk
            rw [htk]
            exact ⟨by simp [hp1_len.1], _, rfl⟩

/-! ## IPv6 loop soundness and completeness -/

private theorem ipv6Loop_pieces_sim {s : String} (dp : ValidIPv6Pieces s) :
    ∀ (addr : List Nat) (pieceIdx : Nat) (compress : Option Nat) (errs : List ValidationError),
      pieceIdx + (evalIPv6Pieces dp).length ≤ 8 →
      ipv6Loop s.toList addr pieceIdx compress errs =
        .ok ((setSlice addr pieceIdx (evalIPv6Pieces dp), pieceIdx + (evalIPv6Pieces dp).length, compress), errs) ∧
      ∀ (next : List Char), next ≠ [] →
        ipv6Loop (s.toList ++ ':' :: next) addr pieceIdx compress errs =
          ipv6Loop next (setSlice addr pieceIdx (evalIPv6Pieces dp)) (pieceIdx + (evalIPv6Pieces dp).length) compress errs := by
  induction dp with
  | single p hp =>
    intro addr pieceIdx compress errs hbound
    obtain ⟨hne, _, _, _, hnc, _⟩ := isValidIPv6Piece_props hp
    have hcs : ∃ c rest0, p.toList = c :: rest0 := by
      cases h : p.toList with
      | nil => exact absurd (String.toList_inj.mp h) hne
      | cons c rest0 => exact ⟨c, rest0, rfl⟩
    rcases hcs with ⟨c, rest0, hpcs⟩
    have hc_ne_colon : c ≠ ':' := fun heq => hnc (hpcs ▸ heq ▸ by simp)
    have hp8_ne : (pieceIdx == 8) = false := by
      simp only [evalIPv6Pieces, List.length_singleton] at hbound
      exact beq_false_of_ne (by omega)
    have hc_beq : (c == ':') = false := beq_false_of_ne hc_ne_colon
    have hnz : ¬ (p.toList.length > 1 ∧ parseHexDigits p.toList < 16 ^ (p.toList.length - 1)) :=
      parseHexDigits_validPiece_no_leading_zero hp
    have hnz_b : (decide (p.toList.length > 1) && decide (parseHexDigits p.toList < 16 ^ (p.toList.length - 1))) = false := by
      by_cases hgt : p.toList.length > 1
      · have : ¬ (parseHexDigits p.toList < 16 ^ (p.toList.length - 1)) := fun h => hnz ⟨hgt, h⟩
        simp [this]
      · simp [hgt]
    constructor
    · have htk := takeUpTo4Hex_of_piece hp [] (Or.inl rfl)
      simp only [List.append_nil] at htk
      rw [hpcs] at htk ⊢
      unfold ipv6Loop
      simp only [hp8_ne, hc_beq, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i heq; rw [htk] at heq; dsimp only at heq; contradiction
      · rename_i heq; rw [htk] at heq; dsimp only at heq; contradiction
      · rw [htk, ← hpcs]
        simp [evalIPv6Pieces, setSlice, hnz_b]
      · rename_i heq; rw [htk] at heq; dsimp only at heq; contradiction
    · intro next hnext
      have hcolon_nh : isAsciiHexDigit ':' = false := by decide
      have htk := takeUpTo4Hex_of_piece hp (':' :: next) (Or.inr ⟨':', next, rfl, hcolon_nh⟩)
      rw [hpcs] at htk ⊢
      simp only [List.cons_append] at htk ⊢
      conv => lhs; unfold ipv6Loop
      have hne_empty : next.isEmpty = false := by cases next with | nil => contradiction | cons _ _ => rfl
      simp only [hp8_ne, hc_beq, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i heq; rw [htk] at heq; dsimp only at heq; injection heq with hch _; exact absurd hch (by decide)
      · rename_i afterColon heq
        rw [htk] at heq; dsimp only at heq; injection heq with _ ha; subst ha
        simp only [htk, hne_empty, Bool.false_eq_true, ↓reduceIte, ← hpcs, hnz_b]
        rfl
      · rename_i heq; rw [htk] at heq; dsimp only at heq; contradiction
      · rename_i hne_col heq; rw [htk] at heq; dsimp only at heq; injection heq with hch _; exact absurd hch.symm hne_col
  | cons p rest hs hp dp_rest ih =>
    intro addr pieceIdx compress errs hbound
    subst hs
    obtain ⟨hp_ne, _, _, _, hnc, _⟩ := isValidIPv6Piece_props hp
    obtain ⟨hr_ne, _, _, _, _⟩ := validIPv6Pieces_props dp_rest
    have hr_list_ne : rest.toList ≠ [] := fun h => hr_ne (String.toList_inj.mp h)
    have hconcat : (p ++ ":" ++ rest).toList = p.toList ++ ':' :: rest.toList := by
      simp [String.toList_append]
    have hpcs : ∃ c rest0, p.toList = c :: rest0 := by
      cases h : p.toList with
      | nil => exact absurd (String.toList_inj.mp h) hp_ne
      | cons c rest0 => exact ⟨c, rest0, rfl⟩
    rcases hpcs with ⟨c, rest0, hc_eq⟩
    have hc_ne_colon : c ≠ ':' := fun heq => hnc (hc_eq ▸ heq ▸ by simp)
    have hp8_ne : (pieceIdx == 8) = false := by
      have hlen_pos : (evalIPv6Pieces dp_rest).length ≥ 1 := by
        cases dp_rest <;> simp [evalIPv6Pieces]
      simp only [evalIPv6Pieces, List.length_cons] at hbound
      exact beq_false_of_ne (by omega)
    have hc_beq : (c == ':') = false := beq_false_of_ne hc_ne_colon
    have hnz : ¬ (p.toList.length > 1 ∧ parseHexDigits p.toList < 16 ^ (p.toList.length - 1)) :=
      parseHexDigits_validPiece_no_leading_zero hp
    have hnz_b : (decide (p.toList.length > 1) && decide (parseHexDigits p.toList < 16 ^ (p.toList.length - 1))) = false := by
      by_cases hgt : p.toList.length > 1
      · have : ¬ parseHexDigits p.toList < 16 ^ (p.toList.length - 1) := fun h => hnz ⟨hgt, h⟩
        simp [this]
      · simp [hgt]
    have hcolon_nh : isAsciiHexDigit ':' = false := by decide
    have hbound' : (pieceIdx + 1) + (evalIPv6Pieces dp_rest).length ≤ 8 := by
      simp only [evalIPv6Pieces, List.length_cons] at hbound; omega
    have ih' := ih (addr.set pieceIdx (parseHexDigits p.toList)) (pieceIdx + 1) compress errs hbound'
    constructor
    · rw [hconcat]
      have htk := takeUpTo4Hex_of_piece hp (':' :: rest.toList) (Or.inr ⟨':', rest.toList, rfl, hcolon_nh⟩)
      rw [hc_eq] at htk ⊢
      simp only [List.cons_append] at htk ⊢
      unfold ipv6Loop
      have hne_empty : rest.toList.isEmpty = false := by
        cases h : rest.toList with | nil => exact absurd h hr_list_ne | cons _ _ => rfl
      simp only [hp8_ne, hc_beq, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i heq; rw [htk] at heq; dsimp only at heq; injection heq with hch _; exact absurd hch (by decide)
      · rename_i afterColon heq
        rw [htk] at heq; dsimp only at heq; injection heq with _ ha; subst ha
        simp only [htk, ← hc_eq, hne_empty, Bool.false_eq_true, ↓reduceIte, hnz_b]
        rw [ih'.1]
        simp [evalIPv6Pieces, setSlice, Nat.add_assoc]; omega
      · rename_i heq; rw [htk] at heq; dsimp only at heq; contradiction
      · rename_i hne_col heq; rw [htk] at heq; dsimp only at heq; injection heq with hch _; exact absurd hch.symm hne_col
    · intro next hnext
      rw [hconcat, List.append_assoc]
      have htk := takeUpTo4Hex_of_piece hp (':' :: (rest.toList ++ ':' :: next))
        (Or.inr ⟨':', _, rfl, hcolon_nh⟩)
      rw [hc_eq] at htk ⊢
      simp only [List.cons_append] at htk ⊢
      conv => lhs; unfold ipv6Loop
      have hne_empty : (rest.toList ++ ':' :: next).isEmpty = false := by
        cases h : rest.toList with | nil => exact absurd h hr_list_ne | cons _ _ => simp
      simp only [hp8_ne, hc_beq, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i heq; rw [htk] at heq; dsimp only at heq; injection heq with hch _; exact absurd hch (by decide)
      · rename_i afterColon heq
        rw [htk] at heq; dsimp only at heq; injection heq with _ ha; subst ha
        simp only [htk, ← hc_eq, hne_empty, Bool.false_eq_true, ↓reduceIte, hnz_b]
        rw [ih'.2 next hnext]
        have haddr : setSlice addr pieceIdx (evalIPv6Pieces (ValidIPv6Pieces.cons p rest rfl hp dp_rest)) =
            setSlice (addr.set pieceIdx (parseHexDigits p.toList)) (pieceIdx + 1) (evalIPv6Pieces dp_rest) := rfl
        have hlen_c : pieceIdx + (evalIPv6Pieces (ValidIPv6Pieces.cons p rest rfl hp dp_rest)).length =
            pieceIdx + 1 + (evalIPv6Pieces dp_rest).length := by
          simp only [evalIPv6Pieces, List.length_cons]; omega
        rw [haddr, hlen_c]
      · rename_i heq; rw [htk] at heq; dsimp only at heq; contradiction
      · rename_i hne_col heq; rw [htk] at heq; dsimp only at heq; injection heq with hch _; exact absurd hch.symm hne_col

private theorem ipv6Loop_piecesAndIPv4_sim {s : String} (d4 : ValidIPv6PiecesAndIPv4 s)
    (addr : List Nat) (pieceIdx : Nat) (compress : Option Nat) (errs : List ValidationError)
    (hbound : pieceIdx + (evalIPv6PiecesAndIPv4 d4).length ≤ 8) :
    ipv6Loop s.toList addr pieceIdx compress errs =
      .ok ((setSlice addr pieceIdx (evalIPv6PiecesAndIPv4 d4),
            pieceIdx + (evalIPv6PiecesAndIPv4 d4).length, compress), errs) := by
  have handle_ipv4 : ∀ {t : String} (hv4 : IsValidIPv4String t)
      (a : List Nat) (pi : Nat) (comp : Option Nat) (es : List ValidationError),
      pi + 2 ≤ 8 →
      ipv6Loop t.toList a pi comp es =
        .ok ((setSlice a pi [evalIPv4String t / 65536, evalIPv4String t % 65536], pi + 2, comp), es) := by
    intro t hv4 a pi comp es hpi
    obtain ⟨ht_ne, ht_head, _, _, _, _⟩ := isValidIPv4String_props hv4
    have hcs : ∃ c0 rest0, t.toList = c0 :: rest0 := by
      cases h : t.toList with
      | nil => exact absurd (String.toList_inj.mp h) ht_ne
      | cons c0 rest0 => exact ⟨c0, rest0, rfl⟩
    rcases hcs with ⟨c0, rest0, htcs⟩
    have hc0_ne : c0 ≠ ':' := fun heq => ht_head (by rw [htcs, heq]; rfl)
    have hpi8 : (pi == 8) = false := beq_false_of_ne (by omega)
    have hc0_b : (c0 == ':') = false := beq_false_of_ne hc0_ne
    obtain ⟨hlen1, r_dot, htk_rest⟩ := takeUpTo4Hex_of_isValidIPv4String hv4
    have hlen_ne0 : ((takeUpTo4Hex t.toList 0 0).2.1 == 0) = false := beq_false_of_ne (by omega)
    have hpi_gt6 : ¬ (pi > 6) := by omega
    have hv4_ok : parseIPv4InIPv6Loop 0 t.toList [] =
        .ok (evalIPv4String t / 65536, evalIPv4String t % 65536) :=
      parseIPv4InIPv6Loop_eq_isValidIPv4String.mpr ⟨hv4, rfl, rfl⟩
    rw [htcs]
    unfold ipv6Loop
    rw [← htcs]
    simp only [hpi8, hc0_b, Bool.false_eq_true, ↓reduceIte]
    split
    · simp [hlen_ne0, hpi_gt6, hv4_ok, setSlice]
    · rename_i heq; rw [htk_rest] at heq; cases heq
    · rename_i heq; rw [htk_rest] at heq; cases heq
    · rename_i hne_dot _ heq; rw [htk_rest] at heq; injection heq with hch _; exact absurd hch.symm hne_dot
  cases d4 with
  | ipv4Only hv4 =>
    simp only [evalIPv6PiecesAndIPv4, List.length_cons, List.length_nil] at hbound ⊢
    exact handle_ipv4 hv4 addr pieceIdx compress errs hbound
  | piecesAndIPv4 lhs rhs hs hlhs hrhs =>
    have hb0 : pieceIdx + ((evalIPv6Pieces hlhs).length + 2) ≤ 8 := by
      simpa [hs, evalIPv6PiecesAndIPv4, List.length_append] using hbound
    obtain ⟨hr_ne, _, _, _, _, _⟩ := isValidIPv4String_props hrhs
    have hr_list_ne : rhs.toList ≠ [] := fun h => hr_ne (String.toList_inj.mp h)
    have hconcat : s.toList = lhs.toList ++ ':' :: rhs.toList := by
      rw [hs]; simp [String.toList_append]
    have hbound1 : pieceIdx + (evalIPv6Pieces hlhs).length ≤ 8 := by omega
    have hbound2 : pieceIdx + (evalIPv6Pieces hlhs).length + 2 ≤ 8 := by omega
    rw [hconcat, (ipv6Loop_pieces_sim hlhs addr pieceIdx compress errs hbound1).2 rhs.toList hr_list_ne]
    rw [handle_ipv4 hrhs _ _ compress errs hbound2]
    simp [evalIPv6PiecesAndIPv4, setSlice_append, Nat.add_assoc]

private theorem ipv6Loop_tail_sim {s : String} (t : ValidIPv6Tail s)
    (addr : List Nat) (pieceIdx : Nat) (compress : Option Nat) (errs : List ValidationError)
    (hbound : pieceIdx + (evalIPv6Tail t).length ≤ 8) :
    ipv6Loop s.toList addr pieceIdx compress errs =
      .ok ((setSlice addr pieceIdx (evalIPv6Tail t),
            pieceIdx + (evalIPv6Tail t).length, compress), errs) := by
  cases t with
  | empty =>
    have h0 : ("" : String).toList = [] := rfl
    rw [h0]
    simp [ipv6Loop, evalIPv6Tail, setSlice]
  | pieces dp => exact (ipv6Loop_pieces_sim dp addr pieceIdx compress errs hbound).1
  | piecesAndIPv4 d4 => exact ipv6Loop_piecesAndIPv4_sim d4 addr pieceIdx compress errs hbound

private theorem ipv6Init_noncolon {c : Char} {rest : List Char} (hc : c ≠ ':') :
    ipv6Init (c :: rest) = Except.ok (c :: rest, 0, none) := by
  simp [ipv6Init, beq_false_of_ne hc]

private theorem ipv6Init_double_colon (r : List Char) :
    ipv6Init (':' :: ':' :: r) = Except.ok (r, 1, some 1) := rfl

private theorem ipv6Init_single_colon {c2 : Char} (hc2 : c2 ≠ ':') (rest' : List Char) :
    ipv6Init (':' :: c2 :: rest') = Except.error [ValidationError.ipv6InvalidCompression] := by
  simp [ipv6Init, beq_false_of_ne hc2]

theorem ipv6Parser_zero_errors_sound {s : String} (d : ValidIPv6 s) :
    ipv6Parser s = .ok (evalIPv6 d, []) := by
  unfold ipv6Parser
  dsimp only
  cases d with
  | pieces8 dp hlen =>
    obtain ⟨hs_ne, hs_head, _, _, _⟩ := validIPv6Pieces_props dp
    cases hcs : s.toList with
    | nil => exact absurd (String.toList_inj.mp hcs) hs_ne
    | cons c rest =>
      have hc : c ≠ ':' := fun heq => hs_head (by rw [hcs, heq]; rfl)
      rw [ipv6Init_noncolon hc]
      dsimp only
      rw [← hcs]
      have hloop := (ipv6Loop_pieces_sim dp (List.replicate 8 0) 0 none [] (by omega)).1
      rw [hloop]
      have hne8 : (0 + (evalIPv6Pieces dp).length != 8) = false := by simp [hlen]
      simp only [hne8, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, and_true, evalIPv6]
      have hset := setSlice_replicate_prefix [] (evalIPv6Pieces dp) 8 (by omega)
      simp only [List.length_nil, List.nil_append, hlen, Nat.sub_self, List.replicate_zero, List.append_nil] at hset
      exact hset
  | piecesAndIPv4_8 d4 hlen =>
    obtain ⟨hs_ne, hs_head, _, _, _⟩ := validIPv6PiecesAndIPv4_props d4
    cases hcs : s.toList with
    | nil => exact absurd (String.toList_inj.mp hcs) hs_ne
    | cons c rest =>
      have hc : c ≠ ':' := fun heq => hs_head (by rw [hcs, heq]; rfl)
      rw [ipv6Init_noncolon hc]
      dsimp only
      rw [← hcs]
      have hloop := ipv6Loop_piecesAndIPv4_sim d4 (List.replicate 8 0) 0 none [] (by omega)
      rw [hloop]
      have hne8 : (0 + (evalIPv6PiecesAndIPv4 d4).length != 8) = false := by simp [hlen]
      simp only [hne8, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq, and_true, evalIPv6]
      have hset := setSlice_replicate_prefix [] (evalIPv6PiecesAndIPv4 d4) 8 (by omega)
      simp only [List.length_nil, List.nil_append, hlen, Nat.sub_self, List.replicate_zero, List.append_nil] at hset
      exact hset
  | compressed l r hs hl hr hlen =>
    cases hl with
    | empty =>
      have hconcat : s.toList = ':' :: ':' :: r.toList := by
        rw [hs]; simp [String.toList_append]
      rw [hconcat, ipv6Init_double_colon]
      dsimp only
      have hloop := ipv6Loop_tail_sim hr (List.replicate 8 0) 1 (some 1) []
        (by simp only [evalIPv6Head, List.length_nil, Nat.zero_add] at hlen; omega)
      rw [hloop]
      simp only [evalIPv6, evalIPv6Head, List.length_nil, Nat.sub_zero, Except.ok.injEq, Prod.mk.injEq, and_true]
      have hrep8 : (List.replicate 8 0) = ([] ++ [0]) ++ List.replicate 7 0 := by decide
      have hset := setSlice_replicate_prefix ([] ++ [0]) (evalIPv6Tail hr) 7
        (by simp only [evalIPv6Head, List.length_nil, Nat.zero_add] at hlen; omega)
      rw [← hrep8] at hset
      simp only [List.length_nil, List.length_cons, Nat.zero_add, List.nil_append] at hset
      rw [hset]
      have hswap := ipv6CompressSwap_spec [] (evalIPv6Tail hr)
        (by simp only [evalIPv6Head, List.length_nil, Nat.zero_add] at hlen ⊢; exact hlen)
      simpa using hswap
    | pieces dp =>
      obtain ⟨hl_ne, hl_head, _, _, _⟩ := validIPv6Pieces_props dp
      have hconcat : s.toList = l.toList ++ ':' :: (':' :: r.toList) := by
        rw [hs]; simp [String.toList_append]
      cases hcs : s.toList with
      | nil => rw [hconcat] at hcs; simp at hcs
      | cons c rest =>
        have hc : c ≠ ':' := by
          rw [hconcat] at hcs
          cases hlcs : l.toList with
          | nil => exact absurd (String.toList_inj.mp hlcs) hl_ne
          | cons c0 tl0 =>
            rw [hlcs] at hcs
            simp only [List.cons_append, List.cons.injEq] at hcs
            intro heq; subst heq
            exact hl_head (by rw [hlcs]; simp [hcs.1])
        rw [ipv6Init_noncolon hc]
        dsimp only
        rw [← hcs, hconcat]
        have hbound1 : 0 + (evalIPv6Pieces dp).length ≤ 8 := by simp only [evalIPv6Head] at hlen; omega
        rw [(ipv6Loop_pieces_sim dp (List.replicate 8 0) 0 none [] hbound1).2 (':' :: r.toList) (by simp)]
        have hl_len7 : (evalIPv6Pieces dp).length ≤ 7 := by simp only [evalIPv6Head] at hlen; omega
        have hpi8 : (0 + (evalIPv6Pieces dp).length == 8) = false := beq_false_of_ne (by omega)
        unfold ipv6Loop
        simp only [hpi8, beq_self_eq_true, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have hbound2 : (0 + (evalIPv6Pieces dp).length + 1) + (evalIPv6Tail hr).length ≤ 8 := by
          simp only [evalIPv6Head] at hlen; omega
        rw [ipv6Loop_tail_sim hr _ (0 + (evalIPv6Pieces dp).length + 1) (some (0 + (evalIPv6Pieces dp).length + 1)) [] hbound2]
        dsimp only
        have hset1 := setSlice_replicate_prefix [] (evalIPv6Pieces dp) 8 (by omega)
        simp only [List.length_nil, List.nil_append] at hset1
        rw [hset1]
        have hrep_split : List.replicate (8 - (evalIPv6Pieces dp).length) 0 =
            [0] ++ List.replicate (7 - (evalIPv6Pieces dp).length) 0 := by
          have hsub : 8 - (evalIPv6Pieces dp).length = (7 - (evalIPv6Pieces dp).length) + 1 := by omega
          rw [hsub, List.replicate_succ]; simp
        rw [hrep_split, ← List.append_assoc]
        have hset2 := setSlice_replicate_prefix (evalIPv6Pieces dp ++ [0]) (evalIPv6Tail hr)
          (7 - (evalIPv6Pieces dp).length) (by simp only [evalIPv6Head] at hlen; omega)
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hset2
        simp only [Nat.zero_add]
        rw [hset2]
        have hswap := ipv6CompressSwap_spec (evalIPv6Pieces dp) (evalIPv6Tail hr)
          (by simpa [evalIPv6Head] using hlen)
        simpa [evalIPv6, evalIPv6Head, Nat.sub_sub] using hswap

private theorem prepend_piece_to_tail {p t_str : String} (hp : isValidIPv6Piece p = true)
    (hne : t_str ≠ "") (t : ValidIPv6Tail t_str) :
    ∃ t' : ValidIPv6Tail (p ++ ":" ++ t_str),
      evalIPv6Tail t' = parseHexDigits p.toList :: evalIPv6Tail t := by
  cases t with
  | empty => exact absurd rfl hne
  | pieces dp =>
    exact ⟨.pieces (.cons p t_str rfl hp dp), rfl⟩
  | piecesAndIPv4 d4 =>
    cases d4 with
    | ipv4Only hv4 =>
      exact ⟨.piecesAndIPv4 (.piecesAndIPv4 p t_str rfl (.single p hp) hv4), rfl⟩
    | piecesAndIPv4 l4 r4 hs4 hl4 hr4 =>
      have heq : p ++ ":" ++ t_str = (p ++ ":" ++ l4) ++ ":" ++ r4 := by
        rw [hs4]; simp [String.append_assoc]
      refine ⟨.piecesAndIPv4 (.piecesAndIPv4 (p ++ ":" ++ l4) r4 heq (.cons p l4 rfl hp hl4) hr4), ?_⟩
      simp [evalIPv6Tail, evalIPv6PiecesAndIPv4, evalIPv6Pieces]

private theorem takeUpTo4Hex_len0_eq {cs : List Char}
    (h : (takeUpTo4Hex cs 0 0).2.1 = 0) : (takeUpTo4Hex cs 0 0).2.2 = cs := by
  unfold takeUpTo4Hex at h ⊢
  cases cs with
  | nil => rfl
  | cons c tl =>
    simp only [show (0 : Nat) < 4 from by decide, ↓reduceDIte] at h ⊢
    by_cases hc : isAsciiHexDigit c = true
    · exfalso
      simp only [hc, ↓reduceIte] at h
      simp only [Nat.zero_mul, Nat.zero_add] at h
      have hge : (takeUpTo4Hex tl (hexDigitVal c) 1).2.1 ≥ 1 :=
        (takeUpTo4Hex_props tl (hexDigitVal c) 1 (by decide)).2.2.1
      omega
    · have hcf : isAsciiHexDigit c = false := Bool.eq_false_iff.mpr hc
      simp [hcf]

private theorem ipv6Loop_errs_nonempty :
    ∀ (n : Nat) (cs : List Char) (addr : List Nat) (pieceIdx : Nat)
      (compress : Option Nat) (errs : List ValidationError)
      (addr' : List Nat) (pIdx' : Nat) (comp' : Option Nat) (errs' : List ValidationError),
      cs.length = n → errs ≠ [] →
      ipv6Loop cs addr pieceIdx compress errs = .ok ((addr', pIdx', comp'), errs') →
      errs' ≠ [] := by
  intro n
  refine Nat.strongRecOn n (fun n ih cs addr pieceIdx compress errs addr' pIdx' comp' errs' hlen hne h => ?_)
  cases cs with
  | nil =>
    unfold ipv6Loop at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hne
  | cons c rest0 =>
    unfold ipv6Loop at h
    by_cases hp8 : pieceIdx == 8
    · simp [hp8] at h
    · simp only [hp8, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcol : c == ':'
      · simp only [hcol, ↓reduceIte] at h
        by_cases hcomp : compress.isSome = true
        · simp [hcomp] at h
        · have hcomp_f : compress.isSome = false := Bool.eq_false_iff.mpr hcomp
          simp only [hcomp_f, Bool.false_eq_true, ↓reduceIte] at h
          exact ih rest0.length (by rw [← hlen]; simp) rest0 addr (pieceIdx + 1) (some (pieceIdx + 1)) errs
            addr' pIdx' comp' errs' rfl hne h
      · simp only [hcol, Bool.false_eq_true, ↓reduceIte] at h
        have hprops := takeUpTo4Hex_props (c :: rest0) 0 0 (by decide)
        split at h
        · split at h
          · contradiction
          · split at h
            · contradiction
            · cases hp4 : parseIPv4InIPv6Loop 0 (c :: rest0) [] with
              | error _ => rw [hp4] at h; contradiction
              | ok _ =>
                simp only [hp4, Except.ok.injEq, Prod.mk.injEq] at h
                rw [← h.2]; exact hne
        · rename_i afterColon hrest
          split at h
          · contradiction
          · have hlt : afterColon.length < n := by
              have hlt' : (takeUpTo4Hex (c :: rest0) 0 0).2.2.length ≤ (c :: rest0).length :=
                hprops.2.2.2
              rw [hrest] at hlt'
              simp only [List.length_cons] at hlt'
              rw [← hlen, List.length_cons]; omega
            have hne_err' : (if (takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
                decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                  16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1)) then
                errs ++ [.ipv6PieceLeadingZero] else errs) ≠ [] := by
              split <;> simp [hne]
            exact ih afterColon.length hlt afterColon _ (pieceIdx + 1) compress _ addr' pIdx' comp' errs' rfl hne_err' h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          split <;> simp [hne]
        · contradiction

private theorem ipv6Loop_complete_some :
    ∀ (n : Nat) (cs : List Char) (addr : List Nat) (pieceIdx comp : Nat)
      (addr' : List Nat) (pIdx' : Nat) (comp' : Option Nat),
      cs.length = n → pieceIdx ≤ 8 →
      ipv6Loop cs addr pieceIdx (some comp) [] = .ok ((addr', pIdx', comp'), []) →
      comp' = some comp ∧
        ∃ t : ValidIPv6Tail (String.ofList cs),
          pieceIdx + (evalIPv6Tail t).length = pIdx' ∧ pIdx' ≤ 8 ∧
          addr' = setSlice addr pieceIdx (evalIPv6Tail t) := by
  intro n
  refine Nat.strongRecOn n (fun n ih cs addr pieceIdx comp addr' pIdx' comp' hlen hpi h => ?_)
  cases cs with
  | nil =>
    unfold ipv6Loop at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
    exact ⟨rfl, .empty, by simp [evalIPv6Tail, hpi, setSlice]⟩
  | cons c rest0 =>
    unfold ipv6Loop at h
    by_cases hp8 : pieceIdx == 8
    · simp [hp8] at h
    · have hpi_lt : pieceIdx < 8 := by
        have hne : pieceIdx ≠ 8 := fun heq => by subst heq; simp at hp8
        omega
      simp only [hp8, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcol : c == ':'
      · simp [hcol] at h
      · have hcol_ne : c ≠ ':' := fun heq => by subst heq; simp at hcol
        simp only [hcol, Bool.false_eq_true, ↓reduceIte] at h
        have hprops := takeUpTo4Hex_props (c :: rest0) 0 0 (by decide)
        split at h
        · by_cases hl0 : (takeUpTo4Hex (c :: rest0) 0 0).2.1 == 0
          · simp [hl0] at h
          · by_cases hp6 : pieceIdx > 6
            · simp [hl0, hp6] at h
            · simp only [hl0, hp6, Bool.false_eq_true, ↓reduceIte] at h
              cases hp4 : parseIPv4InIPv6Loop 0 (c :: rest0) [] with
              | error _ => rw [hp4] at h; contradiction
              | ok hl =>
                rcases hl with ⟨hi16, lo16⟩
                simp only [hp4, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                have hp4' : parseIPv4InIPv6Loop 0 (String.ofList (c :: rest0)).toList [] =
                    .ok (hi16, lo16) := by simpa [String.toList_ofList] using hp4
                obtain ⟨hv4, rfl, rfl⟩ := parseIPv4InIPv6Loop_eq_isValidIPv4String.mp hp4'
                refine ⟨rfl, .piecesAndIPv4 (.ipv4Only (String.ofList (c :: rest0)) hv4), ?_, by omega, ?_⟩
                · simp [evalIPv6Tail, evalIPv6PiecesAndIPv4]
                · simp [evalIPv6Tail, evalIPv6PiecesAndIPv4, setSlice]
        · rename_i afterColon hrest
          by_cases hemp : afterColon.isEmpty = true
          · simp [hemp] at h
          · have hrem'_ne : afterColon ≠ [] := fun heq => by subst heq; simp at hemp
            have hemp_f : afterColon.isEmpty = false := Bool.eq_false_iff.mpr hemp
            simp only [hemp_f, Bool.false_eq_true, ↓reduceIte] at h
            have hlt_r : afterColon.length < n := by
              have hlt' : (takeUpTo4Hex (c :: rest0) 0 0).2.2.length ≤ (c :: rest0).length :=
                hprops.2.2.2
              rw [hrest] at hlt'
              simp only [List.length_cons] at hlt'
              rw [← hlen, List.length_cons]; omega
            have hnz_f : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
                decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                  16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) = false := by
              cases hb : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
                  decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                    16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) with
              | false => rfl
              | true =>
                exfalso
                simp only [hb, ↓reduceIte] at h
                exact ipv6Loop_errs_nonempty afterColon.length afterColon _ (pieceIdx + 1) (some comp)
                  ([.ipv6PieceLeadingZero]) addr' pIdx' comp' [] rfl (by simp) h rfl
            simp only [hnz_f, Bool.false_eq_true, ↓reduceIte] at h
            rcases htk_eq : takeUpTo4Hex (c :: rest0) 0 0 with ⟨val, len, rem⟩
            have hval_eq : (takeUpTo4Hex (c :: rest0) 0 0).1 = val := by rw [htk_eq]
            have hlen_eq : (takeUpTo4Hex (c :: rest0) 0 0).2.1 = len := by rw [htk_eq]
            have hrem_eq : (takeUpTo4Hex (c :: rest0) 0 0).2.2 = rem := by rw [htk_eq]
            have hnz_p : ¬ (len > 1 ∧ val < 16 ^ (len - 1)) := by
              intro ⟨h1, h2⟩
              have hb : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
                  decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                    16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) = true := by
                rw [hval_eq, hlen_eq]; simp [h1, h2]
              rw [hb] at hnz_f; contradiction
            have hlen1 : len ≥ 1 := by
              by_cases hz : len = 0
              · exfalso
                have hrem0 := takeUpTo4Hex_len0_eq (by rw [hlen_eq]; exact hz)
                rw [hrest] at hrem0
                injection hrem0 with h1 _
                exact hcol_ne h1.symm
              · omega
            obtain ⟨p, hp_eq, hp_valid, hval_p, _⟩ := takeUpTo4Hex_to_piece htk_eq hlen1 hnz_p
            have hval_eq2 : (takeUpTo4Hex (c :: rest0) 0 0).1 = parseHexDigits p.toList := by
              rw [hval_eq, hval_p]
            rw [hval_eq2] at h
            obtain ⟨hc', t_rest, hlen_rest, hpi_rest, had_rest⟩ :=
              ih afterColon.length hlt_r afterColon (addr.set pieceIdx (parseHexDigits p.toList))
                (pieceIdx + 1) comp addr' pIdx' comp' rfl (by omega) h
            refine ⟨hc', ?_⟩
            have hp_eq' : c :: rest0 = p.toList ++ ':' :: afterColon := by
              rw [← hrem_eq, hrest] at hp_eq; exact hp_eq
            have hstr_eq : String.ofList (c :: rest0) = p ++ ":" ++ String.ofList afterColon := by
              apply String.toList_inj.mp
              simp only [String.toList_ofList, String.toList_append]
              rw [hp_eq']
              have : (":" : String).toList = [':'] := rfl
              simp [this]
            have hne_rem : String.ofList afterColon ≠ "" := by
              intro h0
              have := congrArg String.toList h0
              simp only [String.toList_ofList] at this
              exact hrem'_ne this
            obtain ⟨t', heval_t'⟩ := prepend_piece_to_tail hp_valid hne_rem t_rest
            rw [hstr_eq]
            refine ⟨t', ?_, hpi_rest, ?_⟩
            · rw [heval_t', List.length_cons]; omega
            · rw [heval_t', setSlice, had_rest]
        · rename_i hrest
          have hnz_f : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
              decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) = false := by
            cases hb : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
                decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                  16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) with
            | false => rfl
            | true => exfalso; simp [hb] at h
          simp only [hnz_f, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
          rcases htk_eq : takeUpTo4Hex (c :: rest0) 0 0 with ⟨val, len, rem⟩
          have hval_eq : (takeUpTo4Hex (c :: rest0) 0 0).1 = val := by rw [htk_eq]
          have hlen_eq : (takeUpTo4Hex (c :: rest0) 0 0).2.1 = len := by rw [htk_eq]
          have hrem_eq : (takeUpTo4Hex (c :: rest0) 0 0).2.2 = rem := by rw [htk_eq]
          have hnz_p : ¬ (len > 1 ∧ val < 16 ^ (len - 1)) := by
            intro ⟨h1, h2⟩
            have hb : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
                decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                  16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) = true := by
              rw [hval_eq, hlen_eq]; simp [h1, h2]
            rw [hb] at hnz_f; contradiction
          have hlen1 : len ≥ 1 := by
            by_cases hz : len = 0
            · exfalso
              have hrem0 := takeUpTo4Hex_len0_eq (by rw [hlen_eq]; exact hz)
              rw [hrest] at hrem0; contradiction
            · omega
          obtain ⟨p, hp_eq, hp_valid, hval_p, _⟩ := takeUpTo4Hex_to_piece htk_eq hlen1 hnz_p
          have hrem_nil : rem = [] := by rw [← hrem_eq, hrest]
          rw [hrem_nil, List.append_nil] at hp_eq
          have hp_str : String.ofList (c :: rest0) = p := by
            apply String.toList_inj.mp
            simpa [String.toList_ofList] using hp_eq
          refine ⟨rfl, ?_⟩
          rw [hp_str]
          refine ⟨.pieces (.single p hp_valid), ?_, by omega, ?_⟩
          · simp [evalIPv6Tail, evalIPv6Pieces]
          · simp [evalIPv6Tail, evalIPv6Pieces, setSlice, hval_p]
        · contradiction

private theorem ipv6Loop_complete_none :
    ∀ (n : Nat) (cs : List Char) (addr : List Nat) (pieceIdx : Nat)
      (addr' : List Nat) (pIdx' : Nat) (comp' : Option Nat),
      cs.length = n → pieceIdx ≤ 8 →
      ipv6Loop cs addr pieceIdx none [] = .ok ((addr', pIdx', comp'), []) →
      (comp' = none ∧
        ∃ t : ValidIPv6Tail (String.ofList cs),
          pieceIdx + (evalIPv6Tail t).length = pIdx' ∧ pIdx' ≤ 8 ∧
          addr' = setSlice addr pieceIdx (evalIPv6Tail t)) ∨
      (∃ c : Nat, comp' = some c ∧
        ((∃ hr : ValidIPv6Tail (String.ofList (cs.drop 1)),
            cs.head? = some ':' ∧ c = pieceIdx + 1 ∧
            pIdx' = c + (evalIPv6Tail hr).length ∧ pIdx' ≤ 8 ∧
            addr' = setSlice addr c (evalIPv6Tail hr)) ∨
         (∃ (l r : String) (hl : ValidIPv6Pieces l) (hr : ValidIPv6Tail r),
            String.ofList cs = l ++ "::" ++ r ∧
            c = pieceIdx + (evalIPv6Pieces hl).length + 1 ∧
            pIdx' = c + (evalIPv6Tail hr).length ∧ pIdx' ≤ 8 ∧
            addr' = setSlice (setSlice addr pieceIdx (evalIPv6Pieces hl)) c (evalIPv6Tail hr)))) := by
  intro n
  refine Nat.strongRecOn n (fun n ih cs addr pieceIdx addr' pIdx' comp' hlen hpi h => ?_)
  cases cs with
  | nil =>
    unfold ipv6Loop at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
    exact Or.inl ⟨rfl, .empty, by simp [evalIPv6Tail, hpi, setSlice]⟩
  | cons c rest0 =>
    unfold ipv6Loop at h
    by_cases hp8 : pieceIdx == 8
    · simp [hp8] at h
    · have hpi_lt : pieceIdx < 8 := by
        have hne : pieceIdx ≠ 8 := fun heq => by subst heq; simp at hp8
        omega
      simp only [hp8, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcol : c == ':'
      · have hc_col : c = ':' := beq_iff_eq.mp hcol
        subst hc_col
        simp only [beq_self_eq_true, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hc', hr, hlen_r, hpi_r, had_r⟩ :=
          ipv6Loop_complete_some rest0.length rest0 addr (pieceIdx + 1) (pieceIdx + 1)
            addr' pIdx' comp' rfl (by omega) h
        refine Or.inr ⟨pieceIdx + 1, hc', Or.inl ⟨hr, rfl, rfl, hlen_r.symm, hpi_r, had_r⟩⟩
      · have hcol_ne : c ≠ ':' := fun heq => by subst heq; simp at hcol
        simp only [hcol, Bool.false_eq_true, ↓reduceIte] at h
        have hprops := takeUpTo4Hex_props (c :: rest0) 0 0 (by decide)
        split at h
        · by_cases hl0 : (takeUpTo4Hex (c :: rest0) 0 0).2.1 == 0
          · simp [hl0] at h
          · by_cases hp6 : pieceIdx > 6
            · simp [hl0, hp6] at h
            · simp only [hl0, hp6, Bool.false_eq_true, ↓reduceIte] at h
              cases hp4 : parseIPv4InIPv6Loop 0 (c :: rest0) [] with
              | error _ => rw [hp4] at h; contradiction
              | ok hl =>
                rcases hl with ⟨hi16, lo16⟩
                simp only [hp4, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
                have hp4' : parseIPv4InIPv6Loop 0 (String.ofList (c :: rest0)).toList [] =
                    .ok (hi16, lo16) := by simpa [String.toList_ofList] using hp4
                obtain ⟨hv4, rfl, rfl⟩ := parseIPv4InIPv6Loop_eq_isValidIPv4String.mp hp4'
                refine Or.inl ⟨rfl, .piecesAndIPv4 (.ipv4Only (String.ofList (c :: rest0)) hv4), ?_, by omega, ?_⟩
                · simp [evalIPv6Tail, evalIPv6PiecesAndIPv4]
                · simp [evalIPv6Tail, evalIPv6PiecesAndIPv4, setSlice]
        · rename_i afterColon hrest
          by_cases hemp : afterColon.isEmpty = true
          · simp [hemp] at h
          · have hrem'_ne : afterColon ≠ [] := fun heq => by subst heq; simp at hemp
            have hemp_f : afterColon.isEmpty = false := Bool.eq_false_iff.mpr hemp
            simp only [hemp_f, Bool.false_eq_true, ↓reduceIte] at h
            have hlt_r : afterColon.length < n := by
              have hlt' : (takeUpTo4Hex (c :: rest0) 0 0).2.2.length ≤ (c :: rest0).length :=
                hprops.2.2.2
              rw [hrest] at hlt'
              simp only [List.length_cons] at hlt'
              rw [← hlen, List.length_cons]; omega
            have hnz_f : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
                decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                  16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) = false := by
              cases hb : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
                  decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                    16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) with
              | false => rfl
              | true =>
                exfalso
                simp only [hb, ↓reduceIte] at h
                exact ipv6Loop_errs_nonempty afterColon.length afterColon _ (pieceIdx + 1) none
                  ([.ipv6PieceLeadingZero]) addr' pIdx' comp' [] rfl (by simp) h rfl
            simp only [hnz_f, Bool.false_eq_true, ↓reduceIte] at h
            rcases htk_eq : takeUpTo4Hex (c :: rest0) 0 0 with ⟨val, len, rem⟩
            have hval_eq : (takeUpTo4Hex (c :: rest0) 0 0).1 = val := by rw [htk_eq]
            have hlen_eq : (takeUpTo4Hex (c :: rest0) 0 0).2.1 = len := by rw [htk_eq]
            have hrem_eq : (takeUpTo4Hex (c :: rest0) 0 0).2.2 = rem := by rw [htk_eq]
            have hnz_p : ¬ (len > 1 ∧ val < 16 ^ (len - 1)) := by
              intro ⟨h1, h2⟩
              have hb : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
                  decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                    16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) = true := by
                rw [hval_eq, hlen_eq]; simp [h1, h2]
              rw [hb] at hnz_f; contradiction
            have hlen1 : len ≥ 1 := by
              by_cases hz : len = 0
              · exfalso
                have hrem0 := takeUpTo4Hex_len0_eq (by rw [hlen_eq]; exact hz)
                rw [hrest] at hrem0
                injection hrem0 with h1 _
                exact hcol_ne h1.symm
              · omega
            obtain ⟨p, hp_eq, hp_valid, hval_p, _⟩ := takeUpTo4Hex_to_piece htk_eq hlen1 hnz_p
            have hval_eq2 : (takeUpTo4Hex (c :: rest0) 0 0).1 = parseHexDigits p.toList := by
              rw [hval_eq, hval_p]
            rw [hval_eq2] at h
            have hp_eq' : c :: rest0 = p.toList ++ ':' :: afterColon := by
              rw [← hrem_eq, hrest] at hp_eq; exact hp_eq
            have hstr_eq : String.ofList (c :: rest0) = p ++ ":" ++ String.ofList afterColon := by
              apply String.toList_inj.mp
              simp only [String.toList_ofList, String.toList_append]
              rw [hp_eq']
              have : (":" : String).toList = [':'] := rfl
              simp [this]
            rcases ih afterColon.length hlt_r afterColon (addr.set pieceIdx (parseHexDigits p.toList))
                (pieceIdx + 1) addr' pIdx' comp' rfl (by omega) h with
              ⟨rfl, t_rest, hlen_rest, hpi_rest, had_rest⟩ | ⟨comp_c, rfl, hcomp_cases⟩
            · have hne_rem : String.ofList afterColon ≠ "" := by
                intro h0
                have := congrArg String.toList h0
                simp only [String.toList_ofList] at this
                exact hrem'_ne this
              obtain ⟨t', heval_t'⟩ := prepend_piece_to_tail hp_valid hne_rem t_rest
              refine Or.inl ⟨rfl, ?_⟩
              rw [hstr_eq]
              refine ⟨t', ?_, hpi_rest, ?_⟩
              · rw [heval_t', List.length_cons]; omega
              · rw [heval_t', setSlice, had_rest]
            · refine Or.inr ⟨comp_c, rfl, Or.inr ?_⟩
              rcases hcomp_cases with
                ⟨hr, hr_head, hc_eq, hpi_r, hp_le8, had_r⟩ |
                ⟨l0, r0, hl0, hr0, hstr0, hc_eq, hpi_r, hp_le8, had_r⟩
              · cases hrem'_cs : afterColon with
                | nil => rw [hrem'_cs] at hr_head; simp at hr_head
                | cons rc rtl =>
                  subst hrem'_cs
                  simp only [List.head?_cons, Option.some.injEq] at hr_head
                  subst hr_head
                  have hs_dc : String.ofList (c :: rest0) = p ++ "::" ++ String.ofList rtl := by
                    rw [hstr_eq]
                    apply String.toList_inj.mp
                    have hcol_s : (":" : String).toList = [':'] := rfl
                    have hdcol_s : ("::" : String).toList = [':', ':'] := rfl
                    simp only [String.toList_append, String.toList_ofList, hcol_s, hdcol_s,
                      List.append_assoc, List.cons_append, List.nil_append]
                  refine ⟨p, String.ofList rtl, .single p hp_valid, hr, hs_dc, ?_, hpi_r, hp_le8, ?_⟩
                  · simp only [evalIPv6Pieces, List.length_singleton]; omega
                  · simp only [evalIPv6Pieces, setSlice]
                    exact had_r
              · have hs_dc : String.ofList (c :: rest0) = (p ++ ":" ++ l0) ++ "::" ++ r0 := by
                  rw [hstr_eq, hstr0]; simp [String.append_assoc]
                refine ⟨p ++ ":" ++ l0, r0, .cons p l0 rfl hp_valid hl0, hr0, hs_dc, ?_, hpi_r, hp_le8, ?_⟩
                · simp only [evalIPv6Pieces, List.length_cons]; omega
                · simp only [evalIPv6Pieces, setSlice]
                  exact had_r
        · rename_i hrest
          have hnz_f : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
              decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) = false := by
            cases hb : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
                decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                  16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) with
            | false => rfl
            | true => exfalso; simp [hb] at h
          simp only [hnz_f, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
          rcases htk_eq : takeUpTo4Hex (c :: rest0) 0 0 with ⟨val, len, rem⟩
          have hval_eq : (takeUpTo4Hex (c :: rest0) 0 0).1 = val := by rw [htk_eq]
          have hlen_eq : (takeUpTo4Hex (c :: rest0) 0 0).2.1 = len := by rw [htk_eq]
          have hrem_eq : (takeUpTo4Hex (c :: rest0) 0 0).2.2 = rem := by rw [htk_eq]
          have hnz_p : ¬ (len > 1 ∧ val < 16 ^ (len - 1)) := by
            intro ⟨h1, h2⟩
            have hb : ((takeUpTo4Hex (c :: rest0) 0 0).2.1 > 1 &&
                decide ((takeUpTo4Hex (c :: rest0) 0 0).1 <
                  16 ^ ((takeUpTo4Hex (c :: rest0) 0 0).2.1 - 1))) = true := by
              rw [hval_eq, hlen_eq]; simp [h1, h2]
            rw [hb] at hnz_f; contradiction
          have hlen1 : len ≥ 1 := by
            by_cases hz : len = 0
            · exfalso
              have hrem0 := takeUpTo4Hex_len0_eq (by rw [hlen_eq]; exact hz)
              rw [hrest] at hrem0; contradiction
            · omega
          obtain ⟨p, hp_eq, hp_valid, hval_p, _⟩ := takeUpTo4Hex_to_piece htk_eq hlen1 hnz_p
          have hrem_nil : rem = [] := by rw [← hrem_eq, hrest]
          rw [hrem_nil, List.append_nil] at hp_eq
          have hp_str : String.ofList (c :: rest0) = p := by
            apply String.toList_inj.mp
            simpa [String.toList_ofList] using hp_eq
          refine Or.inl ⟨rfl, ?_⟩
          rw [hp_str]
          refine ⟨.pieces (.single p hp_valid), ?_, by omega, ?_⟩
          · simp [evalIPv6Tail, evalIPv6Pieces]
          · simp [evalIPv6Tail, evalIPv6Pieces, setSlice, hval_p]
        · contradiction

private theorem validIPv6Tail_of_nonempty {ts : String} (hne : ts ≠ "") (t : ValidIPv6Tail ts) :
    (∃ dp : ValidIPv6Pieces ts, evalIPv6Tail t = evalIPv6Pieces dp) ∨
    (∃ d4 : ValidIPv6PiecesAndIPv4 ts, evalIPv6Tail t = evalIPv6PiecesAndIPv4 d4) := by
  cases t with
  | empty => exact absurd rfl hne
  | pieces dp => exact Or.inl ⟨dp, rfl⟩
  | piecesAndIPv4 d4 => exact Or.inr ⟨d4, rfl⟩

theorem ipv6Parser_zero_errors_complete {s : String} {addr : List Nat}
    (h : ipv6Parser s = .ok (addr, [])) :
    ∃ d : ValidIPv6 s, evalIPv6 d = addr := by
  unfold ipv6Parser at h
  dsimp only at h
  cases hcs : s.toList with
  | nil =>
    rw [hcs] at h
    dsimp only [ipv6Init] at h
    cases hloop : ipv6Loop [] (List.replicate 8 0) 0 none [] with
    | error _ => rw [hloop] at h; contradiction
    | ok pair =>
      rcases pair with ⟨⟨a', pi', c'⟩, es'⟩
      rw [hloop] at h
      have hloop0 : ipv6Loop [] (List.replicate 8 0) 0 none [] = .ok ((List.replicate 8 0, 0, none), []) := by
        simp [ipv6Loop]
      rw [hloop] at hloop0
      simp only [Except.ok.injEq, Prod.mk.injEq] at hloop0
      rcases hloop0 with ⟨⟨_, rfl, rfl⟩, _⟩
      simp at h
  | cons c rest =>
    rw [hcs] at h
    by_cases hcol : c = ':'
    · subst hcol
      cases rest with
      | nil => simp [ipv6Init] at h
      | cons c2 rest' =>
        by_cases hc2 : c2 = ':'
        · subst hc2
          rw [ipv6Init_double_colon] at h
          dsimp only at h
          cases hloop : ipv6Loop rest' (List.replicate 8 0) 1 (some 1) [] with
          | error _ => rw [hloop] at h; contradiction
          | ok pair =>
            rcases pair with ⟨⟨a', pi', c'⟩, es'⟩
            rw [hloop] at h
            dsimp only at h
            have herrs_nil : es' = [] := by
              cases c' with
              | none =>
                by_cases hne8 : (pi' != 8) = true
                · simp [hne8] at h
                · simp [hne8] at h; exact h.2
              | some _ => simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2
            subst herrs_nil
            obtain ⟨hc', hr, hlen_r, hpi_r, had_r⟩ :=
              ipv6Loop_complete_some rest'.length rest' (List.replicate 8 0) 1 1 a' pi' c'
                rfl (by decide) hloop
            subst hc'
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            have hs_eq : s = "" ++ "::" ++ String.ofList rest' := by
              apply String.toList_inj.mp
              rw [hcs]
              have hd : ("::" : String).toList = [':', ':'] := rfl
              simp [String.toList_append, hd, String.toList_ofList]
            have hsum : (evalIPv6Head (ValidIPv6Head.empty)).length + (evalIPv6Tail hr).length ≤ 7 := by
              simp [evalIPv6Head]; omega
            refine ⟨.compressed "" (String.ofList rest') hs_eq .empty hr hsum, ?_⟩
            have hrep8 : List.replicate 8 0 = [0] ++ List.replicate 7 0 := by decide
            rw [had_r, hrep8]
            have hset := setSlice_replicate_prefix [0] (evalIPv6Tail hr) 7 (by omega)
            simp only [List.length_singleton] at hset
            rw [hset]
            have hswap := ipv6CompressSwap_spec [] (evalIPv6Tail hr)
              (by simp only [List.length_nil, Nat.zero_add]; omega)
            have hpi_eq : 1 + (evalIPv6Tail hr).length = pi' := hlen_r
            rw [← hpi_eq]
            simpa [evalIPv6, evalIPv6Head] using hswap.symm
        · rw [ipv6Init_single_colon hc2] at h; contradiction
    · rw [ipv6Init_noncolon hcol] at h
      dsimp only at h
      cases hloop : ipv6Loop (c :: rest) (List.replicate 8 0) 0 none [] with
      | error _ => rw [hloop] at h; contradiction
      | ok pair =>
        rcases pair with ⟨⟨a', pi', c'⟩, es'⟩
        rw [hloop] at h
        dsimp only at h
        have herrs_nil : es' = [] := by
          cases c' with
          | none =>
            by_cases hne8 : (pi' != 8) = true
            · simp [hne8] at h
            · simp [hne8] at h; exact h.2
          | some _ => simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact h.2
        subst herrs_nil
        rcases ipv6Loop_complete_none (c :: rest).length (c :: rest) (List.replicate 8 0) 0
            a' pi' c' rfl (by decide) hloop with
          ⟨rfl, t, hlen_t, hpi_t, had_t⟩ | ⟨comp_c, rfl, hcomp_cases⟩
        · by_cases hne8 : (pi' != 8) = true
          · simp [hne8] at h
          · have hpi8 : pi' = 8 := by
              have : (pi' != 8) = false := Bool.eq_false_iff.mpr hne8
              simpa using this
            simp only [hne8, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            have hset := setSlice_replicate_prefix [] (evalIPv6Tail t) 8 (by omega)
            simp only [List.length_nil, List.nil_append, Nat.zero_add] at hlen_t hset
            rw [hlen_t, hpi8, Nat.sub_self, List.replicate_zero, List.append_nil] at hset
            have hs_eq : String.ofList (c :: rest) = s := by
              rw [← hcs, String.ofList_toList]
            have hne_s : String.ofList (c :: rest) ≠ "" := by
              intro h0
              have : (String.ofList (c :: rest)).toList = [] := by rw [h0]; rfl
              rw [String.toList_ofList] at this
              cases this
            rcases validIPv6Tail_of_nonempty hne_s t with ⟨dp, hdp_eq⟩ | ⟨d4, hd4_eq⟩
            · have hlen_p : (evalIPv6Pieces dp).length = 8 := by simpa [hdp_eq, hpi8] using hlen_t
              obtain ⟨dp', hdp'⟩ : ∃ dp' : ValidIPv6Pieces s, evalIPv6Pieces dp' = evalIPv6Pieces dp := by
                rw [← hs_eq]; exact ⟨dp, rfl⟩
              refine ⟨.pieces8 dp' (by rw [hdp']; exact hlen_p), ?_⟩
              simpa [evalIPv6, hdp_eq, had_t, hdp'] using hset.symm
            · have hlen_4 : (evalIPv6PiecesAndIPv4 d4).length = 8 := by simpa [hd4_eq, hpi8] using hlen_t
              obtain ⟨d4', hd4'⟩ :
                  ∃ d4' : ValidIPv6PiecesAndIPv4 s, evalIPv6PiecesAndIPv4 d4' = evalIPv6PiecesAndIPv4 d4 := by
                rw [← hs_eq]; exact ⟨d4, rfl⟩
              refine ⟨.piecesAndIPv4_8 d4' (by rw [hd4']; exact hlen_4), ?_⟩
              simpa [evalIPv6, hd4_eq, had_t, hd4'] using hset.symm
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          rcases hcomp_cases with
            ⟨_, hr_head, _, _, _, _⟩ | ⟨l, r, hl, hr, hstr, rfl, hpi_r, hp_le8, had_r⟩
          · simp at hr_head; exact absurd hr_head hcol
          · have hs_eq : s = l ++ "::" ++ r := by
              rw [← hstr, ← hcs, String.ofList_toList]
            have hsum : (evalIPv6Head (ValidIPv6Head.pieces hl)).length + (evalIPv6Tail hr).length ≤ 7 := by
              simp [evalIPv6Head]; omega
            refine ⟨.compressed l r hs_eq (.pieces hl) hr hsum, ?_⟩
            have hset1 := setSlice_replicate_prefix [] (evalIPv6Pieces hl) 8 (by simp [evalIPv6Head] at hsum; omega)
            simp only [List.length_nil, List.nil_append, Nat.zero_add] at had_r hpi_r hset1
            rw [hset1] at had_r
            have hrep_split : List.replicate (8 - (evalIPv6Pieces hl).length) 0 =
                [0] ++ List.replicate (7 - (evalIPv6Pieces hl).length) 0 := by
              have hsub : 8 - (evalIPv6Pieces hl).length = (7 - (evalIPv6Pieces hl).length) + 1 := by omega
              rw [hsub, List.replicate_succ]; simp
            rw [hrep_split, ← List.append_assoc] at had_r
            have hset2 := setSlice_replicate_prefix (evalIPv6Pieces hl ++ [0]) (evalIPv6Tail hr)
              (7 - (evalIPv6Pieces hl).length) (by omega)
            simp only [List.length_append, List.length_cons, List.length_nil] at hset2
            rw [hset2] at had_r
            rw [had_r, hpi_r]
            have hswap := ipv6CompressSwap_spec (evalIPv6Pieces hl) (evalIPv6Tail hr) (by omega)
            simpa [evalIPv6, evalIPv6Head, Nat.sub_sub] using hswap.symm

/-! ## Host parser equivalence (`url.bs` lines 1024-1500) -/

private theorem asciiLowerChar_eq_self_of_digit_or_dot {c : Char}
    (h : isAsciiDigit (asciiLowerChar c) = true ∨ asciiLowerChar c = '.') :
    asciiLowerChar c = c := by
  by_cases ha : c.toNat ≤ 127
  · have htbl : (List.range 128).all (fun n =>
        let ch := Char.ofNat n
        let lo := asciiLowerChar ch
        decide (!(isAsciiDigit lo || lo == '.') || lo == ch)) = true := by decide
    have hmem : c.toNat ∈ List.range 128 := List.mem_range.mpr (Nat.lt_succ_of_le ha)
    have ht := List.all_eq_true.mp htbl c.toNat hmem
    have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
    rw [hch] at ht
    rcases h with hd | hdot
    · simp [hd] at ht; exact ht
    · simp [hdot] at ht; rw [hdot]; exact ht
  · unfold asciiLowerChar isAsciiUpperAlpha
    have hZ : ('Z' : Char).toNat = 90 := rfl
    have hf : ('A' ≤ c && c ≤ 'Z') = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; change ¬(c.toNat ≤ 'Z'.toNat); omega
    simp [hf]

private theorem asciiLowercase_eq_self_of_digits_or_dot {s : String}
    (h : ∀ c ∈ (asciiLowercase s).toList, isAsciiDigit c = true ∨ c = '.') :
    asciiLowercase s = s := by
  apply String.toList_inj.mp
  unfold asciiLowercase at h ⊢
  rw [String.toList_ofList] at h ⊢
  suffices hcs : ∀ cs : List Char,
      (∀ c ∈ List.map asciiLowerChar cs, isAsciiDigit c = true ∨ c = '.') →
      List.map asciiLowerChar cs = cs from hcs s.toList h
  intro cs hcs
  induction cs with
  | nil => rfl
  | cons c tl ih =>
    have hc := asciiLowerChar_eq_self_of_digit_or_dot (hcs (asciiLowerChar c) (by simp))
    have htl := ih (fun x hx => hcs x (by simp [hx]))
    simp [hc, htl]

private theorem list_eq_dropLast_append_last {α : Type} {xs : List α} {x : α}
    (h : xs.getLast? = some x) : xs = xs.dropLast ++ [x] := by
  induction xs with
  | nil => simp at h
  | cons a tl ih =>
    cases tl with
    | nil => simp at h; subst h; rfl
    | cons b tl2 =>
      have hl : (b :: tl2).getLast? = some x := by simpa [List.getLast?_cons_cons] using h
      simpa [List.dropLast] using congrArg (a :: ·) (ih hl)

theorem hostParser_patched_sound {u : UTS46} {s : String} (d : ValidHostDerivation u s) :
    hostParser_patched u s false = .ok (evalHostGrammar d, []) := by
  unfold hostParser_patched hostParserCore
  cases d with
  | domain r hto hend =>
    have hno_br : '[' ∉ s.toList := by
      intro hm
      have hdel := u.strict_no_delimiters hto '[' hm
      have ht : isURLHostDelimiter '[' = true := by decide
      rw [ht] at hdel; contradiction
    have hnonbr : hostParserNonBracket u true s false = .ok (.domain r, []) := by
      unfold hostParserNonBracket
      have hnopct := u.strict_no_percent_chars hto
      have hdom_str : u.toASCII (utf8DecodeWithoutBOM (percentDecodeString s)) true = some r := by
        rw [u.strict_domain_bom_equiv hnopct true]
        exact hto
      have hdom := (domainParser_relaxed_zero_errors u (utf8DecodeWithoutBOM (percentDecodeString s)) r).mpr hdom_str
      simp [hnopct, hdom, hend]
    cases hcs : s.toList with
    | nil => exact hnonbr
    | cons c rest =>
      have hc : c ≠ '[' := fun heq => hno_br (hcs ▸ heq ▸ by simp)
      have hcf : (c == '[') = false := beq_false_of_ne hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact hnonbr
  | ipv4 hv4 =>
    have ha := isValidIPv4String_isAscii hv4
    have hno_br : '[' ∉ s.toList := by
      intro hm
      rcases isValidIPv4String_all_digits_or_dot hv4 '[' hm with hd | hc
      · have hf : isAsciiDigit '[' = false := by decide
        rw [hf] at hd; contradiction
      · contradiction
    have hnopct : hasPercentEncodedByte s = false := by
      unfold hasPercentEncodedByte
      have hnp : '%' ∉ s.toList := by
        intro hm
        rcases isValidIPv4String_all_digits_or_dot hv4 '%' hm with hd | hc
        · have hf : isAsciiDigit '%' = false := by decide
          rw [hf] at hd; contradiction
        · contradiction
      suffices hs : ∀ cs : List Char, '%' ∉ cs → hasPercentEncodedByteChars cs = false from hs s.toList hnp
      intro cs hcs
      induction cs with
      | nil => rfl
      | cons ch tl ih =>
        have hch : ch ≠ '%' := fun he => hcs (he ▸ by simp)
        have hne : (ch == '%') = false := beq_false_of_ne hch
        unfold hasPercentEncodedByteChars
        simp [hne, ih (fun h => hcs (by simp [h]))]
    have hto := u.strict_ipv4 hv4
    have hnonbr : hostParserNonBracket u true s false = .ok (.ipv4 (evalIPv4String s), []) := by
      unfold hostParserNonBracket
      have hdom_str : u.toASCII (utf8DecodeWithoutBOM (percentDecodeString s)) true = some s := by
        rw [u.strict_domain_bom_equiv hnopct true]; exact hto
      have hdom := (domainParser_relaxed_zero_errors u (utf8DecodeWithoutBOM (percentDecodeString s)) s).mpr hdom_str
      have hend := endsInNumber_of_isValidIPv4String hv4
      have hv4_ok := ipv4Parser_zero_errors_iff.mpr ⟨hv4, rfl⟩
      simp [hnopct, hdom, hend, ha, hv4_ok]
    cases hcs : s.toList with
    | nil => exact hnonbr
    | cons c rest =>
      have hc : c ≠ '[' := fun heq => hno_br (hcs ▸ heq ▸ by simp)
      have hcf : (c == '[') = false := beq_false_of_ne hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact hnonbr
  | ipv6 inner hs hv6 =>
    have hcs : s.toList = '[' :: (inner.toList ++ [']']) := by
      rw [hs]
      have hL : ("[" : String).toList = ['['] := rfl
      have hR : ("]" : String).toList = [']'] := rfl
      simp [String.toList_append, hL, hR]
    rw [hcs]
    dsimp only
    have hlast : (inner.toList ++ [']']).getLast? = some ']' := by
      have hne_br : ([']'] : List Char) ≠ [] := by simp
      induction inner.toList with
      | nil => rfl
      | cons a t ih =>
        cases t with
        | nil => simp [List.getLast?_cons_cons]
        | cons b tl => simpa [List.getLast?_cons_cons] using ih
    have hne_last : ((inner.toList ++ [']']).getLast? != some ']') = false := by simp [hlast]
    have hdrop : (inner.toList ++ [']']).dropLast = inner.toList := by simp
    simp only [beq_self_eq_true, ↓reduceIte, hne_last, Bool.false_eq_true, hdrop, String.ofList_toList]
    rw [ipv6Parser_zero_errors_sound hv6]
    rfl

theorem hostParser_patched_complete {u : UTS46} {s : String} {h : Host}
    (hok : hostParser_patched u s false = .ok (h, [])) :
    ∃ d : ValidHostDerivation u s, evalHostGrammar d = h := by
  unfold hostParser_patched hostParserCore at hok
  have handle_nonbracket : hostParserNonBracket u true s false = .ok (h, []) →
      ∃ d : ValidHostDerivation u s, evalHostGrammar d = h := by
    intro hnb
    unfold hostParserNonBracket at hnb
    simp only [Bool.false_eq_true, ↓reduceIte] at hnb
    have hnopct : hasPercentEncodedByte s = false := by
      by_cases hp : hasPercentEncodedByte s = true
      · exfalso
        simp only [hp, ↓reduceIte] at hnb
        cases hdom : domainParser u (utf8DecodeWithoutBOM (percentDecodeString s)) false with
        | error _ => rw [hdom] at hnb; contradiction
        | ok pair =>
          rcases pair with ⟨ad, de⟩
          simp only [hdom] at hnb
          by_cases hend : endsInNumber ad = true
          · simp only [hend, ↓reduceIte] at hnb
            cases hv4 : ipv4Parser ad with
            | error _ => rw [hv4] at hnb; contradiction
            | ok p4 =>
              simp only [hv4, Except.ok.injEq, Prod.mk.injEq] at hnb
              have he := hnb.2
              split at he <;> simp at he
          · simp [hend] at hnb
      · exact Bool.eq_false_iff.mpr hp
    simp only [hnopct, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hnb
    cases hdom : domainParser u (utf8DecodeWithoutBOM (percentDecodeString s)) false with
    | error _ => rw [hdom] at hnb; contradiction
    | ok pair =>
      rcases pair with ⟨ad, de⟩
      simp only [hdom] at hnb
      by_cases hend : endsInNumber ad = true
      · simp only [hend, ↓reduceIte] at hnb
        have hde : de = [] := by
          by_cases h : de = []
          · exact h
          · exfalso
            cases hv4 : ipv4Parser ad with
            | error _ => rw [hv4] at hnb; contradiction
            | ok p4 =>
              simp only [hv4, Except.ok.injEq, Prod.mk.injEq] at hnb
              have he := hnb.2
              split at he <;> simp [h] at he
        subst hde
        have ha : isAsciiString s = true := by
          by_cases ha' : isAsciiString s = true
          · exact ha'
          · exfalso
            have haf : (!isAsciiString s) = true := by simp [ha']
            simp only [haf, ↓reduceIte] at hnb
            cases hv4 : ipv4Parser ad with
            | error _ => rw [hv4] at hnb; contradiction
            | ok p4 => simp only [hv4, Except.ok.injEq, Prod.mk.injEq] at hnb; simp at hnb
        have ha_f : (!isAsciiString s) = false := by simp [ha]
        simp only [ha_f, Bool.false_eq_true, ↓reduceIte] at hnb
        cases hv4 : ipv4Parser ad with
        | error _ => rw [hv4] at hnb; contradiction
        | ok p4 =>
          rcases p4 with ⟨addr, v4e⟩
          simp only [hv4, Except.ok.injEq, Prod.mk.injEq] at hnb
          rcases hnb with ⟨rfl, rfl⟩
          obtain ⟨hv4_ad, rfl⟩ := ipv4Parser_zero_errors_iff.mp hv4
          have hto := (domainParser_relaxed_zero_errors u _ ad).mp hdom
          rw [u.strict_domain_bom_equiv hnopct true] at hto
          have had_eq := u.strict_ascii_eq_lower ha hto
          have hlower_self := asciiLowercase_eq_self_of_digits_or_dot
            (by rw [← had_eq]; exact isValidIPv4String_all_digits_or_dot hv4_ad)
          have hs_ad : s = ad := by rw [had_eq, hlower_self]
          rw [← hs_ad] at hv4_ad
          exact ⟨.ipv4 hv4_ad, by simp [evalHostGrammar, hs_ad]⟩
      · have hendf : endsInNumber ad = false := Bool.eq_false_iff.mpr hend
        simp only [hendf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hnb
        rcases hnb with ⟨rfl, rfl⟩
        have hto := (domainParser_relaxed_zero_errors u _ ad).mp hdom
        rw [u.strict_domain_bom_equiv hnopct true] at hto
        exact ⟨.domain ad hto hendf, rfl⟩
  cases hcs : s.toList with
  | nil => rw [hcs] at hok; exact handle_nonbracket hok
  | cons c rest =>
    rw [hcs] at hok
    by_cases hbr : c = '['
    · subst hbr
      simp only [beq_self_eq_true, ↓reduceIte] at hok
      by_cases hclose : rest.getLast? != some ']'
      · simp [hclose] at hok
      · have hclose_f : (rest.getLast? != some ']') = false := Bool.eq_false_iff.mpr hclose
        have hlast_eq : rest.getLast? = some ']' := by simpa using hclose_f
        simp only [hclose_f, Bool.false_eq_true, ↓reduceIte] at hok
        cases hv6 : ipv6Parser (String.ofList rest.dropLast) with
        | error _ => rw [hv6] at hok; contradiction
        | ok pair =>
          rcases pair with ⟨pieces, errs⟩
          simp only [hv6, Except.ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          obtain ⟨d6, rfl⟩ := ipv6Parser_zero_errors_complete hv6
          have hs_eq : s = "[" ++ String.ofList rest.dropLast ++ "]" := by
            apply String.toList_inj.mp
            rw [hcs, list_eq_dropLast_append_last hlast_eq]
            have hL : ("[" : String).toList = ['['] := rfl
            have hR : ("]" : String).toList = [']'] := rfl
            simp [String.toList_append, hL, hR, String.toList_ofList]
          exact ⟨.ipv6 (String.ofList rest.dropLast) hs_eq d6, rfl⟩
    · have hbrf : (c == '[') = false := beq_false_of_ne hbr
      simp only [hbrf, Bool.false_eq_true, ↓reduceIte] at hok
      exact handle_nonbracket hok

theorem hostParser_patched_zero_errors_iff {u : UTS46} {s : String} {h : Host} :
    hostParser_patched u s false = .ok (h, []) ↔
      ∃ d : ValidHostDerivation u s, evalHostGrammar d = h :=
  ⟨hostParser_patched_complete, fun ⟨d, hd⟩ => hd ▸ hostParser_patched_sound d⟩

/-! ## Opaque host equivalence (`s ≠ ""` vs `s = ""`) -/

private theorem urlUnits_nonempty_of_string_nonempty {units : List URLUnit}
    {s : String} (hs : s = URLUnit.toString units) (hne : s ≠ "") : units ≠ [] := by
  intro h0
  rw [h0] at hs
  apply hne hs

theorem opaqueHostParser_sound {s : String} (d : ValidOpaqueHostDerivation s) :
    opaqueHostParser s = .ok (evalOpaqueHostGrammar d, []) := by
  cases d with
  | mk units hs hne hvalid =>
    have hs_ne : s ≠ "" := by
      intro h0
      rw [h0] at hs
      have hflat : URLUnit.flatten units = [] := by
        simpa [URLUnit.toString] using congrArg String.toList hs.symm
      cases units with
      | nil => exact hne rfl
      | cons x _ =>
        cases x with
        | char _ => simp [URLUnit.flatten, URLUnit.toChars] at hflat
        | pct _ _ => simp [URLUnit.flatten, URLUnit.toChars] at hflat
    have hu : isURLUnits isForbiddenHostCodePoint s.toList = true := by
      rw [hs]
      exact isURLUnits_iff_exists.mpr ⟨units, hvalid, by simp [URLUnit.toString]⟩
    exact (opaqueHostParser_zero_errors_nonempty hs_ne).mpr ⟨hu, rfl⟩

theorem opaqueHostParser_complete {s : String} {h : Host} (hne : s ≠ "")
    (hok : opaqueHostParser s = .ok (h, [])) :
    ∃ d : ValidOpaqueHostDerivation s, evalOpaqueHostGrammar d = h := by
  rw [opaqueHostParser_zero_errors_iff] at hok
  rcases hok with ⟨hu, rfl⟩
  have hbe : (s == "") = false := beq_false_of_ne hne
  simp only [hbe, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨units, hvalid, hflat⟩ := isURLUnits_iff_exists.mp hu
  have hs : s = URLUnit.toString units := by
    apply String.toList_inj.mp
    simpa [URLUnit.toString] using hflat.symm
  have hne_u := urlUnits_nonempty_of_string_nonempty hs hne
  exact ⟨.mk units hs hne_u hvalid, rfl⟩

theorem opaqueHostParser_zero_errors_iff_nonempty {s : String} {h : Host} (hne : s ≠ "") :
    opaqueHostParser s = .ok (h, []) ↔
      ∃ d : ValidOpaqueHostDerivation s, evalOpaqueHostGrammar d = h :=
  ⟨opaqueHostParser_complete hne, fun ⟨d, hd⟩ => hd ▸ opaqueHostParser_sound d⟩

theorem hostParser_patched_opaque_sound {u : UTS46} {s : String} (d : ValidOpaqueHostDerivation s) :
    hostParser_patched u s true = .ok (evalOpaqueHostGrammar d, []) := by
  cases d with
  | mk units hs hne hvalid =>
    have hbr_no : '[' ∉ s.toList := by
      rw [hs]
      simp only [URLUnit.toString, String.toList_ofList]
      refine validURLUnits_not_mem_excluded (fun d hd => ?_) hvalid (c := '[') (by decide)
      by_cases ha : d.toNat ≤ 127
      · have htbl : (List.range 128).all (fun n =>
            let ch := Char.ofNat n
            decide (!isAsciiHexDigit ch || !isForbiddenHostCodePoint ch)) = true := by decide
        have hmem : d.toNat ∈ List.range 128 := List.mem_range.mpr (Nat.lt_succ_of_le ha)
        have ht := List.all_eq_true.mp htbl d.toNat hmem
        have hch : Char.ofNat d.toNat = d := Char.toNat_inj.mp (char_ofNat_toNat_eq d.valid)
        rw [hch] at ht
        simp [hd] at ht; exact ht
      · exact absurd (isAsciiHexDigit_le_127 hd) ha
    have hnonbr : hostParserNonBracket u true s true = .ok (evalOpaqueHostGrammar (.mk units hs hne hvalid), []) := by
      unfold hostParserNonBracket
      simp only [↓reduceIte]
      exact opaqueHostParser_sound (.mk units hs hne hvalid)
    unfold hostParser_patched hostParserCore
    cases hcs : s.toList with
    | nil => exact hnonbr
    | cons c _ =>
      have hc : c ≠ '[' := fun he => hbr_no (hcs ▸ he ▸ by simp)
      have hcf : (c == '[') = false := beq_false_of_ne hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact hnonbr

theorem hostParser_patched_opaque_or_ipv6_complete {u : UTS46} {s : String} {h : Host}
    (hne : s ≠ "") (hok : hostParser_patched u s true = .ok (h, [])) :
    (∃ (inner : String) (hv6 : ValidIPv6 inner), s = "[" ++ inner ++ "]" ∧ h = .ipv6 (evalIPv6 hv6)) ∨
    (∃ d : ValidOpaqueHostDerivation s, evalOpaqueHostGrammar d = h) := by
  unfold hostParser_patched hostParserCore at hok
  cases hcs : s.toList with
  | nil => exact absurd (String.toList_inj.mp hcs) hne
  | cons c rest =>
    rw [hcs] at hok
    by_cases hbr : c = '['
    · subst hbr
      simp only [beq_self_eq_true, ↓reduceIte] at hok
      by_cases hclose : rest.getLast? != some ']'
      · simp [hclose] at hok
      · have hclose_f : (rest.getLast? != some ']') = false := Bool.eq_false_iff.mpr hclose
        have hlast_eq : rest.getLast? = some ']' := by simpa using hclose_f
        simp only [hclose_f, Bool.false_eq_true, ↓reduceIte] at hok
        cases hv6 : ipv6Parser (String.ofList rest.dropLast) with
        | error _ => rw [hv6] at hok; contradiction
        | ok pair =>
          rcases pair with ⟨pieces, errs⟩
          simp only [hv6, Except.ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          obtain ⟨d6, rfl⟩ := ipv6Parser_zero_errors_complete hv6
          have hs_eq : s = "[" ++ String.ofList rest.dropLast ++ "]" := by
            apply String.toList_inj.mp
            rw [hcs, list_eq_dropLast_append_last hlast_eq]
            have hL : ("[" : String).toList = ['['] := rfl
            have hR : ("]" : String).toList = [']'] := rfl
            simp [String.toList_append, hL, hR, String.toList_ofList]
          exact Or.inl ⟨String.ofList rest.dropLast, d6, hs_eq, rfl⟩
    · have hbrf : (c == '[') = false := beq_false_of_ne hbr
      simp only [hbrf, Bool.false_eq_true, ↓reduceIte] at hok
      unfold hostParserNonBracket at hok
      simp only [↓reduceIte] at hok
      exact Or.inr (opaqueHostParser_complete hne hok)

theorem hostParser_patched_opaque_empty (u : UTS46) :
    hostParser_patched u "" true = .ok (.empty, []) :=
  opaqueHostParser_zero_errors_empty

end URL
