module

public import UTS46.Proofs.Basic

/-!
# RFC 3492 Punycode Round-Trip & `UTS46.strict_toASCII_is_idempotent` Proof

Proves `punycodeDecodeRaw_encode` (exact left-inverse of `punycodeEncode` on every
code-point list containing a non-ASCII scalar value) and uses it to establish
`UTS46.strict_toASCII_is_idempotent`.
-/

namespace UTS46.Proofs

open UTS46

@[expose] public section

/-! ## Digit & Variable-Length Integer Round-Trip -/

theorem decodeDigit_encodeDigit (d : Nat) (hd : d < 36) :
    decodeDigit (encodeDigit d) = some d := by
  unfold encodeDigit decodeDigit
  split
  · rename_i h26
    have hnat : (Char.ofNat (d + 97)).toNat = d + 97 := char_toNat_ofNat_lt _ (by omega)
    dsimp only
    rw [hnat]
    have h3 : 0x61 ≤ d + 97 ∧ d + 97 ≤ 0x7A := by omega
    simp [h3]
  · rename_i hge
    have hnat : (Char.ofNat (d + 22)).toNat = d + 22 := char_toNat_ofNat_lt _ (by omega)
    dsimp only
    rw [hnat]
    have h1 : 0x30 ≤ d + 22 ∧ d + 22 ≤ 0x39 := by omega
    simp only [h1, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq]
    omega

theorem decodeVarInt_encodeVarInt (q k bias i w maxI : Nat) (rest : List Char)
    (hbound : i + q * w < maxI) :
    decodeVarInt (encodeVarInt q k bias ++ rest) k bias i w maxI = some (i + q * w, rest) := by
  induction q using Nat.strongRecOn generalizing k i w with
  | ind q ih =>
      rw [encodeVarInt]
      dsimp only
      have ht := threshold_bounds k bias
      split
      · rename_i hlt
        simp only [List.singleton_append]
        rw [decodeVarInt, decodeDigit_encodeDigit q (by omega)]
        dsimp only
        have hnotge : ¬(i + q * w ≥ maxI) := by omega
        simp [hnotge, hlt]
      · rename_i hge
        simp only [List.cons_append]
        let t := threshold k bias
        let bm := 36 - t
        let d := t + (q - t) % bm
        let q' := (q - t) / bm
        have hd_lt : d < 36 := by
          have hmod : (q - t) % bm < bm := Nat.mod_lt _ (by omega)
          omega
        have hq_eq : q = d + q' * bm := by
          have hdm : bm * q' + (q - t) % bm = q - t := Nat.div_add_mod (q - t) bm
          have hmul : bm * q' = q' * bm := Nat.mul_comm _ _
          omega
        have hi'_le : i + d * w ≤ i + q * w := by
          have : d * w ≤ q * w := Nat.mul_le_mul_right w (by omega)
          omega
        have hi'_lt : ¬(i + d * w ≥ maxI) := by omega
        have hd_nlt : ¬(d < t) := by omega
        have hsum : (i + d * w) + q' * (w * bm) = i + q * w := by
          have h1 : q' * (w * bm) = (q' * bm) * w := by
            rw [Nat.mul_comm w bm, Nat.mul_assoc]
          have h2 : d * w + (q' * bm) * w = (d + q' * bm) * w := (Nat.add_mul d (q' * bm) w).symm
          rw [h1, Nat.add_assoc, h2, ← hq_eq]
        have hq'_lt : q' < q := by
          have hdiv : (q - t) / bm ≤ q - t := Nat.div_le_self _ _
          omega
        rw [decodeVarInt]
        change (match decodeDigit (encodeDigit d) with
          | none => none
          | some dv =>
              if i + dv * w ≥ maxI then none
              else if dv < t then some (i + dv * w, encodeVarInt q' (k + 36) bias ++ rest)
              else decodeVarInt (encodeVarInt q' (k + 36) bias ++ rest) (k + 36) bias
                (i + dv * w) (w * bm) maxI)
          = some (i + q * w, rest)
        rw [decodeDigit_encodeDigit d hd_lt]
        simp only [hi'_lt, hd_nlt, ↓reduceIte]
        rw [ih q' hq'_lt (k + 36) (i + d * w) (w * bm) (by omega), hsum]

theorem encodeVarInt_ne_nil (q k bias : Nat) : encodeVarInt q k bias ≠ [] := by
  rw [encodeVarInt]
  split <;> simp

/-! ## Accumulator Prepend & Character Properties of `punycodeEncode` -/

theorem punycodeEncodePass_prepend (m b : Nat) (cs : List Char) (h delta bias : Nat)
    (pre acc : List Char) :
    punycodeEncodePass m b cs h delta bias (pre ++ acc) =
      let r := punycodeEncodePass m b cs h delta bias acc
      (pre ++ r.1, r.2) := by
  induction cs generalizing h delta bias acc with
  | nil => rfl
  | cons c tl ih =>
      rw [punycodeEncodePass, punycodeEncodePass]
      split
      · exact ih h (delta + 1) bias acc
      · split
        · rw [List.append_assoc]
          exact ih (h + 1) 0 (adapt delta (h + 1) (h == b)) (acc ++ encodeVarInt delta 36 bias)
        · exact ih h delta bias acc

theorem punycodeEncodePass_acc (m b : Nat) (cs : List Char) (h delta bias : Nat)
    (pre : List Char) :
    punycodeEncodePass m b cs h delta bias pre =
      let r := punycodeEncodePass m b cs h delta bias []
      (pre ++ r.1, r.2) := by
  simpa using punycodeEncodePass_prepend m b cs h delta bias pre []

theorem punycodeEncodeLoop_prepend (cps : List Char) (b : Nat) :
    ∀ (rem h n delta bias : Nat) (pre acc : List Char),
      cps.length - h ≤ rem →
      punycodeEncodeLoop cps b h n delta bias (pre ++ acc) =
        pre ++ punycodeEncodeLoop cps b h n delta bias acc := by
  intro rem
  induction rem with
  | zero =>
      intro h n delta bias pre acc hrem
      rw [punycodeEncodeLoop, punycodeEncodeLoop]
      have hge : ¬(h < cps.length) := by omega
      simp [hge]
  | succ rem ih =>
      intro h n delta bias pre acc hrem
      rw [punycodeEncodeLoop, punycodeEncodeLoop]
      split
      · rename_i hlt
        dsimp only
        split
        · rw [punycodeEncodePass_prepend]
          dsimp only
          split
          · rename_i hinc
            exact ih _ _ _ _ _ _ (by omega)
          · rfl
        · rfl
      · rfl

theorem splitLastDash_append_no_dash (basic tail : List Char) (hnd : '-' ∉ tail) :
    splitLastDash (basic ++ '-' :: tail) = some (basic, tail) := by
  have hnone : splitLastDash tail = none := by
    induction tail with
    | nil => rfl
    | cons x xs ih =>
        rw [splitLastDash]
        have hx : x ≠ '-' := fun h => hnd (by simp [h])
        have hxs : '-' ∉ xs := fun h => hnd (List.mem_cons_of_mem _ h)
        rw [ih hxs]
        simp [hx]
  induction basic with
  | nil =>
      simp only [List.nil_append]
      rw [splitLastDash, hnone]
      simp
  | cons x xs ih =>
      simp only [List.cons_append]
      rw [splitLastDash, ih]

theorem splitLastDash_none_of_no_dash (cs : List Char) (hnd : '-' ∉ cs) :
    splitLastDash cs = none := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
      rw [splitLastDash]
      have hx : x ≠ '-' := fun h => hnd (by simp [h])
      have hxs : '-' ∉ xs := fun h => hnd (List.mem_cons_of_mem _ h)
      rw [ih hxs]
      simp [hx]

/-! ## `minCodePointGe` & Subsequence Filter Lemmas -/

def subseqLt (xs : List Char) (n : Nat) : List Char :=
  xs.filter (fun c => c.toNat < n)

def subseqLe (xs : List Char) (n : Nat) : List Char :=
  xs.filter (fun c => c.toNat ≤ n)

theorem minCodePointGe_le_max (cps : List Char) (n : Nat) :
    minCodePointGe cps n ≤ 0x110000 := by
  induction cps with
  | nil => simp [minCodePointGe]
  | cons c cs ih =>
      rw [minCodePointGe]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        omega
      · exact ih

theorem minCodePointGe_ge (cps : List Char) (n : Nat) (hn : n ≤ 0x110000) :
    n ≤ minCodePointGe cps n := by
  induction cps with
  | nil => simp [minCodePointGe]; omega
  | cons c cs ih =>
      rw [minCodePointGe]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1
      · exact ih

theorem minCodePointGe_le_mem (cps : List Char) (n : Nat) (c : Char)
    (hmem : c ∈ cps) (hge : n ≤ c.toNat) :
    minCodePointGe cps n ≤ c.toNat := by
  induction cps with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [List.mem_cons] at hmem
      rw [minCodePointGe]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hmem with rfl | hmem
        · exact Nat.le_refl _
        · have := ih hmem; omega
      · rename_i hnot
        rcases hmem with rfl | hmem
        · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hnot
          have := hnot hge
          omega
        · exact ih hmem

theorem minCodePointGe_mem_of_lt (cps : List Char) (n : Nat)
    (hlt : minCodePointGe cps n < 0x110000) :
    ∃ c ∈ cps, c.toNat = minCodePointGe cps n := by
  induction cps with
  | nil => simp [minCodePointGe] at hlt
  | cons x xs ih =>
      rw [minCodePointGe] at hlt ⊢
      split at hlt
      · rename_i hcond
        simp only [hcond, ↓reduceIte]
        exact ⟨x, List.mem_cons_self, rfl⟩
      · rename_i hnot
        simp only [hnot]
        obtain ⟨c, hc, heq⟩ := ih hlt
        exact ⟨c, List.mem_cons_of_mem _ hc, heq⟩

theorem subseqLt_eq_subseqLt_min (cps : List Char) (n : Nat) (hn : n ≤ 0x110000) :
    subseqLt cps (minCodePointGe cps n) = subseqLt cps n := by
  unfold subseqLt
  have hge := minCodePointGe_ge cps n hn
  suffices ∀ xs : List Char, (∀ c ∈ xs, c ∈ cps) →
      xs.filter (fun c => c.toNat < minCodePointGe cps n) = xs.filter (fun c => c.toNat < n) from
    this cps (fun _ h => h)
  intro xs hxs
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      have hx : x ∈ cps := hxs x List.mem_cons_self
      have hrest : ∀ c ∈ rest, c ∈ cps := fun c hc => hxs c (List.mem_cons_of_mem _ hc)
      have hiff : (decide (x.toNat < minCodePointGe cps n)) = decide (x.toNat < n) := by
        by_cases hxn : x.toNat < n
        · simp [hxn, show x.toNat < minCodePointGe cps n by omega]
        · have hmin_le : minCodePointGe cps n ≤ x.toNat :=
            minCodePointGe_le_mem cps n x hx (by omega)
          have hnotm : ¬(x.toNat < minCodePointGe cps n) := by omega
          simp [hxn, hnotm]
      simp only [List.filter_cons, hiff, ih hrest]

theorem subseqLe_eq_subseqLt_succ (xs : List Char) (m : Nat) :
    subseqLe xs m = subseqLt xs (m + 1) := by
  unfold subseqLe subseqLt
  congr 1

theorem filter_eq_self_of_length_eq {α : Type} (p : α → Bool) (xs : List α)
    (hlen : (xs.filter p).length = xs.length) :
    xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hp : p x
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
        have hle : (xs.filter p).length ≤ xs.length := List.length_filter_le p xs
        omega
      · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons] at hlen ⊢
        exact congrArg (x :: ·) (ih (by omega))

theorem exists_ge_of_filter_lt_length (cps : List Char) (n : Nat)
    (hlt : (subseqLt cps n).length < cps.length) :
    ∃ c ∈ cps, n ≤ c.toNat := by
  induction cps with
  | nil => simp [subseqLt] at hlt
  | cons x xs ih =>
      unfold subseqLt at hlt
      simp only [List.filter_cons, List.length_cons] at hlt
      by_cases hxn : x.toNat < n
      · simp only [hxn, decide_true, ↓reduceIte, List.length_cons] at hlt
        obtain ⟨c, hc, hge⟩ := ih (by unfold subseqLt; omega)
        exact ⟨c, List.mem_cons_of_mem _ hc, hge⟩
      · exact ⟨x, List.mem_cons_self, by omega⟩

theorem char_ofNat_toNat_eq (c : Char) : Char.ofNat c.toNat = c := by
  cases c with
  | mk val valid =>
      have hv : Nat.isValidChar val.toNat := valid
      simp only [Char.toNat, Char.ofNat, hv, ↓reduceDIte, Char.ofNatAux]
      congr 1

theorem char_toNat_not_surrogate (c : Char) :
    ((0xD800 ≤ c.toNat && c.toNat ≤ 0xDFFF) || c.toNat ≥ 0x110000) = false := by
  have hv := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at hv
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  have hlt : c.toNat < 0x110000 := by
    rcases hv with h1 | ⟨_, h2⟩
    · change c.toNat < 0xD800 at h1; omega
    · change c.toNat < 0x110000 at h2; omega
  refine ⟨?_, by omega⟩
  rcases hv with h1 | ⟨h1, _⟩
  · left; change c.toNat < 0xD800 at h1; omega
  · right; change 0xDFFF < c.toNat at h1; omega

/-! ## Exact Pass & Loop Correspondence (`punycodeEncode` ↔ `punycodeDecodeLoop`) -/

theorem punycodeEncodePass_decode (m b : Nat) (hm : 128 ≤ m ∧ m < 0x110000)
    (pre suf rest : List Char) (n_dec i_dec delta bias : Nat)
    (hn_le : n_dec ≤ m)
    (hout_len : (subseqLe pre m ++ subseqLt suf m).length ≥ b)
    (hfirst : (i_dec == 0) = ((subseqLe pre m ++ subseqLt suf m).length == b))
    (hinv : i_dec + delta = (m - n_dec) * ((subseqLe pre m ++ subseqLt suf m).length + 1) +
      (subseqLe pre m).length)
    (hhas_m : ∃ c ∈ suf, c.toNat = m) :
    let res := punycodeEncodePass m b suf (subseqLe pre m ++ subseqLt suf m).length delta bias []
    let outEnd := subseqLe (pre ++ suf) m
    ∃ i_end,
      res.2.1 = outEnd.length ∧
      (subseqLe pre m ++ subseqLt suf m).length < res.2.1 ∧
      i_end + res.2.2.1 = outEnd.length ∧
      1 ≤ i_end ∧
      res.1 ≠ [] ∧
      punycodeDecodeLoop (res.1 ++ rest) (subseqLe pre m ++ subseqLt suf m) n_dec i_dec bias =
        punycodeDecodeLoop rest outEnd m i_end res.2.2.2 := by
  induction suf generalizing pre n_dec i_dec delta bias with
  | nil =>
      obtain ⟨c, hc, _⟩ := hhas_m
      cases hc
  | cons c tl ih =>
      by_cases hlt : c.toNat < m
      · -- Case 1: c.toNat < m
        have hpre_eq : subseqLe (pre ++ [c]) m = subseqLe pre m ++ [c] := by
          unfold subseqLe
          have hle : c.toNat ≤ m := by omega
          simp [List.filter_append, hle]
        have hout_eq : subseqLe (pre ++ [c]) m ++ subseqLt tl m =
            subseqLe pre m ++ subseqLt (c :: tl) m := by
          rw [hpre_eq]
          unfold subseqLt
          simp [hlt, List.append_assoc]
        have hhas_tl : ∃ x ∈ tl, x.toNat = m := by
          obtain ⟨x, hx, hxm⟩ := hhas_m
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact ⟨x, hx, hxm⟩
        have hinv' : i_dec + (delta + 1) =
            (m - n_dec) * ((subseqLe (pre ++ [c]) m ++ subseqLt tl m).length + 1) +
            (subseqLe (pre ++ [c]) m).length := by
          rw [hout_eq, hpre_eq]
          simp only [List.length_append, List.length_cons, List.length_nil] at hinv ⊢
          omega
        have hrec := ih (pre ++ [c]) n_dec i_dec (delta + 1) bias hn_le
          (by rw [hout_eq]; exact hout_len) (by rw [hout_eq]; exact hfirst) hinv' hhas_tl
        dsimp only at hrec ⊢
        rw [punycodeEncodePass]
        simp only [hlt, ↓reduceIte]
        rw [← hout_eq]
        simpa [List.append_assoc] using hrec
      · by_cases heq : c.toNat == m
        · -- Case 2: c.toNat == m (emit varint, decode inserts c!)
          have hcm : c.toNat = m := by simpa [beq_iff_eq] using heq
          let out := subseqLe pre m ++ subseqLt (c :: tl) m
          let outLen := out.length + 1
          let pos := (subseqLe pre m).length
          let out' := subseqLe (pre ++ [c]) m ++ subseqLt tl m
          have hsub_tl : subseqLt (c :: tl) m = subseqLt tl m := by
            unfold subseqLt
            simp [hlt]
          have hout_def : out = subseqLe pre m ++ subseqLt tl m := by
            simp [out, hsub_tl]
          have hpre_eq : subseqLe (pre ++ [c]) m = subseqLe pre m ++ [c] := by
            unfold subseqLe
            simp [List.filter_append, hcm]
          have hout'_eq : out' = subseqLe pre m ++ c :: subseqLt tl m := by
            simp [out', hpre_eq]
          have hout'_len : out'.length = out.length + 1 := by
            rw [hout'_eq, hout_def]
            simp only [List.length_append, List.length_cons]
            omega
          have hpos_lt : pos < outLen := by
            simp only [pos, outLen, hout_def, List.length_append]
            omega
          have hi'_eq : i_dec + delta = (m - n_dec) * outLen + pos := hinv
          have hbound : i_dec + delta * 1 < (0x110000 - n_dec) * outLen := by
            rw [Nat.mul_one, hi'_eq]
            have h1 : (m - n_dec + 1) * outLen ≤ (0x110000 - n_dec) * outLen :=
              Nat.mul_le_mul_right outLen (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
          have hdiv : (i_dec + delta) / outLen = m - n_dec := by
            rw [hi'_eq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < outLen),
              Nat.div_eq_of_lt hpos_lt, Nat.zero_add]
          have hmod : (i_dec + delta) % outLen = pos := by
            rw [hi'_eq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hpos_lt]
          have hn'_eq : n_dec + (i_dec + delta) / outLen = m := by rw [hdiv]; omega
          have hchar_eq : Char.ofNat m = c := by rw [← hcm]; exact char_ofNat_toNat_eq c
          have hnot_surr : ((0xD800 ≤ m && m ≤ 0xDFFF) || m ≥ 0x110000) = false := by
            rw [← hcm]; exact char_toNat_not_surrogate c
          have htake : out.take pos = subseqLe pre m := by
            rw [hout_def]
            exact List.take_left
          have hdrop : out.drop pos = subseqLt tl m := by
            rw [hout_def]
            exact List.drop_left
          have hinsert : out.take pos ++ Char.ofNat m :: out.drop pos = out' := by
            rw [htake, hdrop, hchar_eq, hout'_eq]
          have hbias_eq : adapt (i_dec + delta - i_dec) outLen (i_dec == 0) =
              adapt delta (out.length + 1) (out.length == b) := by
            rw [Nat.add_sub_cancel_left, hfirst]
          have hne_enc : encodeVarInt delta 36 bias ≠ [] := encodeVarInt_ne_nil delta 36 bias
          -- Now one step of punycodeDecodeLoop consumes encodeVarInt delta 36 bias!
          have hstep : ∀ tail : List Char,
              punycodeDecodeLoop (encodeVarInt delta 36 bias ++ tail) out n_dec i_dec bias =
                punycodeDecodeLoop tail out' m (pos + 1) (adapt delta (out.length + 1) (out.length == b)) := by
            intro tail
            cases hve : encodeVarInt delta 36 bias with
            | nil => exact absurd hve hne_enc
            | cons e es =>
                simp only [List.cons_append]
                rw [punycodeDecodeLoop]
                have hn_lt : ¬(n_dec ≥ 0x110000) := by omega
                simp only [hn_lt, ↓reduceIte]
                have hdv : decodeVarInt (e :: (es ++ tail)) 36 bias i_dec 1 ((0x110000 - n_dec) * outLen) =
                    some (i_dec + delta, tail) := by
                  have h1 := decodeVarInt_encodeVarInt delta 36 bias i_dec 1 ((0x110000 - n_dec) * outLen) tail hbound
                  rw [hve] at h1
                  simpa [Nat.mul_one] using h1
                change (match hdec : decodeVarInt (e :: (es ++ tail)) 36 bias i_dec 1 ((0x110000 - n_dec) * outLen) with
                  | none => none
                  | some (i', rest') =>
                      let n' := n_dec + i' / outLen
                      let p' := i' % outLen
                      let bias' := adapt (i' - i_dec) outLen (i_dec == 0)
                      if (0xD800 ≤ n' && n' ≤ 0xDFFF) || n' ≥ 0x110000 then none
                      else
                        punycodeDecodeLoop rest' (out.take p' ++ Char.ofNat n' :: out.drop p') n' (p' + 1) bias')
                  = _
                split
                · rename_i hnone; rw [hdv] at hnone; cases hnone
                · rename_i i' rest' hsome
                  rw [hdv] at hsome
                  simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                  rcases hsome with ⟨rfl, rfl⟩
                  dsimp only
                  rw [hn'_eq, hmod, hnot_surr, hinsert, hbias_eq]
                  simp
          -- Now split on whether tl has another occurrence of m!
          by_cases htl_m : ∃ x ∈ tl, x.toNat = m
          · have hinv_next : (pos + 1) + 0 =
                (m - m) * (out'.length + 1) + (subseqLe (pre ++ [c]) m).length := by
              rw [hpre_eq]
              simp [pos]
            have hout_len' : out.length ≥ b := hout_len
            have hfirst_next : ((pos + 1) == 0) = (out'.length == b) := by
              have h1 : ((pos + 1) == 0) = false := by simp
              have h2 : (out'.length == b) = false := by
                simp only [beq_eq_false_iff_ne, ne_eq]
                omega
              rw [h1, h2]
            have hrec := ih (pre ++ [c]) m (pos + 1) 0 (adapt delta (out.length + 1) (out.length == b))
              (Nat.le_refl m) (by change out'.length ≥ b; omega) hfirst_next hinv_next htl_m
            dsimp only at hrec ⊢
            obtain ⟨i_end, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hrec
            change (punycodeEncodePass m b tl out'.length 0
              (adapt delta (out.length + 1) (out.length == b)) []).2.1 = _ at hr1
            change out'.length < (punycodeEncodePass m b tl out'.length 0
              (adapt delta (out.length + 1) (out.length == b)) []).2.1 at hr2
            change i_end + (punycodeEncodePass m b tl out'.length 0
              (adapt delta (out.length + 1) (out.length == b)) []).2.2.1 = _ at hr3
            change (punycodeEncodePass m b tl out'.length 0
              (adapt delta (out.length + 1) (out.length == b)) []).1 ≠ [] at hr5
            change punycodeDecodeLoop ((punycodeEncodePass m b tl out'.length 0
              (adapt delta (out.length + 1) (out.length == b)) []).1 ++ rest)
              out' m (pos + 1) (adapt delta (out.length + 1) (out.length == b)) = _ at hr6
            rw [hout'_len] at hr1 hr2 hr3 hr5 hr6
            rw [punycodeEncodePass]
            simp only [hlt, heq, ↓reduceIte]
            rw [List.nil_append, punycodeEncodePass_acc]
            dsimp only
            refine ⟨i_end, ?_, ?_, ?_, hr4, ?_, ?_⟩
            · simpa only [List.append_assoc, List.singleton_append] using hr1
            · change out.length < (punycodeEncodePass m b tl (out.length + 1) 0
                (adapt delta (out.length + 1) (out.length == b)) []).2.1
              omega
            · simpa only [List.append_assoc, List.singleton_append] using hr3
            · intro hemp
              have := List.append_eq_nil_iff.mp hemp
              exact hne_enc this.1
            · rw [List.append_assoc]
              have hs := hstep ((punycodeEncodePass m b tl (out.length + 1) 0
                (adapt delta (out.length + 1) (out.length == b)) []).1 ++ rest)
              change punycodeDecodeLoop
                (encodeVarInt delta 36 bias ++
                  ((punycodeEncodePass m b tl (out.length + 1) 0
                    (adapt delta (out.length + 1) (out.length == b)) []).1 ++ rest))
                out n_dec i_dec bias = _
              rw [hs]
              simpa only [List.append_assoc, List.singleton_append] using hr6
          · -- No more occurrences of m in tl!
            -- Remaining pass emits nothing and increments delta by (subseqLt tl m).length.
            have htail_pass : ∀ (xs : List Char) (h0 d0 b0 : Nat),
                (∀ x ∈ xs, x.toNat ≠ m) →
                punycodeEncodePass m b xs h0 d0 b0 [] =
                  ([], h0, d0 + (subseqLt xs m).length, b0) := by
              intro xs
              induction xs with
              | nil => intro h0 d0 b0 _; simp [punycodeEncodePass, subseqLt]
              | cons y ys ihy =>
                  intro h0 d0 b0 hnm
                  have hy_ne : y.toNat ≠ m := hnm y List.mem_cons_self
                  have hys_ne : ∀ x ∈ ys, x.toNat ≠ m := fun x hx => hnm x (List.mem_cons_of_mem _ hx)
                  rw [punycodeEncodePass]
                  by_cases hylt : y.toNat < m
                  · simp only [hylt, ↓reduceIte]
                    rw [ihy h0 (d0 + 1) b0 hys_ne]
                    unfold subseqLt
                    simp only [List.filter_cons, hylt, decide_true, ↓reduceIte, List.length_cons]
                    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
                    dsimp only
                    omega
                  · have hybeq : (y.toNat == m) = false := by simp [hy_ne]
                    simp only [hylt, hybeq, Bool.false_eq_true, ↓reduceIte]
                    rw [ihy h0 d0 b0 hys_ne]
                    unfold subseqLt
                    simp [hylt]
            have hno_m : ∀ x ∈ tl, x.toNat ≠ m := fun x hx hxm => htl_m ⟨x, hx, hxm⟩
            have htl_eq : subseqLe tl m = subseqLt tl m := by
              unfold subseqLe subseqLt
              suffices ∀ xs : List Char, (∀ x ∈ xs, x.toNat ≠ m) →
                  xs.filter (fun x => x.toNat ≤ m) = xs.filter (fun x => x.toNat < m) from
                this tl hno_m
              intro xs hxs
              induction xs with
              | nil => rfl
              | cons y ys ihy =>
                  have hy : y.toNat ≠ m := hxs y List.mem_cons_self
                  have hiff : decide (y.toNat ≤ m) = decide (y.toNat < m) := by
                    by_cases h1 : y.toNat < m
                    · simp [h1, show y.toNat ≤ m by omega]
                    · simp [h1, show ¬(y.toNat ≤ m) by omega]
                  simp only [List.filter_cons, hiff, ihy (fun x hx => hxs x (List.mem_cons_of_mem _ hx))]
            have hend_eq : subseqLe (pre ++ c :: tl) m = out' := by
              have h1 : pre ++ c :: tl = (pre ++ [c]) ++ tl := by simp
              rw [h1]
              unfold subseqLe
              rw [List.filter_append]
              change subseqLe (pre ++ [c]) m ++ subseqLe tl m = out'
              rw [htl_eq]
            dsimp only
            rw [punycodeEncodePass]
            simp only [hlt, heq, ↓reduceIte]
            rw [List.nil_append, punycodeEncodePass_acc,
              htail_pass tl (out.length + 1) 0 (adapt delta (out.length + 1) (out.length == b)) hno_m]
            dsimp only
            rw [List.append_nil, Nat.zero_add, hend_eq]
            refine ⟨pos + 1, hout'_len.symm, by change out.length < out.length + 1; omega, ?_, by omega, hne_enc, ?_⟩
            · rw [hout'_eq]
              simp only [pos, List.length_append, List.length_cons]
              omega
            · exact hstep rest
        · -- Case 3: c.toNat > m
          have hne : c.toNat ≠ m := by simpa [beq_iff_eq] using heq
          have hpre_eq : subseqLe (pre ++ [c]) m = subseqLe pre m := by
            unfold subseqLe
            have hnotle : ¬(c.toNat ≤ m) := by omega
            simp [List.filter_append, hnotle]
          have hout_eq : subseqLe (pre ++ [c]) m ++ subseqLt tl m =
              subseqLe pre m ++ subseqLt (c :: tl) m := by
            rw [hpre_eq]
            unfold subseqLt
            simp [hlt]
          have hhas_tl : ∃ x ∈ tl, x.toNat = m := by
            obtain ⟨x, hx, hxm⟩ := hhas_m
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact absurd hxm hne
            · exact ⟨x, hx, hxm⟩
          have hinv' : i_dec + delta =
              (m - n_dec) * ((subseqLe (pre ++ [c]) m ++ subseqLt tl m).length + 1) +
              (subseqLe (pre ++ [c]) m).length := by
            rw [hout_eq, hpre_eq]
            exact hinv
          have hrec := ih (pre ++ [c]) n_dec i_dec delta bias hn_le
            (by rw [hout_eq]; exact hout_len) (by rw [hout_eq]; exact hfirst) hinv' hhas_tl
          dsimp only at hrec ⊢
          rw [punycodeEncodePass]
          simp only [hlt, heq, Bool.false_eq_true, ↓reduceIte]
          rw [← hout_eq]
          simpa [List.append_assoc] using hrec

theorem punycodeEncodeLoop_decode (cps : List Char) (b : Nat) :
    ∀ (rem n_enc n_dec i_dec delta bias : Nat),
      let out := subseqLt cps n_enc
      cps.length - out.length ≤ rem →
      128 ≤ n_dec → n_dec ≤ n_enc → n_enc ≤ 0x110000 →
      out.length ≥ b →
      (i_dec == 0) = (out.length == b) →
      (n_enc = n_dec ∧ i_dec = 0 ∧ delta = 0 ∨
        n_enc = n_dec + 1 ∧ i_dec + delta = out.length + 1 ∧ 1 ≤ i_dec) →
      (out.length < cps.length →
        punycodeEncodeLoop cps b out.length n_enc delta bias [] ≠ []) ∧
      punycodeDecodeLoop (punycodeEncodeLoop cps b out.length n_enc delta bias [])
          out n_dec i_dec bias = some cps := by
  intro rem
  induction rem with
  | zero =>
      intro n_enc n_dec i_dec delta bias out hrem _ _ _ _ _ _
      have hge : ¬(out.length < cps.length) := by omega
      have hlen_eq : out.length = cps.length := by
        have hle : out.length ≤ cps.length := List.length_filter_le _ _
        omega
      have hout_eq : out = cps := filter_eq_self_of_length_eq _ cps hlen_eq
      rw [punycodeEncodeLoop]
      simp only [hge, ↓reduceDIte]
      exact ⟨fun h => False.elim h, by simp [punycodeDecodeLoop, hout_eq]⟩
  | succ rem ih =>
      intro n_enc n_dec i_dec delta bias out hrem hn_128 hn_le hn_max hb_le hfirst hstate
      rw [punycodeEncodeLoop]
      by_cases hlt : out.length < cps.length
      · simp only [hlt, ↓reduceDIte]
        obtain ⟨c0, hc0, hc0_ge⟩ := exists_ge_of_filter_lt_length cps n_enc hlt
        let m := minCodePointGe cps n_enc
        have hm_le_c0 : m ≤ c0.toNat := minCodePointGe_le_mem cps n_enc c0 hc0 hc0_ge
        have hc0_lt : c0.toNat < 0x110000 := by
          have hv := c0.valid
          unfold UInt32.isValidChar Nat.isValidChar at hv
          rcases hv with h1 | ⟨_, h2⟩
          · change c0.toNat < 0xD800 at h1; omega
          · change c0.toNat < 0x110000 at h2; omega
        have hm_lt : m < 0x110000 := by omega
        have hm_ge : n_enc ≤ m := minCodePointGe_ge cps n_enc hn_max
        have hhas_m : ∃ c ∈ cps, c.toNat = m := minCodePointGe_mem_of_lt cps n_enc hm_lt
        have hout_m : subseqLt cps m = out := subseqLt_eq_subseqLt_min cps n_enc hn_max
        let delta1 := delta + (m - n_enc) * (out.length + 1)
        have hinv : i_dec + delta1 =
            (m - n_dec) * ((subseqLe [] m ++ subseqLt cps m).length + 1) +
            (subseqLe [] m).length := by
          have hnil : subseqLe [] m = [] := rfl
          rw [hnil, List.nil_append, List.length_nil, Nat.add_zero, hout_m]
          rcases hstate with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hid, hi1⟩
          · simp [delta1]
          · dsimp only [delta1]
            have hstep_m : m - n_dec = (m - (n_dec + 1)) + 1 := by omega
            rw [hstep_m, Nat.add_mul, Nat.one_mul]
            omega
        have hpass := punycodeEncodePass_decode m b ⟨by omega, hm_lt⟩ [] cps
          (punycodeEncodeLoop cps b
            (punycodeEncodePass m b cps out.length delta1 bias []).2.1 (m + 1)
            ((punycodeEncodePass m b cps out.length delta1 bias []).2.2.1 + 1)
            (punycodeEncodePass m b cps out.length delta1 bias []).2.2.2 [])
          n_dec i_dec delta1 bias (by omega)
          (by rw [show subseqLe [] m = [] from rfl, List.nil_append, hout_m]; exact hb_le)
          (by rw [show subseqLe [] m = [] from rfl, List.nil_append, hout_m]; exact hfirst)
          hinv hhas_m
        have hnil : subseqLe [] m = [] := rfl
        simp only [hnil, List.nil_append, hout_m] at hpass
        obtain ⟨i_end, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hpass
        have hm_lt' : minCodePointGe cps n_enc < 0x110000 := hm_lt
        simp only [hm_lt', ↓reduceIte]
        have hinc : out.length < (punycodeEncodePass (minCodePointGe cps n_enc) b cps out.length
            (delta + (minCodePointGe cps n_enc - n_enc) * (out.length + 1)) bias []).2.1 := hr2
        simp only [hinc, ↓reduceDIte]
        let outEnd := subseqLe cps m
        have hr1' : (punycodeEncodePass m b cps out.length delta1 bias []).2.1 = outEnd.length := hr1
        have hr2' : out.length < outEnd.length := by rw [← hr1']; exact hr2
        have hr3' : i_end + (punycodeEncodePass m b cps out.length delta1 bias []).2.2.1 = outEnd.length := hr3
        have houtEnd_eq : subseqLt cps (m + 1) = outEnd := (subseqLe_eq_subseqLt_succ cps m).symm
        have hrec := ih (m + 1) m i_end
          ((punycodeEncodePass m b cps out.length delta1 bias []).2.2.1 + 1)
          (punycodeEncodePass m b cps out.length delta1 bias []).2.2.2
          (by rw [houtEnd_eq]; omega)
          (by omega) (by omega) (by omega)
          (by rw [houtEnd_eq]; omega)
          (by
            rw [houtEnd_eq]
            have h1 : (i_end == 0) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
            have h2 : (outEnd.length == b) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
            rw [h1, h2])
          (Or.inr ⟨rfl, by rw [houtEnd_eq]; omega, hr4⟩)
        rw [houtEnd_eq] at hrec
        have hpre_loop :
            punycodeEncodeLoop cps b (punycodeEncodePass m b cps out.length delta1 bias []).2.1
              (m + 1) ((punycodeEncodePass m b cps out.length delta1 bias []).2.2.1 + 1)
              (punycodeEncodePass m b cps out.length delta1 bias []).2.2.2
              (punycodeEncodePass m b cps out.length delta1 bias []).1 =
            (punycodeEncodePass m b cps out.length delta1 bias []).1 ++
            punycodeEncodeLoop cps b (punycodeEncodePass m b cps out.length delta1 bias []).2.1
              (m + 1) ((punycodeEncodePass m b cps out.length delta1 bias []).2.2.1 + 1)
              (punycodeEncodePass m b cps out.length delta1 bias []).2.2.2 [] := by
          have h1 := punycodeEncodeLoop_prepend cps b
            (cps.length - (punycodeEncodePass m b cps out.length delta1 bias []).2.1)
            (punycodeEncodePass m b cps out.length delta1 bias []).2.1
            (m + 1) ((punycodeEncodePass m b cps out.length delta1 bias []).2.2.1 + 1)
            (punycodeEncodePass m b cps out.length delta1 bias []).2.2.2
            (punycodeEncodePass m b cps out.length delta1 bias []).1 [] (Nat.le_refl _)
          simpa using h1
        rw [hpre_loop]
        refine ⟨?_, ?_⟩
        · intro _ hemp
          exact hr5 (List.append_eq_nil_iff.mp hemp).1
        · rw [hr6, hr1]
          exact hrec.2
      · simp only [hlt, ↓reduceDIte]
        have hlen_eq : out.length = cps.length := by
          have hle : out.length ≤ cps.length := List.length_filter_le _ _
          omega
        have hout_eq : out = cps := filter_eq_self_of_length_eq _ cps hlen_eq
        exact ⟨fun h => False.elim h, by simp [punycodeDecodeLoop, hout_eq]⟩

theorem punycodeDecodeRaw_encode (cps : List Char)
    (hnonasc : cps.any (fun c => c.toNat ≥ 0x80) = true) :
    punycodeDecodeRaw (punycodeEncode cps) = some cps := by
  let basic := subseqLt cps 128
  let b := basic.length
  let tail := punycodeEncodeLoop cps b b 128 0 72 []
  have hlt_len : b < cps.length := by
    rw [List.any_eq_true] at hnonasc
    obtain ⟨c, hc, hge⟩ := hnonasc
    simp only [decide_eq_true_eq] at hge
    have hle : b ≤ cps.length := List.length_filter_le _ _
    by_cases hlt : b < cps.length
    · exact hlt
    · exfalso
      have heq : b = cps.length := by omega
      have hfilt := filter_eq_self_of_length_eq (fun x : Char => decide (x.toNat < 128)) cps heq
      have hc_in : c ∈ cps.filter (fun x : Char => decide (x.toNat < 128)) := by rw [hfilt]; exact hc
      rw [List.mem_filter] at hc_in
      simp only [decide_eq_true_eq] at hc_in
      omega
  have hloop := punycodeEncodeLoop_decode cps b (cps.length - b) 128 128 0 0 72
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (by omega)
    (Nat.le_refl _) (by simp [b, basic]) (Or.inl ⟨rfl, rfl, rfl⟩)
  have htail_ne : tail ≠ [] := hloop.1 hlt_len
  have htail_dec : punycodeDecodeLoop tail basic 128 0 72 = some cps := hloop.2
  have htail_nd : '-' ∉ tail := by
    intro hmem
    have hnd := punycodeEncodeLoop_all (fun c => c ≠ '-')
      (fun d hd => (encodeDigit_props d hd).2.2.2) cps b (cps.length - b) b 128 0 72 []
      (Nat.le_refl _) (fun _ h => by cases h) '-' hmem
    exact hnd rfl
  have henc_eq : punycodeEncode cps = (if b > 0 then basic ++ ['-'] else []) ++ tail := by
    unfold punycodeEncode
    dsimp only
    have h1 := punycodeEncodeLoop_prepend cps b (cps.length - b) b 128 0 72
      (if b > 0 then basic ++ ['-'] else []) [] (Nat.le_refl _)
    simpa [basic, b, tail, subseqLt] using h1
  have henc_ne : (punycodeEncode cps).isEmpty = false := by
    rw [henc_eq]
    cases htail : tail with
    | nil => exact absurd htail htail_ne
    | cons _ _ =>
        split <;> simp
  have henc_asc : (punycodeEncode cps).all (fun c => c.toNat < 0x80) = true := by
    rw [List.all_eq_true]
    intro c hc
    simp [punycodeEncode_all_ascii cps c hc]
  unfold punycodeDecodeRaw
  simp only [henc_ne, henc_asc, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [henc_eq]
  by_cases hb : b > 0
  · simp only [hb, ↓reduceIte, List.append_assoc, List.singleton_append]
    rw [splitLastDash_append_no_dash basic tail htail_nd]
    have hte : tail.isEmpty = false := by
      cases htail : tail with
      | nil => exact absurd htail htail_ne
      | cons _ _ => rfl
    simp [hte, htail_dec, hnonasc]
  · simp only [hb, ↓reduceIte, List.nil_append]
    have hbasic_nil : basic = [] := by
      cases hbe : basic with
      | nil => rfl
      | cons _ _ => simp [b, hbe] at hb
    rw [splitLastDash_none_of_no_dash tail htail_nd]
    rw [hbasic_nil] at htail_dec
    simp [htail_dec, hnonasc]

theorem punycodeDecode_encode (cps : List Char)
    (hnonasc : cps.any (fun c => c.toNat ≥ 0x80) = true) :
    punycodeDecode (punycodeEncode cps) = some cps := by
  unfold punycodeDecode
  rw [punycodeDecodeRaw_encode cps hnonasc]
  simp

/-! ## Challenge Theorem 7: `UTS46.strict_toASCII_is_idempotent` -/

theorem validateLabel_not_xn (lbl : List Char) (fp : Bool)
    (h : validateLabel lbl true true fp = true) :
    startsWithXN lbl = false := by
  unfold validateLabel at h
  simp only [Bool.and_eq_true] at h
  have hh34 : hasHyphensAtPositions3And4 lbl = false := by
    have h1 := h.1.1.1.1.2
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact h1.1.1
  cases hxn : startsWithXN lbl
  · rfl
  · exfalso
    obtain ⟨t, rfl⟩ := startsWithXN_eq_true lbl hxn
    simp [hasHyphensAtPositions3And4] at hh34

theorem validateLabel_fp_true_of_strict (lbl : List Char) (fp : Bool)
    (h : validateLabel lbl true true fp = true) :
    validateLabel lbl true true true = true := by
  have hnotxn := validateLabel_not_xn lbl fp h
  unfold validateLabel at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, by simp [hnotxn]⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem validateLabel_fp_false_of_strict (lbl : List Char) (fp : Bool)
    (h : validateLabel lbl true true fp = true) :
    validateLabel lbl true true false = true := by
  unfold validateLabel at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, by simp⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem processLabel_encodeLabel_strict (lbl : List Char) (fp : Bool)
    (hval : validateLabel lbl true true fp = true) :
    processLabel (encodeLabel lbl) true = some lbl := by
  unfold encodeLabel
  cases hall : lbl.all (fun c => c.toNat < 0x80)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnonasc : lbl.any (fun c => c.toNat ≥ 0x80) = true := by
      rw [List.all_eq_false] at hall
      obtain ⟨c, hc, hnot⟩ := hall
      simp only [decide_eq_true_eq] at hnot
      rw [List.any_eq_true]
      exact ⟨c, hc, by simp; omega⟩
    unfold processLabel
    have hxn : startsWithXN (['x', 'n', '-', '-'] ++ punycodeEncode lbl) = true := rfl
    have hdrop : (['x', 'n', '-', '-'] ++ punycodeEncode lbl).drop 4 = punycodeEncode lbl := rfl
    have hasc : (['x', 'n', '-', '-'] ++ punycodeEncode lbl).all (fun c => c.toNat < 0x80) = true := by
      rw [List.all_eq_true]
      intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | rfl | rfl | rfl) | hc
      · decide
      · decide
      · decide
      · decide
      · simp [punycodeEncode_all_ascii lbl c hc]
    rw [hxn, hasc, hdrop, punycodeDecode_encode lbl hnonasc]
    simp [validateLabel_fp_true_of_strict lbl fp hval]
  · simp only [↓reduceIte]
    unfold processLabel
    rw [validateLabel_not_xn lbl fp hval]
    simp [validateLabel_fp_false_of_strict lbl fp hval]

theorem processLabels_length_eq (beStrict : Bool) (labels outLabels : List (List Char))
    (h : processLabels beStrict labels = some outLabels) :
    outLabels.length = labels.length := by
  induction labels generalizing outLabels with
  | nil =>
      simp only [processLabels, Option.some.injEq] at h
      subst h
      rfl
  | cons lbl rest ih =>
      rw [processLabels] at h
      cases hp : processLabel lbl beStrict with
      | none => simp [hp] at h
      | some l' =>
          cases hps : processLabels beStrict rest with
          | none => simp [hp, hps] at h
          | some ls' =>
              simp only [hp, hps, Option.some.injEq] at h
              subst h
              simp [ih ls' hps]

theorem strict_toASCII_is_idempotent (domain : String) (out : String)
    (h : toASCII domain true = some out) :
    toASCII out true = some out := by
  have hstd3 := strict_toASCII_returns_std3_host_chars domain out h
  have hout_asc : ∀ c ∈ out.toList, c.toNat < 0x80 :=
    fun c hc => isSTD3HostChar_ascii c (hstd3 c hc)
  have hout_low : out.toList.map Infra.asciiLowerChar = out.toList :=
    list_map_eq_self out.toList
      (fun c hc => asciiLowerChar_eq_self c (isSTD3HostChar_not_upper c (hstd3 c hc)))
  unfold toASCII at h
  cases hp : processing domain true with
  | none => simp [hp] at h
  | some outLabels =>
      simp only [hp, Bool.true_and, Bool.not_eq_true'] at h
      cases hvd : verifyDnsLength (outLabels.map encodeLabel)
      · simp [hvd] at h
      · simp only [hvd, Bool.true_eq_false, ↓reduceIte, Option.some.injEq] at h
        unfold processing at hp
        cases hm : mapChars domain.toList with
        | none => simp [hm] at hp
        | some mapped =>
            simp only [hm] at hp
            cases hpl : processLabels true (splitDot (nfc mapped)) with
            | none => simp [hpl] at hp
            | some ls =>
                simp only [hpl] at hp
                cases hbidi : checkDomainBidi ls
                · simp [hbidi] at hp
                · simp only [hbidi, ↓reduceIte, Option.some.injEq] at hp
                  subst hp
                  have hval_all : ∀ lbl ∈ ls, ∃ fp, validateLabel lbl true true fp = true := by
                    refine processLabels_all (P := fun l => ∃ fp, validateLabel l true true fp = true)
                      (splitDot (nfc mapped)) ls hpl ?_
                    intro lbl l' _ hproc
                    unfold processLabel at hproc
                    split at hproc
                    · split at hproc
                      · simp at hproc
                      · cases hd : punycodeDecode (lbl.drop 4) with
                        | none => simp [hd] at hproc
                        | some dec =>
                            simp only [hd] at hproc
                            split at hproc
                            · rename_i hval
                              simp only [Option.some.injEq] at hproc
                              subst hproc
                              exact ⟨true, hval⟩
                            · simp at hproc
                    · split at hproc
                      · rename_i hval
                        simp only [Option.some.injEq] at hproc
                        subst hproc
                        exact ⟨false, hval⟩
                      · simp at hproc
                  have hne : ls.map encodeLabel ≠ [] := by
                    have hlen := processLabels_length_eq true (splitDot (nfc mapped)) ls hpl
                    have hsp_ne := splitDot_ne_nil (nfc mapped)
                    intro hemp
                    have hls_nil : ls = [] := List.map_eq_nil_iff.mp hemp
                    rw [hls_nil] at hlen
                    cases hsp : splitDot (nfc mapped) with
                    | nil => exact hsp_ne hsp
                    | cons _ _ => simp [hsp] at hlen
                  have hnodot : ∀ al ∈ ls.map encodeLabel, '.' ∉ al := by
                    intro al hal
                    rw [List.mem_map] at hal
                    obtain ⟨lbl, hlbl, rfl⟩ := hal
                    obtain ⟨fp, hval⟩ := hval_all lbl hlbl
                    intro hdot
                    have hbasic : ∀ c ∈ lbl, c.toNat < 0x80 → isSTD3HostChar c = true ∧ c ≠ '.' := by
                      intro c hc hlt
                      have ⟨hnd, hs⟩ := validateLabel_std3 lbl fp hval c hc
                      exact ⟨hs hlt, hnd⟩
                    exact (encodeLabel_all_std3 lbl hbasic '.' hdot).2 rfl
                  have hsplit : splitDot out.toList = ls.map encodeLabel := by
                    rw [← h, String.toList_ofList]
                    exact splitDot_joinDot (ls.map encodeLabel) hne hnodot
                  have hpl2 : processLabels true (ls.map encodeLabel) = some ls := by
                    suffices ∀ xs : List (List Char),
                        (∀ lbl ∈ xs, ∃ fp, validateLabel lbl true true fp = true) →
                        processLabels true (xs.map encodeLabel) = some xs from
                      this ls hval_all
                    intro xs hxs
                    induction xs with
                    | nil => rfl
                    | cons x rest ih =>
                        obtain ⟨fp, hvx⟩ := hxs x List.mem_cons_self
                        simp only [List.map_cons]
                        rw [processLabels, processLabel_encodeLabel_strict x fp hvx,
                          ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
                  unfold toASCII processing
                  rw [mapChars_ascii out.toList hout_asc, hout_low]
                  dsimp only
                  rw [nfc_ascii out.toList hout_asc, hsplit, hpl2]
                  simp [hbidi, hvd, h]

end

end UTS46.Proofs
