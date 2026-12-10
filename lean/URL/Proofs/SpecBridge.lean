module

public import URL.Proofs.Infra

/-!
# Spec-Bridge Equivalence Theorems (`URL.Generated` ↔ `URL.Proofs.GrammarModel`)

Bridges every Bikeshed-compiled definition in `URL.Generated` to its
clean algebraic / structural model in `URL.Proofs.GrammarModel`:
1. `percentDecodeBytes_eq_clean`, `percentEncodeAfterEncoding_utf8_eq`,
   `utf8PercentEncodeSpec_eq`, `utf8PercentEncodeScalar_eq`,
   `utf8QueryEncoder_encodeQuery_eq`.
2. `isURLUnitsList_eq_parseURLUnitsList_isSome` and `isURLUnitsList_iff_exists_valid`.
3. `ipv4Parser_eq_clean`, `ipv6Parser_eq_clean`, `opaqueHostParser_eq_clean`.
4. Exact `↔` theorems equating every compiled grammar `Prop` (`ValidDomainString`,
   `ValidIPv4AddressString`, ..., `ValidHostString`, ..., `ValidURLString`) to the
   existence of an inductive derivation in `URL.Proofs.GrammarModel`.
-/

namespace URL.Proofs

open URL

@[expose] public section

/-! ## Section 1: Small Arithmetic & List Indexing Helpers -/

private theorem beq_false_of_ne_sb {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false :=
  Bool.eq_false_iff.mpr (fun heq => h (eq_of_beq heq))

private theorem id_map_eq {α β : Type} (f : α → β) (x : Id α) : f <$> x = f x := rfl

private theorem pow256_eq (n : Nat) : pow256 n = 256 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [pow256, ih, Nat.pow_succ]; omega

private theorem pow16_eq_sb (n : Nat) : pow16 n = 16 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [pow16, ih, Nat.pow_succ]; omega

private theorem list_drop_lt {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) :
    xs.drop i = xs[i] :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
      cases i with
      | zero => simp
      | succ k =>
          simp only [List.length_cons] at hi
          exact ih (by omega)

private theorem list_getElem?_drop {α : Type} (xs : List α) (i j : Nat) :
    (xs.drop i)[j]? = xs[i + j]? := by
  simp [List.getElem?_drop]

private theorem hasTwoFollowingByte_eq {p : UInt8 → Bool} {bs : List UInt8} {idx : Nat}
    (hlt : idx < bs.length) :
    Bikeshed2Lean.hasTwoFollowing p bs idx =
      match bs.drop (idx + 1) with
      | b1 :: b2 :: _ => p b1 && p b2
      | _ => false := by
  unfold Bikeshed2Lean.hasTwoFollowing
  have _ := hlt
  have h1 : bs[idx + 1]? = (bs.drop (idx + 1))[0]? := by simp
  have h2 : bs[idx + 2]? = (bs.drop (idx + 1))[1]? := by simp [Nat.add_assoc]
  rw [h1, h2]
  cases bs.drop (idx + 1) with
  | nil => rfl
  | cons b1 t1 =>
      cases t1 with
      | nil => rfl
      | cons b2 t2 => rfl

private theorem hexDigitVal_char_ofNat_eq_hexByteVal (b : UInt8) :
    Bikeshed2Lean.hexDigitVal (Char.ofNat b.toNat) = hexByteVal b := by
  have hlt : b.toNat < 256 := b.toNat_lt
  have hcn : (Char.ofNat b.toNat).toNat = b.toNat := char_ofNat_toNat_lt (Or.inl (by omega))
  unfold Bikeshed2Lean.hexDigitVal hexByteVal Bikeshed2Lean.hexByteVal
  simp only [hcn]
  have hle_iff : ∀ k : UInt8, (k ≤ b) ↔ (k.toNat ≤ b.toNat) := fun _ => UInt8.le_iff_toNat_le
  have hge_iff : ∀ k : UInt8, (b ≤ k) ↔ (b.toNat ≤ k.toNat) := fun _ => UInt8.le_iff_toNat_le
  by_cases h1 : 0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39
  · have hb1 : (0x30 : UInt8) ≤ b ∧ b ≤ 0x39 := ⟨(hle_iff 0x30).mpr h1.1, (hge_iff 0x39).mpr h1.2⟩
    simp [h1.1, h1.2, hb1.1, hb1.2]
  · have hb1 : ¬((0x30 : UInt8) ≤ b ∧ b ≤ 0x39) := fun h => h1 ⟨(hle_iff 0x30).mp h.1, (hge_iff 0x39).mp h.2⟩
    by_cases h2 : 0x41 ≤ b.toNat ∧ b.toNat ≤ 0x46
    · have hb2 : (0x41 : UInt8) ≤ b ∧ b ≤ 0x46 := ⟨(hle_iff 0x41).mpr h2.1, (hge_iff 0x46).mpr h2.2⟩
      simp [h1, hb1, h2.1, h2.2, hb2.1, hb2.2]
    · have hb2 : ¬((0x41 : UInt8) ≤ b ∧ b ≤ 0x46) := fun h => h2 ⟨(hle_iff 0x41).mp h.1, (hge_iff 0x46).mp h.2⟩
      by_cases h3 : 0x61 ≤ b.toNat ∧ b.toNat ≤ 0x66
      · have hb3 : (0x61 : UInt8) ≤ b ∧ b ≤ 0x66 := ⟨(hle_iff 0x61).mpr h3.1, (hge_iff 0x66).mpr h3.2⟩
        simp [h1, hb1, h2, hb2, h3.1, h3.2, hb3.1, hb3.2]
      · have hb3 : ¬((0x61 : UInt8) ≤ b ∧ b ≤ 0x66) := fun h => h3 ⟨(hle_iff 0x61).mp h.1, (hge_iff 0x66).mp h.2⟩
        simp [h1, hb1, h2, hb2, h3, hb3]

/-! ## Section 2: Percent-Decoding & Percent-Encoding Bridges -/

private theorem percentDecodeBytes_loop_spec (input : Infra.ByteSequence) (idx : Nat)
    (acc : Infra.ByteSequence) (hi : idx ≤ input.toList.length) :
    Bikeshed2Lean.forEachSkipLoopWithSkip (Ret := Infra.ByteSequence)
      (fun _idx byte output_1 =>
        if !(Bikeshed2Lean.isIdentical (byte) (0x25)) then
          Bikeshed2Lean.LoopStep.continue_ (Bikeshed2Lean.SeqLike.push output_1 byte, 0)
        else
          if (Bikeshed2Lean.isIdentical (byte) (0x25)) &&
              (!(Bikeshed2Lean.hasTwoFollowing
                (fun _b => (0x30 ≤ _b && _b ≤ 0x39) || (0x41 ≤ _b && _b ≤ 0x46) || (0x61 ≤ _b && _b ≤ 0x66))
                (Bikeshed2Lean.SeqLike.toList input) _idx)) then
            Bikeshed2Lean.LoopStep.continue_ (Bikeshed2Lean.SeqLike.push output_1 byte, 0)
          else
            let bytePoint :=
              Bikeshed2Lean.parseRadixNat 16
                (Infra.isomorphicDecode (Bikeshed2Lean.SeqLike.ofList
                  [(Bikeshed2Lean.SeqLike.toList input)[_idx + 1]!,
                   (Bikeshed2Lean.SeqLike.toList input)[_idx + 2]!])).toList
            Bikeshed2Lean.LoopStep.continue_ (Bikeshed2Lean.SeqLike.push output_1 (UInt8.ofNat bytePoint), 2))
      (input.toList.drop idx) idx 0 acc =
      .completed (Infra.ByteSequence.ofList (acc.toList ++ percentDecodeBytesClean (input.toList.drop idx))) := by
  have wf : ∀ n (idx : Nat) (acc : Infra.ByteSequence),
      n = input.toList.length - idx → idx ≤ input.toList.length →
      Bikeshed2Lean.forEachSkipLoopWithSkip (Ret := Infra.ByteSequence)
        (fun _idx byte output_1 =>
          if !(Bikeshed2Lean.isIdentical (byte) (0x25)) then
            Bikeshed2Lean.LoopStep.continue_ (Bikeshed2Lean.SeqLike.push output_1 byte, 0)
          else
            if (Bikeshed2Lean.isIdentical (byte) (0x25)) &&
                (!(Bikeshed2Lean.hasTwoFollowing
                  (fun _b => (0x30 ≤ _b && _b ≤ 0x39) || (0x41 ≤ _b && _b ≤ 0x46) || (0x61 ≤ _b && _b ≤ 0x66))
                  (Bikeshed2Lean.SeqLike.toList input) _idx)) then
              Bikeshed2Lean.LoopStep.continue_ (Bikeshed2Lean.SeqLike.push output_1 byte, 0)
            else
              let bytePoint :=
                Bikeshed2Lean.parseRadixNat 16
                  (Infra.isomorphicDecode (Bikeshed2Lean.SeqLike.ofList
                    [(Bikeshed2Lean.SeqLike.toList input)[_idx + 1]!,
                     (Bikeshed2Lean.SeqLike.toList input)[_idx + 2]!])).toList
              Bikeshed2Lean.LoopStep.continue_ (Bikeshed2Lean.SeqLike.push output_1 (UInt8.ofNat bytePoint), 2))
        (input.toList.drop idx) idx 0 acc =
        .completed (Infra.ByteSequence.ofList (acc.toList ++ percentDecodeBytesClean (input.toList.drop idx))) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro idx acc hn hi
        by_cases hlt : idx < input.toList.length
        · have hdrop : input.toList.drop idx = input.toList[idx] :: input.toList.drop (idx + 1) := list_drop_lt hlt
          rw [hdrop]
          unfold Bikeshed2Lean.forEachSkipLoopWithSkip
          dsimp only
          by_cases hpct : input.toList[idx] = 0x25
          · rw [hpct]
            simp only [Bikeshed2Lean.isIdentical, beq_self_eq_true, Bool.not_true, Bool.true_and,
              Bool.false_eq_true, ↓reduceIte]
            have htwo := hasTwoFollowingByte_eq (bs := input.toList)
              (p := fun _b => decide (0x30 ≤ _b) && decide (_b ≤ 0x39) ||
                decide (0x41 ≤ _b) && decide (_b ≤ 0x46) ||
                decide (0x61 ≤ _b) && decide (_b ≤ 0x66)) hlt
            cases hrest : input.toList.drop (idx + 1) with
            | nil =>
                rw [hrest] at htwo
                simp only [Infra.SeqLike.toList_byteSequence, htwo, Bool.not_false, ↓reduceIte]
                have hrec := ih (input.toList.length - (idx + 1)) (by omega) (idx + 1)
                  (Bikeshed2Lean.SeqLike.push acc 0x25) rfl (by omega)
                rw [hrest] at hrec
                simpa [percentDecodeBytesClean] using hrec
            | cons b1 t1 =>
                cases t1 with
                | nil =>
                    rw [hrest] at htwo
                    simp only [Infra.SeqLike.toList_byteSequence, htwo, Bool.not_false, ↓reduceIte]
                    have hrec := ih (input.toList.length - (idx + 1)) (by omega) (idx + 1)
                      (Bikeshed2Lean.SeqLike.push acc 0x25) rfl (by omega)
                    rw [hrest] at hrec
                    simpa [percentDecodeBytesClean, List.append_assoc] using hrec
                | cons b2 t2 =>
                    rw [hrest] at htwo
                    have hlen2 : idx + 2 < input.toList.length := by
                      have hdl := congrArg List.length hrest
                      simp only [List.length_drop, List.length_cons] at hdl
                      omega
                    have h1eq : input.toList[idx + 1]! = b1 := by
                      rw [getElem!_pos input.toList (idx + 1) (by omega)]
                      have h0 := congrArg List.head? hrest
                      rw [list_drop_lt (by omega : idx + 1 < input.toList.length)] at h0
                      exact Option.some.inj h0
                    have h2eq : input.toList[idx + 2]! = b2 := by
                      rw [getElem!_pos input.toList (idx + 2) hlen2]
                      have h1 : input.toList.drop (idx + 2) = b2 :: t2 := by
                        have hstep : input.toList.drop (idx + 1) = input.toList[idx + 1] :: input.toList.drop (idx + 2) :=
                          list_drop_lt (by omega)
                        rw [hstep] at hrest
                        exact (List.cons.inj hrest).2
                      have h0 := congrArg List.head? h1
                      rw [list_drop_lt hlen2] at h0
                      exact Option.some.inj h0
                    have hdrop3 : input.toList.drop (idx + 3) = t2 := by
                      have h1 : input.toList.drop (idx + 1) = input.toList[idx + 1] :: input.toList.drop (idx + 2) :=
                        list_drop_lt (by omega)
                      have h2 : input.toList.drop (idx + 2) = input.toList[idx + 2] :: input.toList.drop (idx + 3) :=
                        list_drop_lt hlen2
                      rw [h1, h2] at hrest
                      exact (List.cons.inj (List.cons.inj hrest).2).2
                    have hhexEq :
                        ((decide (0x30 ≤ b1) && decide (b1 ≤ 0x39) ||
                          decide (0x41 ≤ b1) && decide (b1 ≤ 0x46) ||
                          decide (0x61 ≤ b1) && decide (b1 ≤ 0x66)) &&
                         (decide (0x30 ≤ b2) && decide (b2 ≤ 0x39) ||
                          decide (0x41 ≤ b2) && decide (b2 ≤ 0x46) ||
                          decide (0x61 ≤ b2) && decide (b2 ≤ 0x66))) =
                        (isDecodedHexByte b1 && isDecodedHexByte b2) := rfl
                    dsimp only at htwo
                    rw [hhexEq] at htwo
                    by_cases hhex : (isDecodedHexByte b1 && isDecodedHexByte b2) = true
                    · simp only [Infra.SeqLike.toList_byteSequence]
                      rw [htwo, hhex]
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      rw [h1eq, h2eq]
                      have hbp :
                          Bikeshed2Lean.parseRadixNat 16
                              (Infra.isomorphicDecode (Bikeshed2Lean.SeqLike.ofList [b1, b2])).toList =
                            hexByteVal b1 * 16 + hexByteVal b2 := by
                        simp only [Infra.isomorphicDecode, Infra.IsomorphicString.toList,
                          Infra.SeqLike.ofList_byteSequence, Infra.SeqLike.toList_byteSequence,
                          Infra.ByteSequence.toList_ofList,
                          List.map_cons, List.map_nil, String.toList_ofList,
                          Bikeshed2Lean.parseRadixNat, List.foldl_cons, List.foldl_nil,
                          Nat.zero_mul, Nat.zero_add, hexDigitVal_char_ofNat_eq_hexByteVal]
                      rw [hbp]
                      dsimp only [Bikeshed2Lean.forEachSkipLoopWithSkip]
                      have hrec := ih (input.toList.length - (idx + 3)) (by omega) (idx + 3)
                        (Bikeshed2Lean.SeqLike.push acc (UInt8.ofNat (hexByteVal b1 * 16 + hexByteVal b2)))
                        rfl (by omega)
                      rw [hdrop3] at hrec
                      have hclean :
                          percentDecodeBytesClean (0x25 :: b1 :: b2 :: t2) =
                            UInt8.ofNat (hexByteVal b1 * 16 + hexByteVal b2) :: percentDecodeBytesClean t2 := by
                        have ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp hhex
                        simp [percentDecodeBytesClean, hb1, hb2]
                      rw [hclean]
                      have hidx3 : idx + 1 + 1 + 1 = idx + 3 := by omega
                      rw [hidx3]
                      simpa [List.append_assoc] using hrec
                    · have hhexf : (isDecodedHexByte b1 && isDecodedHexByte b2) = false :=
                        Bool.eq_false_iff.mpr hhex
                      simp only [Infra.SeqLike.toList_byteSequence]
                      rw [htwo, hhexf]
                      simp only [Bool.not_false, ↓reduceIte]
                      have hrec := ih (input.toList.length - (idx + 1)) (by omega) (idx + 1)
                        (Bikeshed2Lean.SeqLike.push acc 0x25) rfl (by omega)
                      rw [hrest] at hrec
                      have hclean :
                          percentDecodeBytesClean (0x25 :: b1 :: b2 :: t2) =
                            0x25 :: percentDecodeBytesClean (b1 :: b2 :: t2) := by
                        simp only [percentDecodeBytesClean, beq_self_eq_true, Bool.true_and, hhexf,
                          Bool.false_eq_true, ↓reduceIte]
                      rw [hclean]
                      simpa [List.append_assoc] using hrec
          · have hbne : (!(Bikeshed2Lean.isIdentical input.toList[idx] 0x25)) = true := by
              simp [Bikeshed2Lean.isIdentical, beq_false_of_ne_sb hpct]
            simp only [hbne, ↓reduceIte]
            have hrec := ih (input.toList.length - (idx + 1)) (by omega) (idx + 1)
              (Bikeshed2Lean.SeqLike.push acc input.toList[idx]) rfl (by omega)
            have hclean : percentDecodeBytesClean (input.toList[idx] :: input.toList.drop (idx + 1)) =
                input.toList[idx] :: percentDecodeBytesClean (input.toList.drop (idx + 1)) := by
              cases input.toList.drop (idx + 1) with
              | nil => rfl
              | cons b1 t1 =>
                  cases t1 with
                  | nil => rfl
                  | cons b2 t2 => simp [percentDecodeBytesClean, beq_false_of_ne_sb hpct]
            rw [hclean]
            simpa [List.append_assoc] using hrec
        · have heq : idx = input.toList.length := by omega
          subst heq
          simp [Bikeshed2Lean.forEachSkipLoopWithSkip, percentDecodeBytesClean]
  exact wf (input.toList.length - idx) idx acc rfl hi

theorem percentDecodeBytes_eq_clean (input : Infra.ByteSequence) :
    (percentDecodeBytes input).toList = percentDecodeBytesClean input.toList := by
  unfold percentDecodeBytes Bikeshed2Lean.forEachSkipLoop
  dsimp only
  have h := percentDecodeBytes_loop_spec input 0 (Bikeshed2Lean.SeqLike.empty : Infra.ByteSequence) (Nat.zero_le _)
  rw [List.drop_zero] at h
  simp only [Infra.SeqLike.toList_byteSequence] at h ⊢
  rw [h]
  simp

theorem percentDecodeBytes_utf8EncodeList_of_no_pct {cs : List Char}
    (hno : hasPercentEncodedByteList cs = false) :
    (percentDecodeBytes (Infra.ByteSequence.ofList (utf8EncodeList cs))).toList = utf8EncodeList cs := by
  rw [percentDecodeBytes_eq_clean]
  exact percentDecodeBytesClean_utf8EncodeList_of_no_pct hno

theorem utf8DecodeWithoutBOM_percentDecode_of_no_pct {s : String}
    (hno : hasPercentEncodedByte s = false) :
    utf8DecodeWithoutBOM (percentDecodeString s) = s := by
  simp only [utf8DecodeWithoutBOM, percentDecodeString]
  have hno' : hasPercentEncodedByteList s.toList = false := hno
  simp only [Bikeshed2Lean.SeqLike.toList, Bikeshed2Lean.SeqLike.ofList]
  rw [Encoding.utf8Encode_eq_utf8EncodeList,
    percentDecodeBytes_utf8EncodeList_of_no_pct hno',
    ← Encoding.utf8Encode_eq_utf8EncodeList,
    Encoding.utf8DecodeWithoutBOM_inverts_utf8Encode, String.ofList_toList]

private theorem string_push_append_ofList (s : String) (c : Char) (cs : List Char) :
    s.push c ++ String.ofList cs = s ++ String.ofList (c :: cs) := by
  apply String.ext
  simp [List.append_assoc]

private theorem string_append_percentEncodeByte (s : String) (b : UInt8) (cs : List Char) :
    (s ++ (percentEncodeByte b).val) ++ String.ofList cs = s ++ String.ofList (percentEncodeByteList b ++ cs) := by
  apply String.ext
  simp [percentEncodeByte, percentEncodeByteList, List.append_assoc]

private theorem forEachLoop_percentEncode_bytes (spaceAsPlus : Bool) (set : PercentEncodeSet)
    (bs : List UInt8) (acc : Infra.ASCIIString)
    (f : UInt8 → Infra.ASCIIString → Bikeshed2Lean.LoopStep Infra.ASCIIString Infra.ASCIIString)
    (hf : ∀ b o, ∃ o', f b o = .continue_ o' ∧
      o'.val =
        if spaceAsPlus && b == 0x20 then o.val.push '+'
        else if !(set.contains (Char.ofNat b.toNat)) then o.val.push (Char.ofNat b.toNat)
        else o.val ++ (percentEncodeByte b).val) :
    ∃ out, @Bikeshed2Lean.forEachLoop UInt8 Infra.ASCIIString Infra.ASCIIString bs f acc = .completed out ∧
      out.val = acc.val ++ String.ofList (bs.flatMap fun b =>
        if spaceAsPlus && b == 0x20 then ['+'] else utf8PercentEncodeByte set.contains b) := by
  induction bs generalizing acc with
  | nil => exact ⟨acc, rfl, by simp⟩
  | cons b rest ih =>
      unfold Bikeshed2Lean.forEachLoop
      rcases hf b acc with ⟨o', hfo, hval⟩
      rw [hfo]
      rcases ih o' with ⟨out, hout, hout_val⟩
      refine ⟨out, hout, ?_⟩
      rw [hout_val, hval]
      by_cases hsp : (spaceAsPlus && b == 0x20) = true
      · simp only [hsp, ↓reduceIte, List.flatMap_cons, List.singleton_append, string_push_append_ofList]
      · have hspf : (spaceAsPlus && b == 0x20) = false := Bool.eq_false_iff.mpr hsp
        simp only [hspf, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
        cases hc : set.contains (Char.ofNat b.toNat)
        · have hu : utf8PercentEncodeByte set.contains b = [Char.ofNat b.toNat] := by
            simp [utf8PercentEncodeByte, hc]
          simp only [Bool.not_false, ↓reduceIte, hu, List.singleton_append, string_push_append_ofList]
        · have hu : utf8PercentEncodeByte set.contains b = percentEncodeByteList b := by
            simp [utf8PercentEncodeByte, hc]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hu, string_append_percentEncodeByte]

theorem percentEncodeAfterEncoding_utf8_eq (input : String) (set : PercentEncodeSet) :
    (percentEncodeAfterEncoding Encoding.utf8 input set (Or.inl rfl)).val =
      percentEncodeAfterEncodingUTF8 input set.contains (set == .formUrlencoded) := by
  unfold percentEncodeAfterEncoding percentEncodeAfterEncodingUTF8 utf8EncodeString
  dsimp only
  rw [percentEncodeAfterEncoding.loop]
  simp only [Option.isSome_some, ↓reduceIte, Encoding.getEncoder_utf8_run,
    Encoding.utf8Encode_eq_utf8EncodeList, List.nil_append,
    Infra.SeqLike.toList_byteSequence,
    Infra.SeqLike.ofList_byteSequence, Infra.ByteSequence.toList_ofList]
  have hstep : ∀ b (o : Infra.ASCIIString), ∃ o' : Infra.ASCIIString,
      (if (Bikeshed2Lean.isIdentical (if (Bikeshed2Lean.isIdentical set PercentEncodeSet.formUrlencoded) = true then true else false) true && Bikeshed2Lean.isIdentical b 32) = true then
        Bikeshed2Lean.LoopStep.continue_ (Ret := Infra.ASCIIString)
          { val := o.val.push '+', valid := by
              have _hv := o.valid
              simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push,
                List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at _hv ⊢
              refine ⟨_hv, ?_⟩; decide }
      else
        if _h_if_9 : (!set.contains (Char.ofNat (Infra.byteValue b))) = true then
          Bikeshed2Lean.LoopStep.continue_ (Ret := Infra.ASCIIString)
            { val := o.val.push (Char.ofNat (Infra.byteValue b)), valid := by
                have _hv := o.valid
                simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push,
                  List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at _hv ⊢
                refine ⟨_hv, ?_⟩
                exact Decidable.byContradiction fun _h_nc => by
                  have hinc : set.contains (Char.ofNat (Infra.byteValue b)) = true := by
                    cases set <;> simp [PercentEncodeSet.contains, Infra.isASCIICodePoint, inC0EncodeSet,
                      inFragmentEncodeSet, inQueryEncodeSet, inSpecialQueryEncodeSet, inPathEncodeSet,
                      inUserinfoEncodeSet, inComponentEncodeSet, inFormUrlencodedEncodeSet, Infra.isC0Control,
                      Bikeshed2Lean.CharLike.toNat_char] at _h_nc ⊢ <;> omega
                  simp_all }
        else
          Bikeshed2Lean.LoopStep.continue_ (Ret := Infra.ASCIIString)
            { val := o.val ++ (percentEncodeByte b).val, valid := by
                have _h1 := o.valid; have _h2 := (percentEncodeByte b).valid
                simp only [Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append,
                  List.all_append, Bool.and_eq_true] at _h1 _h2 ⊢
                exact ⟨_h1, _h2⟩ }) = Bikeshed2Lean.LoopStep.continue_ o' ∧
      o'.val =
        if (if set == .formUrlencoded then true else false) && b == 0x20 then o.val.push '+'
        else if !(set.contains (Char.ofNat b.toNat)) then o.val.push (Char.ofNat b.toNat)
        else o.val ++ (percentEncodeByte b).val := by
    intro b o
    by_cases hsp : ((if set == .formUrlencoded then true else false) && b == 0x20) = true
    · have hsp1 : (Bikeshed2Lean.isIdentical (if Bikeshed2Lean.isIdentical set .formUrlencoded then true else false) true && Bikeshed2Lean.isIdentical b 0x20) = true := by
        simpa using hsp
      simp only [hsp1, hsp, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩
    · have hspf : ((if set == .formUrlencoded then true else false) && b == 0x20) = false :=
        Bool.eq_false_iff.mpr hsp
      have hspf1 : (Bikeshed2Lean.isIdentical (if Bikeshed2Lean.isIdentical set .formUrlencoded then true else false) true && Bikeshed2Lean.isIdentical b 0x20) = false := by
        simpa using hspf
      simp only [hspf1, hspf, Bool.false_eq_true, ↓reduceIte, Infra.byteValue]
      by_cases hc : (!(set.contains (Char.ofNat b.toNat))) = true
      · simp only [hc, ↓reduceDIte, ↓reduceIte]
        exact ⟨_, rfl, rfl⟩
      · have hcf : (!(set.contains (Char.ofNat b.toNat))) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        exact ⟨_, rfl, rfl⟩
  rcases forEachLoop_percentEncode_bytes (if set == .formUrlencoded then true else false) set
    (utf8EncodeList input.toList) ⟨"", by decide⟩ _ hstep with ⟨out, hfor, hout_val⟩
  rw [hfor]
  dsimp only
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [percentEncodeAfterEncoding.loop]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [hout_val]
  simp only [String.empty_append]
  congr 1
  apply congrArg (List.flatMap · (utf8EncodeList input.toList))
  funext b
  by_cases hf : set = .formUrlencoded <;> simp [hf]

theorem percentEncodeAfterEncoding_returns_ascii (encoding : Encoding.Encoding) (input : String) (set : PercentEncodeSet)
    (h_assert : Bikeshed2Lean.isIdentical (encoding) (Encoding.utf8) = true ∨
      Bikeshed2Lean.isIdentical (set) (PercentEncodeSet.specialQuery) = true ∨
      Bikeshed2Lean.isIdentical (set) (PercentEncodeSet.formUrlencoded) = true) :
    isASCIIString (percentEncodeAfterEncoding encoding input set h_assert).val = true :=
  (percentEncodeAfterEncoding encoding input set h_assert).valid

theorem utf8PercentEncodeSpec_eq (input : String) (set : PercentEncodeSet) :
    (utf8PercentEncodeSpec input set).val =
      percentEncodeAfterEncodingUTF8 input set.contains (set == .formUrlencoded) := by
  unfold utf8PercentEncodeSpec
  exact percentEncodeAfterEncoding_utf8_eq input set

theorem utf8PercentEncodeSpec_eq_string (input : String) (set : PercentEncodeSet)
    (hne : set ≠ .formUrlencoded) :
    (utf8PercentEncodeSpec input set).val = utf8PercentEncodeString input set.contains := by
  rw [utf8PercentEncodeSpec_eq]
  have hbf : (set == .formUrlencoded) = false := beq_false_of_ne_sb hne
  simp [percentEncodeAfterEncodingUTF8, hbf, utf8PercentEncodeString, utf8PercentEncodeList,
    utf8EncodeString, utf8PercentEncodeBytes]

theorem utf8PercentEncodeScalar_eq (c : Char) (set : PercentEncodeSet) (hne : set ≠ .formUrlencoded) :
    (utf8PercentEncodeScalar c set).val = String.ofList (utf8PercentEncodeCharList set.contains c) := by
  unfold utf8PercentEncodeScalar
  rw [percentEncodeAfterEncoding_utf8_eq]
  have hbf : (set == .formUrlencoded) = false := beq_false_of_ne_sb hne
  unfold percentEncodeAfterEncodingUTF8 utf8EncodeString
  simp only [hbf, Bool.false_eq_true, Bool.false_and, ↓reduceIte, String.toList_singleton,
    utf8EncodeList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    utf8PercentEncodeCharList, utf8PercentEncodeBytes]

theorem utf8QueryEncoder_encodeQuery_eq (isSpecial : Bool) (q : String) :
    (utf8QueryEncoder.encodeQuery isSpecial q).val =
      utf8PercentEncodeString q (if isSpecial then inSpecialQueryEncodeSet else inQueryEncodeSet) := by
  unfold utf8QueryEncoder Encoding.Encoding.toQueryEncoder
  dsimp only
  split
  · rw [percentEncodeAfterEncoding_utf8_eq]
    have hbf : (PercentEncodeSet.specialQuery == .formUrlencoded) = false := by decide
    simp [percentEncodeAfterEncodingUTF8, hbf, utf8PercentEncodeString, utf8PercentEncodeList,
      utf8EncodeString, utf8PercentEncodeBytes, PercentEncodeSet.contains]
  · rw [percentEncodeAfterEncoding_utf8_eq]
    have hbf : (PercentEncodeSet.query == .formUrlencoded) = false := by decide
    simp [percentEncodeAfterEncodingUTF8, hbf, utf8PercentEncodeString, utf8PercentEncodeList,
      utf8EncodeString, utf8PercentEncodeBytes, PercentEncodeSet.contains]

/-! ## Section 3: URL Units Bridge -/

private theorem isURLUnitsList_eq_parseURLUnitsList_isSome_aux (excluded : Char → Bool) :
    ∀ (n : Nat) (cs : List Char), cs.length ≤ n →
      isURLUnitsList excluded cs = (parseURLUnitsList excluded cs).isSome
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => rfl
  | n + 1, c :: rest, h => by
      unfold isURLUnitsList Bikeshed2Lean.matchesEscapedUnits parseURLUnitsList
      by_cases hp : c = '%'
      · subst hp
        simp only [beq_self_eq_true, ↓reduceIte]
        cases rest with
        | nil => rfl
        | cons h1 t1 =>
            cases t1 with
            | nil => rfl
            | cons h2 tail =>
                by_cases hok : (isASCIIHexDigit h1 && isASCIIHexDigit h2 &&
                    !excluded '%' && !excluded h1 && !excluded h2) = true
                · simp only [hok, ↓reduceIte, Option.isSome_map]
                  exact isURLUnitsList_eq_parseURLUnitsList_isSome_aux excluded n tail (by simp at h; omega)
                · simp only [hok, Bool.false_eq_true, ↓reduceIte]; rfl
      · have hne : (c == '%') = false := beq_false_of_ne_sb hp
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hok : (isURLCodePoint c && !excluded c) = true
        · simp only [hok, ↓reduceIte, Option.isSome_map]
          exact isURLUnitsList_eq_parseURLUnitsList_isSome_aux excluded n rest (by simp at h; omega)
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]; rfl

theorem isURLUnitsList_eq_parseURLUnitsList_isSome (excluded : Char → Bool) (cs : List Char) :
    isURLUnitsList excluded cs = (parseURLUnitsList excluded cs).isSome :=
  isURLUnitsList_eq_parseURLUnitsList_isSome_aux excluded cs.length cs (Nat.le_refl _)

theorem isURLUnitsList_iff_exists_valid (excluded : Char → Bool) (cs : List Char) :
    isURLUnitsList excluded cs = true ↔
      ∃ us : List URLUnit, (∀ u ∈ us, u.isValid excluded = true) ∧ renderURLUnitsList us = cs := by
  rw [isURLUnitsList_eq_parseURLUnitsList_isSome, Option.isSome_iff_exists]
  constructor
  · rintro ⟨us, hus⟩
    exact ⟨us, parseURLUnitsList_render hus⟩
  · rintro ⟨us, hv, hr⟩
    exact ⟨us, (parseURLUnitsList_eq_some_iff).mpr ⟨hv, hr⟩⟩

theorem isURLUnitsList_iff_validURLUnits (excluded : Char → Bool) (s : String) :
    isURLUnitsList excluded s.toList = true ↔ ∃ u : ValidURLUnits excluded, u.render = s := by
  rw [isURLUnitsList_iff_exists_valid]
  constructor
  · rintro ⟨us, hv, hr⟩
    refine ⟨⟨us, hv⟩, ?_⟩
    simp only [ValidURLUnits.render, renderURLUnits]
    exact String.ext (by simp [hr])
  · rintro ⟨u, hr⟩
    refine ⟨u.units, u.valid, ?_⟩
    have := congrArg String.toList hr
    simpa [ValidURLUnits.render, renderURLUnits] using this

/-! ## Section 4: Host Parser Bridges (`ipv4Parser`, `ipv6Parser`, `opaqueHostParser`) -/

private theorem list_getLast!_eq_getLast?_getD {α : Type} [Inhabited α] (xs : List α) :
    xs.getLast! = xs.getLast?.getD default := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases rest with
      | nil => rfl
      | cons y ys =>
          simp only [List.getLast!, List.getLast?_cons_cons] at ih ⊢
          exact ih

private theorem list_getLast?_map_ofList_eq_empty (ps : List (List Char)) (hne : ps ≠ []) :
    (((ps.map String.ofList).getLast!) == "") = (ps.getLast? == some []) := by
  rw [list_getLast!_eq_getLast?_getD]
  cases ps with
  | nil => exact False.elim (hne rfl)
  | cons p rest =>
      induction rest generalizing p with
      | nil =>
          apply Bool.eq_iff_iff.mpr
          simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.getD_some,
            beq_iff_eq]
          constructor
          · intro h
            have ht := congrArg String.toList h
            simpa using ht
          · intro h; cases h; rfl
      | cons q qs ih =>
          simp only [List.map_cons, List.getLast?_cons_cons] at ih ⊢
          exact ih q (List.cons_ne_nil q qs)

private theorem forEachLoopM_ipv4Parts (ps : List Infra.ASCIIString) (qs : List (List Char))
    (hmap : ps.map Infra.ASCIIString.val = qs.map String.ofList) (nums : List Nat)
    (f : Infra.ASCIIString → List Nat → Bikeshed2Lean.ParseM ValidationError (Bikeshed2Lean.LoopStep (List Nat) UInt32))
    (hf : ∀ part acc st,
      ((f part acc).run).run st =
        match parseIPv4Number part with
        | none => (Except.error (), { st with errors := st.errors ++ [.ipv4NonNumericPart] })
        | some (n, true) => (Except.ok (.continue_ (acc ++ [n])), { st with errors := st.errors ++ [.ipv4NonDecimalPart] })
        | some (n, false) => (Except.ok (.continue_ (acc ++ [n])), st))
    (st : Bikeshed2Lean.ParseState ValidationError) :
    ((Bikeshed2Lean.forEachLoopM (m := Bikeshed2Lean.ParseM ValidationError) (Ret := UInt32) ps f nums).run).run st =
      match parseIPv4Parts qs nums st.errors with
      | (none, e) => (Except.error (), { st with errors := e })
      | (some ns, e) => (Except.ok (Bikeshed2Lean.LoopOutcome.completed ns), { st with errors := e }) := by
  induction ps generalizing qs nums st with
  | nil =>
      cases qs with
      | nil => simp [Bikeshed2Lean.forEachLoopM, parseIPv4Parts]
      | cons _ _ => simp at hmap
  | cons p rest ih =>
      cases qs with
      | nil => simp at hmap
      | cons q qrest =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          rcases hmap with ⟨hpq, hrest⟩
          unfold Bikeshed2Lean.forEachLoopM parseIPv4Parts
          simp only [parseM_run_bind, hf]
          have hnum_eq : parseIPv4NumberStr (String.ofList q) = parseIPv4Number p := by
            rw [← hpq]
            simp only [parseIPv4NumberStr, isASCIIString, p.valid, ↓reduceDIte]
          rw [hnum_eq]
          cases hp : parseIPv4Number p with
          | none => rfl
          | some res =>
              rcases res with ⟨n, isNonDec⟩
              dsimp only
              cases isNonDec
              · exact ih qrest hrest (nums ++ [n]) st
              · exact ih qrest hrest (nums ++ [n]) { st with errors := st.errors ++ [.ipv4NonDecimalPart] }

private theorem forEachLoopM_ipv4Fold (xs : List Nat) (counter acc : Nat)
    (st : Bikeshed2Lean.ParseState ValidationError) :
    ((Bikeshed2Lean.forEachLoopM (m := Bikeshed2Lean.ParseM ValidationError) (Ret := UInt32) xs
      (fun n (counter_8, ipv4_9) => do
        let ipv4_10 := ipv4_9 + n * 256 ^ (3 - counter_8)
        let counter_11 := counter_8 + 1
        pure (Bikeshed2Lean.LoopStep.continue_ (counter_11, ipv4_10)))
      (counter, acc)).run).run st =
      (Except.ok (Bikeshed2Lean.LoopOutcome.completed (counter + xs.length,
        (xs.zipIdx counter).foldl (fun a (n, c) => a + n * pow256 (3 - c)) acc)), st) := by
  induction xs generalizing counter acc with
  | nil => simp [Bikeshed2Lean.forEachLoopM]
  | cons x rest ih =>
      unfold Bikeshed2Lean.forEachLoopM
      simp only [parseM_run_bind, parseM_run_pure, List.zipIdx_cons, List.foldl_cons, List.length_cons]
      rw [pow256_eq]
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih (counter + 1) (acc + x * 256 ^ (3 - counter))

private theorem parseIPv4Parts_nonempty {ps : List (List Char)} {nums res : List Nat} {errs errs' : List ValidationError}
    (h : ps ≠ [] ∨ nums ≠ [])
    (hp : parseIPv4Parts ps nums errs = (some res, errs')) : res ≠ [] := by
  induction ps generalizing nums errs with
  | nil =>
      rcases h with hne | hne
      · exact False.elim (hne rfl)
      · simp [parseIPv4Parts] at hp
        rcases hp with ⟨rfl, _⟩
        exact hne
  | cons p rest ih =>
      unfold parseIPv4Parts at hp
      cases hnum : parseIPv4NumberStr (String.ofList p) with
      | none => simp [hnum] at hp
      | some val =>
          simp only [hnum] at hp
          exact ih (Or.inr (by simp)) hp

local macro "solve_ipv4_tail" aps:ident ps:ident hmap:ident hps_ne:ident errs0:term : tactic => `(tactic| (
  have hlen_eq : ($aps).length = ($ps).length := by
    have h1 := congrArg List.length $hmap
    simp only [List.length_map] at h1
    exact h1
  simp only [Infra.listSize, hlen_eq]
  by_cases hgt4 : ($ps).length > 4
  · simp [hgt4, parseM_run_bind, parseM_run_recordError, parseM_run_fail]
  · simp only [hgt4, ↓reduceIte, parseM_run_bind]
    rw [forEachLoopM_ipv4Parts $aps $ps $hmap [] _ (by
      intro part acc st
      cases parseIPv4Number part with
      | none => simp [parseM_run_bind, parseM_run_recordError, parseM_run_fail]
      | some res => rcases res with ⟨n, b⟩; cases b <;> simp [parseM_run_bind, parseM_run_recordError, id_map_eq, Except.map])]
    cases hpp : parseIPv4Parts $ps [] $errs0 with
    | mk nums? errs3 =>
        dsimp only
        cases nums? with
        | none => rfl
        | some numbers =>
            dsimp only
            by_cases hany : numbers.any (fun _item => decide (_item > 255)) = true
            · simp only [hany, ↓reduceIte, parseM_run_bind, parseM_run_recordError]
              by_cases hdrop : numbers.dropLast.any (fun _item => decide (_item > 255)) = true
              · simp [hdrop, parseM_run_fail]
              · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
                have hnne : numbers ≠ [] := parseIPv4Parts_nonempty (Or.inl $hps_ne) hpp
                cases hlastn : numbers.getLast? with
                | none =>
                    exfalso; cases numbers with | nil => exact hnne rfl | cons _ _ => simp at hlastn
                | some ln =>
                    have hlast! : numbers.getLast! = ln := by rw [list_getLast!_eq_getLast?_getD, hlastn]; rfl
                    simp only [hlast!, pow256_eq]
                    by_cases hbig : ln ≥ 256 ^ (5 - numbers.length)
                    · simp [hbig, parseM_run_fail]
                    · simp only [hbig, ↓reduceIte, parseM_run_bind, forEachLoopM_ipv4Fold, parseM_run_pure, pow256_eq]
            · simp only [hany, Bool.false_eq_true, ↓reduceIte]
              by_cases hdrop : numbers.dropLast.any (fun _item => decide (_item > 255)) = true
              · simp [hdrop, parseM_run_fail]
              · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
                have hnne : numbers ≠ [] := parseIPv4Parts_nonempty (Or.inl $hps_ne) hpp
                cases hlastn : numbers.getLast? with
                | none =>
                    exfalso; cases numbers with | nil => exact hnne rfl | cons _ _ => simp at hlastn
                | some ln =>
                    have hlast! : numbers.getLast! = ln := by rw [list_getLast!_eq_getLast?_getD, hlastn]; rfl
                    simp only [hlast!, pow256_eq]
                    by_cases hbig : ln ≥ 256 ^ (5 - numbers.length)
                    · simp [hbig, parseM_run_fail]
                    · simp only [hbig, ↓reduceIte, parseM_run_bind, forEachLoopM_ipv4Fold, parseM_run_pure, pow256_eq]
))

private theorem ascii_list_getLast!_val {xs : List Infra.ASCIIString} (hne : xs ≠ []) :
    xs.getLast!.val = (xs.map Infra.ASCIIString.val).getLast! := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x rest ih =>
      cases rest with
      | nil => rfl
      | cons y ys =>
          simp only [List.map_cons, List.getLast!] at ih ⊢
          exact ih (List.cons_ne_nil y ys)

theorem ipv4Parser_eq_clean (s : Infra.ASCIIString) :
    ipv4Parser s = ipv4ParserClean s.val := by
  unfold ipv4Parser Bikeshed2Lean.runParseM ipv4ParserClean
  dsimp only
  simp only [Bikeshed2Lean.isIdentical, Infra.listRemove_last_snd]
  have hdot : (Bikeshed2Lean.CharLike.ofChar '.' : Infra.ASCIICodePoint).val = '.' := by decide
  have hmap0 : (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')).map Infra.ASCIIString.val =
      (splitOnChar '.' s.val.toList).map String.ofList := by
    rw [Infra.strictlySplit_asciiString_map_val, hdot, strictlySplit_eq_splitOnChar]
  have hne : splitOnChar '.' s.val.toList ≠ [] := splitOnChar_ne_nil '.' s.val.toList
  have hne_a : Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.') ≠ [] := by
    intro he
    have h1 := congrArg List.length hmap0
    rw [he] at h1
    simp only [List.map_nil, List.length_nil, List.length_map] at h1
    exact hne (List.eq_nil_of_length_eq_zero h1.symm)
  have hlen0 : (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')).length = (splitOnChar '.' s.val.toList).length := by
    have h1 := congrArg List.length hmap0
    simp only [List.length_map] at h1
    exact h1
  have hlast : (((Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')).getLast!).val == "") =
      ((splitOnChar '.' s.val.toList).getLast? == some []) := by
    rw [ascii_list_getLast!_val hne_a, hmap0]
    exact list_getLast?_map_ofList_eq_empty (splitOnChar '.' s.val.toList) hne
  by_cases hgl : (splitOnChar '.' s.val.toList).getLast? == some []
  · have hgl1 : (((Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')).getLast!).val == "") = true := by
      rw [hlast]; exact hgl
    by_cases hgt1 : (splitOnChar '.' s.val.toList).length > 1
    · have hdl_map : (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')).dropLast.map Infra.ASCIIString.val =
          (splitOnChar '.' s.val.toList).dropLast.map String.ofList := by
        rw [List.map_dropLast, hmap0, ← List.map_dropLast]
      have hdl_ne : (splitOnChar '.' s.val.toList).dropLast ≠ [] := by
        cases hsp : splitOnChar '.' s.val.toList with
        | nil => exact False.elim (hne hsp)
        | cons _ rest =>
            cases rest with
            | nil => simp [hsp] at hgt1
            | cons _ _ => simp
      have hgt1' : Infra.listSize (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')) > 1 := by
        simpa only [Infra.listSize, hlen0] using hgt1
      simp only [hgl, hgl1, hgt1, hgt1', ↓reduceIte, parseM_run_bind, parseM_run_recordError,
        parseM_run_pure, List.nil_append]
      by_cases hlt4 : (splitOnChar '.' s.val.toList).dropLast.length < 4
      · have hlt4' : Infra.listSize (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')).dropLast < 4 := by
          simpa only [Infra.listSize, List.length_dropLast, hlen0] using hlt4
        simp only [hlt4, hlt4', ↓reduceIte, parseM_run_bind, parseM_run_recordError,
          List.cons_append, List.nil_append]
        generalize haps_eq : (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')).dropLast = aps
        generalize hps_eq : (splitOnChar '.' s.val.toList).dropLast = ps
        have hmap_sub : aps.map Infra.ASCIIString.val = ps.map String.ofList := haps_eq ▸ hps_eq ▸ hdl_map
        have hps_ne : ps ≠ [] := hps_eq ▸ hdl_ne
        solve_ipv4_tail aps ps hmap_sub hps_ne [ValidationError.ipv4EmptyPart, ValidationError.ipv4TooFewParts]
      · have hlt4' : ¬ Infra.listSize (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')).dropLast < 4 := by
          simpa only [Infra.listSize, List.length_dropLast, hlen0] using hlt4
        simp only [hlt4, hlt4', ↓reduceIte]
        generalize haps_eq : (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')).dropLast = aps
        generalize hps_eq : (splitOnChar '.' s.val.toList).dropLast = ps
        have hmap_sub : aps.map Infra.ASCIIString.val = ps.map String.ofList := haps_eq ▸ hps_eq ▸ hdl_map
        have hps_ne : ps ≠ [] := hps_eq ▸ hdl_ne
        solve_ipv4_tail aps ps hmap_sub hps_ne [ValidationError.ipv4EmptyPart]
    · have hgt1' : ¬ Infra.listSize (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')) > 1 := by
        simpa only [Infra.listSize, hlen0] using hgt1
      simp only [hgl, hgl1, hgt1, hgt1', ↓reduceIte, parseM_run_bind, parseM_run_recordError,
        parseM_run_pure, List.nil_append]
      by_cases hlt4 : (splitOnChar '.' s.val.toList).length < 4
      · have hlt4' : Infra.listSize (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')) < 4 := by
          simpa only [Infra.listSize, hlen0] using hlt4
        simp only [hlt4, hlt4', ↓reduceIte, parseM_run_bind, parseM_run_recordError,
          List.cons_append, List.nil_append]
        generalize haps_eq : Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.') = aps
        generalize hps_eq : splitOnChar '.' s.val.toList = ps
        have hmap_sub : aps.map Infra.ASCIIString.val = ps.map String.ofList := haps_eq ▸ hps_eq ▸ hmap0
        have hps_ne : ps ≠ [] := hps_eq ▸ hne
        solve_ipv4_tail aps ps hmap_sub hps_ne [ValidationError.ipv4EmptyPart, ValidationError.ipv4TooFewParts]
      · have hlt4' : ¬ Infra.listSize (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')) < 4 := by
          simpa only [Infra.listSize, hlen0] using hlt4
        simp only [hlt4, hlt4', ↓reduceIte]
        generalize haps_eq : Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.') = aps
        generalize hps_eq : splitOnChar '.' s.val.toList = ps
        have hmap_sub : aps.map Infra.ASCIIString.val = ps.map String.ofList := haps_eq ▸ hps_eq ▸ hmap0
        have hps_ne : ps ≠ [] := hps_eq ▸ hne
        solve_ipv4_tail aps ps hmap_sub hps_ne [ValidationError.ipv4EmptyPart]
  · have hglf : ((splitOnChar '.' s.val.toList).getLast? == some []) = false := Bool.eq_false_iff.mpr hgl
    have hgl1f : (((Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')).getLast!).val == "") = false := by
      rw [hlast]; exact hglf
    simp only [hglf, hgl1f, Bool.false_eq_true, ↓reduceIte, parseM_run_bind, parseM_run_pure]
    by_cases hlt4 : (splitOnChar '.' s.val.toList).length < 4
    · have hlt4' : Infra.listSize (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')) < 4 := by
        simpa only [Infra.listSize, hlen0] using hlt4
      simp only [hlt4, hlt4', ↓reduceIte, parseM_run_bind, parseM_run_recordError, List.nil_append]
      generalize haps_eq : Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.') = aps
      generalize hps_eq : splitOnChar '.' s.val.toList = ps
      have hmap_sub : aps.map Infra.ASCIIString.val = ps.map String.ofList := haps_eq ▸ hps_eq ▸ hmap0
      have hps_ne : ps ≠ [] := hps_eq ▸ hne
      solve_ipv4_tail aps ps hmap_sub hps_ne [ValidationError.ipv4TooFewParts]
    · have hlt4' : ¬ Infra.listSize (Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.')) < 4 := by
        simpa only [Infra.listSize, hlen0] using hlt4
      simp only [hlt4, hlt4', ↓reduceIte]
      generalize haps_eq : Infra.strictlySplit s (Bikeshed2Lean.CharLike.ofChar '.') = aps
      generalize hps_eq : splitOnChar '.' s.val.toList = ps
      have hmap_sub : aps.map Infra.ASCIIString.val = ps.map String.ofList := haps_eq ▸ hps_eq ▸ hmap0
      have hps_ne : ps ≠ [] := hps_eq ▸ hne
      solve_ipv4_tail aps ps hmap_sub hps_ne []

private theorem opaqueHost_any_nonURLUnitChar (cs : List Char) :
    cs.any (fun ch => !isURLCodePoint ch && ch != '%') = hasNonURLUnitChar cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [hasNonURLUnitChar, ih]

private theorem opaqueHost_hasFollowingPairViolation (cs : List Char) :
    Bikeshed2Lean.hasFollowingPairViolation '%' Infra.isASCIIHexDigit cs = hasInvalidPctUnit cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      unfold Bikeshed2Lean.hasFollowingPairViolation hasInvalidPctUnit
      rw [ih]
      cases hb : c == '%'
      · simp
      · simp only [↓reduceIte]
        cases rest with
        | nil => simp
        | cons h1 t1 =>
            cases t1 <;> simp [isASCIIHexDigit]

theorem opaqueHostParser_eq_clean (s : String) :
    opaqueHostParser s = opaqueHostParserClean s := by
  unfold opaqueHostParser Bikeshed2Lean.runParseM opaqueHostParserClean opaqueHostUnitsErrors
  simp only [Bikeshed2Lean.isIdentical]
  rw [opaqueHost_any_nonURLUnitChar, opaqueHost_hasFollowingPairViolation]
  have henc : (utf8PercentEncodeSpec s .c0Control).val = utf8PercentEncodeString s inC0EncodeSet := by
    rw [utf8PercentEncodeSpec_eq_string _ _ (by decide)]
    rfl
  by_cases hforb : s.toList.any isForbiddenHostCodePoint = true
  · simp [hforb, parseM_run_bind, parseM_run_recordError, parseM_run_fail]
  · simp only [hforb, Bool.false_eq_true, ↓reduceIte]
    cases hasNonURLUnitChar s.toList <;> cases hasInvalidPctUnit s.toList <;>
      simp only [parseM_run_bind, parseM_run_recordError,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.cons_append] <;>
      (by_cases hemp : (utf8PercentEncodeSpec s .c0Control).val == ""
       · have hemp' : (utf8PercentEncodeString s inC0EncodeSet == "") = true := by rwa [← henc]
         simp only [hemp, hemp', ↓reduceDIte, parseM_run_pure]
       · have hempf : ((utf8PercentEncodeSpec s .c0Control).val == "") = false := Bool.eq_false_iff.mpr hemp
         have hempf' : (utf8PercentEncodeString s inC0EncodeSet == "") = false := by rwa [← henc]
         simp only [hempf, hempf', Bool.false_eq_true, ↓reduceDIte, parseM_run_pure]
         congr 3
         apply OpaqueHost.ext
         apply Infra.ASCIIString.ext
         exact henc)

private theorem scanHex4Aux_props (cs : List Char) (ptr val len : Nat)
    (hlen : len ≤ 4) (hptr : ptr ≤ cs.length) :
    let r := scanHex4Aux cs ptr val len
    r.2.2 = ptr + (r.2.1 - len) ∧ r.2.2 ≤ cs.length ∧ len ≤ r.2.1 ∧ r.2.1 ≤ 4 := by
  have wf : ∀ k (ptr val len : Nat), k = 4 - len → len ≤ 4 → ptr ≤ cs.length →
      let r := scanHex4Aux cs ptr val len
      r.2.2 = ptr + (r.2.1 - len) ∧ r.2.2 ≤ cs.length ∧ len ≤ r.2.1 ∧ r.2.1 ≤ 4 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro ptr val len hk hlen hptr
        unfold scanHex4Aux
        by_cases hl : len < 4
        · simp only [hl, ↓reduceDIte]
          by_cases hp : ptr < cs.length
          · simp only [hp, ↓reduceDIte]
            by_cases hhex : isASCIIHexDigit cs[ptr] = true
            · simp only [hhex, ↓reduceIte]
              have hrec := ih (4 - (len + 1)) (by omega) (ptr + 1)
                (val * 16 + hexDigitVal cs[ptr]) (len + 1) rfl (by omega) (by omega)
              dsimp only at hrec
              exact ⟨by omega, hrec.2.1, by omega, hrec.2.2.2⟩
            · have hhf : isASCIIHexDigit cs[ptr] = false := Bool.eq_false_iff.mpr hhex
              simp only [hhf, Bool.false_eq_true, ↓reduceIte]
              exact ⟨by omega, hptr, Nat.le_refl _, hlen⟩
          · simp only [hp, ↓reduceDIte]
            exact ⟨by omega, hptr, Nat.le_refl _, hlen⟩
        · simp only [hl, ↓reduceDIte]
          exact ⟨by omega, hptr, Nat.le_refl _, hlen⟩
  exact wf (4 - len) ptr val len rfl hlen hptr

private theorem int_natCast_lt_zero (n : Nat) : ¬ ((n : Int) < 0) := by omega

private theorem int_ptr_get? (cs : List Char) (ptr : Nat) :
    (if (ptr : Int) < 0 then none else cs[(ptr : Int).toNat]?) = cs[ptr]? := by
  simp [int_natCast_lt_zero]

private theorem int_natCast_add_nat (a b : Nat) : ((a : Int) + (b : Int)) = ((a + b : Nat) : Int) := by
  omega

private theorem int_natCast_sub_nat {a b : Nat} (h : b ≤ a) :
    ((a : Int) - (b : Int)) = ((a - b : Nat) : Int) := by
  omega

private theorem list_getElem!_uint16 (xs : List UInt16) (i : Nat) :
    xs[i]! = xs[i]?.getD 0 := by
  by_cases hi : i < xs.length
  · rw [getElem!_pos xs i hi, List.getElem?_eq_getElem hi]; rfl
  · rw [getElem!_neg xs i hi, List.getElem?_eq_none (Nat.le_of_not_lt hi)]; rfl

private theorem scanHex4_rec_eq (s : String) (len ptr val : Nat)
    (hlen : len ≤ 4) (hptr : ptr ≤ s.toList.length)
    (st : Bikeshed2Lean.ParseState ValidationError) :
    ((ipv6Parser.loop.innerLoop s len (ptr : Int) val).run).run st =
      let r := scanHex4Aux s.toList ptr val len
      (.ok (r.2.1, (r.2.2 : Int), r.1), st) := by
  have wf : ∀ k (len ptr val : Nat), k = 4 - len → len ≤ 4 → ptr ≤ s.toList.length →
      ((ipv6Parser.loop.innerLoop s len (ptr : Int) val).run).run st =
        let r := scanHex4Aux s.toList ptr val len
        (.ok (r.2.1, (r.2.2 : Int), r.1), st) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro len ptr val hk hlen hptr
        rw [ipv6Parser.loop.innerLoop]
        unfold scanHex4Aux
        by_cases hl : len < 4
        · simp only [hl, decide_true, Bool.true_and, ↓reduceDIte, int_ptr_get?]
          by_cases hp : ptr < s.toList.length
          · have hget : s.toList[ptr]? = some s.toList[ptr] := List.getElem?_eq_getElem hp
            simp only [hp, ↓reduceDIte, hget, Option.getD_some]
            by_cases hhex : isASCIIHexDigit s.toList[ptr] = true
            · simp only [hhex, ↓reduceIte, ↓reduceDIte]
              have hadd : ((ptr : Int) + (1 : Int)) = ((ptr + 1 : Nat) : Int) := by omega
              rw [hadd]
              exact ih (4 - (len + 1)) (by omega) (len + 1) (ptr + 1)
                (val * 16 + hexDigitVal s.toList[ptr]) rfl (by omega) (by omega)
            · have hhf : isASCIIHexDigit s.toList[ptr] = false := Bool.eq_false_iff.mpr hhex
              simp only [hhf, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, parseM_run_pure]
          · have hnone : s.toList[ptr]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hp)
            simp only [hp, ↓reduceDIte, hnone, Bool.false_eq_true, parseM_run_pure]
        · simp only [hl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceDIte, parseM_run_pure]
  exact wf (4 - len) len ptr val rfl hlen hptr

private theorem decDigitVal_le_9_sb (c : Char) : decDigitVal c ≤ 9 := by
  unfold decDigitVal Bikeshed2Lean.decDigitVal
  split
  · rename_i h
    have : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using h
    omega
  · omega

private theorem scanIPv4InIPv6Octet_bounds_sb (cs : List Char) (ptr : Nat) (acc : Option Nat)
    (hptr : ptr ≤ cs.length)
    {v nextPtr : Nat} (h : scanIPv4InIPv6Octet cs ptr acc = (some (v, nextPtr), none)) :
    (acc = none → ptr < nextPtr) ∧ ptr ≤ nextPtr ∧ nextPtr ≤ cs.length := by
  have wf : ∀ k (ptr : Nat) (acc : Option Nat), k = cs.length - ptr → ptr ≤ cs.length →
      scanIPv4InIPv6Octet cs ptr acc = (some (v, nextPtr), none) →
      (acc = none → ptr < nextPtr) ∧ ptr ≤ nextPtr ∧ nextPtr ≤ cs.length := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro ptr acc hk hptr h
        unfold scanIPv4InIPv6Octet at h
        by_cases hp : ptr < cs.length
        · simp only [hp, ↓reduceDIte] at h
          by_cases hd : isASCIIDigit cs[ptr] = true
          · simp only [hd, ↓reduceIte] at h
            cases acc with
            | none =>
                dsimp only at h
                have hrec := ih (cs.length - (ptr + 1)) (by omega) (ptr + 1) (some (decDigitVal cs[ptr])) rfl (by omega) h
                exact ⟨fun _ => by omega, by omega, hrec.2.2⟩
            | some a =>
                dsimp only at h
                by_cases hz : a == 0
                · simp [hz] at h
                · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hgt : a * 10 + decDigitVal cs[ptr] > 255
                  · simp [hgt] at h
                  · simp only [hgt, ↓reduceIte] at h
                    have hrec := ih (cs.length - (ptr + 1)) (by omega) (ptr + 1) (some (a * 10 + decDigitVal cs[ptr])) rfl (by omega) h
                    exact ⟨(fun hne => by cases hne), by omega, hrec.2.2⟩
          · have hdf : isASCIIDigit cs[ptr] = false := Bool.eq_false_iff.mpr hd
            simp only [hdf, Bool.false_eq_true, ↓reduceIte] at h
            cases acc with
            | none => simp at h
            | some a =>
                cases h
                exact ⟨(fun hne => by cases hne), Nat.le_refl _, Nat.le_of_lt hp⟩
        · simp only [hp, ↓reduceDIte] at h
          cases acc with
          | none => simp at h
          | some a =>
              cases h
              exact ⟨(fun hne => by cases hne), Nat.le_refl _, hptr⟩
  exact wf (cs.length - ptr) ptr acc rfl hptr h

private theorem scanIPv4InIPv6Octet_rec_eq (s : String) (acc : Option Nat) (ptr : Nat)
    (hnonempty : acc = none → ∃ ch, s.toList[ptr]? = some ch ∧ isASCIIDigit ch = true)
    (hptr : ptr ≤ s.toList.length)
    (st : Bikeshed2Lean.ParseState ValidationError) :
    ((ipv6Parser.loop.innerLoop2.nestedLoop s acc (ptr : Int)).run).run st =
      match scanIPv4InIPv6Octet s.toList ptr acc with
      | (some (v, nextPtr), _) => (.ok (some v, (nextPtr : Int)), st)
      | (none, some e) => (.error (), { st with errors := st.errors ++ [e] })
      | (none, none) => (.error (), st) := by
  have wf : ∀ k (acc : Option Nat) (ptr : Nat),
      k = s.toList.length - ptr →
      (acc = none → ∃ ch, s.toList[ptr]? = some ch ∧ isASCIIDigit ch = true) →
      ptr ≤ s.toList.length →
      ((ipv6Parser.loop.innerLoop2.nestedLoop s acc (ptr : Int)).run).run st =
        match scanIPv4InIPv6Octet s.toList ptr acc with
        | (some (v, nextPtr), _) => (.ok (some v, (nextPtr : Int)), st)
        | (none, some e) => (.error (), { st with errors := st.errors ++ [e] })
        | (none, none) => (.error (), st) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro acc ptr hk hnonempty hptr
        rw [ipv6Parser.loop.innerLoop2.nestedLoop]
        unfold scanIPv4InIPv6Octet
        by_cases hp : ptr < s.toList.length
        · have hpInt : (0 : Int) ≤ (ptr : Int) ∧ (ptr : Int) < (s.toList.length : Int) := by omega
          have hget : s.toList[ptr]? = some s.toList[ptr] := List.getElem?_eq_getElem hp
          simp only [hp, hpInt, ↓reduceDIte, parseM_run_dite, int_ptr_get?, hget, Option.getD_some,
            Bikeshed2Lean.isIdentical]
          by_cases hd : isASCIIDigit s.toList[ptr] = true
          · simp only [hd, ↓reduceIte, ↓reduceDIte, parseM_run_bind,
              parseM_run_pure, parseM_run_recordError, parseM_run_fail]
            cases acc with
            | none =>
                have hle9 := decDigitVal_le_9_sb s.toList[ptr]
                have hng : ¬(decDigitVal s.toList[ptr] > 255) := by omega
                simp only [Option.isNone_none, ↓reduceDIte, Option.getD_some, hng]
                have hadd : ((ptr : Int) + (1 : Int)) = ((ptr + 1 : Nat) : Int) := by omega
                rw [hadd]
                exact ih (s.toList.length - (ptr + 1)) (by omega)
                  (some (decDigitVal s.toList[ptr])) (ptr + 1) rfl (fun h => by cases h) (by omega)
            | some a =>
                simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceDIte]
                by_cases hz : a = 0
                · subst hz
                  simp only [beq_self_eq_true, ↓reduceDIte, ↓reduceIte, and_self]
                · have hzf : (some a == some 0) = false := by simp [hz]
                  have hzbf : (a == 0) = false := beq_false_of_ne_sb hz
                  simp only [hzf, hzbf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Option.getD_some]
                  by_cases hgt : a * 10 + decDigitVal s.toList[ptr] > 255
                  · simp only [hgt, ↓reduceDIte, ↓reduceIte, and_self,
                      parseM_run_bind, parseM_run_recordError, parseM_run_fail]
                  · simp only [hgt, ↓reduceDIte, ↓reduceIte]
                    have hadd : ((ptr : Int) + (1 : Int)) = ((ptr + 1 : Nat) : Int) := by omega
                    rw [hadd]
                    exact ih (s.toList.length - (ptr + 1)) (by omega)
                      (some (a * 10 + decDigitVal s.toList[ptr])) (ptr + 1) rfl (fun h => by cases h) (by omega)
          · have hdf : isASCIIDigit s.toList[ptr] = false := Bool.eq_false_iff.mpr hd
            simp only [hdf, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, parseM_run_pure]
            cases acc with
            | none =>
                rcases hnonempty rfl with ⟨ch, hch, hdig⟩
                rw [hget] at hch; cases hch; rw [hdig] at hdf; cases hdf
            | some a => rfl
        · have hpInt : ¬((0 : Int) ≤ (ptr : Int) ∧ (ptr : Int) < (s.toList.length : Int)) := by omega
          simp only [hp, hpInt, ↓reduceDIte, parseM_run_pure]
          cases acc with
          | none =>
              have hnone : s.toList[ptr]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hp)
              rcases hnonempty rfl with ⟨ch, hch, _⟩
              rw [hnone] at hch; cases hch
          | some a => rfl
  exact wf (s.toList.length - ptr) acc ptr rfl hnonempty hptr

private theorem scanIPv4InIPv6Octet_some_no_err (cs : List Char) (p : Nat) (acc : Option Nat)
    {v nextPtr : Nat} {e : ValidationError}
    (h : scanIPv4InIPv6Octet cs p acc = (some (v, nextPtr), some e)) : False := by
  have hgen : ∀ k (p : Nat) (acc : Option Nat), k = cs.length - p →
      scanIPv4InIPv6Octet cs p acc = (some (v, nextPtr), some e) → False := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
        intro p acc hk h2
        unfold scanIPv4InIPv6Octet at h2
        by_cases hp : p < cs.length
        · simp only [hp, ↓reduceDIte] at h2
          by_cases hd : isASCIIDigit cs[p] = true
          · simp only [hd, ↓reduceIte] at h2
            cases acc with
            | none => exact ih _ (by omega) _ _ rfl h2
            | some a =>
                dsimp only at h2
                by_cases hz : a == 0
                · simp [hz] at h2
                · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h2
                  by_cases hgt : a * 10 + decDigitVal cs[p] > 255
                  · simp [hgt] at h2
                  · simp only [hgt, ↓reduceIte] at h2
                    exact ih _ (by omega) _ _ rfl h2
          · have hdf : isASCIIDigit cs[p] = false := Bool.eq_false_iff.mpr hd
            simp only [hdf, Bool.false_eq_true, ↓reduceIte] at h2
            cases acc <;> simp at h2
        · simp only [hp, ↓reduceDIte] at h2
          cases acc <;> simp at h2
  exact hgen (cs.length - p) p acc rfl h

private theorem ipv4InIPv6Loop_rec_eq (s : String)
    (sub : { _t : Option Nat × Nat × Int // _t.2.1 ≤ 8 }) (a b : Nat) (c : Int)
    (addr : List UInt16) (numbersSeen pieceIndex ptr : Nat)
    (hptr : ptr ≤ s.toList.length) (hbd : numbersSeen ≤ 4)
    (st : Bikeshed2Lean.ParseState ValidationError) :
    (let (res, st') :=
      (((do
          let (address_64, numbersSeen_65, pieceIndex_66, _) ←
            ipv6Parser.loop.innerLoop2 s sub a b c addr numbersSeen pieceIndex (ptr : Int) hbd
          if _h_if_68 : (!(Bikeshed2Lean.isIdentical numbersSeen_65 4)) then do
            Bikeshed2Lean.MonadParse.recordError ValidationError.ipv4InIPv6TooFewParts
            Bikeshed2Lean.MonadParse.fail
          else
            pure (address_64, pieceIndex_66)) : Bikeshed2Lean.ParseM ValidationError (List UInt16 × Nat)).run).run st
     match res with
     | Except.error () => ((none, st'.errors) : Option (List UInt16 × Nat) × List ValidationError)
     | Except.ok v => (some v, st'.errors)) =
      ipv4InIPv6Loop s.toList ptr addr pieceIndex numbersSeen st.errors := by
  have wf : ∀ k (addr : List UInt16) (numbersSeen pieceIndex ptr : Nat)
      (hbd : numbersSeen ≤ 4) (st : Bikeshed2Lean.ParseState ValidationError),
      k = s.toList.length - ptr → ptr ≤ s.toList.length →
      (let (res, st') :=
        (((do
            let (address_64, numbersSeen_65, pieceIndex_66, _) ←
              ipv6Parser.loop.innerLoop2 s sub a b c addr numbersSeen pieceIndex (ptr : Int) hbd
            if _h_if_68 : (!(Bikeshed2Lean.isIdentical numbersSeen_65 4)) then do
              Bikeshed2Lean.MonadParse.recordError ValidationError.ipv4InIPv6TooFewParts
              Bikeshed2Lean.MonadParse.fail
            else
              pure (address_64, pieceIndex_66)) : Bikeshed2Lean.ParseM ValidationError (List UInt16 × Nat)).run).run st
       match res with
       | Except.error () => ((none, st'.errors) : Option (List UInt16 × Nat) × List ValidationError)
       | Except.ok v => (some v, st'.errors)) =
        ipv4InIPv6Loop s.toList ptr addr pieceIndex numbersSeen st.errors := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro addr numbersSeen pieceIndex ptr hbd st hk hptr
        rw [ipv6Parser.loop.innerLoop2]
        unfold ipv4InIPv6Loop
        by_cases hp : ptr < s.toList.length
        · have hget : s.toList[ptr]? = some s.toList[ptr] := List.getElem?_eq_getElem hp
          simp only [hp, ↓reduceDIte, parseM_run_bind, parseM_run_dite, int_ptr_get?, hget,
            Option.isSome_some, parseM_run_pure, parseM_run_recordError, parseM_run_fail,
            Bikeshed2Lean.isIdentical]
          by_cases hcond : (numbersSeen == 0 || (s.toList[ptr] == '.' && numbersSeen < 4)) = true
          · simp only [hcond, ↓reduceIte]
            have hns_lt : numbersSeen < 4 := by
              cases numbersSeen with
              | zero => omega
              | succ m =>
                  have hne0 : (m + 1 == 0) = false := beq_false_of_ne_sb (Nat.add_one_ne_zero m)
                  simp only [hne0, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hcond
                  exact hcond.2
            cases numbersSeen with
            | zero =>
                have hzero : ¬ (0 > 0) := by omega
                simp only [hzero, ↓reduceDIte, ↓reduceIte]
                by_cases hdig : isASCIIDigit s.toList[ptr] = true
                · simp only [hdig, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
                  have hne_dig : (none : Option Nat) = none → ∃ ch, s.toList[ptr]? = some ch ∧ isASCIIDigit ch = true :=
                    fun _ => ⟨s.toList[ptr], hget, hdig⟩
                  rw [scanIPv4InIPv6Octet_rec_eq s none ptr hne_dig hptr st]
                  cases hres : scanIPv4InIPv6Octet s.toList ptr none with
                  | mk opt err? =>
                      dsimp only
                      cases opt with
                      | none =>
                          cases err? with
                          | none => simp
                          | some e => simp
                      | some vp =>
                          rcases vp with ⟨v, nextPtr⟩
                          cases err? with
                          | some e => exact False.elim (scanIPv4InIPv6Octet_some_no_err s.toList ptr none hres)
                          | none =>
                              have hbd2 := scanIPv4InIPv6Octet_bounds_sb s.toList ptr none hptr hres
                              have hlt1 := hbd2.1 rfl
                              have hlt_np : ptr < nextPtr ∧ nextPtr ≤ s.toList.length := ⟨by omega, hbd2.2.2⟩
                              simp only [hlt_np, and_self, ↓reduceDIte, Option.getD_some, list_getElem!_uint16]
                              have h24f : ((0 + 1 == 2) || (0 + 1 == 4)) = false := rfl
                              simp only [h24f, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                              have hih := ih (s.toList.length - nextPtr) (by omega)
                                (addr.set pieceIndex (UInt16.ofNat ((addr[pieceIndex]?.getD 0).toNat * 0x100 + v)))
                                (0 + 1) pieceIndex nextPtr (by omega) st rfl hlt_np.2
                              simp only [parseM_run_bind, parseM_run_dite, parseM_run_recordError,
                                parseM_run_fail, parseM_run_pure] at hih
                              rw [← hih]
                · have hdigf : isASCIIDigit s.toList[ptr] = false := Bool.eq_false_iff.mpr hdig
                  simp only [hdigf, Bool.not_false, ↓reduceDIte]
                  unfold scanIPv4InIPv6Octet
                  simp [hp, hdigf]
            | succ m =>
                have hne0 : (m + 1 == 0) = false := beq_false_of_ne_sb (Nat.add_one_ne_zero m)
                have hdot : (some s.toList[ptr] == some '.' && decide (m + 1 < 4)) = true := by
                  simp only [hne0, Bool.false_or, Bool.and_eq_true,
                    beq_iff_eq, Option.some.injEq, decide_eq_true_eq] at hcond ⊢
                  exact hcond
                have hpos : m + 1 > 0 := Nat.add_one_pos m
                have hadd : ((ptr : Int) + (1 : Int)) = ((ptr + 1 : Nat) : Int) := by omega
                have hoct_le : ptr + 1 ≤ s.toList.length := by omega
                simp only [hpos, ↓reduceDIte, ↓reduceIte, hdot, hadd, int_ptr_get?]
                cases hco : s.toList[ptr + 1]? with
                | none =>
                    have hoct_ge_len : ¬ ptr + 1 < s.toList.length := by
                      intro hlt; rw [List.getElem?_eq_getElem hlt] at hco; cases hco
                    dsimp only
                    simp only [Bool.not_false, ↓reduceDIte]
                    unfold scanIPv4InIPv6Octet
                    simp [hoct_ge_len]
                | some ch =>
                    dsimp only
                    by_cases hdig : Infra.isASCIIDigit ch = true
                    · simp only [hdig, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
                      have hne_dig : (none : Option Nat) = none → ∃ ch', s.toList[ptr + 1]? = some ch' ∧ isASCIIDigit ch' = true :=
                        fun _ => ⟨ch, hco, hdig⟩
                      rw [scanIPv4InIPv6Octet_rec_eq s none (ptr + 1) hne_dig hoct_le st]
                      cases hres : scanIPv4InIPv6Octet s.toList (ptr + 1) none with
                      | mk opt err? =>
                          dsimp only
                          cases opt with
                          | none =>
                              cases err? with
                              | none => simp
                              | some e => simp
                          | some vp =>
                              rcases vp with ⟨v, nextPtr⟩
                              cases err? with
                              | some e => exact False.elim (scanIPv4InIPv6Octet_some_no_err s.toList (ptr + 1) none hres)
                              | none =>
                                  have hbd2 := scanIPv4InIPv6Octet_bounds_sb s.toList (ptr + 1) none hoct_le hres
                                  have hlt1 := hbd2.1 rfl
                                  have hlt_np : ptr < nextPtr ∧ nextPtr ≤ s.toList.length := ⟨by omega, hbd2.2.2⟩
                                  simp only [hlt_np, and_self, ↓reduceDIte, Option.getD_some, list_getElem!_uint16]
                                  by_cases h24 : (m + 1 + 1 == 2 || m + 1 + 1 == 4) = true
                                  · simp only [h24, ↓reduceDIte, ↓reduceIte]
                                    have hih := ih (s.toList.length - nextPtr) (by omega)
                                      (addr.set pieceIndex (UInt16.ofNat ((addr[pieceIndex]?.getD 0).toNat * 0x100 + v)))
                                      (m + 1 + 1) (pieceIndex + 1) nextPtr (by omega) st rfl hlt_np.2
                                    simp only [parseM_run_bind, parseM_run_dite, parseM_run_recordError,
                                parseM_run_fail, parseM_run_pure] at hih
                                    rw [← hih]
                                  · simp only [h24, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                                    have hih := ih (s.toList.length - nextPtr) (by omega)
                                      (addr.set pieceIndex (UInt16.ofNat ((addr[pieceIndex]?.getD 0).toNat * 0x100 + v)))
                                      (m + 1 + 1) pieceIndex nextPtr (by omega) st rfl hlt_np.2
                                    simp only [parseM_run_bind, parseM_run_dite, parseM_run_recordError,
                                parseM_run_fail, parseM_run_pure] at hih
                                    rw [← hih]
                    · have hdigf : Infra.isASCIIDigit ch = false := Bool.eq_false_iff.mpr hdig
                      simp only [hdigf, Bool.not_false, ↓reduceDIte]
                      have hoct_lt : ptr + 1 < s.toList.length :=
                        Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hco; cases hco)
                      have hch : s.toList[ptr + 1] = ch := by
                        rw [List.getElem?_eq_getElem hoct_lt] at hco; injection hco
                      unfold scanIPv4InIPv6Octet
                      simp [hoct_lt, hch, isASCIIDigit, hdigf]
          · have hcondf : (numbersSeen == 0 || (s.toList[ptr] == '.' && numbersSeen < 4)) = false :=
              Bool.eq_false_iff.mpr hcond
            simp only [hcondf, Bool.false_eq_true, ↓reduceIte]
            have hgt0 : numbersSeen > 0 := by
              cases numbersSeen with
              | zero => simp at hcondf
              | succ m => exact Nat.succ_pos m
            have hif_f : (some s.toList[ptr] == some '.' && decide (numbersSeen < 4)) = false := by
              simpa using (Bool.or_eq_false_iff.mp hcondf).2
            simp only [hgt0, ↓reduceDIte, hif_f, Bool.false_eq_true]
        · have hnone : s.toList[ptr]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hp)
          simp only [hp, ↓reduceDIte, parseM_run_bind, int_ptr_get?, hnone,
            Option.isSome_none, Bool.false_eq_true, parseM_run_pure, Bikeshed2Lean.isIdentical]
          by_cases hns4 : (numbersSeen == 4) = true
          · simp only [hns4, Bool.not_true, bne, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
              parseM_run_pure]
          · have hns4f : (numbersSeen == 4) = false := Bool.eq_false_iff.mpr hns4
            simp only [hns4f, Bool.not_false, bne, ↓reduceDIte, ↓reduceIte,
              parseM_run_bind, parseM_run_recordError, parseM_run_fail]
  exact wf (s.toList.length - ptr) addr numbersSeen pieceIndex ptr hbd st rfl hptr

private theorem ipv6CompressSwap_rec_eq (cIdx : Nat) (addr : List UInt16) (pieceIndex swaps : Nat)
    (st : Bikeshed2Lean.ParseState ValidationError) :
    ∃ p' s',
      ((ipv6Parser.loop2 (some cIdx) addr pieceIndex swaps).run).run st =
        (.ok (ipv6CompressSwapLoop addr cIdx pieceIndex swaps, p', s'), st) := by
  induction swaps generalizing addr pieceIndex with
  | zero =>
      rw [ipv6Parser.loop2]
      unfold ipv6CompressSwapLoop
      refine ⟨pieceIndex, 0, ?_⟩
      simp
  | succ k ih =>
      rw [ipv6Parser.loop2]
      unfold ipv6CompressSwapLoop
      by_cases hpi : pieceIndex = 0
      · subst hpi; refine ⟨0, k + 1, ?_⟩; simp
      · have hpi_ne : (pieceIndex == 0) = false := beq_false_of_ne_sb hpi
        have hsw_pos : decide (k + 1 > 0) = true := decide_eq_true (Nat.succ_pos k)
        simp only [Bikeshed2Lean.isIdentical, hpi_ne, Bool.not_false, hsw_pos, Bool.and_self,
          ↓reduceDIte, Option.getD_some, Bikeshed2Lean.swapAt,
          show cIdx + (k + 1) - 1 = cIdx + k by omega, Nat.add_sub_cancel]
        exact ih _ (pieceIndex - 1)

private theorem ipv6Loop_rec_eq (s : String)
    (sub : { _t : Option Nat × Nat × Int // _t.2.1 ≤ 8 }) (a : Nat)
    (ptr : Nat) (addr : List UInt16) (pieceIndex : Nat) (compress : Option Nat)
    (hptr : ptr ≤ s.toList.length) (hbd : pieceIndex ≤ 8)
    (st : Bikeshed2Lean.ParseState ValidationError) :
    (let (res, st') := ((ipv6Parser.loop s sub a addr compress pieceIndex (ptr : Int) hbd).run).run st
     match res with
     | .error () => ((none, st'.errors) : Option (List UInt16 × Nat × Option Nat) × List ValidationError)
     | .ok (addr1, comp1, pi1, _) => (some (addr1, pi1, comp1), st'.errors)) =
      ipv6Loop s.toList ptr addr pieceIndex compress st.errors := by
  have wf : ∀ k (ptr : Nat) (addr : List UInt16) (pieceIndex : Nat) (compress : Option Nat)
      (hbd : pieceIndex ≤ 8) (st : Bikeshed2Lean.ParseState ValidationError),
      k = s.toList.length - ptr → ptr ≤ s.toList.length →
      (let (res, st') := ((ipv6Parser.loop s sub a addr compress pieceIndex (ptr : Int) hbd).run).run st
       match res with
       | .error () => ((none, st'.errors) : Option (List UInt16 × Nat × Option Nat) × List ValidationError)
       | .ok (addr1, comp1, pi1, _) => (some (addr1, pi1, comp1), st'.errors)) =
        ipv6Loop s.toList ptr addr pieceIndex compress st.errors := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro ptr addr pieceIndex compress hbd st hk hptr
        rw [ipv6Parser.loop]
        unfold ipv6Loop
        by_cases hp : ptr < s.toList.length
        · have hget : s.toList[ptr]? = some s.toList[ptr] := List.getElem?_eq_getElem hp
          simp only [hp, ↓reduceDIte, parseM_run_dite, int_ptr_get?, hget, Option.isSome_some,
            Bikeshed2Lean.isIdentical]
          by_cases h8 : pieceIndex = 8
          · subst h8
            simp only [beq_self_eq_true, ↓reduceDIte, ↓reduceIte,
              parseM_run_bind, parseM_run_recordError, parseM_run_fail]
          · have h8f : (pieceIndex == 8) = false := beq_false_of_ne_sb h8
            simp only [h8f, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            by_cases hcol : s.toList[ptr] = ':'
            · simp only [hcol, beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
              cases compress with
              | some ci =>
                  simp only [Option.isSome_some, ↓reduceDIte, ↓reduceIte,
                    parseM_run_bind, parseM_run_recordError, parseM_run_fail]
              | none =>
                  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                  have hadd : ((ptr : Int) + (1 : Int)) = ((ptr + 1 : Nat) : Int) := by omega
                  rw [hadd]
                  exact ih (s.toList.length - (ptr + 1)) (by omega)
                    (ptr + 1) addr (pieceIndex + 1) (some (pieceIndex + 1)) (by omega) st rfl (by omega)
            · have hcolf : (s.toList[ptr] == ':') = false := beq_false_of_ne_sb hcol
              have hcolopt : (some s.toList[ptr] == some ':') = false := by simp [hcol]
              simp only [hcolf, hcolopt, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, parseM_run_bind]
              rw [scanHex4_rec_eq s 0 ptr 0 (by omega) hptr st]
              have hhb := scanHex4Aux_props s.toList ptr 0 0 (by omega) hptr
              generalize hr_def : scanHex4Aux s.toList ptr 0 0 = r at hhb ⊢
              rcases r with ⟨val, len, ptr2⟩
              dsimp only at hhb ⊢
              have hptr2_le : ptr2 ≤ s.toList.length := hhb.2.1
              have hptr_eq : ptr + len = ptr2 := by omega
              simp only [int_ptr_get?, parseM_run_dite]
              by_cases hp2 : ptr2 < s.toList.length
              · have hget2 : s.toList[ptr2]? = some s.toList[ptr2] := List.getElem?_eq_getElem hp2
                simp only [hp2, ↓reduceDIte, hget2]
                by_cases hdot : s.toList[ptr2] = '.'
                · simp only [hdot, beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
                  by_cases hlen0 : len = 0
                  · subst hlen0
                    simp only [beq_self_eq_true, ↓reduceDIte, ↓reduceIte,
                      parseM_run_bind, parseM_run_recordError, parseM_run_fail]
                  · have hlen0f : (len == 0) = false := beq_false_of_ne_sb hlen0
                    simp only [hlen0f, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                    have hsub : ((ptr2 : Int) - (len : Int)) = ((ptr : Nat) : Int) := by omega
                    by_cases hgt6 : pieceIndex > 6
                    · simp only [hgt6, ↓reduceDIte, ↓reduceIte,
                        parseM_run_bind, parseM_run_recordError, parseM_run_fail]
                    · simp only [hgt6, ↓reduceDIte, ↓reduceIte, hsub]
                      have hv4 := ipv4InIPv6Loop_rec_eq s sub a pieceIndex (ptr2 : Int) addr 0 pieceIndex ptr hptr (by omega) st
                      simp only [parseM_run_bind] at hv4 ⊢
                      cases hres : ((ipv6Parser.loop.innerLoop2 s sub a pieceIndex (ptr2 : Int) addr 0 pieceIndex (ptr : Int) (by omega)).run).run st with
                      | mk r3 st3 =>
                          rw [hres] at hv4
                          cases r3 with
                          | error e =>
                              cases e
                              dsimp only at hv4 ⊢
                              rw [← hv4]
                          | ok tup =>
                              rcases tup with ⟨addr3, ns3, pi3, ptr3⟩
                              dsimp only at hv4 ⊢
                              by_cases hns4 : (ns3 == 4) = true
                              · simp only [Bikeshed2Lean.isIdentical, hns4, Bool.not_true,
                                  Bool.false_eq_true, ↓reduceDIte, parseM_run_pure] at hv4 ⊢
                                rw [← hv4]
                              · have hns4f : (ns3 == 4) = false := Bool.eq_false_iff.mpr hns4
                                simp only [Bikeshed2Lean.isIdentical, hns4f, Bool.not_false,
                                  ↓reduceDIte, parseM_run_bind, parseM_run_recordError,
                                  parseM_run_fail] at hv4 ⊢
                                rw [← hv4]
                · have hdotf : (s.toList[ptr2] == '.') = false := beq_false_of_ne_sb hdot
                  have hdotopt : (some s.toList[ptr2] == some '.') = false := by simp [hdot]
                  simp only [hdotf, hdotopt, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
                    parseM_run_bind]
                  by_cases hcol2 : s.toList[ptr2] = ':'
                  · simp only [hcol2, beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
                    have hadd2 : ((ptr2 : Int) + (1 : Int)) = ((ptr2 + 1 : Nat) : Int) := by omega
                    simp only [hadd2, int_ptr_get?]
                    by_cases heof2 : ptr2 + 1 ≥ s.toList.length
                    · have hnone2 : s.toList[ptr2 + 1]? = none := List.getElem?_eq_none heof2
                      simp only [heof2, ↓reduceDIte, hnone2, Option.isNone_none,
                        parseM_run_recordError, parseM_run_fail]
                    · have hlt21 : ptr2 + 1 < s.toList.length := by omega
                      have hget21 : s.toList[ptr2 + 1]? = some s.toList[ptr2 + 1] := List.getElem?_eq_getElem hlt21
                      have hlt_step : ptr < ptr2 + 1 := by omega
                      simp only [heof2, ↓reduceDIte, hget21, Option.isNone_some, Bool.false_eq_true,
                        hlt_step, parseM_run_pure]
                      by_cases hlead : (decide (len > 1) && decide (val < 16 ^ (len - 1))) = true
                      · have hleadp : (decide (len > 1) && decide (val < pow16 (len - 1))) = true := by
                          simpa [pow16_eq_sb] using hlead
                        simp only [hlead, hleadp, ↓reduceDIte, ↓reduceIte]
                        exact ih (s.toList.length - (ptr2 + 1)) (by omega)
                          (ptr2 + 1) (addr.set pieceIndex (UInt16.ofNat val))
                          (pieceIndex + 1) compress (by omega)
                          { st with errors := st.errors ++ [.ipv6PieceLeadingZero] } rfl (by omega)
                      · have hleadp : (decide (len > 1) && decide (val < pow16 (len - 1))) = false := by
                          rw [pow16_eq_sb]; exact Bool.eq_false_iff.mpr hlead
                        simp only [hlead, hleadp, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                        exact ih (s.toList.length - (ptr2 + 1)) (by omega)
                          (ptr2 + 1) (addr.set pieceIndex (UInt16.ofNat val))
                          (pieceIndex + 1) compress (by omega) st rfl (by omega)
                  · have hcol2f : (s.toList[ptr2] == ':') = false := beq_false_of_ne_sb hcol2
                    have hcol2opt : (some s.toList[ptr2] == some ':') = false := by simp [hcol2]
                    simp only [hcol2f, hcol2opt, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
                      Option.isSome_some, parseM_run_recordError, parseM_run_fail]
              · have hnone2 : s.toList[ptr2]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hp2)
                have hptr2_eq : ptr2 = s.toList.length := by omega
                have hlt_step : ptr < ptr2 := by omega
                have hnf : ((none : Option Char) == some '.') = false := rfl
                have hnc : ((none : Option Char) == some ':') = false := rfl
                simp only [hp2, hnone2, hnf, hnc, Bool.false_eq_true, ↓reduceDIte, hlt_step,
                  hptr2_le, and_self, parseM_run_bind, Option.isSome_none, parseM_run_pure]
                by_cases hlead : (decide (len > 1) && decide (val < 16 ^ (len - 1))) = true
                · have hleadp : (decide (len > 1) && decide (val < pow16 (len - 1))) = true := by
                    simpa [pow16_eq_sb] using hlead
                  simp only [hlead, hleadp, ↓reduceDIte, ↓reduceIte]
                  exact ih (s.toList.length - ptr2) (by omega)
                    ptr2 (addr.set pieceIndex (UInt16.ofNat val))
                    (pieceIndex + 1) compress (by omega)
                    { st with errors := st.errors ++ [.ipv6PieceLeadingZero] } rfl hptr2_le
                · have hleadp : (decide (len > 1) && decide (val < pow16 (len - 1))) = false := by
                    rw [pow16_eq_sb]; exact Bool.eq_false_iff.mpr hlead
                  simp only [hlead, hleadp, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                  exact ih (s.toList.length - ptr2) (by omega)
                    ptr2 (addr.set pieceIndex (UInt16.ofNat val))
                    (pieceIndex + 1) compress (by omega) st rfl hptr2_le
        · have hnone : s.toList[ptr]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hp)
          simp only [hp, ↓reduceDIte, int_ptr_get?, hnone, Option.isSome_none,
            Bool.false_eq_true, parseM_run_pure]
  exact wf (s.toList.length - ptr) ptr addr pieceIndex compress hbd st rfl hptr

private theorem ipv6Parser_sub (s : String)
    (sub : { _t : Option Nat × Nat × Int // _t.2.1 ≤ 8 }) (a : Nat)
    (ptr0 pi0 : Nat) (comp0 : Option Nat)
    (hptr0 : ptr0 ≤ s.toList.length) (hbd : pi0 ≤ 8)
    (st : Bikeshed2Lean.ParseState ValidationError) (herr : st.errors = []) :
    (let (res, st') :=
      (((do
          let (address_77, compress_78, pieceIndex_79, _) ←
            ipv6Parser.loop s sub a (List.replicate 8 0) comp0 pi0 (ptr0 : Int) hbd
          let (address_92, _) ←
            if compress_78.isSome then do
              let swaps := pieceIndex_79 - compress_78.getD 0
              let (address_89, pieceIndex_90, _) ←
                ipv6Parser.loop2 compress_78 address_77 7 swaps
              pure (address_89, pieceIndex_90)
            else do
              if compress_78.isNone && !(Bikeshed2Lean.isIdentical pieceIndex_79 8) then do
                Bikeshed2Lean.MonadParse.recordError ValidationError.ipv6TooFewPieces
                Bikeshed2Lean.MonadParse.fail
              else
                pure (address_77, pieceIndex_79)
          pure address_92) : Bikeshed2Lean.ParseM ValidationError (List UInt16)).run).run st
     match res with
     | Except.ok v => ({ value := some v, errors := st'.errors } : ParseOutcome (List UInt16))
     | Except.error () => { value := none, errors := st'.errors }) =
      (let (loopRes, errs1) := ipv6Loop s.toList ptr0 (List.replicate 8 0) pi0 comp0 []
       match loopRes with
       | none => { value := none, errors := errs1 }
       | some (addr1, pi1, comp1) =>
           match comp1 with
           | some cIdx => { value := some (ipv6CompressSwapLoop addr1 cIdx 7 (pi1 - cIdx)), errors := errs1 }
           | none =>
               if pi1 != 8 then { value := none, errors := errs1 ++ [ValidationError.ipv6TooFewPieces] }
               else { value := some addr1, errors := errs1 }) := by
  have hloop := ipv6Loop_rec_eq s sub a ptr0 (List.replicate 8 0) pi0 comp0 hptr0 hbd st
  rw [herr] at hloop
  simp only [parseM_run_bind]
  cases hres : ((ipv6Parser.loop s sub a (List.replicate 8 0) comp0 pi0 (ptr0 : Int) hbd).run).run st with
  | mk r1 st1 =>
      rw [hres] at hloop
      cases r1 with
      | error e =>
          cases e
          dsimp only at hloop ⊢
          rw [← hloop]
      | ok tup =>
          rcases tup with ⟨addr1, comp1, pi1, ptr1⟩
          dsimp only at hloop ⊢
          rw [← hloop]
          cases comp1 with
          | some cIdx =>
              simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, parseM_run_bind]
              rcases ipv6CompressSwap_rec_eq cIdx addr1 7 (pi1 - cIdx) st1 with ⟨p', s', hsw⟩
              rw [hsw]
              simp
          | none =>
              simp only [Option.isSome_none, Option.isNone_none, Bool.false_eq_true, Bool.true_and,
                ↓reduceIte, Bikeshed2Lean.isIdentical]
              by_cases hpi8 : pi1 = 8
              · simp [hpi8]
              · simp [hpi8, parseM_run_bind, parseM_run_recordError, parseM_run_fail, id_map_eq, Except.map]

private theorem ipv6ParserClean_eq_ite (s : String) :
    ipv6ParserClean s =
      if (s.toList[0]? == some ':') = true then
        if !((s.toList.drop 1).head? == some ':') = true then
          { value := none, errors := [.ipv6InvalidCompression] }
        else
          let (loopRes, errs1) := ipv6Loop s.toList 2 (List.replicate 8 0) 1 (some 1) []
          match loopRes with
          | none => { value := none, errors := errs1 }
          | some (addr1, pi1, comp1) =>
              match comp1 with
              | some cIdx => { value := some (ipv6CompressSwapLoop addr1 cIdx 7 (pi1 - cIdx)), errors := errs1 }
              | none =>
                  if pi1 != 8 then { value := none, errors := errs1 ++ [.ipv6TooFewPieces] }
                  else { value := some addr1, errors := errs1 }
      else
        let (loopRes, errs1) := ipv6Loop s.toList 0 (List.replicate 8 0) 0 none []
        match loopRes with
        | none => { value := none, errors := errs1 }
        | some (addr1, pi1, comp1) =>
            match comp1 with
            | some cIdx => { value := some (ipv6CompressSwapLoop addr1 cIdx 7 (pi1 - cIdx)), errors := errs1 }
            | none =>
                if pi1 != 8 then { value := none, errors := errs1 ++ [.ipv6TooFewPieces] }
                else { value := some addr1, errors := errs1 } := by
  unfold ipv6ParserClean
  cases hcs : s.toList with
  | nil => rfl
  | cons c rest =>
      cases rest with
      | nil =>
          by_cases hc : c = ':'
          · subst hc; rfl
          · simp [hc]; rfl
      | cons c2 r2 =>
          by_cases hc : c = ':'
          · subst hc
            by_cases hc2 : c2 = ':'
            · subst hc2; rfl
            · simp [hc2]
          · simp [hc]; rfl

theorem ipv6Parser_eq_clean (s : String) :
    ipv6Parser s = ipv6ParserClean s := by
  rw [ipv6ParserClean_eq_ite]
  unfold ipv6Parser Bikeshed2Lean.runParseM
  dsimp only
  have hz0 : ¬ ((0 : Int) < 0) := by omega
  simp only [hz0, ↓reduceIte, Int.toNat_zero, Nat.zero_add, Bikeshed2Lean.isIdentical]
  by_cases h0 : (s.toList[0]? == some ':') = true
  · simp only [h0, ↓reduceIte]
    by_cases h1 : ((s.toList.drop 1).head? == some ':') = true
    · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
        parseM_run_bind, parseM_run_pure]
      have hlen : 2 ≤ s.toList.length := by
        cases hcs : s.toList with
        | nil => simp [hcs] at h0
        | cons _ r =>
            cases r with
            | nil => simp [hcs] at h1
            | cons _ _ => simp
      have hsub := ipv6Parser_sub s ⟨(some 1, 1, (2 : Int)), by decide⟩ 1 2 1 (some 1) hlen (by omega)
        { input := s.toList, pointer := 0, errors := [] } rfl
      have h02 : ((0 : Int) + (2 : Int)) = ((2 : Nat) : Int) := rfl
      have h2eq : (2 : Int) = ((2 : Nat) : Int) := rfl
      simp only [h02, ← h2eq]
      simp only [parseM_run_bind, ← h2eq, Bikeshed2Lean.isIdentical] at hsub
      rw [← hsub]
      cases ((ipv6Parser.loop s ⟨(some 1, 1, (2 : Int)), by decide⟩ 1 (List.replicate 8 0) (some 1) 1 (2 : Int) (by omega)).run).run { input := s.toList } with
      | mk r st1 =>
          cases r with
          | error e => cases e; rfl
          | ok a =>
              dsimp only
              by_cases hs : a.2.1.isSome = true
              · simp [hs, id_map_eq]
                cases StateT.run (ExceptT.run (ipv6Parser.loop2 a.2.fst a.fst 7 (a.2.2.fst - a.2.fst.getD 0))) st1 with
                | mk r2 st2 => cases r2 <;> rfl
              · by_cases hn : (a.2.1.isNone && !(a.2.2.1 == 8)) = true <;> simp [hs, hn, id_map_eq, Except.map]
    · have h1f : ((s.toList.drop 1).head? == some ':') = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, decide_false, Bool.not_false, ↓reduceDIte, ↓reduceIte,
        parseM_run_bind, parseM_run_recordError, parseM_run_fail, List.nil_append]
  · have h0f : (s.toList[0]? == some ':') = false := Bool.eq_false_iff.mpr h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte, parseM_run_bind, parseM_run_pure]
    have hsub := ipv6Parser_sub s ⟨(none, 0, (0 : Int)), by decide⟩ 0 0 0 none (Nat.zero_le _) (by omega)
      { input := s.toList, pointer := 0, errors := [] } rfl
    have h0eq : (0 : Int) = ((0 : Nat) : Int) := rfl
    simp only [parseM_run_bind, ← h0eq, Bikeshed2Lean.isIdentical] at hsub
    rw [← hsub]
    cases ((ipv6Parser.loop s ⟨(none, 0, (0 : Int)), by decide⟩ 0 (List.replicate 8 0) none 0 (0 : Int) (by omega)).run).run { input := s.toList } with
    | mk r st1 =>
        cases r with
        | error e => cases e; rfl
        | ok a =>
            dsimp only
            by_cases hs : a.2.1.isSome = true
            · simp [hs, id_map_eq]
              cases StateT.run (ExceptT.run (ipv6Parser.loop2 a.2.fst a.fst 7 (a.2.2.fst - a.2.fst.getD 0))) st1 with
              | mk r2 st2 => cases r2 <;> rfl
            · by_cases hn : (a.2.1.isNone && !(a.2.2.1 == 8)) = true <;> simp [hs, hn, id_map_eq, Except.map]

/-! ## Section 5: Compiled Grammar `Prop` ↔ `GrammarModel` Derivation Equivalences -/

private theorem hexDigitVal_eq_decDigitVal_sb {c : Char} (h : isASCIIDigit c = true) :
    hexDigitVal c = decDigitVal c := by
  simp only [isASCIIDigit, Infra.isASCIIDigit, Bikeshed2Lean.CharLike.toNat_char,
    Bool.and_eq_true, decide_eq_true_eq] at h
  unfold hexDigitVal Bikeshed2Lean.hexDigitVal decDigitVal Bikeshed2Lean.decDigitVal
  simp only [Bool.and_eq_true, decide_eq_true_eq, h.1, h.2, and_self, ↓reduceIte]

private theorem parseRadixNatList_10_eq (cs : List Char) (_h : cs.all isASCIIDigit = true) :
    parseRadixNatList 10 cs = parseDecNatList cs := by
  rfl

private theorem parseRadixNatList_16_eq (cs : List Char) :
    parseRadixNatList 16 cs = parseHexNatList cs := rfl

private theorem isRadixDigit_10_eq (c : Char) :
    isRadixDigit 10 c = isASCIIDigit c := by
  unfold isRadixDigit Bikeshed2Lean.isRadixDigit isASCIIDigit Infra.isASCIIDigit
  by_cases h1 : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39
  · simp [h1.1, h1.2]; omega
  · by_cases h2 : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46
    · simp only [h1, h2.1, h2.2, Bool.and_eq_true, decide_eq_true_eq, and_self, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr; simp; omega
    · by_cases h3 : 0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66
      · simp only [h1, h2, h3.1, h3.2, Bool.and_eq_true, decide_eq_true_eq, and_self, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr; simp; omega
      · simp [h1, h2, h3]; omega

private theorem hexDigitVal_lt_16_sb (c : Char) : hexDigitVal c < 16 := by
  unfold hexDigitVal Bikeshed2Lean.hexDigitVal
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem isRadixDigit_16_eq (c : Char) :
    isRadixDigit 16 c = isASCIIHexDigit c := by
  unfold isRadixDigit Bikeshed2Lean.isRadixDigit isASCIIHexDigit Infra.isASCIIHexDigit
    Infra.isASCIIUpperHexDigit Infra.isASCIILowerHexDigit Infra.isASCIIDigit
  by_cases h1 : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39
  · simp [h1.1, h1.2]; omega
  · by_cases h2 : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46
    · simp [h1, h2.1, h2.2]; omega
    · by_cases h3 : 0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66
      · simp [h1, h2, h3.1, h3.2]; omega
      · simp [h1, h2, h3]; omega

private theorem parseHexNatList_foldl_lt (cs : List Char) (acc : Nat) :
    cs.foldl (fun a c => a * 16 + hexDigitVal c) acc < (acc + 1) * 16 ^ cs.length := by
  induction cs generalizing acc with
  | nil => simp
  | cons c rest ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.pow_succ']
      have h1 : hexDigitVal c < 16 := hexDigitVal_lt_16_sb c
      have h2 := ih (acc * 16 + hexDigitVal c)
      have h3 : (acc * 16 + hexDigitVal c + 1) ≤ (acc + 1) * 16 := by omega
      have h4 := Nat.mul_le_mul_right (16 ^ rest.length) h3
      calc
        rest.foldl (fun a c => a * 16 + hexDigitVal c) (acc * 16 + hexDigitVal c)
            < (acc * 16 + hexDigitVal c + 1) * 16 ^ rest.length := h2
        _ ≤ (acc + 1) * 16 * 16 ^ rest.length := h4
        _ = (acc + 1) * (16 * 16 ^ rest.length) := by rw [Nat.mul_assoc]

private theorem parseHexNatList_foldl_ge (cs : List Char) (acc : Nat) :
    acc * 16 ^ cs.length ≤ cs.foldl (fun a c => a * 16 + hexDigitVal c) acc := by
  induction cs generalizing acc with
  | nil => simp
  | cons c rest ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.pow_succ']
      have h1 : acc * 16 ≤ acc * 16 + hexDigitVal c := by omega
      have h2 := Nat.le_trans (Nat.mul_le_mul_right (16 ^ rest.length) h1) (ih (acc * 16 + hexDigitVal c))
      simpa [Nat.mul_assoc] using h2

private theorem hexDigitVal_pos_of_ne_zero_sb {c : Char} (h : isASCIIHexDigit c = true) (hne : c ≠ '0') :
    1 ≤ hexDigitVal c := by
  unfold hexDigitVal Bikeshed2Lean.hexDigitVal
  simp only [isASCIIHexDigit, Infra.isASCIIHexDigit, Infra.isASCIIUpperHexDigit,
    Infra.isASCIILowerHexDigit, Infra.isASCIIDigit, Bikeshed2Lean.CharLike.toNat_char,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hneNat : c.toNat ≠ 0x30 := fun heq => hne (Char.toNat_inj.mp (by rw [heq]; rfl))
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · simp only [h1, h2, and_self, ↓reduceIte]; omega
  · have hnd : ¬(0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) := by omega
    simp only [hnd, h1, h2, and_self, ↓reduceIte]; omega
  · simp only [h1, h2, and_self, ↓reduceIte]; omega
  · have hnd : ¬(0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) := by omega
    have hnu : ¬(0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46) := by omega
    simp only [hnd, hnu, h1, h2, and_self, ↓reduceIte]; omega

private theorem pow16_ge_65536 : ∀ n, 4 ≤ n → 65536 ≤ 16 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | n + 5, _ => by
      have ih := pow16_ge_65536 (n + 4) (by omega)
      have hpow : 16 ^ (n + 5) = 16 ^ (n + 4) * 16 := Nat.pow_succ 16 (n + 4)
      omega

theorem isShortestRadixInRange_10_255_iff (s : String) :
    isShortestRadixInRange 10 0 255 s = true ↔ isValidIPv4PartList s.toList = true := by
  unfold isShortestRadixInRange Bikeshed2Lean.isShortestRadixInRange isValidIPv4PartList
  dsimp only
  have hdig : s.toList.all (isRadixDigit 10) = s.toList.all isASCIIDigit := by
    have : isRadixDigit 10 = isASCIIDigit := funext isRadixDigit_10_eq
    rw [this]
  change (!s.toList.isEmpty && s.toList.all (isRadixDigit 10) &&
    (s.toList.length == 1 || s.toList.head? != some '0') &&
    decide (0 ≤ parseRadixNatList 10 s.toList) && decide (parseRadixNatList 10 s.toList ≤ 255)) = true ↔ _
  rw [hdig]
  by_cases hall : s.toList.all isASCIIDigit = true
  · simp [hall, parseRadixNatList, decide_eq_true_eq]
  · simp [hall]

theorem isShortestRadixInRange_16_65535_iff (s : String) :
    isShortestRadixInRange 16 0 65535 s = true ↔ isValidIPv6PieceList s.toList = true := by
  unfold isShortestRadixInRange Bikeshed2Lean.isShortestRadixInRange isValidIPv6PieceList
  dsimp only
  have hdig : s.toList.all (isRadixDigit 16) = s.toList.all isASCIIHexDigit := by
    have : isRadixDigit 16 = isASCIIHexDigit := funext isRadixDigit_16_eq
    rw [this]
  change (!s.toList.isEmpty && s.toList.all (isRadixDigit 16) &&
    (s.toList.length == 1 || s.toList.head? != some '0') &&
    decide (0 ≤ parseRadixNatList 16 s.toList) && decide (parseRadixNatList 16 s.toList ≤ 65535)) = true ↔ _
  rw [hdig, parseRadixNatList_16_eq]
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨⟨hne, hall⟩, hlead⟩, _⟩, hle⟩
    refine ⟨⟨⟨hne, ?_⟩, hall⟩, hlead⟩
    by_cases hgt : s.toList.length ≤ 4
    · exact hgt
    · exfalso
      have hge5 : 5 ≤ s.toList.length := by omega
      cases hcs : s.toList with
      | nil => simp [hcs] at hge5
      | cons c rest =>
          rw [hcs] at hge5 hlead hall hle
          simp only [List.length_cons] at hge5
          simp only [List.all_cons, Bool.and_eq_true] at hall
          have hcne : c ≠ '0' := by
            simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.head?_cons] at hlead
            rcases hlead with h1 | h1
            · simp only [List.length_cons] at h1; omega
            · intro hc0; exact h1 (congrArg some hc0)
          have hpos := hexDigitVal_pos_of_ne_zero_sb hall.1 hcne
          have hge := parseHexNatList_foldl_ge rest (hexDigitVal c)
          have hpow := pow16_ge_65536 rest.length (by omega)
          have hval : parseHexNatList (c :: rest) = rest.foldl (fun a x => a * 16 + hexDigitVal x) (hexDigitVal c) := by
            simp [parseHexNatList, parseRadixNatList, Bikeshed2Lean.parseRadixNat]
          have hmul : 65536 ≤ hexDigitVal c * 16 ^ rest.length := by
            calc 65536 = 1 * 65536 := by omega
            _ ≤ hexDigitVal c * 16 ^ rest.length := Nat.mul_le_mul hpos hpow
          omega
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h ⊢
    rcases h with ⟨⟨⟨hne, hlen⟩, hall⟩, hlead⟩
    refine ⟨⟨⟨⟨hne, hall⟩, hlead⟩, Nat.zero_le _⟩, ?_⟩
    have hlt := parseHexNatList_foldl_lt s.toList 0
    have hpow : 16 ^ s.toList.length ≤ 65536 := by
      have h1 : 16 ^ s.toList.length ≤ 16 ^ 4 := Nat.pow_le_pow_right (by omega) hlen
      exact Nat.le_trans h1 (by decide)
    change s.toList.foldl (fun a c => a * 16 + hexDigitVal c) 0 ≤ 65535
    omega

theorem validDomainString_iff (s : String) :
    ValidDomainString s ↔ ∃ d : ValidDomainDerivation, d.raw = s := by
  unfold ValidDomainString isValidDomain domainParser Bikeshed2Lean.runParseM
  simp only [Infra.isScalarValueString_ofString, Infra.toString_ofString,
    Bikeshed2Lean.isIdentical, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    cases hto : domainParserToASCII s true with
    | none =>
        simp [hto, parseM_run_bind, parseM_run_recordError, parseM_run_fail] at h
    | some ascii =>
        simp only [hto, ↓reduceIte, Option.isNone_some, Bool.false_eq_true] at h
        by_cases hend : endsInNumber ascii.val ascii.nonEmpty_isIdentical = true
        · simp [hend] at h
        · have hendf : endsInNumber ascii.val ascii.nonEmpty_isIdentical = false := Bool.eq_false_iff.mpr hend
          exact ⟨⟨s, ascii, hto, hendf⟩, rfl⟩
  · rintro ⟨⟨raw, ascii, hto, hend⟩, rfl⟩
    simp [hto, hend]

theorem validIPv4AddressString_iff (s : String) :
    ValidIPv4AddressString s ↔ ∃ d : ValidIPv4Derivation, d.render = s := by
  unfold ValidIPv4AddressString
  constructor
  · rintro ⟨parts, hlen, hall, hs⟩
    match parts, hlen with
    | [s1, s2, s3, s4], _ =>
        have h1 : isValidIPv4PartList s1.toList = true :=
          (isShortestRadixInRange_10_255_iff s1).mp (hall s1 (by simp))
        have h2 : isValidIPv4PartList s2.toList = true :=
          (isShortestRadixInRange_10_255_iff s2).mp (hall s2 (by simp))
        have h3 : isValidIPv4PartList s3.toList = true :=
          (isShortestRadixInRange_10_255_iff s3).mp (hall s3 (by simp))
        have h4 : isValidIPv4PartList s4.toList = true :=
          (isShortestRadixInRange_10_255_iff s4).mp (hall s4 (by simp))
        refine ⟨⟨⟨s1.toList, h1⟩, ⟨s2.toList, h2⟩, ⟨s3.toList, h3⟩, ⟨s4.toList, h4⟩⟩, ?_⟩
        simpa [ValidIPv4Derivation.render, ValidIPv4Derivation.renderList] using hs.symm
  · rintro ⟨d, rfl⟩
    refine ⟨[String.ofList d.firstPart.chars, String.ofList d.secondPart.chars,
             String.ofList d.thirdPart.chars, String.ofList d.fourthPart.chars], rfl, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact (isShortestRadixInRange_10_255_iff _).mpr (by simpa using d.firstPart.valid)
      · exact (isShortestRadixInRange_10_255_iff _).mpr (by simpa using d.secondPart.valid)
      · exact (isShortestRadixInRange_10_255_iff _).mpr (by simpa using d.thirdPart.valid)
      · exact (isShortestRadixInRange_10_255_iff _).mpr (by simpa using d.fourthPart.valid)
    · simp [ValidIPv4Derivation.render, ValidIPv4Derivation.renderList]

theorem validIPv6PieceString_iff (s : String) :
    ValidIPv6PieceString s ↔ ∃ p : ValidIPv6Piece, String.ofList p.chars = s := by
  unfold ValidIPv6PieceString
  rw [isShortestRadixInRange_16_65535_iff]
  constructor
  · intro h
    exact ⟨⟨s.toList, h⟩, String.ofList_toList⟩
  · rintro ⟨p, rfl⟩
    simpa using p.valid

private theorem list_all_validIPv6Piece_iff (parts : List String) :
    (∀ p ∈ parts, ValidIPv6PieceString p) ↔
      ∃ ps : List ValidIPv6Piece, parts = ps.map (fun p => String.ofList p.chars) := by
  induction parts with
  | nil =>
      exact ⟨fun _ => ⟨[], rfl⟩, fun _ _ h => by cases h⟩
  | cons s rest ih =>
      constructor
      · intro hall
        rcases (validIPv6PieceString_iff s).mp (hall s (by simp)) with ⟨p, rfl⟩
        rcases ih.mp (fun x hx => hall x (by simp [hx])) with ⟨ps, rfl⟩
        exact ⟨p :: ps, rfl⟩
      · rintro ⟨ps, hps⟩ x hx
        rw [hps] at hx
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
        exact (validIPv6PieceString_iff _).mpr ⟨p, rfl⟩

theorem validIPv6PiecesString_iff (effLen : Nat) (s : String) :
    ValidIPv6PiecesString effLen s ↔
      ∃ d : ValidIPv6PiecesDerivation, d.effectivePieceLength = effLen ∧ String.ofList d.renderList = s := by
  unfold ValidIPv6PiecesString
  constructor
  · rintro ⟨hge, parts, hlen, hall, hs⟩
    rcases (list_all_validIPv6Piece_iff parts).mp hall with ⟨ps, rfl⟩
    have hne : ps ≠ [] := by
      intro hempty; subst hempty; simp at hlen; omega
    refine ⟨⟨ps, hne⟩, by simpa [ValidIPv6PiecesDerivation.effectivePieceLength] using hlen, ?_⟩
    simpa [ValidIPv6PiecesDerivation.renderList, List.map_map, Function.comp_def] using hs.symm
  · rintro ⟨d, hlen, rfl⟩
    have hge : effLen ≥ 1 := by
      rw [← hlen]; unfold ValidIPv6PiecesDerivation.effectivePieceLength
      cases hp : d.pieces with
      | nil => exact False.elim (d.nonEmpty hp)
      | cons _ _ => simp
    refine ⟨hge, d.pieces.map (fun p => String.ofList p.chars),
      by simpa [ValidIPv6PiecesDerivation.effectivePieceLength] using hlen,
      (list_all_validIPv6Piece_iff _).mpr ⟨d.pieces, rfl⟩, ?_⟩
    simp [ValidIPv6PiecesDerivation.renderList, List.map_map, Function.comp_def]

theorem validIPv6PiecesAndIPv4String_iff (effLen : Nat) (s : String) :
    ValidIPv6PiecesAndIPv4String effLen s ↔
      ∃ d : ValidIPv6PiecesAndIPv4Derivation, d.effectivePieceLength = effLen ∧ String.ofList d.renderList = s := by
  unfold ValidIPv6PiecesAndIPv4String
  constructor
  · rintro (⟨hge, s5, s6, hp, hv4, hs⟩ | ⟨heq, hv4⟩)
    · rcases (validIPv6PiecesString_iff (effLen - 2) s5).mp hp with ⟨pre, hpre, rfl⟩
      rcases (validIPv4AddressString_iff s6).mp hv4 with ⟨v4, rfl⟩
      refine ⟨.piecesFollowedByIPv4 pre v4, by simp [ValidIPv6PiecesAndIPv4Derivation.effectivePieceLength]; omega, ?_⟩
      rw [hs]
      apply String.ext
      simp [ValidIPv6PiecesAndIPv4Derivation.renderList, ValidIPv4Derivation.render, List.append_assoc]
    · rcases (validIPv4AddressString_iff s).mp hv4 with ⟨v4, rfl⟩
      exact ⟨.ipv4Only v4, by simp [ValidIPv6PiecesAndIPv4Derivation.effectivePieceLength, heq], rfl⟩
  · rintro ⟨d, hlen, rfl⟩
    cases d with
    | piecesFollowedByIPv4 pre v4 =>
        left
        have hpre_pos : pre.effectivePieceLength ≥ 1 := by
          unfold ValidIPv6PiecesDerivation.effectivePieceLength
          cases hp : pre.pieces with
          | nil => exact False.elim (pre.nonEmpty hp)
          | cons _ _ => simp
        simp only [ValidIPv6PiecesAndIPv4Derivation.effectivePieceLength] at hlen
        refine ⟨by omega, String.ofList pre.renderList, v4.render,
          (validIPv6PiecesString_iff (effLen - 2) _).mpr ⟨pre, by omega, rfl⟩,
          (validIPv4AddressString_iff _).mpr ⟨v4, rfl⟩, ?_⟩
        apply String.ext
        simp [ValidIPv6PiecesAndIPv4Derivation.renderList, ValidIPv4Derivation.render, List.append_assoc]
    | ipv4Only v4 =>
        right
        simp only [ValidIPv6PiecesAndIPv4Derivation.effectivePieceLength] at hlen
        exact ⟨hlen.symm, (validIPv4AddressString_iff _).mpr ⟨v4, rfl⟩⟩

theorem validIPv6AddressString_iff (s : String) :
    ValidIPv6AddressString s ↔ ∃ d : ValidIPv6Derivation, d.render = s := by
  unfold ValidIPv6AddressString
  constructor
  · rintro (hfull | hv4 | ⟨preStr, postStr, n, m, hle, hpre, hpost, hs⟩)
    · rcases (validIPv6PiecesString_iff 8 s).mp hfull with ⟨ps, hlen, rfl⟩
      exact ⟨.fullPieces ps hlen, rfl⟩
    · rcases (validIPv6PiecesAndIPv4String_iff 8 s).mp hv4 with ⟨pv4, hlen, rfl⟩
      exact ⟨.fullPiecesAndIPv4 pv4 hlen, rfl⟩
    · have hpre' : ∃ pre : Option ValidIPv6PiecesDerivation,
          (pre.map (·.effectivePieceLength) |>.getD 0) = n ∧ String.ofList (pre.map (·.renderList) |>.getD []) = preStr := by
        rcases hpre with ⟨rfl, rfl⟩ | hp
        · exact ⟨none, rfl, rfl⟩
        · rcases (validIPv6PiecesString_iff n preStr).mp hp with ⟨p, hlen, rfl⟩
          exact ⟨some p, hlen, rfl⟩
      have hpost' : ∃ post : IPv6CompressedSuffix,
          post.effectivePieceLength = m ∧ String.ofList post.renderList = postStr := by
        rcases hpost with ⟨rfl, rfl⟩ | hp | hpv4
        · exact ⟨.empty, rfl, rfl⟩
        · rcases (validIPv6PiecesString_iff m postStr).mp hp with ⟨p, hlen, rfl⟩
          exact ⟨.pieces p, hlen, rfl⟩
        · rcases (validIPv6PiecesAndIPv4String_iff m postStr).mp hpv4 with ⟨pv4, hlen, rfl⟩
          exact ⟨.piecesAndIPv4 pv4, hlen, rfl⟩
      rcases hpre' with ⟨pre, hn, rfl⟩
      rcases hpost' with ⟨post, hm, rfl⟩
      refine ⟨.compressed pre post (by omega), ?_⟩
      rw [hs]
      apply String.ext
      simp [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList, List.append_assoc]
  · rintro ⟨d, rfl⟩
    cases d with
    | fullPieces ps hlen =>
        exact Or.inl ((validIPv6PiecesString_iff 8 _).mpr ⟨ps, hlen, rfl⟩)
    | fullPiecesAndIPv4 pv4 hlen =>
        exact Or.inr (Or.inl ((validIPv6PiecesAndIPv4String_iff 8 _).mpr ⟨pv4, hlen, rfl⟩))
    | compressed pre post hle =>
        right; right
        refine ⟨String.ofList (pre.map (·.renderList) |>.getD []),
          String.ofList post.renderList,
          pre.map (·.effectivePieceLength) |>.getD 0, post.effectivePieceLength, hle, ?_, ?_, ?_⟩
        · cases pre with
          | none => exact Or.inl ⟨rfl, rfl⟩
          | some p => exact Or.inr ((validIPv6PiecesString_iff p.effectivePieceLength _).mpr ⟨p, rfl, rfl⟩)
        · cases post with
          | empty => exact Or.inl ⟨rfl, rfl⟩
          | pieces p => exact Or.inr (Or.inl ((validIPv6PiecesString_iff p.effectivePieceLength _).mpr ⟨p, rfl, rfl⟩))
          | piecesAndIPv4 pv4 =>
              exact Or.inr (Or.inr ((validIPv6PiecesAndIPv4String_iff pv4.effectivePieceLength _).mpr ⟨pv4, rfl, rfl⟩))
        · apply String.ext
          simp [ValidIPv6Derivation.render, ValidIPv6Derivation.renderList, List.append_assoc]

theorem validHostString_iff (s : String) :
    ValidHostString s ↔ ∃ d : ValidHostDerivation, d.render = s := by
  unfold ValidHostString
  constructor
  · rintro (hd | hv4 | ⟨s11, hv6, rfl⟩)
    · rcases (validDomainString_iff s).mp hd with ⟨d, rfl⟩
      exact ⟨.domain d, rfl⟩
    · rcases (validIPv4AddressString_iff s).mp hv4 with ⟨v4, rfl⟩
      exact ⟨.ipv4 v4, rfl⟩
    · rcases (validIPv6AddressString_iff s11).mp hv6 with ⟨v6, rfl⟩
      exact ⟨.ipv6 v6, rfl⟩
  · rintro ⟨d, rfl⟩
    cases d with
    | domain d => exact Or.inl ((validDomainString_iff _).mpr ⟨d, rfl⟩)
    | ipv4 v4 => exact Or.inr (Or.inl ((validIPv4AddressString_iff _).mpr ⟨v4, rfl⟩))
    | ipv6 v6 => exact Or.inr (Or.inr ⟨v6.render, (validIPv6AddressString_iff _).mpr ⟨v6, rfl⟩, rfl⟩)

theorem validOpaqueHostString_iff (s : String) :
    ValidOpaqueHostString s ↔ ∃ d : ValidOpaqueHostDerivation, d.render = s := by
  unfold ValidOpaqueHostString
  constructor
  · rintro (⟨hu, hne⟩ | ⟨s12, hv6, rfl⟩)
    · rcases (isURLUnitsList_iff_validURLUnits isForbiddenHostCodePoint s).mp hu with ⟨u, rfl⟩
      have hune : u.units ≠ [] := by
        intro hempty
        apply hne
        simp [ValidURLUnits.render, renderURLUnits, renderURLUnitsList, hempty]
      exact ⟨.units u.units hune u.valid, rfl⟩
    · rcases (validIPv6AddressString_iff s12).mp hv6 with ⟨v6, rfl⟩
      exact ⟨.ipv6 v6, rfl⟩
  · rintro ⟨d, rfl⟩
    cases d with
    | units us hne hall =>
        left
        refine ⟨(isURLUnitsList_iff_validURLUnits isForbiddenHostCodePoint _).mpr ⟨⟨us, hall⟩, rfl⟩, ?_⟩
        intro hempty
        cases us with
        | nil => exact hne rfl
        | cons u rest =>
            have hlist := congrArg String.toList hempty
            cases u <;> simp [ValidOpaqueHostDerivation.render, renderURLUnits, renderURLUnitsList, URLUnit.renderList] at hlist
    | ipv6 v6 =>
        exact Or.inr ⟨v6.render, (validIPv6AddressString_iff _).mpr ⟨v6, rfl⟩, rfl⟩

theorem urlSchemeString_iff (s : String) :
    URLSchemeString s ↔ ∃ d : ValidURLScheme, d.raw = s := by
  unfold URLSchemeString
  constructor
  · rintro ⟨s13, s15, ⟨ch, rfl, halpha⟩, hcont, rfl⟩
    have hv : isURLSchemeString (String.singleton ch ++ s15) = true := by
      unfold isURLSchemeString
      have hlist : (String.singleton ch ++ s15).toList = ch :: s15.toList := by simp
      rw [hlist]
      simp only [Bool.and_eq_true, List.all_eq_true]
      exact ⟨halpha, hcont⟩
    exact ⟨⟨String.singleton ch ++ s15, hv⟩, rfl⟩
  · rintro ⟨⟨raw, hv⟩, rfl⟩
    unfold isURLSchemeString at hv
    cases hlist : raw.toList with
    | nil => simp [hlist] at hv
    | cons ch rest =>
        simp only [hlist, Bool.and_eq_true, List.all_eq_true] at hv
        refine ⟨String.singleton ch, String.ofList rest, ⟨ch, rfl, hv.1⟩, ?_, ?_⟩
        · intro c hc
          simp only [String.toList_ofList] at hc
          exact hv.2 c hc
        · apply String.ext
          simp [hlist]

theorem urlPortString_iff (s : String) :
    URLPortString s ↔ ∃ d : ValidURLPort, d.raw = s := by
  unfold URLPortString
  constructor
  · intro h
    have hv : isValidPortString s = true := by
      unfold isValidPortString
      rcases h with rfl | hr
      · simp
      · unfold Bikeshed2Lean.isRadixInRange at hr
        dsimp only at hr
        have hdig : s.toList.all (isRadixDigit 10) = s.toList.all isASCIIDigit := by
          have : isRadixDigit 10 = isASCIIDigit := funext isRadixDigit_10_eq
          rw [this]
        change (!s.toList.isEmpty && s.toList.all (isRadixDigit 10) &&
          decide (0 ≤ parseRadixNatList 10 s.toList) && decide (parseRadixNatList 10 s.toList ≤ 65535)) = true at hr
        rw [hdig] at hr
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hr
        rcases hr with ⟨⟨⟨_, hall⟩, _⟩, hle⟩
        simp [hall, hle]
    exact ⟨⟨s, hv⟩, rfl⟩
  · rintro ⟨⟨raw, hv⟩, rfl⟩
    unfold isValidPortString at hv
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with rfl | ⟨hall, hle⟩
    · exact Or.inl rfl
    · by_cases hempty : raw = ""
      · exact Or.inl hempty
      · right
        unfold Bikeshed2Lean.isRadixInRange
        dsimp only
        have hdig : raw.toList.all (isRadixDigit 10) = raw.toList.all isASCIIDigit := by
          have : isRadixDigit 10 = isASCIIDigit := funext isRadixDigit_10_eq
          rw [this]
        change (!raw.toList.isEmpty && raw.toList.all (isRadixDigit 10) &&
          decide (0 ≤ parseRadixNatList 10 raw.toList) && decide (parseRadixNatList 10 raw.toList ≤ 65535)) = true
        rw [hdig]
        have hne : raw.toList.isEmpty = false := by
          cases hcs : raw.toList with
          | nil => exact False.elim (hempty (String.ext (by simp [hcs])))
          | cons _ _ => rfl
        simp [hne, hall, hle]

private theorem asciiLowerChar_eq_ascii_sb {c target : Char} (ht : target.toNat ≤ 0x7F)
    (h : asciiLowerChar c = target) :
    c.toNat ≤ 0x7F := by
  by_cases hle : c.toNat ≤ 0x7F
  · exact hle
  · exfalso
    have hl : asciiLowerChar c = c := by
      unfold asciiLowerChar Infra.asciiLowerChar Infra.isASCIIUpperAlpha
      simp [show ¬(0x41 ≤ c.toNat ∧ c.toNat ≤ 0x5A) by omega]
    rw [hl] at h
    subst h
    omega

private theorem asciiLowerChar_eq_pct_sb {c : Char} (h : asciiLowerChar c = '%') : c = '%' := by
  have ha := asciiLowerChar_eq_ascii_sb (by decide) h
  have hfin : ∀ n : Fin 128, asciiLowerChar (Char.ofNat n.val) = '%' → Char.ofNat n.val = '%' := by decide
  have hc := Char.ofNat_toNat c
  simpa [hc] using hfin ⟨c.toNat, by omega⟩ (by simpa [hc] using h)

private theorem asciiLowerChar_eq_2_sb {c : Char} (h : asciiLowerChar c = '2') : c = '2' := by
  have ha := asciiLowerChar_eq_ascii_sb (by decide) h
  have hfin : ∀ n : Fin 128, asciiLowerChar (Char.ofNat n.val) = '2' → Char.ofNat n.val = '2' := by decide
  have hc := Char.ofNat_toNat c
  simpa [hc] using hfin ⟨c.toNat, by omega⟩ (by simpa [hc] using h)

private theorem asciiLowerChar_eq_dot_sb {c : Char} (h : asciiLowerChar c = '.') : c = '.' := by
  have ha := asciiLowerChar_eq_ascii_sb (by decide) h
  have hfin : ∀ n : Fin 128, asciiLowerChar (Char.ofNat n.val) = '.' → Char.ofNat n.val = '.' := by decide
  have hc := Char.ofNat_toNat c
  simpa [hc] using hfin ⟨c.toNat, by omega⟩ (by simpa [hc] using h)

private theorem asciiLowerChar_eq_e_sb {c : Char} (h : asciiLowerChar c = 'e') : c = 'e' ∨ c = 'E' := by
  have ha := asciiLowerChar_eq_ascii_sb (by decide) h
  have hfin : ∀ n : Fin 128, asciiLowerChar (Char.ofNat n.val) = 'e' →
      Char.ofNat n.val = 'e' ∨ Char.ofNat n.val = 'E' := by decide
  have hc := Char.ofNat_toNat c
  simpa [hc] using hfin ⟨c.toNat, by omega⟩ (by simpa [hc] using h)

private theorem isSingleDotSegment_isURLUnitsList {s : String} (h : isSingleDotSegmentString s = true) :
    isURLUnitsList (fun c => c == '/' || c == '?') s.toList = true := by
  unfold isSingleDotSegmentString at h
  split at h
  · unfold isSingleDotSegment Infra.isASCIICaseInsensitive at h
    simp only [Bool.or_eq_true, Bikeshed2Lean.isIdentical, beq_iff_eq] at h
    rcases h with rfl | hlow
    · decide
    · have hlist : s.toList.map asciiLowerChar = ['%', '2', 'e'] := by
        have h1 := congrArg String.toList hlow
        have h2 : (Infra.asciiLowercase "%2e").toList = ['%', '2', 'e'] := by decide
        rw [h2] at h1
        simpa [Infra.asciiLowercase] using h1
      suffices ∀ cs : List Char, cs.map asciiLowerChar = ['%', '2', 'e'] →
          isURLUnitsList (fun c => c == '/' || c == '?') cs = true from this s.toList hlist
      intro cs hcs
      rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩
      · simp at hcs
      · simp at hcs
      · simp at hcs
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcs
        rcases hcs with ⟨h1, h2, h3⟩
        have hc1 := asciiLowerChar_eq_pct_sb h1
        have hc2 := asciiLowerChar_eq_2_sb h2
        rcases asciiLowerChar_eq_e_sb h3 with rfl | rfl <;> (subst hc1; subst hc2; decide)
      · simp at hcs
  · cases h

private theorem isDoubleDotSegment_isURLUnitsList {s : String} (h : isDoubleDotSegmentString s = true) :
    isURLUnitsList (fun c => c == '/' || c == '?') s.toList = true := by
  unfold isDoubleDotSegmentString at h
  split at h
  · unfold isDoubleDotSegment Infra.isASCIICaseInsensitive at h
    simp only [Bool.or_eq_true, Bikeshed2Lean.isIdentical, beq_iff_eq] at h
    rcases h with rfl | ((hlow | hlow) | hlow)
    · decide
    · have hlist : s.toList.map asciiLowerChar = ['.', '%', '2', 'e'] := by
        have h1 := congrArg String.toList hlow
        have h2 : (Infra.asciiLowercase ".%2e").toList = ['.', '%', '2', 'e'] := by decide
        rw [h2] at h1
        simpa [Infra.asciiLowercase] using h1
      suffices ∀ cs : List Char, cs.map asciiLowerChar = ['.', '%', '2', 'e'] →
          isURLUnitsList (fun c => c == '/' || c == '?') cs = true from this s.toList hlist
      intro cs hcs
      rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | _⟩⟩⟩⟩
      · simp at hcs
      · simp at hcs
      · simp at hcs
      · simp at hcs
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcs
        rcases hcs with ⟨h1, h2, h3, h4⟩
        have hc1 := asciiLowerChar_eq_dot_sb h1
        have hc2 := asciiLowerChar_eq_pct_sb h2
        have hc3 := asciiLowerChar_eq_2_sb h3
        rcases asciiLowerChar_eq_e_sb h4 with rfl | rfl <;> (subst hc1; subst hc2; subst hc3; decide)
      · simp at hcs
    · have hlist : s.toList.map asciiLowerChar = ['%', '2', 'e', '.'] := by
        have h1 := congrArg String.toList hlow
        have h2 : (Infra.asciiLowercase "%2e.").toList = ['%', '2', 'e', '.'] := by decide
        rw [h2] at h1
        simpa [Infra.asciiLowercase] using h1
      suffices ∀ cs : List Char, cs.map asciiLowerChar = ['%', '2', 'e', '.'] →
          isURLUnitsList (fun c => c == '/' || c == '?') cs = true from this s.toList hlist
      intro cs hcs
      rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | _⟩⟩⟩⟩
      · simp at hcs
      · simp at hcs
      · simp at hcs
      · simp at hcs
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcs
        rcases hcs with ⟨h1, h2, h3, h4⟩
        have hc1 := asciiLowerChar_eq_pct_sb h1
        have hc2 := asciiLowerChar_eq_2_sb h2
        have hc4 := asciiLowerChar_eq_dot_sb h4
        rcases asciiLowerChar_eq_e_sb h3 with rfl | rfl <;> (subst hc1; subst hc2; subst hc4; decide)
      · simp at hcs
    · have hlist : s.toList.map asciiLowerChar = ['%', '2', 'e', '%', '2', 'e'] := by
        have h1 := congrArg String.toList hlow
        have h2 : (Infra.asciiLowercase "%2e%2e").toList = ['%', '2', 'e', '%', '2', 'e'] := by decide
        rw [h2] at h1
        simpa [Infra.asciiLowercase] using h1
      suffices ∀ cs : List Char, cs.map asciiLowerChar = ['%', '2', 'e', '%', '2', 'e'] →
          isURLUnitsList (fun c => c == '/' || c == '?') cs = true from this s.toList hlist
      intro cs hcs
      rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | _⟩⟩⟩⟩⟩⟩
      · simp at hcs
      · simp at hcs
      · simp at hcs
      · simp at hcs
      · simp at hcs
      · simp at hcs
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcs
        rcases hcs with ⟨h1, h2, h3, h4, h5, h6⟩
        have hc1 := asciiLowerChar_eq_pct_sb h1
        have hc2 := asciiLowerChar_eq_2_sb h2
        have hc4 := asciiLowerChar_eq_pct_sb h4
        have hc5 := asciiLowerChar_eq_2_sb h5
        rcases asciiLowerChar_eq_e_sb h3 with rfl | rfl <;>
        rcases asciiLowerChar_eq_e_sb h6 with rfl | rfl <;>
          (subst hc1; subst hc2; subst hc4; subst hc5; decide)
      · simp at hcs
  · cases h

theorem urlPathSegmentString_iff (s : String) :
    URLPathSegmentString s ↔ ∃ d : ValidURLPathSegment, d.render = s := by
  unfold URLPathSegmentString
  rw [← isURLUnitsList_iff_validURLUnits (fun c => c == '/' || c == '?') s]
  constructor
  · rintro (⟨hu, _, _⟩ | hs | hd)
    · exact hu
    · exact isSingleDotSegment_isURLUnitsList hs
    · exact isDoubleDotSegment_isURLUnitsList hd
  · intro hu
    by_cases hs : isSingleDotSegmentString s = true
    · exact Or.inr (Or.inl hs)
    · by_cases hd : isDoubleDotSegmentString s = true
      · exact Or.inr (Or.inr hd)
      · exact Or.inl ⟨hu, Bool.eq_false_iff.mpr hs, Bool.eq_false_iff.mpr hd⟩

private theorem list_all_urlPathSegment_iff (parts : List String) :
    (∀ p ∈ parts, URLPathSegmentString p) ↔
      ∃ segs : List ValidURLPathSegment, parts = segs.map (·.render) := by
  induction parts with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ _ h => by cases h⟩
  | cons s rest ih =>
      constructor
      · intro hall
        rcases (urlPathSegmentString_iff s).mp (hall s (by simp)) with ⟨seg, rfl⟩
        rcases ih.mp (fun x hx => hall x (by simp [hx])) with ⟨segs, rfl⟩
        exact ⟨seg :: segs, rfl⟩
      · rintro ⟨segs, hsegs⟩ x hx
        rw [hsegs] at hx
        rcases List.mem_map.mp hx with ⟨seg, _, rfl⟩
        exact (urlPathSegmentString_iff _).mpr ⟨seg, rfl⟩

theorem pathAbsoluteURLString_iff (s : String) :
    PathAbsoluteURLString s ↔ ∃ d : ValidPathAbsolute, d.render = s := by
  unfold PathAbsoluteURLString
  constructor
  · rintro ⟨s16, ⟨parts, hlen, hall, hs16⟩, hs⟩
    rcases (list_all_urlPathSegment_iff parts).mp hall with ⟨segs, rfl⟩
    have hne : segs ≠ [] := by
      intro hempty; subst hempty; simp at hlen
    refine ⟨⟨segs, hne⟩, ?_⟩
    rw [hs, hs16]
    apply String.ext
    simp [ValidPathAbsolute.render, ValidPathAbsolute.renderList, ValidURLUnits.render,
      ValidURLUnits.renderList, renderURLUnits, List.map_map, Function.comp_def]
  · rintro ⟨d, rfl⟩
    have hlen : d.segments.length ≥ 1 := by
      cases hs : d.segments with
      | nil => exact False.elim (d.nonEmpty hs)
      | cons _ _ => simp
    refine ⟨String.ofList (List.intercalate ['/'] (d.segments.map (·.renderList))),
      ⟨d.segments.map (·.render), by simpa using hlen,
       (list_all_urlPathSegment_iff _).mpr ⟨d.segments, rfl⟩, ?_⟩, ?_⟩
    · simp [ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits, List.map_map, Function.comp_def]
    · apply String.ext
      simp [ValidPathAbsolute.render, ValidPathAbsolute.renderList]

theorem schemeRelativeSpecialURLString_iff (s : String) :
    SchemeRelativeSpecialURLString s ↔ ∃ d : ValidSchemeRelativeSpecial, d.render = s := by
  unfold SchemeRelativeSpecialURLString
  constructor
  · rintro ⟨s19, s20, s22, hh, hp, hpa, hs⟩
    rcases (validHostString_iff s19).mp hh with ⟨h, rfl⟩
    have hp' : ∃ port? : Option ValidURLPort, (port?.map (fun p => ":" ++ p.raw) |>.getD "") = s20 := by
      rcases hp with rfl | ⟨s21, hport, rfl⟩
      · exact ⟨none, rfl⟩
      · rcases (urlPortString_iff s21).mp hport with ⟨p, rfl⟩
        exact ⟨some p, rfl⟩
    have hpa' : ∃ path? : Option ValidPathAbsolute, (path?.map (·.render) |>.getD "") = s22 := by
      rcases hpa with rfl | hpath
      · exact ⟨none, rfl⟩
      · rcases (pathAbsoluteURLString_iff s22).mp hpath with ⟨pa, rfl⟩
        exact ⟨some pa, rfl⟩
    rcases hp' with ⟨port?, rfl⟩
    rcases hpa' with ⟨path?, rfl⟩
    refine ⟨ValidSchemeRelativeSpecial.mk h port? path?, ?_⟩
    exact hs.symm
  · rintro ⟨d, rfl⟩
    refine ⟨d.host.render, d.port.map (fun p => ":" ++ p.raw) |>.getD "",
      d.path.map (·.render) |>.getD "",
      (validHostString_iff _).mpr ⟨d.host, rfl⟩, ?_, ?_, ?_⟩
    · cases d.port with
      | none => exact Or.inl rfl
      | some p => exact Or.inr ⟨p.raw, (urlPortString_iff _).mpr ⟨p, rfl⟩, by simp⟩
    · cases d.path with
      | none => exact Or.inl rfl
      | some pa => exact Or.inr ((pathAbsoluteURLString_iff _).mpr ⟨pa, by simp⟩)
    · rfl

theorem opaqueHostAndPortString_iff (s : String) :
    OpaqueHostAndPortString s ↔ ∃ d : ValidOpaqueHostAndPort, d.render = s := by
  unfold OpaqueHostAndPortString
  constructor
  · rintro (rfl | ⟨s23, s24, hh, hp, hs⟩)
    · exact ⟨.empty, rfl⟩
    · rcases (validOpaqueHostString_iff s23).mp hh with ⟨h, rfl⟩
      have hp' : ∃ port? : Option ValidURLPort, (port?.map (fun p => ":" ++ p.raw) |>.getD "") = s24 := by
        rcases hp with rfl | ⟨s25, hport, rfl⟩
        · exact ⟨none, rfl⟩
        · rcases (urlPortString_iff s25).mp hport with ⟨p, rfl⟩
          exact ⟨some p, rfl⟩
      rcases hp' with ⟨port?, rfl⟩
      exact ⟨.hostAndPort h port?, hs.symm⟩
  · rintro ⟨d, rfl⟩
    cases d with
    | empty => exact Or.inl rfl
    | hostAndPort h port? =>
        right
        refine ⟨h.render, port?.map (fun p => ":" ++ p.raw) |>.getD "",
          (validOpaqueHostString_iff _).mpr ⟨h, rfl⟩, ?_, rfl⟩
        cases port? with
        | none => exact Or.inl rfl
        | some p => exact Or.inr ⟨p.raw, (urlPortString_iff _).mpr ⟨p, rfl⟩, rfl⟩

theorem schemeRelativeURLString_iff (s : String) :
    SchemeRelativeURLString s ↔ ∃ d : ValidSchemeRelative, d.render = s := by
  unfold SchemeRelativeURLString
  constructor
  · rintro ⟨s26, s27, ha, hpa, hs⟩
    rcases (opaqueHostAndPortString_iff s26).mp ha with ⟨auth, rfl⟩
    have hpa' : ∃ path? : Option ValidPathAbsolute, (path?.map (·.render) |>.getD "") = s27 := by
      rcases hpa with rfl | hpath
      · exact ⟨none, rfl⟩
      · rcases (pathAbsoluteURLString_iff s27).mp hpath with ⟨pa, rfl⟩
        exact ⟨some pa, rfl⟩
    rcases hpa' with ⟨path?, rfl⟩
    exact ⟨⟨auth, path?⟩, hs.symm⟩
  · rintro ⟨d, rfl⟩
    refine ⟨d.hostAndPort.render, d.path.map (·.render) |>.getD "",
      (opaqueHostAndPortString_iff _).mpr ⟨d.hostAndPort, rfl⟩, ?_, rfl⟩
    cases d.path with
    | none => exact Or.inl rfl
    | some pa => exact Or.inr ((pathAbsoluteURLString_iff _).mpr ⟨pa, rfl⟩)

private theorem validPathSegment_no_slash_aux (us : List URLUnit)
    (hall : ∀ u ∈ us, u.isValid (fun c => c == '/' || c == '?') = true) :
    '/' ∉ renderURLUnitsList us := by
  induction us with
  | nil => simp [renderURLUnitsList]
  | cons u rest ih =>
      simp only [renderURLUnitsList, List.flatMap_cons, List.mem_append, not_or]
      have hu := hall u (by simp)
      refine ⟨?_, ih (fun x hx => hall x (by simp [hx]))⟩
      cases u with
      | codePoint c =>
          simp only [URLUnit.isValid, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
            beq_eq_false_iff_ne] at hu
          simp only [URLUnit.renderList, List.mem_singleton]
          exact Ne.symm hu.2.1
      | percentEncodedByte h1 h2 =>
          simp only [URLUnit.isValid, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
            beq_eq_false_iff_ne] at hu
          rcases hu with ⟨⟨⟨⟨_, _⟩, _⟩, hh1, _⟩, hh2, _⟩
          simp only [URLUnit.renderList, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨by decide, Ne.symm hh1, Ne.symm hh2⟩

private theorem validPathSegment_no_slash (seg : ValidURLPathSegment) :
    '/' ∉ seg.renderList :=
  validPathSegment_no_slash_aux seg.units seg.valid

private theorem validPathSegment_head_ne_slash (seg : ValidURLPathSegment) :
    seg.renderList.head? ≠ some '/' := by
  intro h
  cases hrl : seg.renderList with
  | nil => simp [hrl] at h
  | cons c _ =>
      rw [hrl] at h
      have hc : c = '/' := Option.some.inj h
      subst hc
      exact validPathSegment_no_slash seg (by simp [hrl])

private theorem validURLUnits_renderList_eq_nil_iff {excluded : Char → Bool} (u : ValidURLUnits excluded) :
    u.renderList = [] ↔ u.units = [] := by
  cases hu : u.units with
  | nil => simp [ValidURLUnits.renderList, renderURLUnitsList, hu]
  | cons x rest =>
      cases x <;> simp [ValidURLUnits.renderList, renderURLUnitsList, URLUnit.renderList, hu]

private theorem string_startsWith_prefix_iff (s pre : String) :
    s.startsWith pre = true ↔ ∃ rest : List Char, s.toList = pre.toList ++ rest := by
  rw [String.startsWith_string_iff]
  constructor
  · rintro ⟨rest, h⟩; exact ⟨rest, h.symm⟩
  · rintro ⟨rest, h⟩; exact ⟨rest, h.symm⟩

private theorem intercalate_slash_head_eq_slash_iff (segs : List ValidURLPathSegment) :
    (List.intercalate ['/'] (segs.map (·.renderList))).head? = some '/' ↔
      match segs with | s0 :: _ :: _ => s0.units = [] | _ => False := by
  cases segs with
  | nil => simp
  | cons s0 rest =>
      cases rest with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.intercalate_singleton, iff_false]
          exact validPathSegment_head_ne_slash s0
      | cons s1 rest' =>
          simp only [List.map_cons]
          rw [List.intercalate_cons_of_ne_nil (by simp)]
          cases hrl : s0.renderList with
          | nil =>
              have hu := (validURLUnits_renderList_eq_nil_iff s0).mp hrl
              simp [hu]
          | cons c cs =>
              have hne_u : s0.units ≠ [] := by
                intro hu
                have := (validURLUnits_renderList_eq_nil_iff s0).mpr hu
                simp [hrl] at this
              have hc : c ≠ '/' := fun h => validPathSegment_no_slash s0 (by simp [hrl, h])
              simp [hc, hne_u]

theorem pathAbsoluteNonAuthorityorityURLString_iff (s : String) :
    PathAbsoluteNonAuthorityURLString s ↔ ∃ d : ValidPathAbsoluteNonAuthority, d.render = s := by
  unfold PathAbsoluteNonAuthorityURLString
  constructor
  · rintro ⟨hpa, hnsw⟩
    rcases (pathAbsoluteURLString_iff s).mp hpa with ⟨pa, rfl⟩
    have hnot : match pa.segments with | s0 :: _ :: _ => s0.units ≠ [] | _ => True := by
      cases hsegs : pa.segments with
      | nil => trivial
      | cons s0 rest =>
          cases rest with
          | nil => trivial
          | cons s1 rest' =>
              intro hu
              have hhead : (List.intercalate ['/'] (pa.segments.map (·.renderList))).head? = some '/' := by
                rw [intercalate_slash_head_eq_slash_iff, hsegs]; exact hu
              cases hint : List.intercalate ['/'] (pa.segments.map (·.renderList)) with
              | nil => simp [hint] at hhead
              | cons c cs =>
                  rw [hint] at hhead
                  have hc : c = '/' := Option.some.inj hhead
                  subst hc
                  have hsw : pa.render.startsWith "//" = true := by
                    rw [string_startsWith_prefix_iff]
                    exact ⟨cs, by simp [ValidPathAbsolute.render, ValidPathAbsolute.renderList, hint]⟩
                  simp [hsw] at hnsw
    exact ⟨⟨pa, hnot⟩, rfl⟩
  · rintro ⟨⟨pa, hnot⟩, rfl⟩
    refine ⟨(pathAbsoluteURLString_iff _).mpr ⟨pa, rfl⟩, ?_⟩
    rw [Bool.eq_false_iff]
    intro hsw
    rcases (string_startsWith_prefix_iff _ _).mp hsw with ⟨rest, hlist⟩
    simp only [ValidPathAbsoluteNonAuthority.render, ValidPathAbsolute.render,
      ValidPathAbsolute.renderList, String.toList_ofList] at hlist
    have hhead : (List.intercalate ['/'] (pa.segments.map (·.renderList))).head? = some '/' := by
      have htail : List.intercalate ['/'] (pa.segments.map (·.renderList)) = '/' :: rest := by
        simpa using congrArg List.tail hlist
      simp [htail]
    rw [intercalate_slash_head_eq_slash_iff] at hhead
    cases hsegs : pa.segments with
    | nil => simp [hsegs] at hhead
    | cons s0 rs =>
        cases rs with
        | nil => simp [hsegs] at hhead
        | cons s1 rs' =>
            simp only [hsegs] at hhead hnot
            exact hnot hhead

theorem opaquePathURLString_iff (s : String) :
    OpaquePathURLString s ↔ ∃ d : ValidOpaquePath, d.render = s := by
  unfold OpaquePathURLString
  constructor
  · rintro ⟨hu, hns⟩
    rcases (isURLUnitsList_iff_validURLUnits (fun c => c == '?') s).mp hu with ⟨body, rfl⟩
    have hhead : body.units.head? ≠ some (.codePoint '/') := by
      intro h
      apply hns
      cases hbu : body.units with
      | nil => simp [hbu] at h
      | cons u rest =>
          rw [hbu] at h
          have hu' : u = .codePoint '/' := Option.some.inj h
          subst hu'
          simp [ValidURLUnits.render, renderURLUnits, renderURLUnitsList, URLUnit.renderList, hbu]
    exact ⟨⟨body, hhead⟩, rfl⟩
  · rintro ⟨⟨body, hhead⟩, rfl⟩
    refine ⟨(isURLUnitsList_iff_validURLUnits (fun c => c == '?') _).mpr ⟨body, rfl⟩, ?_⟩
    intro h
    apply hhead
    cases hbu : body.units with
    | nil =>
        simp [ValidOpaquePath.render, ValidURLUnits.render, renderURLUnits, renderURLUnitsList, hbu] at h
    | cons u rest =>
        cases u with
        | codePoint c =>
            simp [ValidOpaquePath.render, ValidURLUnits.render, renderURLUnits, renderURLUnitsList,
              URLUnit.renderList, hbu] at h
            subst h
            rfl
        | percentEncodedByte h1 h2 =>
            simp [ValidOpaquePath.render, ValidURLUnits.render, renderURLUnits, renderURLUnitsList,
              URLUnit.renderList, hbu] at h

theorem schemeRelativeFileURLString_iff (s : String) :
    SchemeRelativeFileURLString s ↔ ∃ d : ValidSchemeRelativeFile, d.render = s := by
  unfold SchemeRelativeFileURLString
  constructor
  · rintro ⟨s28, (rfl | ⟨s29, s30, hh, hpa, rfl⟩ | hpa), rfl⟩
    · exact ⟨⟨.empty⟩, rfl⟩
    · rcases (validHostString_iff s29).mp hh with ⟨h, rfl⟩
      have hpa' : ∃ path? : Option ValidPathAbsolute, (path?.map (·.render) |>.getD "") = s30 := by
        rcases hpa with rfl | hpath
        · exact ⟨none, rfl⟩
        · rcases (pathAbsoluteURLString_iff s30).mp hpath with ⟨pa, rfl⟩
          exact ⟨some pa, rfl⟩
      rcases hpa' with ⟨path?, rfl⟩
      exact ⟨⟨.hostAndPath h path?⟩, rfl⟩
    · rcases (pathAbsoluteURLString_iff s28).mp hpa with ⟨pa, rfl⟩
      exact ⟨⟨.pathOnly pa⟩, rfl⟩
  · rintro ⟨⟨body⟩, rfl⟩
    cases body with
    | empty => exact ⟨"", Or.inl rfl, rfl⟩
    | hostAndPath h path? =>
        refine ⟨h.render ++ (path?.map (·.render) |>.getD ""), Or.inr (Or.inl ⟨h.render,
          path?.map (·.render) |>.getD "", (validHostString_iff _).mpr ⟨h, rfl⟩, ?_, rfl⟩), rfl⟩
        cases path? with
        | none => exact Or.inl rfl
        | some pa => exact Or.inr ((pathAbsoluteURLString_iff _).mpr ⟨pa, rfl⟩)
    | pathOnly pa =>
        exact ⟨pa.render, Or.inr (Or.inr ((pathAbsoluteURLString_iff _).mpr ⟨pa, rfl⟩)), rfl⟩

theorem urlQueryString_iff (s : String) :
    URLQueryString s ↔ ∃ d : ValidURLQuery, d.render = s :=
  isURLUnitsList_iff_validURLUnits (fun _ => false) s

theorem urlFragmentString_iff (s : String) :
    URLFragmentString s ↔ ∃ d : ValidURLFragment, d.render = s :=
  isURLUnitsList_iff_validURLUnits (fun _ => false) s

private theorem isASCIICaseInsensitive_file_eq (s : String) :
    Infra.isASCIICaseInsensitive s "file" = (asciiLowercase s == "file") := by
  unfold Infra.isASCIICaseInsensitive
  have hfile : Infra.asciiLowercase "file" = "file" := by decide
  rw [hfile]

theorem absoluteURLString_iff (s : String) :
    AbsoluteURLString s ↔ ∃ d : ValidAbsoluteURL, d.render = s := by
  unfold AbsoluteURLString
  constructor
  · rintro ⟨s31, s38, hbody, hq, hs⟩
    have hq' : ∃ q? : Option ValidURLQuery, (q?.map (fun q => "?" ++ q.render) |>.getD "") = s38 := by
      rcases hq with rfl | ⟨s39, hqs, rfl⟩
      · exact ⟨none, rfl⟩
      · rcases (urlQueryString_iff s39).mp hqs with ⟨q, rfl⟩
        exact ⟨some q, rfl⟩
    rcases hq' with ⟨q?, rfl⟩
    rcases hbody with ⟨s32, s33, ⟨hsch, hsp, hnf⟩, hsr, rfl⟩ |
                      ⟨s34, s35, ⟨hsch, hnsp⟩, hnsb, rfl⟩ |
                      ⟨s36, s37, ⟨hsch, hf⟩, hsf, rfl⟩
    · rcases (urlSchemeString_iff s32).mp hsch with ⟨sch, rfl⟩
      rcases (schemeRelativeSpecialURLString_iff s33).mp hsr with ⟨body, rfl⟩
      rw [isASCIICaseInsensitive_file_eq, beq_eq_false_iff_ne] at hnf
      have hsp' : isSpecialSchemeString (asciiLowercase sch.raw) = true := hsp
      have hkind : sch.kind = .special := by
        simp [ValidURLScheme.kind, ValidURLScheme.lowercase, hsp', hnf]
      exact ⟨.special sch hkind body q?, hs.symm⟩
    · rcases (urlSchemeString_iff s34).mp hsch with ⟨sch, rfl⟩
      have hnsp' : isSpecialSchemeString (asciiLowercase sch.raw) = false := hnsp
      have hnf : asciiLowercase sch.raw ≠ "file" := by
        intro heq
        rw [heq] at hnsp'
        have hfile : isSpecialSchemeString "file" = true := by decide
        rw [hfile] at hnsp'
        cases hnsp'
      have hkind : sch.kind = .nonSpecial := by
        simp [ValidURLScheme.kind, ValidURLScheme.lowercase, hnsp', hnf]
      have hnsb' : ∃ body : ValidNonSpecialBody, body.render = s35 := by
        rcases hnsb with h1 | h2 | h3
        · rcases (schemeRelativeURLString_iff s35).mp h1 with ⟨b, rfl⟩; exact ⟨.schemeRelative b, rfl⟩
        · rcases (pathAbsoluteNonAuthorityorityURLString_iff s35).mp h2 with ⟨b, rfl⟩; exact ⟨.pathAbsoluteNonAuthority b, rfl⟩
        · rcases (opaquePathURLString_iff s35).mp h3 with ⟨b, rfl⟩; exact ⟨.opaquePath b, rfl⟩
      rcases hnsb' with ⟨body, rfl⟩
      exact ⟨.nonSpecial sch hkind body q?, hs.symm⟩
    · rcases (urlSchemeString_iff s36).mp hsch with ⟨sch, rfl⟩
      rcases (schemeRelativeFileURLString_iff s37).mp hsf with ⟨body, rfl⟩
      rw [isASCIICaseInsensitive_file_eq, beq_iff_eq] at hf
      have hkind : sch.kind = .file := by
        simp [ValidURLScheme.kind, ValidURLScheme.lowercase, hf]
      exact ⟨.file sch hkind body q?, hs.symm⟩
  · rintro ⟨d, rfl⟩
    cases d with
    | special sch hkind body q? =>
        have hsp_nf : isSpecialSchemeString (asciiLowercase sch.raw) = true ∧ asciiLowercase sch.raw ≠ "file" := by
          unfold ValidURLScheme.kind ValidURLScheme.lowercase at hkind
          by_cases hf : asciiLowercase sch.raw = "file"
          · simp [hf] at hkind
          · by_cases hsp : isSpecialSchemeString (asciiLowercase sch.raw) = true
            · exact ⟨hsp, hf⟩
            · simp [hf, hsp] at hkind
        have hnf_ci : Infra.isASCIICaseInsensitive sch.raw "file" = false := by
          rw [isASCIICaseInsensitive_file_eq, beq_eq_false_iff_ne]
          exact hsp_nf.2
        refine ⟨sch.raw ++ ":" ++ body.render, q?.map (fun q => "?" ++ q.render) |>.getD "",
          Or.inl ⟨sch.raw, body.render, ⟨(urlSchemeString_iff _).mpr ⟨sch, rfl⟩, hsp_nf.1, hnf_ci⟩,
            (schemeRelativeSpecialURLString_iff _).mpr ⟨body, rfl⟩, rfl⟩, ?_, ?_⟩
        · cases q? with
          | none => exact Or.inl rfl
          | some q => exact Or.inr ⟨q.render, (urlQueryString_iff _).mpr ⟨q, rfl⟩, rfl⟩
        · rfl
    | file sch hkind body q? =>
        have hf : asciiLowercase sch.raw = "file" := by
          unfold ValidURLScheme.kind ValidURLScheme.lowercase at hkind
          by_cases hf : asciiLowercase sch.raw = "file"
          · exact hf
          · by_cases hsp : isSpecialSchemeString (asciiLowercase sch.raw) = true <;> simp [hf, hsp] at hkind
        have hf_ci : Infra.isASCIICaseInsensitive sch.raw "file" = true := by
          rw [isASCIICaseInsensitive_file_eq, beq_iff_eq]
          exact hf
        refine ⟨sch.raw ++ ":" ++ body.render, q?.map (fun q => "?" ++ q.render) |>.getD "",
          Or.inr (Or.inr ⟨sch.raw, body.render, ⟨(urlSchemeString_iff _).mpr ⟨sch, rfl⟩, hf_ci⟩,
            (schemeRelativeFileURLString_iff _).mpr ⟨body, rfl⟩, rfl⟩), ?_, ?_⟩
        · cases q? with
          | none => exact Or.inl rfl
          | some q => exact Or.inr ⟨q.render, (urlQueryString_iff _).mpr ⟨q, rfl⟩, rfl⟩
        · rfl
    | nonSpecial sch hkind body q? =>
        have hnsp : isSpecialSchemeString (asciiLowercase sch.raw) = false := by
          unfold ValidURLScheme.kind ValidURLScheme.lowercase at hkind
          by_cases hf : asciiLowercase sch.raw = "file"
          · simp [hf] at hkind
          · by_cases hsp : isSpecialSchemeString (asciiLowercase sch.raw) = true
            · simp [hf, hsp] at hkind
            · exact Bool.eq_false_iff.mpr hsp
        refine ⟨sch.raw ++ ":" ++ body.render, q?.map (fun q => "?" ++ q.render) |>.getD "",
          Or.inr (Or.inl ⟨sch.raw, body.render, ⟨(urlSchemeString_iff _).mpr ⟨sch, rfl⟩, hnsp⟩, ?_, rfl⟩), ?_, ?_⟩
        · cases body with
          | schemeRelative sr => exact Or.inl ((schemeRelativeURLString_iff _).mpr ⟨sr, rfl⟩)
          | pathAbsoluteNonAuthority pa => exact Or.inr (Or.inl ((pathAbsoluteNonAuthorityorityURLString_iff _).mpr ⟨pa, rfl⟩))
          | opaquePath op => exact Or.inr (Or.inr ((opaquePathURLString_iff _).mpr ⟨op, rfl⟩))
        · cases q? with
          | none => exact Or.inl rfl
          | some q => exact Or.inr ⟨q.render, (urlQueryString_iff _).mpr ⟨q, rfl⟩, rfl⟩
        · rfl

theorem absoluteURLWithFragmentString_iff (s : String) :
    AbsoluteURLWithFragmentString s ↔
      ∃ (abs : ValidAbsoluteURL) (frag? : Option ValidURLFragment),
        abs.render ++ (frag?.map (fun f => "#" ++ f.render) |>.getD "") = s := by
  unfold AbsoluteURLWithFragmentString
  constructor
  · rintro ⟨s40, s41, habs, hf, hs⟩
    rcases (absoluteURLString_iff s40).mp habs with ⟨abs, rfl⟩
    have hf' : ∃ frag? : Option ValidURLFragment, (frag?.map (fun f => "#" ++ f.render) |>.getD "") = s41 := by
      rcases hf with rfl | ⟨s42, hfrag, rfl⟩
      · exact ⟨none, rfl⟩
      · rcases (urlFragmentString_iff s42).mp hfrag with ⟨f, rfl⟩
        exact ⟨some f, rfl⟩
    rcases hf' with ⟨frag?, rfl⟩
    exact ⟨abs, frag?, hs.symm⟩
  · rintro ⟨abs, frag?, rfl⟩
    refine ⟨abs.render, frag?.map (fun f => "#" ++ f.render) |>.getD "",
      (absoluteURLString_iff _).mpr ⟨abs, rfl⟩, ?_, ?_⟩
    · cases frag? with
      | none => exact Or.inl rfl
      | some f => exact Or.inr ⟨f.render, (urlFragmentString_iff _).mpr ⟨f, rfl⟩, by simp⟩
    · rfl

theorem pathRelativeURLString_iff (s : String) :
    PathRelativeURLString s ↔ ∃ d : ValidPathRelative, d.render = s := by
  unfold PathRelativeURLString
  constructor
  · rintro ⟨⟨parts, hlen, hall, hs⟩, hnsw⟩
    rcases (list_all_urlPathSegment_iff parts).mp hall with ⟨segs, rfl⟩
    have hne : segs ≠ [] := by
      intro hempty; subst hempty; simp at hlen
    have hrender : String.ofList (List.intercalate ['/'] (segs.map (·.renderList))) = s := by
      simpa [ValidURLUnits.render, ValidURLUnits.renderList, renderURLUnits, List.map_map, Function.comp_def] using hs.symm
    cases segs with
    | nil => exact False.elim (hne rfl)
    | cons s0 rest =>
        cases rest with
        | nil =>
            exact ⟨⟨[s0], hne, trivial⟩, hrender⟩
        | cons s1 rest' =>
            have hnot : s0.units ≠ [] := by
              intro hu
              have hhead : (List.intercalate ['/'] ((s0 :: s1 :: rest').map (·.renderList))).head? = some '/' :=
                (intercalate_slash_head_eq_slash_iff (s0 :: s1 :: rest')).mpr hu
              cases hint : List.intercalate ['/'] ((s0 :: s1 :: rest').map (·.renderList)) with
              | nil => rw [hint] at hhead; simp at hhead
              | cons c cs =>
                  rw [hint] at hhead
                  have hc : c = '/' := Option.some.inj hhead
                  subst hc
                  have hsw : s.startsWith "/" = true := by
                    rw [string_startsWith_prefix_iff]
                    exact ⟨cs, by rw [← hrender, hint]; simp⟩
                  simp [hsw] at hnsw
            exact ⟨⟨s0 :: s1 :: rest', hne, hnot⟩, hrender⟩
  · rintro ⟨⟨segs, hne, hnot⟩, rfl⟩
    have hlen : segs.length ≥ 1 := by
      cases hs : segs with
      | nil => exact False.elim (hne hs)
      | cons _ _ => simp
    refine ⟨⟨segs.map (·.render), by simpa using hlen,
      (list_all_urlPathSegment_iff _).mpr ⟨segs, rfl⟩, ?_⟩, ?_⟩
    · simp [ValidPathRelative.render, ValidPathRelative.renderList, ValidURLUnits.render,
        ValidURLUnits.renderList, renderURLUnits, List.map_map, Function.comp_def]
    · rw [Bool.eq_false_iff]
      intro hsw
      rcases (string_startsWith_prefix_iff _ _).mp hsw with ⟨rest, hlist⟩
      simp only [ValidPathRelative.render, ValidPathRelative.renderList, String.toList_ofList] at hlist
      have hhead : (List.intercalate ['/'] (segs.map (·.renderList))).head? = some '/' := by
        simp [hlist]
      rw [intercalate_slash_head_eq_slash_iff] at hhead
      cases segs with
      | nil => simp at hhead
      | cons s0 rs =>
          cases rs with
          | nil => simp at hhead
          | cons s1 rs' =>
              exact hnot hhead

private theorem scanSchemePrefixList_ne_none_iff (cs : List Char) :
    scanSchemePrefixList cs ≠ none ↔
      ∃ pre post : String, (∃ sch : String, URLSchemeString sch ∧ pre = sch ++ ":") ∧
        String.ofList cs = pre ++ post := by
  constructor
  · intro hne
    cases cs with
    | nil => simp [scanSchemePrefixList] at hne
    | cons c0 rest =>
        simp only [scanSchemePrefixList] at hne
        by_cases ha : isASCIIAlpha c0 = true
        · simp only [ha, ↓reduceIte] at hne
          cases hsp : Bikeshed2Lean.splitFirst (fun c => !isURLSchemeContinuationChar c) rest with
          | mk tail opt =>
              rw [hsp] at hne
              cases opt with
              | none => simp at hne
              | some p =>
                  rcases p with ⟨c, afterColon⟩
                  by_cases hc : c = ':'
                  · subst hc
                    have hsplit := (splitFirstChar_eq_some_iff (fun c => !isURLSchemeContinuationChar c) rest tail ':' afterColon).mp hsp
                    have hsch : URLSchemeString (String.ofList (c0 :: tail)) := by
                      refine ⟨String.singleton c0, String.ofList tail, ⟨c0, rfl, ha⟩, ?_, ?_⟩
                      · intro x hx
                        simp only [String.toList_ofList] at hx
                        have hf : isURLSchemeContinuationChar x = true := by simpa using hsplit.2.1 x hx
                        exact hf
                      · apply String.ext; simp
                    refine ⟨String.ofList (c0 :: tail) ++ ":", String.ofList afterColon,
                      ⟨String.ofList (c0 :: tail), hsch, rfl⟩, ?_⟩
                    apply String.ext
                    simp [hsplit.1, List.append_assoc]
                  · simp [hc] at hne
        · simp [ha] at hne
  · rintro ⟨pre, post, ⟨sch, hsch, rfl⟩, hcs⟩
    rcases (urlSchemeString_iff sch).mp hsch with ⟨⟨raw, hv⟩, rfl⟩
    unfold isURLSchemeString at hv
    cases hraw : raw.toList with
    | nil => simp [hraw] at hv
    | cons c0 tail =>
        simp only [hraw, Bool.and_eq_true, List.all_eq_true] at hv
        have hlist := congrArg String.toList hcs
        simp only [String.toList_ofList, String.toList_append, hraw, List.cons_append] at hlist
        rw [hlist]
        unfold scanSchemePrefixList
        simp only [hv.1, ↓reduceIte]
        have hcolon : (!isURLSchemeContinuationChar ':') = true := by decide
        have hsp : Bikeshed2Lean.splitFirst (fun c => !isURLSchemeContinuationChar c) (tail ++ ":".toList ++ post.toList) =
            (tail, some (':', post.toList)) := by
          rw [splitFirstChar_eq_some_iff]
          refine ⟨by simp [List.append_assoc], ?_, hcolon⟩
          intro x hx
          simp [hv.2 x hx]
        rw [hsp]
        simp

theorem pathRelativeSchemeLessURLString_iff (s : String) :
    PathRelativeSchemeLessURLString s ↔ ∃ d : ValidPathRelativeSchemeLess, d.render = s := by
  unfold PathRelativeSchemeLessURLString
  constructor
  · rintro ⟨hpr, hnosch⟩
    rcases (pathRelativeURLString_iff s).mp hpr with ⟨pr, rfl⟩
    have hnone : scanSchemePrefixList pr.renderList = none := by
      cases hsc : scanSchemePrefixList pr.renderList with
      | none => rfl
      | some res =>
          exfalso
          exact hnosch ((scanSchemePrefixList_ne_none_iff pr.renderList).mp (by simp [hsc]))
    exact ⟨⟨pr, hnone⟩, rfl⟩
  · rintro ⟨⟨pr, hnone⟩, rfl⟩
    refine ⟨(pathRelativeURLString_iff _).mpr ⟨pr, rfl⟩, ?_⟩
    intro hex
    exact ((scanSchemePrefixList_ne_none_iff pr.renderList).mpr hex) hnone

theorem relativeURLString_iff (base : Option URLRecord) (s : String) :
    RelativeURLString base s ↔
      ∃ (body : ValidRelativeBody base) (q? : Option ValidURLQuery),
        body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") = s := by
  unfold RelativeURLString
  constructor
  · rintro ⟨s48, s52, hbody, hq, hs⟩
    have hq' : ∃ q? : Option ValidURLQuery, (q?.map (fun q => "?" ++ q.render) |>.getD "") = s52 := by
      rcases hq with rfl | ⟨s53, hqs, rfl⟩
      · exact ⟨none, rfl⟩
      · rcases (urlQueryString_iff s53).mp hqs with ⟨q, rfl⟩
        exact ⟨some q, rfl⟩
    rcases hq' with ⟨q?, rfl⟩
    have hbody' : ∃ body : ValidRelativeBody base, body.render = s48 := by
      rcases hbody with h1 | h2 | ⟨b, hb, hsp, hsr⟩ | ⟨b, hb, hf, hsf⟩ | ⟨b, hb, hnsp, hsr⟩
      · rcases (pathAbsoluteNonAuthorityorityURLString_iff s48).mp h1 with ⟨pa, rfl⟩
        exact ⟨.pathAbsoluteNonAuthority pa, rfl⟩
      · rcases (pathRelativeSchemeLessURLString_iff s48).mp h2 with ⟨pr, rfl⟩
        exact ⟨.pathRelativeSchemeLess pr, rfl⟩
      · rcases (schemeRelativeSpecialURLString_iff s48).mp hsr with ⟨sr, rfl⟩
        exact ⟨.schemeRelativeSpecial b hb hsp sr, rfl⟩
      · rcases (schemeRelativeFileURLString_iff s48).mp hsf with ⟨sf, rfl⟩
        exact ⟨.schemeRelativeFile b hb hf sf, rfl⟩
      · rcases (schemeRelativeURLString_iff s48).mp hsr with ⟨sr, rfl⟩
        have hns : isSpecialScheme b.scheme = false := by
          cases h : isSpecialScheme b.scheme
          · rfl
          · exact False.elim (hnsp.1 ⟨h, hnsp.2⟩)
        exact ⟨.schemeRelative b hb hns sr, rfl⟩
    rcases hbody' with ⟨body, rfl⟩
    exact ⟨body, q?, hs.symm⟩
  · rintro ⟨body, q?, rfl⟩
    refine ⟨body.render, q?.map (fun q => "?" ++ q.render) |>.getD "", ?_, ?_, ?_⟩
    · cases body with
      | pathAbsoluteNonAuthority pa => exact Or.inl ((pathAbsoluteNonAuthorityorityURLString_iff _).mpr ⟨pa, rfl⟩)
      | pathRelativeSchemeLess pr => exact Or.inr (Or.inl ((pathRelativeSchemeLessURLString_iff _).mpr ⟨pr, rfl⟩))
      | schemeRelativeSpecial b hb hsp sr =>
          exact Or.inr (Or.inr (Or.inl ⟨b, hb, hsp, (schemeRelativeSpecialURLString_iff _).mpr ⟨sr, rfl⟩⟩))
      | schemeRelativeFile b hb hf sf =>
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb, hf, (schemeRelativeFileURLString_iff _).mpr ⟨sf, rfl⟩⟩)))
      | schemeRelative b hb hnsp sr =>
          have hcond : ¬(isSpecialScheme b.scheme = true ∧ b.scheme.val ≠ "file") ∧ ¬(b.scheme.val = "file") := by
            refine ⟨(fun h => by rw [h.1] at hnsp; cases hnsp), fun hf => ?_⟩
            simp [isSpecialScheme, hf] at hnsp
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hb, hcond, (schemeRelativeURLString_iff _).mpr ⟨sr, rfl⟩⟩)))
    · cases q? with
      | none => exact Or.inl rfl
      | some q => exact Or.inr ⟨q.render, (urlQueryString_iff _).mpr ⟨q, rfl⟩, by simp⟩
    · rfl

theorem relativeURLWithFragmentString_iff (base : Option URLRecord) (s : String) :
    RelativeURLWithFragmentString base s ↔
      ∃ d : ValidRelativeURLWithFragment true base, d.render = s := by
  unfold RelativeURLWithFragmentString
  constructor
  · rintro ⟨_, (⟨b1, hb1, hop, ⟨s54, hf, rfl⟩⟩ | ⟨b1, hb1, hnop, ⟨s56, s57, hrel, hf, rfl⟩⟩)⟩
    · rcases (urlFragmentString_iff s54).mp hf with ⟨f, rfl⟩
      exact ⟨.opaqueBaseFragment b1 hb1 hop f, rfl⟩
    · rcases (relativeURLString_iff base s56).mp hrel with ⟨body, q?, rfl⟩
      have hf' : ∃ frag? : Option ValidURLFragment, (frag?.map (fun f => "#" ++ f.render) |>.getD "") = s57 := by
        rcases hf with rfl | ⟨s58, hfrag, rfl⟩
        · exact ⟨none, rfl⟩
        · rcases (urlFragmentString_iff s58).mp hfrag with ⟨f, rfl⟩
          exact ⟨some f, rfl⟩
      rcases hf' with ⟨frag?, rfl⟩
      have hbase : base.isSome = true ∧ ∀ b, base = some b → ¬ b.opaquePath := by
        refine ⟨by simp [hb1], fun b hb => ?_⟩
        rw [hb1] at hb; cases hb; simp [hnop]
      exact ⟨.nonOpaqueBase hbase body q? frag?, rfl⟩
  · rintro ⟨d, rfl⟩
    cases d with
    | opaqueBaseFragment b hb hop frag =>
        exact ⟨by simp [hb], Or.inl ⟨b, hb, hop, ⟨frag.render, (urlFragmentString_iff _).mpr ⟨frag, rfl⟩, rfl⟩⟩⟩
    | nonOpaqueBase hbase body q? frag? =>
        rcases Option.isSome_iff_exists.mp hbase.1 with ⟨b, hb⟩
        have hnop : b.opaquePath = false := Bool.eq_false_iff.mpr (hbase.2 b hb)
        refine ⟨hbase.1, Or.inr ⟨b, hb, hnop,
          ⟨body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD ""),
           frag?.map (fun f => "#" ++ f.render) |>.getD "",
           (relativeURLString_iff base _).mpr ⟨body, q?, rfl⟩, ?_, ?_⟩⟩⟩
        · cases frag? with
          | none => exact Or.inl rfl
          | some f => exact Or.inr ⟨f.render, (urlFragmentString_iff _).mpr ⟨f, rfl⟩, by simp⟩
        · rfl

theorem validURLString_iff (base : Option URLRecord) (s : String) :
    ValidURLString base s ↔ ∃ d : ValidURLDerivation base, d.render = s := by
  unfold ValidURLString
  constructor
  · rintro (habs | ⟨_, hrel⟩)
    · rcases (absoluteURLWithFragmentString_iff s).mp habs with ⟨abs, frag?, rfl⟩
      exact ⟨.absolute abs frag?, rfl⟩
    · rcases (relativeURLWithFragmentString_iff base s).mp hrel with ⟨rel, rfl⟩
      exact ⟨.relative rel, rfl⟩
  · rintro ⟨d, rfl⟩
    cases d with
    | absolute abs frag? =>
        exact Or.inl ((absoluteURLWithFragmentString_iff _).mpr ⟨abs, frag?, rfl⟩)
    | relative rel =>
        have hsome : base.isSome = true := by
          cases rel with
          | opaqueBaseFragment _ hb _ _ => simp [hb]
          | nonOpaqueBase hbase _ _ _ => exact hbase.1
        exact Or.inr ⟨hsome, (relativeURLWithFragmentString_iff base _).mpr ⟨rel, rfl⟩⟩

end

end URL.Proofs

