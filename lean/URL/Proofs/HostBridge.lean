import URL.Spec.HostParser
import URL.Proofs.InfraLemmas

/-!
Bridges `URL.Spec.ipv6Parser` and `URL.Spec.hostParser` to index-based reference forms
(`ipv6Parser_ref`, `hostParser_ref`) for clean proof transport in `URL.Proofs.HostEquiv`
and `URL.Proofs.ParserBridge`.
-/

namespace URL.Proofs

open URL.Spec

theorem drop_succ_of_lt {α : Type} {xs : List α} {i : Nat} (h : i < xs.length) :
    xs.drop i = xs[i] :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x rest ih =>
      cases i with
      | zero => simp
      | succ k => exact ih (by simpa using h)

theorem drop_eq_nil_of_ge {α : Type} {xs : List α} {i : Nat} (h : xs.length ≤ i) :
    xs.drop i = [] :=
  List.drop_eq_nil_iff.mpr h

/-! ## Reference Index-Based IPv6 Helpers -/

def scanHex4Aux (cs : List Char) (ptr val len : Nat) : Nat × Nat × Nat :=
  if _hlen : len < 4 then
    if _hptr : ptr < cs.length then
      let ch := cs[ptr]
      if isASCIIHexDigit ch then
        scanHex4Aux cs (ptr + 1) (val * 16 + hexDigitVal ch) (len + 1)
      else
        (val, len, ptr)
    else
      (val, len, ptr)
  else
    (val, len, ptr)
termination_by 4 - len

theorem scanHex4Aux_bounds (cs : List Char) (ptr val len : Nat) (hptr : ptr ≤ cs.length) :
    let res := scanHex4Aux cs ptr val len
    ptr ≤ res.2.2 ∧ res.2.2 ≤ cs.length ∧ (len ≤ 4 → res.2.1 ≤ 4) ∧
      len ≤ res.2.1 ∧ (res.2.2 = ptr ↔ res.2.1 = len) := by
  unfold scanHex4Aux
  split
  · next hlen =>
    split
    · next hlt =>
      dsimp only
      split
      · have ih := scanHex4Aux_bounds cs (ptr + 1) (val * 16 + hexDigitVal cs[ptr]) (len + 1) hlt
        refine ⟨by omega, ih.2.1, fun _ => ih.2.2.1 (by omega), by omega, ?_⟩
        constructor <;> intro h <;> omega
      · exact ⟨Nat.le_refl _, hptr, id, Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · exact ⟨Nat.le_refl _, hptr, id, Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · exact ⟨Nat.le_refl _, hptr, id, Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩
termination_by 4 - len

def scanIPv4InIPv6Octet (cs : List Char) (ptr : Nat) (acc : Option Nat) :
    Option (Nat × Nat) × Option ValidationError :=
  if _hptr : ptr < cs.length then
    let ch := cs[ptr]
    if isASCIIDigit ch then
      let d := decDigitVal ch
      match acc with
      | none => scanIPv4InIPv6Octet cs (ptr + 1) (some d)
      | some v =>
          if v == 0 then
            (none, some .ipv4InIPv6InvalidCodePoint)
          else
            let nv := v * 10 + d
            if nv > 255 then
              (none, some .ipv4InIPv6OutOfRangePart)
            else
              scanIPv4InIPv6Octet cs (ptr + 1) (some nv)
    else
      match acc with
      | none => (none, some .ipv4InIPv6InvalidCodePoint)
      | some v => (some (v, ptr), none)
  else
    match acc with
    | none => (none, some .ipv4InIPv6InvalidCodePoint)
    | some v => (some (v, ptr), none)
termination_by cs.length - ptr

private theorem decDigitVal_le_9 (c : Char) : decDigitVal c ≤ 9 := by
  unfold decDigitVal isASCIIDigit
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · omega

theorem scanIPv4InIPv6Octet_bounds (cs : List Char) (ptr : Nat) (acc : Option Nat)
    (hptr : ptr ≤ cs.length) (hacc : ∀ v, acc = some v → v ≤ 255) :
    ∀ v nextPtr, (scanIPv4InIPv6Octet cs ptr acc).1 = some (v, nextPtr) →
        (acc.isNone → ptr < nextPtr) ∧ ptr ≤ nextPtr ∧ nextPtr ≤ cs.length ∧ v ≤ 255 := by
  intro v nextPtr hres
  unfold scanIPv4InIPv6Octet at hres
  split at hres
  · next hlt =>
    dsimp only at hres
    split at hres
    · cases acc with
      | none =>
          dsimp only at hres
          have hd : decDigitVal cs[ptr] ≤ 255 := Nat.le_trans (decDigitVal_le_9 _) (by omega)
          have ih := scanIPv4InIPv6Octet_bounds cs (ptr + 1) (some (decDigitVal cs[ptr])) hlt (fun _ h => by cases h; exact hd) v nextPtr hres
          simp only [Option.isNone_none]
          exact ⟨fun _ => by omega, by omega, by omega, by omega⟩
      | some a =>
          dsimp only at hres
          split at hres
          · simp at hres
          · split at hres
            · simp at hres
            · have ih := scanIPv4InIPv6Octet_bounds cs (ptr + 1) (some (a * 10 + decDigitVal cs[ptr])) hlt (fun _ h => by cases h; omega) v nextPtr hres
              simp only [Option.isNone_some, Bool.false_eq_true, false_implies, true_and]
              omega
    · cases acc with
      | none => simp at hres
      | some _ =>
          cases hres
          simp only [Option.isNone_some, Bool.false_eq_true, false_implies, true_and]
          exact ⟨Nat.le_refl _, hptr, hacc v rfl⟩
  · cases acc with
    | none => simp at hres
    | some _ =>
        cases hres
        simp only [Option.isNone_some, Bool.false_eq_true, false_implies, true_and]
        exact ⟨Nat.le_refl _, hptr, hacc v rfl⟩
termination_by cs.length - ptr

def ipv4InIPv6Loop_ref (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex numbersSeen : Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat) × List ValidationError :=
  if hptr : ptr < cs.length then
    if numbersSeen == 0 || (cs[ptr] == '.' && numbersSeen < 4) then
      let octPtr := if numbersSeen > 0 then ptr + 1 else ptr
      have hoct : octPtr ≤ cs.length := by
        dsimp only [octPtr]
        split <;> omega
      let res := scanIPv4InIPv6Octet cs octPtr none
      match ho : res.1 with
      | none => (none, errs ++ res.2.toList)
      | some (ipv4Piece, nextPtr) =>
          have hb : ptr < nextPtr := by
            have h := (scanIPv4InIPv6Octet_bounds cs octPtr none hoct (fun _ h => by cases h) ipv4Piece nextPtr ho).1 rfl
            dsimp only [octPtr] at h
            split at h <;> omega
          let curVal := (address[pieceIndex]?.getD 0).toNat
          let address' := address.set pieceIndex (UInt16.ofNat (curVal * 0x100 + ipv4Piece))
          let numbersSeen' := numbersSeen + 1
          let pieceIndex' := if numbersSeen' == 2 || numbersSeen' == 4 then pieceIndex + 1 else pieceIndex
          ipv4InIPv6Loop_ref cs nextPtr address' pieceIndex' numbersSeen' errs
    else
      (none, errs ++ [.ipv4InIPv6InvalidCodePoint])
  else
    if numbersSeen != 4 then
      (none, errs ++ [.ipv4InIPv6TooFewParts])
    else
      (some (address, pieceIndex), errs)
termination_by cs.length - ptr

def ipv6Loop_ref (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex : Nat) (compress : Option Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat × Option Nat) × List ValidationError :=
  if hptr : ptr < cs.length then
    if pieceIndex == 8 then
      (none, errs ++ [.ipv6TooManyPieces])
    else if cs[ptr] == ':' then
      if compress.isSome then
        (none, errs ++ [.ipv6MultipleCompression])
      else
        let pieceIndex' := pieceIndex + 1
        ipv6Loop_ref cs (ptr + 1) address pieceIndex' (some pieceIndex') errs
    else
      match hscan : scanHex4Aux cs ptr 0 0 with
      | (value, length, nextPtr) =>
        have hnp_ge : ptr ≤ nextPtr := by
          have hb := (scanHex4Aux_bounds cs ptr 0 0 (Nat.le_of_lt hptr)).1
          rw [hscan] at hb
          exact hb
        if hnp : nextPtr < cs.length then
          let ch := cs[nextPtr]
          if ch == '.' then
            if length == 0 then
              (none, errs ++ [.ipv4InIPv6InvalidCodePoint])
            else if pieceIndex > 6 then
              (none, errs ++ [.ipv4InIPv6TooManyPieces])
            else
              let (v4res, errs') := ipv4InIPv6Loop_ref cs ptr address pieceIndex 0 errs
              match v4res with
              | none => (none, errs')
              | some (addr', pIdx') => (some (addr', pIdx', compress), errs')
          else if ch == ':' then
            if hge : nextPtr + 1 ≥ cs.length then
              (none, errs ++ [.ipv6InvalidCodePoint])
            else
              have _hterm : cs.length - (nextPtr + 1) < cs.length - ptr := by omega
              let errs' := if length > 1 && value < pow16 (length - 1) then errs ++ [.ipv6PieceLeadingZero] else errs
              let address' := address.set pieceIndex (UInt16.ofNat value)
              ipv6Loop_ref cs (nextPtr + 1) address' (pieceIndex + 1) compress errs'
          else
            (none, errs ++ [.ipv6InvalidCodePoint])
        else
          have _hterm : cs.length - nextPtr < cs.length - ptr := by omega
          let errs' := if length > 1 && value < pow16 (length - 1) then errs ++ [.ipv6PieceLeadingZero] else errs
          let address' := address.set pieceIndex (UInt16.ofNat value)
          ipv6Loop_ref cs nextPtr address' (pieceIndex + 1) compress errs'
  else
    (some (address, pieceIndex, compress), errs)
termination_by cs.length - ptr

def ipv6CompressSwapLoop_ref (address : List UInt16) (compress pieceIndex swaps : Nat) : List UInt16 :=
  if hstop : pieceIndex == 0 || swaps == 0 then
    address
  else
    have hswaps : swaps > 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hstop
      exact Nat.pos_of_ne_zero hstop.2
    let j := compress + swaps - 1
    let ai := address[pieceIndex]?.getD 0
    let aj := address[j]?.getD 0
    let addr1 := address.set pieceIndex aj
    let addr2 := addr1.set j ai
    ipv6CompressSwapLoop_ref addr2 compress (pieceIndex - 1) (swaps - 1)
termination_by swaps

def ipv6Parser_ref (inp : String) : ParseOutcome (List UInt16) :=
  let cs := inp.toList
  let address0 : List UInt16 := List.replicate 8 0
  let step5? : Option (Nat × Nat × Option Nat) :=
    match cs with
    | ':' :: ':' :: _ => some (2, 1, some 1)
    | ':' :: _ => none
    | _ => some (0, 0, none)
  match step5? with
  | none => ⟨none, [.ipv6InvalidCompression]⟩
  | some (ptr0, pieceIndex0, compress0) =>
      let (loopRes, errs1) := ipv6Loop_ref cs ptr0 address0 pieceIndex0 compress0 []
      match loopRes with
      | none => ⟨none, errs1⟩
      | some (addr1, pieceIndex1, compress1) =>
          match compress1 with
          | some cIdx =>
              let swaps := pieceIndex1 - cIdx
              let addr2 := ipv6CompressSwapLoop_ref addr1 cIdx 7 swaps
              ⟨some addr2, errs1⟩
          | none =>
              if pieceIndex1 != 8 then
                ⟨none, errs1 ++ [.ipv6TooFewPieces]⟩
              else
                ⟨some addr1, errs1⟩

def checkURLUnitsErrors : List Char → List ValidationError
  | [] => []
  | c :: rest =>
      let e1 := if !isURLCodePoint c && c != '%' then [.invalidURLUnit] else []
      let e2 :=
        if c == '%' then
          match rest with
          | h1 :: h2 :: _ => if isASCIIHexDigit h1 && isASCIIHexDigit h2 then [] else [.invalidURLUnit]
          | _ => [.invalidURLUnit]
        else []
      e1 ++ e2 ++ checkURLUnitsErrors rest

theorem opaqueHostUnitsErrors_eq_nil_iff (cs : List Char) :
    opaqueHostUnitsErrors cs = [] ↔ checkURLUnitsErrors cs = [] := by
  induction cs with
  | nil => simp [opaqueHostUnitsErrors, hasNonURLUnitChar, hasInvalidPctUnit, checkURLUnitsErrors]
  | cons c rest ih =>
      simp only [opaqueHostUnitsErrors, hasNonURLUnitChar, hasInvalidPctUnit, checkURLUnitsErrors]
      by_cases h1 : (!isURLCodePoint c && c != '%') = true
      · simp [h1]
      · have h1f : (!isURLCodePoint c && c != '%') = false := Bool.eq_false_iff.mpr h1
        by_cases hc : c = '%'
        · subst hc
          cases rest with
          | nil => simp
          | cons a tl =>
            cases tl with
            | nil => simp
            | cons b bs =>
              by_cases hx : (isASCIIHexDigit a && isASCIIHexDigit b) = true
              · simp only [h1f, Bool.false_or, beq_self_eq_true, ↓reduceIte, hx, Bool.not_true]
                simpa [opaqueHostUnitsErrors, List.append_eq_nil_iff] using ih
              · have hxf : (isASCIIHexDigit a && isASCIIHexDigit b) = false := Bool.eq_false_iff.mpr hx
                simp [hxf]
        · have hcf : (c == '%') = false := beq_false_of_ne hc
          simp only [h1f, Bool.false_or, hcf, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          simpa [opaqueHostUnitsErrors, List.append_eq_nil_iff] using ih

/-- Unmodified `url/url.bs` host parser checking `domain` instead of `inp` before IPv4 parsing
    (used exclusively for gap counterexamples in `Counterexamples.lean`). -/
def hostParser_unmodified (uts : UTS46) (inp : String) (isOpaque : Bool) : ParseOutcome Host :=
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
      let domRes := domainParser uts.toOracle domain false
      let errs2 := errs1 ++ domRes.errors
      match domRes.value with
      | none => ⟨none, errs2⟩
      | some asciiDomain =>
          if endsInNumber asciiDomain then
            let errs3 := if !isASCIIString domain then errs2 ++ [.ipv4NonASCIIInput] else errs2
            let v4Res := ipv4Parser asciiDomain
            ⟨v4Res.value.map .ipv4, errs3 ++ v4Res.errors⟩
          else
            ⟨some (.domain asciiDomain), errs2⟩

/-! ## Equivalence Proofs: `URL.Spec.ipv6Parser = ipv6Parser_ref` -/

theorem scanHexPiece_eq (cs : List Char) (ptr val len : Nat)
    (_hptr : ptr ≤ cs.length) (hlen : len ≤ 4) :
    let r := scanHex4Aux cs ptr val len
    scanHexPiece (4 - len) (cs.drop ptr) val len = (r.1, r.2.1, cs.drop r.2.2) := by
  unfold scanHex4Aux
  by_cases hl : len < 4
  · have hstep : ∃ k, 4 - len = k + 1 := ⟨3 - len, by omega⟩
    rcases hstep with ⟨k, hk⟩
    simp only [hl, ↓reduceDIte]
    by_cases hp : ptr < cs.length
    · rw [drop_succ_of_lt hp, hk, scanHexPiece.eq_def]
      simp only [hp, ↓reduceDIte]
      by_cases hd : isASCIIHexDigit cs[ptr]
      · simp only [hd, ↓reduceIte]
        have hk' : 4 - (len + 1) = k := by omega
        have ih := scanHexPiece_eq cs (ptr + 1) (val * 16 + hexDigitVal cs[ptr]) (len + 1) hp hl
        simpa [hk'] using ih
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        rw [← drop_succ_of_lt hp]
    · have hge : cs.length ≤ ptr := Nat.le_of_not_lt hp
      rw [drop_eq_nil_of_ge hge, hk, scanHexPiece.eq_def]
      simp only [hp, ↓reduceDIte, drop_eq_nil_of_ge hge]
  · have heq4 : len = 4 := by omega
    subst heq4
    rw [scanHexPiece.eq_def]
    simp only [Nat.sub_self, hl, ↓reduceDIte]
termination_by 4 - len

theorem scanIPv4Octet_eq (cs : List Char) (ptr : Nat) (acc : Option Nat) :
    scanIPv4Octet (cs.drop ptr) acc =
      match scanIPv4InIPv6Octet cs ptr acc with
      | (some (v, nextPtr), err?) => (some (v, cs.drop nextPtr), err?)
      | (none, err?) => (none, err?) := by
  unfold scanIPv4InIPv6Octet
  by_cases hp : ptr < cs.length
  · rw [drop_succ_of_lt hp, scanIPv4Octet.eq_def]
    simp only [hp, ↓reduceDIte]
    by_cases hd : isASCIIDigit cs[ptr]
    · simp only [hd, ↓reduceIte]
      cases acc with
      | none =>
          exact scanIPv4Octet_eq cs (ptr + 1) (some (decDigitVal cs[ptr]))
      | some v =>
          by_cases hv0 : v == 0
          · simp [hv0]
          · by_cases hgt : v * 10 + decDigitVal cs[ptr] > 255
            · simp [hv0, hgt]
            · simp only [hv0, Bool.false_eq_true, ↓reduceIte, hgt]
              exact scanIPv4Octet_eq cs (ptr + 1) (some (v * 10 + decDigitVal cs[ptr]))
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases acc with
      | none => rfl
      | some v =>
          simp only
          rw [← drop_succ_of_lt hp]
  · have hge : cs.length ≤ ptr := Nat.le_of_not_lt hp
    rw [drop_eq_nil_of_ge hge, scanIPv4Octet.eq_def]
    simp only [hp, ↓reduceDIte]
    cases acc <;> simp [drop_eq_nil_of_ge hge]
termination_by cs.length - ptr

theorem parseIPv4InIPv6_eq (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex numbersSeen : Nat) (errs : List ValidationError)
    (hptr : ptr ≤ cs.length) (hseen : numbersSeen ≤ 4) :
    parseIPv4InIPv6 (cs.drop ptr) address pieceIndex numbersSeen errs =
      ipv4InIPv6Loop_ref cs ptr address pieceIndex numbersSeen errs := by
  unfold ipv4InIPv6Loop_ref
  by_cases hp : ptr < cs.length
  · rw [drop_succ_of_lt hp, parseIPv4InIPv6.eq_def]
    simp only [hp, ↓reduceDIte]
    by_cases hge4 : numbersSeen ≥ 4
    · have hns4 : numbersSeen = 4 := by omega
      subst hns4
      simp
    · simp only [hge4, ↓reduceDIte]
      by_cases hcond : (numbersSeen == 0 || cs[ptr] == '.') = true
      · have hcond_ref : (numbersSeen == 0 || (cs[ptr] == '.' && numbersSeen < 4)) = true := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcond ⊢
          rcases hcond with h0 | hdot
          · exact Or.inl h0
          · exact Or.inr ⟨hdot, by omega⟩
        simp only [hcond, ↓reduceIte, hcond_ref]
        have hoct : (if numbersSeen > 0 then ptr + 1 else ptr) ≤ cs.length := by split <;> omega
        have hoct_rem : (if numbersSeen > 0 then cs.drop (ptr + 1) else cs[ptr] :: cs.drop (ptr + 1)) =
            cs.drop (if numbersSeen > 0 then ptr + 1 else ptr) := by
          split
          · rfl
          · exact (drop_succ_of_lt hp).symm
        rw [hoct_rem, scanIPv4Octet_eq cs _ none]
        cases hres : scanIPv4InIPv6Octet cs (if numbersSeen > 0 then ptr + 1 else ptr) none with
        | mk opt err? =>
            cases opt with
            | none => simp
            | some p =>
                rcases p with ⟨ipv4Piece, nextPtr⟩
                have hbd := scanIPv4InIPv6Octet_bounds cs (if numbersSeen > 0 then ptr + 1 else ptr)
                  none hoct (fun _ h => by cases h) ipv4Piece nextPtr (by simp [hres])
                simp only
                exact parseIPv4InIPv6_eq cs nextPtr _ _ (numbersSeen + 1) errs hbd.2.2.1 (by omega)
      · have hcf : (numbersSeen == 0 || cs[ptr] == '.') = false := Bool.eq_false_iff.mpr hcond
        have hcf_ref : (numbersSeen == 0 || (cs[ptr] == '.' && numbersSeen < 4)) = false := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hcf ⊢
          exact ⟨hcf.1, Or.inl hcf.2⟩
        simp [hcf, hcf_ref]
  · have hge : cs.length ≤ ptr := Nat.le_of_not_lt hp
    rw [drop_eq_nil_of_ge hge, parseIPv4InIPv6.eq_def]
    simp [hp]
termination_by 4 - numbersSeen

theorem ipv6Loop_eq (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex : Nat) (compress : Option Nat) (errs : List ValidationError)
    (hptr : ptr ≤ cs.length) (hpidx : pieceIndex ≤ 8) :
    ipv6Loop (cs.drop ptr) address pieceIndex compress errs =
      ipv6Loop_ref cs ptr address pieceIndex compress errs := by
  unfold ipv6Loop_ref
  by_cases hp : ptr < cs.length
  · rw [drop_succ_of_lt hp]
    simp only [hp, ↓reduceDIte]
    by_cases hp8 : pieceIndex == 8
    · have hp8' : pieceIndex ≥ 8 := by simp only [beq_iff_eq] at hp8; omega
      rw [ipv6Loop.eq_def]
      simp [hp8, hp8']
    · have hp_lt8 : pieceIndex < 8 := by simp only [beq_iff_eq] at hp8; omega
      have hnge8 : ¬ pieceIndex ≥ 8 := by omega
      simp only [hp8, Bool.false_eq_true, ↓reduceIte]
      by_cases hcol : cs[ptr] == ':'
      · simp only [hcol, ↓reduceIte]
        rw [ipv6Loop.eq_def]
        simp only [hnge8, ↓reduceDIte, hcol, ↓reduceIte]
        cases hcmp : compress with
        | some _ => simp
        | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            exact ipv6Loop_eq cs (ptr + 1) address (pieceIndex + 1) (some (pieceIndex + 1)) errs hp hp_lt8
      · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
        have hscan_eq := scanHexPiece_eq cs ptr 0 0 hptr (by omega)
        dsimp only at hscan_eq
        cases hscan : scanHex4Aux cs ptr 0 0 with
        | mk val lenNext =>
            rcases lenNext with ⟨length, nextPtr⟩
            have hb := scanHex4Aux_bounds cs ptr 0 0 hptr
            rw [hscan] at hb hscan_eq
            dsimp only at hb hscan_eq
            rw [ipv6Loop.eq_def]
            simp only [hnge8, ↓reduceDIte, hcol, Bool.false_eq_true]
            rw [← drop_succ_of_lt hp, hscan_eq]
            dsimp only
            by_cases hnp : nextPtr < cs.length
            · rw [drop_succ_of_lt hnp]
              simp only [hnp, ↓reduceDIte]
              by_cases hdot : cs[nextPtr] == '.'
              · have hdeq : cs[nextPtr] = '.' := eq_of_beq hdot
                simp only [↓reduceIte, hdeq]
                by_cases hl0 : length == 0
                · simp [hl0]
                · simp only [hl0, Bool.false_eq_true, ↓reduceIte]
                  by_cases hpg : pieceIndex > 6
                  · simp [hpg]
                  · simp only [hpg, ↓reduceIte, beq_self_eq_true]
                    rw [parseIPv4InIPv6_eq cs ptr address pieceIndex 0 errs hptr (by omega)]
                    rfl
              · simp only [hdot, Bool.false_eq_true, ↓reduceIte]
                by_cases hcol2 : cs[nextPtr] == ':'
                · have hceq : cs[nextPtr] = ':' := eq_of_beq hcol2
                  simp only [hceq, beq_self_eq_true, ↓reduceIte]
                  by_cases hge : nextPtr + 1 ≥ cs.length
                  · rw [drop_eq_nil_of_ge hge]
                    simp [hge]
                  · have hlt2 : nextPtr + 1 < cs.length := Nat.lt_of_not_ge hge
                    rw [drop_succ_of_lt hlt2]
                    simp only [hge, ↓reduceDIte, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                    rw [← drop_succ_of_lt hlt2]
                    exact ipv6Loop_eq cs (nextPtr + 1) _ (pieceIndex + 1) compress _ (Nat.le_of_lt hlt2) hp_lt8
                · simp only [hcol2, Bool.false_eq_true, ↓reduceIte]
                  have hdne : cs[nextPtr] ≠ '.' := fun he => hdot (by simp [he])
                  have hcne : cs[nextPtr] ≠ ':' := fun he => hcol2 (by simp [he])
                  split
                  · next he => exact False.elim (hdne (List.cons.inj he).1)
                  · next he => exact False.elim (hcne (List.cons.inj he).1)
                  · next he => cases he
                  · rfl
            · have hge : cs.length ≤ nextPtr := Nat.le_of_not_lt hnp
              rw [drop_eq_nil_of_ge hge]
              simp only [hnp, ↓reduceDIte]
              have hih := ipv6Loop_eq cs nextPtr
                (address.set pieceIndex (UInt16.ofNat val)) (pieceIndex + 1) compress
                (if length > 1 && val < pow16 (length - 1) then errs ++ [.ipv6PieceLeadingZero] else errs)
                hb.2.1 hp_lt8
              rw [drop_eq_nil_of_ge hge] at hih
              exact hih
  · have hge : cs.length ≤ ptr := Nat.le_of_not_lt hp
    rw [drop_eq_nil_of_ge hge]
    simp [hp, ipv6Loop]
termination_by 9 - pieceIndex

theorem ipv6CompressSwapLoop_eq (address : List UInt16) (compress pieceIndex swaps : Nat) :
    ipv6CompressSwapLoop address compress pieceIndex swaps =
      ipv6CompressSwapLoop_ref address compress pieceIndex swaps := by
  induction swaps generalizing address pieceIndex with
  | zero =>
      unfold ipv6CompressSwapLoop ipv6CompressSwapLoop_ref
      simp
  | succ k ih =>
      unfold ipv6CompressSwapLoop ipv6CompressSwapLoop_ref
      by_cases hp : pieceIndex == 0
      · simp [hp]
      · simp only [hp, Bool.false_or, Nat.add_sub_cancel]
        exact ih _ (pieceIndex - 1)

private theorem ipv6Parser_tail_eq (rem : List Char) (cs : List Char)
    (ptr0 p0 : Nat) (c0 : Option Nat)
    (hloop : ipv6Loop rem (List.replicate 8 0) p0 c0 [] = ipv6Loop_ref cs ptr0 (List.replicate 8 0) p0 c0 []) :
    ((let (loopRes, errs) := ipv6Loop rem (List.replicate 8 0) p0 c0 []
      match loopRes with
      | none => ParseOutcome.mk none errs
      | some (addr1, pieceIndex1, compress1) =>
          match compress1 with
          | some cIdx =>
              let swaps := pieceIndex1 - cIdx
              let addr2 := ipv6CompressSwapLoop addr1 cIdx 7 swaps
              ParseOutcome.mk (some addr2) errs
          | none =>
              if pieceIndex1 != 8 then ParseOutcome.mk none (errs ++ [ValidationError.ipv6TooFewPieces])
              else ParseOutcome.mk (some addr1) errs) =
     (let (loopRes, errs1) := ipv6Loop_ref cs ptr0 (List.replicate 8 0) p0 c0 []
      match loopRes with
      | none => ParseOutcome.mk none errs1
      | some (addr1, pieceIndex1, compress1) =>
          match compress1 with
          | some cIdx =>
              let swaps := pieceIndex1 - cIdx
              ParseOutcome.mk (some (ipv6CompressSwapLoop_ref addr1 cIdx 7 swaps)) errs1
          | none =>
              if pieceIndex1 != 8 then ParseOutcome.mk none (errs1 ++ [ValidationError.ipv6TooFewPieces])
              else ParseOutcome.mk (some addr1) errs1)) := by
  dsimp only
  rw [hloop]
  cases ipv6Loop_ref cs ptr0 (List.replicate 8 0) p0 c0 [] with
  | mk opt errs =>
      cases opt with
      | none => rfl
      | some v =>
          rcases v with ⟨addr1, p1, comp1⟩
          cases comp1 with
          | none => rfl
          | some cIdx => simp only [ipv6CompressSwapLoop_eq]

theorem ipv6Parser_eq_ref (inp : String) :
    ipv6Parser inp = ipv6Parser_ref inp := by
  unfold ipv6Parser ipv6Parser_ref
  cases hcs : inp.toList with
  | nil =>
      exact ipv6Parser_tail_eq [] [] 0 0 none
        (ipv6Loop_eq [] 0 (List.replicate 8 0) 0 none [] (by simp) (by omega))
  | cons c rest =>
      by_cases hc : c = ':'
      · subst hc
        cases rest with
        | nil => rfl
        | cons c2 rest2 =>
            by_cases hc2 : c2 = ':'
            · subst hc2
              have hloop := ipv6Loop_eq (':' :: ':' :: rest2) 2 (List.replicate 8 0) 1 (some 1) [] (by simp) (by omega)
              simp only [List.drop_succ_cons, List.drop_zero] at hloop
              exact ipv6Parser_tail_eq rest2 (':' :: ':' :: rest2) 2 1 (some 1) hloop
            · have hrhs :
                  (match ':' :: c2 :: rest2 with
                    | ':' :: ':' :: _ => some (2, 1, some 1)
                    | ':' :: _ => none
                    | _ => some (0, 0, none)) = (none : Option (Nat × Nat × Option Nat)) := by
                split
                · next he => exact False.elim (hc2 (List.cons.inj (List.cons.inj he).2).1)
                · rfl
                · next _ h => exact False.elim (h _ rfl)
              simp only [hrhs]
              split
              · next he => exact False.elim (hc2 (List.cons.inj (List.cons.inj he).2).1)
              · rfl
              · next _ h => exact False.elim (h _ rfl)
      · have hloop := ipv6Loop_eq (c :: rest) 0 (List.replicate 8 0) 0 none [] (by simp) (by omega)
        simp only [List.drop_zero] at hloop
        have htail := ipv6Parser_tail_eq (c :: rest) (c :: rest) 0 0 none hloop
        have hrhs :
            (match c :: rest with
              | ':' :: ':' :: _ => some (2, 1, some 1)
              | ':' :: _ => none
              | _ => some (0, 0, none)) = some (0, 0, none) := by
          split
          · next he => exact False.elim (hc (List.cons.inj he).1)
          · next he => exact False.elim (hc (List.cons.inj he).1)
          · rfl
        simp only [hrhs]
        split
        · next he => exact False.elim (hc (List.cons.inj he).1)
        · next he => exact False.elim (hc (List.cons.inj he).1)
        · exact htail

end URL.Proofs
