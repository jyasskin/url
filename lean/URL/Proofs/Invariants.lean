module

public import URL.Proofs.PhaseParser
public import URL.Proofs.HostEquiv

/-!
# URL Representation Invariants and Parser Preservation

Proves `basicURLParserWith_preserves_invariants` and `basicURLParserFull_preserves_base_url_invariant`
for ALL non-failure parses (with or without validation errors) against the Bikeshed-compiled
`Host.Invariant`, `URLRecord.Invariant`, and `BaseURLInvariant` (`URL.Generated`) together with
`HostFnValid` (`URL.Spec`).
-/

namespace URL.Proofs

open URL

@[expose] public section

/-! ## Private Decomposition Helpers for Compiled `URLRecord.Invariant` -/

private theorem urlSchemeString_iff_bool (s : String) :
    URLSchemeString s ↔ isURLSchemeString s = true := by
  rw [urlSchemeString_iff]
  exact ⟨fun ⟨d, hd⟩ => hd ▸ d.valid, fun h => ⟨⟨s, h⟩, rfl⟩⟩

private def ValidSchemeHostPriv (scheme : Infra.ASCIIString) : Option Host → Prop
  | none => ¬ isSpecialScheme scheme
  | some .empty => scheme.val = "file" ∨ ¬ isSpecialScheme scheme
  | some (.domain d) => isSpecialScheme scheme ∧ Host.Invariant (.domain d)
  | some (.ipv4 a) => isSpecialScheme scheme ∧ Host.Invariant (.ipv4 a)
  | some (.ipv6 ps) => Host.Invariant (.ipv6 ps)
  | some (.opaque v) => ¬ isSpecialScheme scheme ∧ Host.Invariant (.opaque v)

private def ValidPathForURLPriv (u : URLRecord) : Prop :=
  match u.path with
  | .opaque _ =>
      ¬ u.isSpecial ∧ u.host = none ∧ u.username.val = "" ∧ u.password.val = "" ∧ u.port = none
  | .list _ => True

private theorem isEmptyHost_iff (h : Option Host) :
    (match h with | some .empty => true | _ => false) = true ↔ h = some .empty := by
  cases h with
  | none => simp
  | some x => cases x <;> simp

private theorem urlRecord_invariant_mk (u : URLRecord)
    (hsch : isURLSchemeString u.scheme.val = true ∧ u.scheme.val = asciiLowercase u.scheme.val)
    (hho : ValidSchemeHostPriv u.scheme u.host)
    (hcr : (u.host = none ∨ u.host = some .empty ∨ u.scheme.val = "file") →
      u.username.val = "" ∧ u.password.val = "")
    (hpo : ∀ p, u.port = some p →
      u.host.isSome ∧ u.host ≠ some .empty ∧ u.scheme.val ≠ "file" ∧
        ¬ u.opaquePath ∧ defaultPort u.scheme ≠ some p)
    (hpa : ValidPathForURLPriv u) :
    URLRecord.Invariant u := by
  refine ⟨(urlSchemeString_iff_bool u.scheme.val).mpr hsch.1, hsch.2.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc
    simp only [cannotHaveUsernamePasswordPort, Bool.or_eq_true, Option.isNone_iff_eq_none,
      beq_iff_eq] at hc
    exact hcr (by
      rcases hc with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl ((isEmptyHost_iff _).mp h2))
      · exact Or.inr (Or.inr h3))
  · cases hh : u.host with
    | none => trivial
    | some h =>
        rw [hh] at hho
        cases h with
        | domain _ => exact hho.2
        | ipv4 _ => exact hho.2
        | ipv6 _ => exact hho
        | «opaque» _ => exact hho.2
        | empty => trivial
  · intro hsp
    simp only [URLRecord.isSpecial] at hsp
    cases hh : u.host with
    | none =>
        rw [hh] at hho
        exact False.elim (hho hsp)
    | some h =>
        rw [hh] at hho
        refine ⟨rfl, ?_, ?_⟩
        · intro v heq
          simp only [Option.some.injEq] at heq
          subst heq
          exact hho.1 hsp
        · intro heq
          simp only [Option.some.injEq] at heq
          subst heq
          rcases hho with hf | hnsp
          · exact hf
          · exact False.elim (hnsp hsp)
  · intro hnsp
    have hsp_f : isSpecialScheme u.scheme = false := by
      simpa [URLRecord.isNotSpecial, URLRecord.isSpecial] using hnsp
    cases hh : u.host with
    | none => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | some h =>
        rw [hh] at hho
        cases h with
        | domain d =>
            have : isSpecialScheme u.scheme = true := hho.1
            rw [hsp_f] at this; cases this
        | ipv4 a =>
            have : isSpecialScheme u.scheme = true := hho.1
            rw [hsp_f] at this; cases this
        | ipv6 _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
        | «opaque» _ => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
        | empty => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · intro hps
    cases hpt : u.port with
    | none => simp [hpt] at hps
    | some p =>
        rcases hpo p hpt with ⟨hhs, hne, hnf, hnop, hnd⟩
        refine ⟨Bool.eq_false_iff.mpr hnop, ?_, fun heq => hnd heq.symm⟩
        have hneq_f : (u.scheme.val == "file") = false :=
          Bool.eq_false_iff.mpr (fun heq => hnf (eq_of_beq heq))
        cases hh : u.host with
        | none => simp [hh] at hhs
        | some x => cases x <;> simp [cannotHaveUsernamePasswordPort, hh, hneq_f] at hne ⊢
  · intro hsp
    cases hup : u.path with
    | list _ => rfl
    | «opaque» op =>
        unfold ValidPathForURLPriv at hpa
        rw [hup] at hpa
        exact False.elim (hpa.1 hsp)
  · intro hop
    cases hup : u.path with
    | list _ => simp [URLRecord.opaquePath, hup] at hop
    | «opaque» op =>
        unfold ValidPathForURLPriv at hpa
        rw [hup] at hpa
        exact hpa.2

private theorem urlRecord_invariant_elim {u : URLRecord} (h : URLRecord.Invariant u) :
    (isURLSchemeString u.scheme.val = true ∧ u.scheme.val = asciiLowercase u.scheme.val) ∧
    ValidSchemeHostPriv u.scheme u.host ∧
    ((u.host = none ∨ u.host = some .empty ∨ u.scheme.val = "file") →
      u.username.val = "" ∧ u.password.val = "") ∧
    (∀ p, u.port = some p →
      u.host.isSome ∧ u.host ≠ some .empty ∧ u.scheme.val ≠ "file" ∧
        ¬ u.opaquePath ∧ defaultPort u.scheme ≠ some p) ∧
    ValidPathForURLPriv u := by
  rcases h with ⟨hsch1, hsch2, hcr, hhost_inv, hsp_host, hnsp_host, hport, hsp_list, hop_path⟩
  refine ⟨⟨(urlSchemeString_iff_bool u.scheme.val).mp hsch1, hsch2.symm⟩, ?_, ?_, ?_, ?_⟩
  · cases hh : u.host with
    | none =>
        intro hsp
        have h1 := (hsp_host hsp).1
        simp [hh] at h1
    | some h =>
        simp only [hh, Option.elim_some] at hhost_inv
        cases h with
        | domain d =>
            refine ⟨?_, hhost_inv⟩
            cases hs : isSpecialScheme u.scheme
            · have hns : u.isNotSpecial = true := by simp [URLRecord.isNotSpecial, URLRecord.isSpecial, hs]
              exact False.elim ((hnsp_host hns).1 d hh)
            · rfl
        | ipv4 a =>
            refine ⟨?_, hhost_inv⟩
            cases hs : isSpecialScheme u.scheme
            · have hns : u.isNotSpecial = true := by simp [URLRecord.isNotSpecial, URLRecord.isSpecial, hs]
              exact False.elim ((hnsp_host hns).2 a hh)
            · rfl
        | ipv6 ps => exact hhost_inv
        | «opaque» v =>
            refine ⟨?_, hhost_inv⟩
            intro hsp
            exact (hsp_host hsp).2.1 v hh
        | empty =>
            cases hs : isSpecialScheme u.scheme
            · exact Or.inr (by simp [hs])
            · exact Or.inl ((hsp_host hs).2.2 hh)
  · intro hbad
    apply hcr
    simp only [cannotHaveUsernamePasswordPort, Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq]
    rcases hbad with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ((isEmptyHost_iff _).mpr h2))
    · exact Or.inr h3
  · intro p hp
    rcases hport (by simp [hp]) with ⟨hnop, hcan, hnd⟩
    simp only [cannotHaveUsernamePasswordPort, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at hcan
    have hhs : u.host.isSome = true := by
      cases hh : u.host with
      | none => simp [hh] at hcan
      | some _ => rfl
    have hne_e : u.host ≠ some .empty := fun h => by
      rw [h] at hcan
      simp at hcan
    refine ⟨hhs, hne_e, hcan.2, by simp [hnop], fun heq => hnd (hp.trans heq.symm)⟩
  · unfold ValidPathForURLPriv
    cases hup : u.path with
    | list _ => trivial
    | «opaque» op =>
        have hop : u.opaquePath = true := by simp [URLRecord.opaquePath, hup]
        refine ⟨?_, hop_path hop⟩
        intro hsp
        have hlist := hsp_list hsp
        simp [hup] at hlist

private theorem urlRecord_invariant_with_query {u : URLRecord} (q : Option Infra.ASCIIString)
    (h : URLRecord.Invariant u) : URLRecord.Invariant { u with query := q } := by
  simpa [URLRecord.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial,
    URLRecord.opaquePath, cannotHaveUsernamePasswordPort] using h

private theorem urlRecord_invariant_with_fragment {u : URLRecord} (f : Option Infra.ASCIIString)
    (h : URLRecord.Invariant u) : URLRecord.Invariant { u with fragment := f } := by
  simpa [URLRecord.Invariant, URLRecord.isSpecial, URLRecord.isNotSpecial,
    URLRecord.opaquePath, cannotHaveUsernamePasswordPort] using h

/-! ## Host Parser Invariant Preservation -/

private theorem ipv4InIPv6Loop_length (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex numbersSeen : Nat) (errs : List ValidationError)
    (hlen : address.length = 8) {addr' : List UInt16} {pi' : Nat} {errs' : List ValidationError}
    (h : ipv4InIPv6Loop cs ptr address pieceIndex numbersSeen errs = (some (addr', pi'), errs')) :
    addr'.length = 8 := by
  unfold ipv4InIPv6Loop at h
  split at h
  · next hlt =>
    split at h
    · cases hres : scanIPv4InIPv6Octet cs (if numbersSeen > 0 then ptr + 1 else ptr) none with
      | mk opt rem =>
          cases opt with
          | none =>
              simp only [hres] at h
              cases h
          | some p =>
              rcases p with ⟨ipv4Piece, nextPtr⟩
              simp only [hres] at h
              split at h
              · next hno =>
                have hnext : ptr < nextPtr := hno.1
                let curVal := (address[pieceIndex]?.getD 0).toNat
                let address' := address.set pieceIndex (UInt16.ofNat (curVal * 0x100 + ipv4Piece))
                let numbersSeen' := numbersSeen + 1
                let pieceIndex' := if numbersSeen' == 2 || numbersSeen' == 4 then pieceIndex + 1 else pieceIndex
                have hlen' : address'.length = 8 := by simp [address', hlen]
                have _hterm : cs.length - nextPtr < cs.length - ptr := by omega
                exact ipv4InIPv6Loop_length cs nextPtr address' pieceIndex' numbersSeen' errs hlen' h
              · cases h
    · simp at h
  · split at h
    · simp at h
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨⟨rfl, _⟩, _⟩
      exact hlen
termination_by cs.length - ptr

private theorem ipv6Loop_length (cs : List Char) (ptr : Nat) (address : List UInt16)
    (pieceIndex : Nat) (compress : Option Nat) (errs : List ValidationError)
    (hlen : address.length = 8) {addr' : List UInt16} {pi' : Nat} {c' : Option Nat}
    {errs' : List ValidationError}
    (h : ipv6Loop cs ptr address pieceIndex compress errs = (some (addr', pi', c'), errs')) :
    addr'.length = 8 := by
  unfold ipv6Loop at h
  split at h
  · next hlt =>
    split at h
    · simp at h
    · split at h
      · split at h
        · simp at h
        · exact ipv6Loop_length cs (ptr + 1) address (pieceIndex + 1) (some (pieceIndex + 1)) errs hlen h
      · cases hscan : scanHex4Aux cs ptr 0 0 with
        | mk val lenNext =>
            rcases lenNext with ⟨length, nextPtr⟩
            simp only [hscan] at h
            have hbd := scanHex4Aux_complete cs ptr 0 0 (Nat.le_of_lt hlt) (by omega)
            rw [hscan] at hbd
            have hnp_ge : ptr ≤ nextPtr := by dsimp only at hbd; omega
            have hnp_le : nextPtr ≤ cs.length := hbd.2.2.2.1
            split at h
            · next hnp =>
              split at h
              · split at h
                · simp at h
                · split at h
                  · simp at h
                  · cases hv4 : ipv4InIPv6Loop cs ptr address pieceIndex 0 errs with
                    | mk opt4 es4 =>
                        simp only [hv4] at h
                        cases opt4 with
                        | none => simp at h
                        | some p4 =>
                            rcases p4 with ⟨a4, pi4⟩
                            simp only [Prod.mk.injEq, Option.some.injEq] at h
                            rcases h with ⟨⟨rfl, _, _⟩, _⟩
                            exact ipv4InIPv6Loop_length cs ptr address pieceIndex 0 errs hlen hv4
              · split at h
                · split at h
                  · simp at h
                  · split at h
                    · have _hterm : cs.length - (nextPtr + 1) < cs.length - ptr := by omega
                      let address' := address.set pieceIndex (UInt16.ofNat val)
                      have hlen' : address'.length = 8 := by simp [address', hlen]
                      exact ipv6Loop_length cs (nextPtr + 1) address' (pieceIndex + 1) compress _ hlen' h
                    · simp at h
                · simp at h
            · next hnot =>
              have hnp_eq : nextPtr = cs.length := by omega
              split at h
              · have _hterm : cs.length - nextPtr < cs.length - ptr := by omega
                let address' := address.set pieceIndex (UInt16.ofNat val)
                have hlen' : address'.length = 8 := by simp [address', hlen]
                exact ipv6Loop_length cs nextPtr address' (pieceIndex + 1) compress _ hlen' h
              · cases h
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨⟨rfl, _, _⟩, _⟩
    exact hlen
termination_by cs.length - ptr

private theorem ipv6CompressSwapLoop_length (address : List UInt16) (compress pieceIndex swaps : Nat)
    (hlen : address.length = 8) :
    (ipv6CompressSwapLoop address compress pieceIndex swaps).length = 8 := by
  unfold ipv6CompressSwapLoop
  by_cases hstop : (pieceIndex == 0 || swaps == 0) = true
  · simp [hstop, hlen]
  · have hsw : swaps > 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hstop
      exact Nat.pos_of_ne_zero hstop.2
    simp only [hstop]
    have hlen1 : (address.set pieceIndex (address[compress + swaps - 1]?.getD 0)).length = 8 := by
      simp [hlen]
    have hlen2 :
        ((address.set pieceIndex (address[compress + swaps - 1]?.getD 0)).set
          (compress + swaps - 1) (address[pieceIndex]?.getD 0)).length = 8 := by
      simp [hlen1]
    exact ipv6CompressSwapLoop_length _ compress (pieceIndex - 1) (swaps - 1) hlen2
termination_by swaps

private theorem ipv6Parser_length (inp : String) {ps : List UInt16} {errs : List ValidationError}
    (h : ipv6Parser inp = ⟨some ps, errs⟩) : ps.length = 8 := by
  rw [ipv6Parser_eq_clean] at h
  unfold ipv6ParserClean at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i ptr0 pi0 comp0 _
    cases hloop : ipv6Loop inp.toList ptr0 (List.replicate 8 0) pi0 comp0 [] with
    | mk res errs1 =>
        simp only [hloop] at h
        cases res with
        | none => simp at h
        | some triple =>
            rcases triple with ⟨addr1, pi1, comp1⟩
            have hlen1 := ipv6Loop_length inp.toList ptr0 (List.replicate 8 0) pi0 comp0 []
              (by simp) hloop
            cases comp1 with
            | none =>
                dsimp only at h
                split at h
                · simp at h
                · cases h; exact hlen1
            | some cIdx =>
                simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at h
                rcases h with ⟨rfl, _⟩
                exact ipv6CompressSwapLoop_length addr1 cIdx 7 (pi1 - cIdx) hlen1

private theorem upperHexDigitChar_no_forbidden_cases : ∀ n < 16,
    isForbiddenHostCodePoint (upperHexDigitChar n) = false := by
  intro n hn
  match n with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | 9 => decide | 10 => decide | 11 => decide
  | 12 => decide | 13 => decide | 14 => decide | 15 => decide
  | k + 16 => omega

private theorem percentEncodeByteList_not_forbiddenHostCP (b : UInt8) :
    ∀ c ∈ percentEncodeByteList b, isForbiddenHostCodePoint c = false := by
  intro c hc
  simp only [percentEncodeByteList, List.mem_cons, List.not_mem_nil, or_false] at hc
  have h16a : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  have h16b : b.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
  rcases hc with rfl | rfl | rfl
  · decide
  · exact upperHexDigitChar_no_forbidden_cases _ h16a
  · exact upperHexDigitChar_no_forbidden_cases _ h16b

private theorem utf8PercentEncodeCharList_not_forbiddenHostCP {c x : Char}
    (hc : isForbiddenHostCodePoint c = false)
    (hx : x ∈ utf8PercentEncodeCharList inC0EncodeSet c) :
    isForbiddenHostCodePoint x = false := by
  simp only [utf8PercentEncodeCharList, utf8PercentEncodeBytes, List.mem_flatMap] at hx
  rcases hx with ⟨b, hb, hxb⟩
  unfold utf8PercentEncodeByte at hxb
  split at hxb
  · exact percentEncodeByteList_not_forbiddenHostCP b x hxb
  · next hset =>
    simp only [List.mem_singleton] at hxb
    subst hxb
    have hle : b.toNat ≤ 0x7E := by
      by_cases hgt : b > 0x7E
      · have hb_lt : b.toNat < 0xD800 := by have := b.toNat_lt; omega
        have hgt' : (Char.ofNat b.toNat).toNat > 0x7E := by
          rw [char_ofNat_toNat_lt (Or.inl hb_lt)]; exact hgt
        exact False.elim (Bool.false_ne_true (by simp [inC0EncodeSet_nonASCII _ hgt'] at hset))
      · exact UInt8.not_lt.mp hgt
    have hc_le : c.toNat ≤ 0x7F := by
      have hcv := char_toNat_valid c
      unfold utf8EncodeCharList at hb
      dsimp only at hb
      split at hb
      · simp only [List.mem_singleton] at hb
        have hbn : b.toNat = c.toNat := by rw [hb, uint8_ofNat_toNat]; omega
        omega
      · split at hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> rw [uint8_ofNat_toNat] at hle <;> omega
        · split at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          · rcases hb with rfl | rfl | rfl <;> rw [uint8_ofNat_toNat] at hle <;> omega
          · rcases hb with rfl | rfl | rfl | rfl <;> rw [uint8_ofNat_toNat] at hle <;> omega
    have hb_eq : b = UInt8.ofNat c.toNat := by
      unfold utf8EncodeCharList at hb
      simp only [hc_le, ↓reduceIte, List.mem_singleton] at hb
      exact hb
    rw [hb_eq, char_ofNat_uint8_toNat hc_le]
    exact hc

private theorem utf8PercentEncodeList_not_forbiddenHostCP (cs : List Char)
    (hno : ∀ c ∈ cs, isForbiddenHostCodePoint c = false) :
    ∀ x ∈ utf8PercentEncodeList inC0EncodeSet cs, isForbiddenHostCodePoint x = false := by
  intro x hx
  induction cs with
  | nil => simp [utf8PercentEncodeList, utf8PercentEncodeBytes, utf8EncodeList] at hx
  | cons c rest ih =>
      rw [utf8PercentEncodeList_cons, List.mem_append] at hx
      rcases hx with hx1 | hx2
      · exact utf8PercentEncodeCharList_not_forbiddenHostCP (hno c (by simp)) hx1
      · exact ih (fun y hy => hno y (by simp [hy])) hx2

private theorem utf8EncodeCharList_ne_nil (c : Char) : utf8EncodeCharList c ≠ [] :=
  (utf8EncodeCharList_returns_valid_utf8_byte_ranges c).1

private theorem opaqueHostParser_valid {inp : String} {h : Host} {errs : List ValidationError}
    (ho : opaqueHostParser inp = ⟨some h, errs⟩) :
    Host.Invariant h ∧ (∀ d, h ≠ .domain d) ∧ (∀ a, h ≠ .ipv4 a) ∧ (inp ≠ "" → h ≠ .empty) := by
  rw [opaqueHostParser_eq_clean] at ho
  unfold opaqueHostParserClean at ho
  split at ho
  · simp at ho
  · next hforb =>
    have hno : ∀ c ∈ inp.toList, isForbiddenHostCodePoint c = false := by
      intro c hc
      cases hf : isForbiddenHostCodePoint c
      · rfl
      · exact False.elim (hforb (List.any_eq_true.mpr ⟨c, hc, hf⟩))
    have hnoforb : ∀ x ∈ (utf8PercentEncodeString inp inC0EncodeSet).toList,
        isForbiddenHostCodePoint x = false := by
      simp only [utf8PercentEncodeString, String.toList_ofList]
      exact utf8PercentEncodeList_not_forbiddenHostCP inp.toList hno
    dsimp only at ho
    split at ho
    · next heq =>
      have hemp : inp = "" := by
        have he1 : utf8PercentEncodeString inp inC0EncodeSet = "" := eq_of_beq heq
        have hl : utf8PercentEncodeList inC0EncodeSet inp.toList = [] := by
          have := congrArg String.toList he1
          simpa [utf8PercentEncodeString] using this
        cases hs : inp.toList with
        | nil => exact String.ext (by simp [hs])
        | cons c rest =>
            rw [hs, utf8PercentEncodeList_cons] at hl
            have h1 := (List.append_eq_nil_iff.mp hl).1
            cases hu : utf8EncodeCharList c with
            | nil => exact False.elim (utf8EncodeCharList_ne_nil c hu)
            | cons b bs =>
                simp only [utf8PercentEncodeCharList, hu, utf8PercentEncodeBytes, List.flatMap_cons] at h1
                have ha := (List.append_eq_nil_iff.mp h1).1
                unfold utf8PercentEncodeByte at ha
                split at ha <;> simp [percentEncodeByteList] at ha
      simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at ho
      rcases ho with ⟨rfl, _⟩
      refine ⟨trivial, (fun d hd => by cases hd), (fun a ha => by cases ha), (fun hne => False.elim (hne hemp))⟩
    · next hne =>
      simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at ho
      rcases ho with ⟨rfl, _⟩
      exact ⟨hnoforb, (fun d hd => by cases hd), (fun a ha => by cases ha), (fun _ hEq => by cases hEq)⟩

private def domainParserFalseCleanInv (domain : String) : ParseOutcome Domain :=
  let strictResult := domainParserToASCII domain true
  let errs : List ValidationError := if strictResult.isNone then [.domainToASCII] else []
  let result? : Option Infra.ASCIIString :=
    if h : isASCIIString domain = true then some (Infra.asciiLowercase (⟨domain, h⟩ : Infra.ASCIIString))
    else domainParserToASCII domain false
  match result? with
  | none => ⟨none, errs⟩
  | some result =>
      if h : result.val == "" then ⟨none, errs⟩
      else if result.toList.any isForbiddenDomainCodePoint then ⟨none, errs⟩
      else ⟨some ⟨result, by simpa using h⟩, errs⟩

private theorem domainParser_false_eq_clean_inv (domain : String) :
    domainParser domain false = domainParserFalseCleanInv domain := by
  unfold domainParser Bikeshed2Lean.runParseM domainParserFalseCleanInv
  dsimp only
  simp only [parseM_run_bind, parseM_run_ite, parseM_run_dite, parseM_run_recordError, parseM_run_pure,
    parseM_run_fail, isASCIIString, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  cases (domainParserToASCII domain true).isNone <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] <;>
    (by_cases hasc : Infra.isASCIIString domain = true
     · simp only [hasc, ↓reduceDIte]
       by_cases hemp : ((Infra.asciiLowercase (⟨domain, hasc⟩ : Infra.ASCIIString)).val == "") = true
       · simp only [hemp, ↓reduceDIte]
       · have hempf : ((Infra.asciiLowercase (⟨domain, hasc⟩ : Infra.ASCIIString)).val == "") = false :=
           Bool.eq_false_iff.mpr hemp
         simp only [hempf, Bool.false_eq_true, ↓reduceDIte]
         by_cases hforb : (Infra.asciiLowercase (⟨domain, hasc⟩ : Infra.ASCIIString)).toList.any isForbiddenDomainCodePoint = true
         · simp only [hforb, ↓reduceIte]
         · have hforbf : (Infra.asciiLowercase (⟨domain, hasc⟩ : Infra.ASCIIString)).toList.any isForbiddenDomainCodePoint = false :=
             Bool.eq_false_iff.mpr hforb
           simp only [hforbf, Bool.false_eq_true, ↓reduceIte]
     · have hascf : Infra.isASCIIString domain = false := Bool.eq_false_iff.mpr hasc
       simp only [hascf, Bool.false_eq_true, ↓reduceDIte]
       cases hr : domainParserToASCII domain false with
       | none => simp [parseM_run_bind, parseM_run_fail]
       | some res =>
           simp only [parseM_run_bind, parseM_run_pure, parseM_run_dite, parseM_run_ite, parseM_run_fail]
           by_cases hemp : (res.val == "") = true
           · simp only [hemp, ↓reduceDIte]
           · have hempf : (res.val == "") = false := Bool.eq_false_iff.mpr hemp
             simp only [hempf, Bool.false_eq_true, ↓reduceDIte]
             by_cases hforb : res.toList.any isForbiddenDomainCodePoint = true
             · simp only [hforb, ↓reduceIte]
             · have hforbf : res.toList.any isForbiddenDomainCodePoint = false := Bool.eq_false_iff.mpr hforb
               simp only [hforbf, Bool.false_eq_true, ↓reduceIte])

private theorem domainParser_valid (domain : String) {res : Domain} {errs : List ValidationError}
    (hd : domainParser domain false = ⟨some res, errs⟩) :
    res.val.val ≠ "" ∧ ∀ c ∈ res.val.val.toList, isForbiddenDomainCodePoint c = false := by
  rw [domainParser_false_eq_clean_inv] at hd
  unfold domainParserFalseCleanInv at hd
  dsimp only at hd
  have hcheck : ∀ (r : Infra.ASCIIString) (e : List ValidationError),
      (if h : r.val == "" then ⟨none, e⟩
       else if r.toList.any isForbiddenDomainCodePoint then ⟨none, e⟩
       else ⟨some ⟨r, by simpa using h⟩, e⟩) = (⟨some res, errs⟩ : ParseOutcome Domain) →
      res.val.val ≠ "" ∧ ∀ c ∈ res.val.val.toList, isForbiddenDomainCodePoint c = false := by
    intro r e h0
    by_cases he : (r.val == "") = true
    · simp [he] at h0
    · have hef : (r.val == "") = false := Bool.eq_false_iff.mpr he
      simp only [hef, Bool.false_eq_true, ↓reduceDIte] at h0
      by_cases hf : r.toList.any isForbiddenDomainCodePoint = true
      · simp only [hf, ↓reduceIte] at h0; cases h0
      · have hff : r.toList.any isForbiddenDomainCodePoint = false := Bool.eq_false_iff.mpr hf
        simp only [hff, Bool.false_eq_true, ↓reduceIte, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at h0
        rcases h0 with ⟨rfl, _⟩
        refine ⟨fun hemp => he (beq_iff_eq.mpr hemp), fun c hc => ?_⟩
        cases hfc : isForbiddenDomainCodePoint c
        · rfl
        · exact False.elim (hf (List.any_eq_true.mpr ⟨c, hc, hfc⟩))
  by_cases hasc : isASCIIString domain = true
  · simp only [hasc, ↓reduceDIte] at hd
    exact hcheck (Infra.asciiLowercase (⟨domain, hasc⟩ : Infra.ASCIIString)) _ hd
  · have hascf : isASCIIString domain = false := Bool.eq_false_iff.mpr hasc
    simp only [hascf, Bool.false_eq_true, ↓reduceDIte] at hd
    cases hrel : domainParserToASCII domain false with
    | none => simp [hrel] at hd
    | some rv =>
        simp only [hrel] at hd
        exact hcheck rv _ hd

private def hostParserCleanInv (input : String) (isOpaque : Bool) : ParseOutcome Host :=
  if input.startsWith "[" then
    if !input.endsWith "]" then
      ⟨none, [.ipv6Unclosed]⟩
    else
      let pRes := ipv6Parser (String.ofList ((input.toList.drop 1).dropLast))
      ⟨pRes.value.map Host.ipv6, pRes.errors⟩
  else if isOpaque then
    opaqueHostParser input
  else
    let errs0 : List ValidationError := if hasPercentEncodedByte input then [.domainPercentEncoded] else []
    let domain := utf8DecodeWithoutBOM (percentDecodeString input)
    let pRes3 := domainParser domain false
    let errs1 := errs0 ++ pRes3.errors
    match pRes3.value with
    | none => ⟨none, errs1⟩
    | some asciiDomain =>
        if endsInNumber asciiDomain.val asciiDomain.nonEmpty_isIdentical then
          let errs2 := if !isASCIIString input then errs1 ++ [.ipv4NonASCIIInput] else errs1
          let pRes4 := ipv4Parser asciiDomain.val
          ⟨pRes4.value.map Host.ipv4, errs2 ++ pRes4.errors⟩
        else
          ⟨some (.domain asciiDomain), errs1⟩

private theorem hostParser_eq_clean_inv (input : String) (isOpaque : Bool) :
    hostParser input isOpaque = hostParserCleanInv input isOpaque := by
  unfold hostParser Bikeshed2Lean.runParseM hostParserCleanInv
  dsimp only
  simp only [parseM_run_bind, parseM_run_ite, parseM_run_recordError, parseM_run_recordErrors,
    parseM_run_fail, Bikeshed2Lean.isIdentical]
  by_cases hsw : input.startsWith "[" = true
  · simp only [hsw, ↓reduceIte]
    by_cases hew : input.endsWith "]" = true
    · simp only [hew, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      cases (ipv6Parser (String.ofList ((input.toList.drop 1).dropLast))).value <;> rfl
    · have hewf : input.endsWith "]" = false := Bool.eq_false_iff.mpr hew
      simp [hewf]
  · have hswf : input.startsWith "[" = false := Bool.eq_false_iff.mpr hsw
    simp only [hswf, Bool.false_eq_true, ↓reduceIte]
    by_cases hopq : isOpaque = true
    · subst hopq
      simp only [beq_self_eq_true, ↓reduceIte, List.nil_append]
      cases hr : opaqueHostParser input with
      | mk val errs =>
          cases val <;> simp
    · have hopqf : isOpaque = false := Bool.eq_false_iff.mpr hopq
      subst hopqf
      simp only [show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hpct : hasPercentEncodedByte input = true <;>
        (simp only [hpct, Bool.false_eq_true, ↓reduceIte, List.nil_append]
         cases (domainParser (utf8DecodeWithoutBOM (percentDecodeString input)) false).value with
         | none => rfl
         | some asciiDomain =>
             dsimp only
             by_cases hend : endsInNumber asciiDomain.val asciiDomain.nonEmpty_isIdentical = true
             · simp only [hend, ↓reduceIte, parseM_run_bind, parseM_run_ite,
                 parseM_run_recordError, parseM_run_recordErrors]
               by_cases hasc : Infra.isASCIIString input = true
               · simp only [hasc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                 cases (ipv4Parser asciiDomain.val).value
                 · simp only [utf8DecodeWithoutBOM]; rfl
                 · simp [utf8DecodeWithoutBOM]
               · simp only [hasc, Bool.not_false, ↓reduceIte]
                 cases (ipv4Parser asciiDomain.val).value
                 · simp only [utf8DecodeWithoutBOM]; rfl
                 · simp [utf8DecodeWithoutBOM]
             · simp only [hend, Bool.false_eq_true, ↓reduceIte, parseM_run_pure])

/-- `hostParser_patched` satisfies `HostFnValid`. -/
theorem hostParser_patched_valid : HostFnValid hostParser_patched := by
  intro inp isOpaque h errs hp
  unfold hostParser_patched at hp
  rw [hostParser_eq_clean_inv] at hp
  unfold hostParserCleanInv at hp
  dsimp only at hp
  by_cases hsw : inp.startsWith "[" = true
  · simp only [hsw, ↓reduceIte] at hp
    by_cases hew : inp.endsWith "]" = true
    · simp only [hew, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases heq : ipv6Parser (String.ofList (inp.toList.drop 1).dropLast) with
      | mk v6 es6 =>
          cases v6 with
          | none => rw [heq] at hp; simp at hp
          | some ps =>
              have hlen : ps.length = 8 := ipv6Parser_length _ heq
              simp only [heq, Option.map_some, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
              rcases hp with ⟨rfl, _⟩
              exact ⟨hlen, (fun _ => ⟨(fun _ hh => by cases hh), (fun hh => by cases hh)⟩),
                (fun _ => ⟨(fun _ hh => by cases hh), (fun _ hh => by cases hh)⟩), (fun _ hh => by cases hh)⟩
    · have hewf : inp.endsWith "]" = false := Bool.eq_false_iff.mpr hew
      simp [hewf] at hp
  · have hswf : inp.startsWith "[" = false := Bool.eq_false_iff.mpr hsw
    simp only [hswf, Bool.false_eq_true, ↓reduceIte] at hp
    by_cases hop : isOpaque = true
    · subst hop
      simp only [↓reduceIte] at hp
      rcases opaqueHostParser_valid hp with ⟨hinv, hnd, hna, hne⟩
      exact ⟨hinv, (fun hf => by cases hf), (fun _ => ⟨hnd, hna⟩), hne⟩
    · have hopf : isOpaque = false := Bool.eq_false_iff.mpr hop
      subst hopf
      simp only [Bool.false_eq_true, ↓reduceIte] at hp
      cases heq : domainParser (utf8DecodeWithoutBOM (percentDecodeString inp)) false with
      | mk dv herrs =>
          cases dv with
          | none => rw [heq] at hp; simp at hp
          | some asciiDom =>
              have ⟨_, hnof⟩ := domainParser_valid _ heq
              simp only [heq] at hp
              split at hp
              · cases hv4 : (ipv4Parser asciiDom.val).value with
                | none => simp [hv4] at hp
                | some a =>
                    simp only [hv4, Option.map_some, Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
                    rcases hp with ⟨rfl, _⟩
                    exact ⟨trivial, (fun _ => ⟨(fun _ hh => by cases hh), (fun hh => by cases hh)⟩),
                      (fun ht => by cases ht), (fun _ hh => by cases hh)⟩
              · simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
                rcases hp with ⟨rfl, _⟩
                exact ⟨hnof, (fun _ => ⟨(fun _ hh => by cases hh), (fun hh => by cases hh)⟩),
                  (fun ht => by cases ht), (fun _ hh => by cases hh)⟩

/-! ## ASCII & URL Helper Invariants -/

private theorem beq_false_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false :=
  Bool.eq_false_iff.mpr (fun heq => h (eq_of_beq heq))

private theorem asciiLowerChar_idem (c : Char) :
    asciiLowerChar (asciiLowerChar c) = asciiLowerChar c := by
  unfold asciiLowerChar Infra.asciiLowerChar
  split
  · next hu =>
    simp only [Infra.isASCIIUpperAlpha, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq] at hu
    have hlt : c.toNat + 32 < 0xD800 := by omega
    have hlow : Infra.isASCIIUpperAlpha (Char.ofNat (c.toNat + 32)) = false := by
      simp only [Infra.isASCIIUpperAlpha, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Nat.not_le]
      rw [char_ofNat_toNat_lt (Or.inl hlt)]
      right; omega
    simp [hlow]
  · simp

private theorem isASCIIAlpha_asciiLowerChar {c : Char} (h : isASCIIAlpha c = true) :
    isASCIIAlpha (asciiLowerChar c) = true := by
  unfold asciiLowerChar Infra.asciiLowerChar
  split
  · next hu =>
    simp only [Infra.isASCIIUpperAlpha, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq] at hu
    have hlt : c.toNat + 32 < 0xD800 := by omega
    simp only [isASCIIAlpha, Infra.isASCIIAlpha, Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha,
      Bikeshed2Lean.CharLike.toNat_char, Bikeshed2Lean.CharLike.ofNat_char,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [char_ofNat_toNat_lt (Or.inl hlt)]
    right; omega
  · exact h

private theorem isURLSchemeContinuationChar_asciiLowerChar {c : Char} (h : isURLSchemeContinuationChar c = true) :
    isURLSchemeContinuationChar (asciiLowerChar c) = true := by
  unfold asciiLowerChar Infra.asciiLowerChar
  split
  · next hu =>
    simp only [Infra.isASCIIUpperAlpha, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq] at hu
    have hlt : c.toNat + 32 < 0xD800 := by omega
    have hlow : Infra.isASCIILowerAlpha (Char.ofNat (c.toNat + 32)) = true := by
      simp only [Infra.isASCIILowerAlpha, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq]
      rw [char_ofNat_toNat_lt (Or.inl hlt)]
      omega
    simp [isURLSchemeContinuationChar, Infra.isASCIIAlphanumeric, Infra.isASCIIAlpha, hlow]
  · exact h

private theorem scanSchemePrefixList_scheme_valid {cs : List Char} {schemeStr : String}
    {afterColon : List Char} (h : scanSchemePrefixList cs = some (schemeStr, afterColon)) :
    isURLSchemeString schemeStr = true ∧ schemeStr = asciiLowercase schemeStr := by
  cases cs with
  | nil => simp [scanSchemePrefixList] at h
  | cons c0 rest =>
      simp only [scanSchemePrefixList] at h
      split at h
      · next ha =>
        cases hsp : splitFirstChar (fun c => !isURLSchemeContinuationChar c) rest with
        | mk tail tail? =>
            simp only [hsp] at h
            cases tail? with
            | none => simp at h
            | some p =>
                rcases p with ⟨d, rest'⟩
                by_cases hcol : d = ':'
                · subst hcol
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩
                  have htail := (splitFirstChar_eq_some_iff (fun c => !isURLSchemeContinuationChar c) rest
                    tail ':' rest').mp hsp |>.2.1
                  constructor
                  · simp only [isURLSchemeString, String.toList_ofList, List.map_cons]
                    have ha' : Infra.isASCIIAlpha (asciiLowerChar c0) = true := isASCIIAlpha_asciiLowerChar ha
                    rw [ha', Bool.true_and, List.all_eq_true]
                    intro x hx
                    rw [List.mem_map] at hx
                    rcases hx with ⟨y, hy, rfl⟩
                    have hyc : isURLSchemeContinuationChar y = true := by
                      have := htail y hy
                      cases hs : isURLSchemeContinuationChar y <;> simp_all
                    exact isURLSchemeContinuationChar_asciiLowerChar hyc
                  · simp only [asciiLowercase, Infra.asciiLowercase,
                      Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.StringLike.ofChars_string,
                      String.toList_ofList, List.map_map]
                    apply congrArg String.ofList
                    symm
                    apply List.map_congr_left
                    intro x _
                    exact asciiLowerChar_idem x
                · simp [hcol] at h
      · simp at h

private theorem isURLSchemeString_isASCII {s : String} (h : isURLSchemeString s = true) :
    isASCIIString s = true := by
  cases hs : s.toList with
  | nil => simp [isURLSchemeString, hs] at h
  | cons c0 rest =>
      simp only [isURLSchemeString, hs, Bool.and_eq_true, List.all_eq_true] at h
      simp only [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
        hs, List.all_cons, Bool.and_eq_true, List.all_eq_true]
      refine ⟨Infra.isASCIICodePoint_of_isASCIIAlpha c0 h.1, fun c hc => ?_⟩
      have hsc := h.2 c hc
      simp only [isURLSchemeContinuationChar, Bool.or_eq_true, beq_iff_eq] at hsc
      rcases hsc with (((ha | rfl) | rfl) | rfl)
      · exact Infra.isASCIICodePoint_of_isASCIIAlphanumeric c ha
      · decide
      · decide
      · decide

private theorem isWindowsDriveLetter_ascii {s : String} (h : isWindowsDriveLetter s = true) :
    isASCIIString s = true := by
  unfold isWindowsDriveLetter at h
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons c1 rest =>
      rw [hs] at h
      cases rest with
      | nil => simp at h
      | cons c2 tail =>
          cases tail with
          | nil =>
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
              have hc1_a : Infra.isASCIIAlpha c1 = true := by simpa using h.2.1
              have hc1 : isASCII c1 = true := by
                simp only [Infra.isASCIIAlpha, Infra.isASCIIUpperAlpha, Infra.isASCIILowerAlpha,
                  isASCII, Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
                  Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc1_a ⊢
                omega
              have hc2_eq : c2 = ':' ∨ c2 = '|' := by simpa using h.2.2
              have hc2 : isASCII c2 = true := by
                rcases hc2_eq with rfl | rfl <;> decide
              simp [isASCIIString, Infra.isASCIIString, hs, hc1, hc2]
          | cons _ _ => simp at h

private theorem dropLast_mem {α : Type} {xs : List α} {x : α} (hx : x ∈ xs.dropLast) : x ∈ xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      cases ys with
      | nil => simp at hx
      | cons z zs =>
          simp only [List.dropLast_cons_of_ne_nil (by simp : z :: zs ≠ []), List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp
          · exact List.mem_cons.mpr (Or.inr (ih hx))

private theorem shortenPathModel_preserves_list (u : URLRecord)
    (hlist : ∃ segs, u.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true) :
    ∃ segs, (shortenPathModel u).path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true := by
  rcases hlist with ⟨segs, hp, hasc⟩
  unfold shortenPathModel
  rw [hp]
  dsimp only
  split
  · exact ⟨segs, hp, hasc⟩
  · exact ⟨segs.dropLast, rfl, fun s hs => hasc s (dropLast_mem hs)⟩

private theorem applyPathSegment_preserves (u : URLRecord) (buf : List Char) (c : Option Char)
    (hlist : ∃ segs, u.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true)
    (_hbuf : ∀ ch ∈ buf, isASCII ch = true) :
    (∃ segs, (applyPathSegment u buf c).1.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true) ∧
      ((c ≠ some '/' ∧ !(u.isSpecial && c == some '\\')) →
        ∃ segs, (applyPathSegment u buf c).1.path = .list segs ∧ segs ≠ []) := by
  rcases hlist with ⟨segs, hp, hasc⟩
  unfold applyPathSegment
  dsimp only
  split
  · have hsh := shortenPathModel_preserves_list u ⟨segs, hp, hasc⟩
    rcases hsh with ⟨s1, hp1, ha1⟩
    split
    · exact ⟨⟨s1 ++ [Infra.ASCIIString.empty], by simp [appendPathSegment, hp1], fun s _ => s.valid⟩,
        fun _ => ⟨s1 ++ [Infra.ASCIIString.empty], by simp [appendPathSegment, hp1], by simp⟩⟩
    · next hsb =>
      refine ⟨⟨s1, hp1, ha1⟩, fun hcond => False.elim ?_⟩
      simp only [Bool.not_eq_true'] at hsb
      rcases hcond with ⟨hne, hns⟩
      cases hcc : c == some '/' <;> cases hcb : (u.isSpecial && c == some '\\') <;> simp_all [beq_iff_eq]
  · split
    · exact ⟨⟨segs ++ [Infra.ASCIIString.empty], by simp [appendPathSegment, hp], fun s _ => s.valid⟩,
        fun _ => ⟨segs ++ [Infra.ASCIIString.empty], by simp [appendPathSegment, hp], by simp⟩⟩
    · split
      · refine ⟨⟨segs ++ [toASCIIStringOrEmpty (if u.scheme.val == "file" && (pathList u).isEmpty && isWindowsDriveLetter (String.ofList buf) then normalizeWindowsDriveLetter (String.ofList buf) else String.ofList buf)], by simp [appendPathSegment, hp], fun s _ => s.valid⟩,
          fun _ => ⟨segs ++ [toASCIIStringOrEmpty (if u.scheme.val == "file" && (pathList u).isEmpty && isWindowsDriveLetter (String.ofList buf) then normalizeWindowsDriveLetter (String.ofList buf) else String.ofList buf)], by simp [appendPathSegment, hp], by simp⟩⟩
      · next hn1 _ =>
        refine ⟨⟨segs, hp, hasc⟩, fun hcond => False.elim ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hn1
        rcases hcond with ⟨hne, hns⟩
        have hc1 : (c == some '/') = false := by cases hc : c == some '/' <;> simp_all [beq_iff_eq]
        have hc2 : (u.isSpecial && c == some '\\') = false := by
          cases hb : u.isSpecial && c == some '\\' <;> simp_all
        have hsb_f : (c == some '/' || (u.isSpecial && c == some '\\')) = false := by simp [hc1, hc2]
        rw [hsb_f] at hn1
        simp_all

private theorem applyPathSegment_fields (u : URLRecord) (buf : List Char) (c : Option Char) :
    let u1 := (applyPathSegment u buf c).1
    u1.scheme = u.scheme ∧ u1.username = u.username ∧ u1.password = u.password ∧
      u1.host = u.host ∧ u1.port = u.port ∧ u1.query = u.query ∧ u1.fragment = u.fragment := by
  unfold applyPathSegment
  dsimp only
  split
  · unfold shortenPathModel
    cases u.path with
    | «opaque» _ =>
        dsimp only
        split <;> (try split) <;> simp
    | list _ =>
        dsimp only
        split <;> (try split) <;> simp
  · split
    · simp
    · split <;> simp

private theorem phasePathBody_invariants (url : URLRecord) (errs : List ValidationError)
    (buf : List Char) (endDelim : Option Char) (cs : List Char)
    (hlist : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true)
    (hbuf : ∀ ch ∈ buf, isASCII ch = true)
    (hed : endDelim ≠ some '/' ∧ !(url.isSpecial && endDelim == some '\\')) :
    let u1 := (phasePathBody url errs buf endDelim cs).1
    u1.scheme = url.scheme ∧ u1.username = url.username ∧ u1.password = url.password ∧
      u1.host = url.host ∧ u1.port = url.port ∧ u1.query = url.query ∧ u1.fragment = url.fragment ∧
      (∃ segs, u1.path = .list segs ∧ segs ≠ [] ∧ ∀ s ∈ segs, isASCIIString s.val = true) := by
  induction cs generalizing url errs buf with
  | nil =>
      simp only [phasePathBody]
      have hf := applyPathSegment_fields url buf endDelim
      have hp := applyPathSegment_preserves url buf endDelim hlist hbuf
      rcases hp.1 with ⟨segs1, hpath1, hasc1⟩
      rcases hp.2 hed with ⟨segs2, hpath2, hne2⟩
      rw [hpath1] at hpath2
      cases hpath2
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2,
        segs1, hpath1, hne2, hasc1⟩
  | cons ch rest ih =>
      simp only [phasePathBody]
      split
      · have hf := applyPathSegment_fields url buf (some ch)
        have hp := (applyPathSegment_preserves url buf (some ch) hlist hbuf).1
        have hed' : endDelim ≠ some '/' ∧ !((applyPathSegment url buf (some ch)).1.isSpecial && endDelim == some '\\') := by
          simpa [URLRecord.isSpecial, hf.1] using hed
        have hrec := ih (applyPathSegment url buf (some ch)).1
          (errs ++ (applyPathSegment url buf (some ch)).2) [] hp (fun _ hm => by cases hm) hed'
        rcases hrec with ⟨hs, hu, hpw, hh, hpt, hq, hfr, segs, hpath, hne, hasc⟩
        exact ⟨hs.trans hf.1, hu.trans hf.2.1, hpw.trans hf.2.2.1, hh.trans hf.2.2.2.1,
          hpt.trans hf.2.2.2.2.1, hq.trans hf.2.2.2.2.2.1, hfr.trans hf.2.2.2.2.2.2,
          segs, hpath, hne, hasc⟩
      · have hbuf' : ∀ x ∈ buf ++ utf8PercentEncodeCharList inPathEncodeSet ch, isASCII x = true := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hbuf x h1
          · exact utf8PercentEncodeBytes_isASCII inPathEncodeSet_nonASCII _ x h2
        exact ih url (errs ++ validateURLUnitHead ch rest) (buf ++ utf8PercentEncodeCharList inPathEncodeSet ch)
          hlist hbuf' hed

private theorem splitHostPort_fst_nil_iff (cs h : List Char) (p? : Option (List Char))
    (hsp : splitHostPort false cs = (h, p?)) (hh : h = []) :
    cs = [] ∨ p?.isSome = true := by
  cases cs with
  | nil => exact Or.inl rfl
  | cons c rest =>
      by_cases hc : c = ':'
      · subst hc
        simp only [splitHostPort, Prod.mk.injEq] at hsp
        rw [← hsp.2]
        exact Or.inr rfl
      · unfold splitHostPort at hsp
        split at hsp
        · next heq => cases heq
        · next heq => exact False.elim (hc (List.cons.inj heq).1)
        · simp only [Prod.mk.injEq] at hsp
          rw [← hsp.1] at hh
          cases hh

/-! ## Structural Phase-by-Phase Invariant Preservation -/

private theorem phaseFragment_preserves (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) (hinv : BaseURLInvariant url) :
    ∀ u errs', phaseFragment url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  unfold phaseFragment at hp
  simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
  rcases hp with ⟨rfl, _⟩
  exact ⟨urlRecord_invariant_with_fragment _ hinv.1, hinv.2⟩

private theorem phaseQuery_preserves (enc : CheckedQueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) (hinv : BaseURLInvariant url) :
    ∀ u errs', phaseQuery enc.toQueryEncoder url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  unfold phaseQuery at hp
  cases hsp : splitFirstChar (· == '#') cs with
  | mk qChars tail? =>
      simp only [hsp] at hp
      let uq : URLRecord := { url with query := some (url.query.getD Infra.ASCIIString.empty ++ encodeQueryForSchemeRaw enc.toQueryEncoder url.scheme (String.ofList qChars)) }
      cases tail? with
      | none =>
          simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          exact ⟨urlRecord_invariant_with_query _ hinv.1, hinv.2⟩
      | some p =>
          let uf : URLRecord := { uq with fragment := some Infra.ASCIIString.empty }
          have huf : BaseURLInvariant uf :=
            ⟨urlRecord_invariant_with_fragment _ (urlRecord_invariant_with_query _ hinv.1), hinv.2⟩
          exact phaseFragment_preserves uf _ p.2 huf u errs' hp

private theorem phasePath_preserves (enc : CheckedQueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (initBuf cs : List Char)
    (hsch : isURLSchemeString url.scheme.val = true ∧ url.scheme.val = asciiLowercase url.scheme.val)
    (hho : ValidSchemeHostPriv url.scheme url.host)
    (hcr : (url.host = none ∨ url.host = some .empty ∨ url.scheme.val = "file") →
      url.username.val = "" ∧ url.password.val = "")
    (hpo : ∀ p, url.port = some p →
      url.host.isSome ∧ url.host ≠ some .empty ∧ url.scheme.val ≠ "file" ∧
        ¬ url.opaquePath ∧ defaultPort url.scheme ≠ some p)
    (hlist : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true)
    (hbuf : ∀ ch ∈ initBuf, isASCII ch = true) :
    ∀ u errs', phasePath enc.toQueryEncoder url errs initBuf cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  unfold phasePath at hp
  cases hsp : splitFirstChar (fun c => c == '?' || c == '#') cs with
  | mk pChars tail? =>
      simp only [hsp] at hp
      have hed : tail?.map (·.1) ≠ some '/' ∧ !(url.isSpecial && tail?.map (·.1) == some '\\') := by
        cases tail? with
        | none => simp
        | some p =>
            have hdelim := (splitFirstChar_eq_some_iff (fun c => c == '?' || c == '#') cs pChars p.1 p.2).mp hsp |>.2.2
            simp only [Bool.or_eq_true, beq_iff_eq] at hdelim
            rcases hdelim with hd | hd <;> simp [hd]
      have hbody := phasePathBody_invariants url errs initBuf (tail?.map (·.1)) pChars hlist hbuf hed
      rcases hbody with ⟨hs1, hu1, hp1, hh1, hpo1, hq1, hfr1, segs, hpath1, hne1, _⟩
      let u1 := (phasePathBody url errs initBuf (tail?.map (·.1)) pChars).1
      change u1.scheme = url.scheme at hs1
      change u1.username = url.username at hu1
      change u1.password = url.password at hp1
      change u1.host = url.host at hh1
      change u1.port = url.port at hpo1
      change u1.query = url.query at hq1
      change u1.fragment = url.fragment at hfr1
      change u1.path = .list segs at hpath1
      have hpa1 : ValidPathForURLPriv u1 := by
        unfold ValidPathForURLPriv
        rw [hpath1]
        trivial
      have hinv1 : BaseURLInvariant u1 := by
        refine ⟨urlRecord_invariant_mk u1 ?_ ?_ ?_ ?_ hpa1, ?_⟩
        · rwa [hs1]
        · rw [hs1, hh1]; exact hho
        · rw [hh1, hs1, hu1, hp1]; exact hcr
        · intro p hp
          rw [hpo1] at hp
          have hg := hpo p hp
          refine ⟨by rw [hh1]; exact hg.1, by rw [hh1]; exact hg.2.1,
            by rw [hs1]; exact hg.2.2.1, by simp [URLRecord.opaquePath, URLPath.isOpaque, hpath1],
            by rw [hs1]; exact hg.2.2.2.2⟩
        · intro _; exact ⟨segs, hpath1, hne1⟩
      cases tail? with
      | none =>
          simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          exact hinv1
      | some p =>
          dsimp only at hp
          split at hp
          · exact phaseQuery_preserves enc { u1 with query := some Infra.ASCIIString.empty } _ p.2
              ⟨urlRecord_invariant_with_query _ hinv1.1, hinv1.2⟩ u errs' hp
          · exact phaseFragment_preserves { u1 with fragment := some Infra.ASCIIString.empty } _ p.2
              ⟨urlRecord_invariant_with_fragment _ hinv1.1, hinv1.2⟩ u errs' hp

private theorem phasePathStart_preserves (enc : CheckedQueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (cs : List Char) (hinv : BaseURLInvariant url)
    (hlist : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true) :
    ∀ u errs', phasePathStart enc.toQueryEncoder url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  rcases urlRecord_invariant_elim hinv.1 with ⟨hsch, hho, hcr, hpo, _⟩
  unfold phasePathStart at hp
  split at hp
  · split at hp
    · exact phasePath_preserves enc url errs [] _ hsch hho hcr hpo hlist
        (fun _ h => by cases h) u errs' hp
    · exact phasePath_preserves enc url _ [] _ hsch hho hcr hpo hlist
        (fun _ h => by cases h) u errs' hp
    · exact phasePath_preserves enc url errs [] _ hsch hho hcr hpo hlist
        (fun _ h => by cases h) u errs' hp
  · split at hp
    · exact phaseQuery_preserves enc { url with query := some Infra.ASCIIString.empty } errs _
        ⟨urlRecord_invariant_with_query _ hinv.1, hinv.2⟩ u errs' hp
    · exact phaseFragment_preserves { url with fragment := some Infra.ASCIIString.empty } errs _
        ⟨urlRecord_invariant_with_fragment _ hinv.1, hinv.2⟩ u errs' hp
    · exact phasePath_preserves enc url errs [] _ hsch hho hcr hpo hlist
        (fun _ h => by cases h) u errs' hp
    · simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
      rcases hp with ⟨rfl, _⟩
      exact hinv
    · exact phasePath_preserves enc url errs [] _ hsch hho hcr hpo hlist
        (fun _ h => by cases h) u errs' hp

private theorem phaseOpaquePath_preserves (enc : CheckedQueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (cs : List Char)
    (hsch : isURLSchemeString url.scheme.val = true ∧ url.scheme.val = asciiLowercase url.scheme.val)
    (hnsp : ¬ url.isSpecial)
    (hus : url.username.val = "") (hpw : url.password.val = "")
    (hho : url.host = none) (hpo : url.port = none)
    (hop : ∃ op, url.path = .opaque op) :
    ∀ u errs', phaseOpaquePath enc.toQueryEncoder url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  rcases hop with ⟨op, hpath⟩
  have hfile_ne : url.scheme.val ≠ "file" := by
    intro hEq
    exact hnsp (by simp [URLRecord.isSpecial, isSpecialScheme, hEq])
  unfold phaseOpaquePath at hp
  cases hsp : splitFirstChar (fun c => c == '?' || c == '#') cs with
  | mk opChars tail? =>
      simp only [hsp] at hp
      have mk_inv : ∀ (fbd : Bool),
          BaseURLInvariant { url with path := appendOpaquePath url.path ⟨encodeOpaquePathChars fbd opChars, encodeOpaquePathChars_isASCII fbd opChars⟩ } := by
        intro fbd
        refine ⟨urlRecord_invariant_mk _ hsch ?_ ?_ ?_ ?_,
          fun hf => False.elim (hfile_ne hf)⟩
        · simp only [hho, ValidSchemeHostPriv]
          simpa [URLRecord.isSpecial] using hnsp
        · intro _; exact ⟨hus, hpw⟩
        · intro p hp; simp [hpo] at hp
        · simp only [ValidPathForURLPriv, appendOpaquePath, hpath]
          exact ⟨hnsp, hho, hus, hpw, hpo⟩
      cases tail? with
      | none =>
          simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          exact mk_inv false
      | some p =>
          dsimp only at hp
          let uBase := { url with path := appendOpaquePath url.path ⟨encodeOpaquePathChars true opChars, encodeOpaquePathChars_isASCII true opChars⟩ }
          have hbase_inv := mk_inv true
          split at hp
          · exact phaseQuery_preserves enc { uBase with query := some Infra.ASCIIString.empty } _ p.2
              ⟨urlRecord_invariant_with_query _ hbase_inv.1, hbase_inv.2⟩ u errs' hp
          · exact phaseFragment_preserves { uBase with fragment := some Infra.ASCIIString.empty } _ p.2
              ⟨urlRecord_invariant_with_fragment _ hbase_inv.1, hbase_inv.2⟩ u errs' hp

private theorem phasePort_preserves (enc : CheckedQueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (pChars afterAuth : List Char)
    (hsch : isURLSchemeString url.scheme.val = true ∧ url.scheme.val = asciiLowercase url.scheme.val)
    (hne_file : url.scheme.val ≠ "file")
    (hho : ValidSchemeHostPriv url.scheme url.host)
    (hhost_ne : ∃ h, url.host = some h ∧ h ≠ .empty)
    (hpo : ∀ p, url.port = some p →
      url.host.isSome ∧ url.host ≠ some .empty ∧ url.scheme.val ≠ "file" ∧
        ¬ url.opaquePath ∧ defaultPort url.scheme ≠ some p)
    (hlist : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true) :
    ∀ u errs', phasePort enc.toQueryEncoder url errs pChars afterAuth = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  rcases hhost_ne with ⟨h0, hh0, hhne⟩
  have hcr : (url.host = none ∨ url.host = some .empty ∨ url.scheme.val = "file") →
      url.username.val = "" ∧ url.password.val = "" := by
    intro hbad
    rcases hbad with h1 | h2 | h3
    · simp [hh0] at h1
    · simp [hh0] at h2; exact False.elim (hhne h2)
    · exact False.elim (hne_file h3)
  have hpa : ValidPathForURLPriv url := by
    rcases hlist with ⟨segs, hp', _⟩
    unfold ValidPathForURLPriv; rw [hp']; trivial
  have hinv_base : BaseURLInvariant url :=
    ⟨urlRecord_invariant_mk url hsch hho hcr hpo hpa, fun hf => False.elim (hne_file hf)⟩
  unfold phasePort at hp
  split at hp
  · split at hp
    · exact phasePathStart_preserves enc url errs afterAuth hinv_base hlist u errs' hp
    · cases hpb : parsePortBuffer url.scheme pChars with
      | error e => simp [hpb] at hp
      | ok portVal =>
          simp only [hpb] at hp
          have hpo' : ∀ p, portVal = some p →
              url.host.isSome ∧ url.host ≠ some .empty ∧ url.scheme.val ≠ "file" ∧
                ¬ url.opaquePath ∧ defaultPort url.scheme ≠ some p := by
            intro p hpeq
            unfold parsePortBuffer at hpb
            dsimp only at hpb
            split at hpb
            · simp at hpb
            · split at hpb
              · simp [hpeq] at hpb
              · next hnd =>
                simp only [Except.ok.injEq] at hpb
                subst hpb
                cases hpeq
                rcases hlist with ⟨segs, hps, _⟩
                refine ⟨by simp [hh0], by simp [hh0, hhne], hne_file, by simp [URLRecord.opaquePath, URLPath.isOpaque, hps], ?_⟩
                intro heq; exact hnd (by simpa using heq.symm)
          have hinv' : BaseURLInvariant { url with port := portVal } :=
            ⟨urlRecord_invariant_mk { url with port := portVal } hsch hho hcr hpo' (by
              rcases hlist with ⟨segs, hp', _⟩
              unfold ValidPathForURLPriv; simp [hp']),
              fun hf => False.elim (hne_file hf)⟩
          exact phasePathStart_preserves enc { url with port := portVal } errs afterAuth hinv'
            (by simpa using hlist) u errs' hp
  · simp at hp

private theorem hostValid_from_fn {hostFn : String → Bool → ParseOutcome Host}
    (hfn : HostFnValid hostFn) (scheme : Infra.ASCIIString) (inp : String) (h : Host)
    (errs : List ValidationError)
    (hp : hostFn inp (!isSpecialScheme scheme) = ⟨some h, errs⟩) :
    ValidSchemeHostPriv scheme (some h) ∧ (inp ≠ "" → h ≠ .empty) := by
  rcases hfn inp (!isSpecialScheme scheme) h errs hp with ⟨hinv, hsp, hnsp, hne⟩
  constructor
  · cases h with
    | domain d =>
        by_cases hs : isSpecialScheme scheme
        · exact ⟨hs, hinv⟩
        · have ht : (!isSpecialScheme scheme) = true := by simp [hs]
          exact False.elim ((hnsp ht).1 d rfl)
    | ipv4 a =>
        by_cases hs : isSpecialScheme scheme
        · exact ⟨hs, hinv⟩
        · have ht : (!isSpecialScheme scheme) = true := by simp [hs]
          exact False.elim ((hnsp ht).2 a rfl)
    | ipv6 ps => exact hinv
    | «opaque» v =>
        by_cases hs : isSpecialScheme scheme
        · have hf : (!isSpecialScheme scheme) = false := by simp [hs]
          exact False.elim ((hsp hf).1 v rfl)
        · exact ⟨hs, hinv⟩
    | empty =>
        by_cases hs : isSpecialScheme scheme
        · have hf : (!isSpecialScheme scheme) = false := by simp [hs]
          exact False.elim ((hsp hf).2 rfl)
        · exact Or.inr hs
  · exact hne

private theorem phaseHostPort_preserves (hostFn : String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (enc : CheckedQueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (hostPort afterAuth : List Char)
    (hsch : isURLSchemeString url.scheme.val = true ∧ url.scheme.val = asciiLowercase url.scheme.val)
    (hne_file : url.scheme.val ≠ "file")
    (hcr_empty : hostPort ≠ [] ∨ (url.username.val = "" ∧ url.password.val = ""))
    (hpo : url.port = none)
    (hlist : url.path = .list []) :
    ∀ u errs', phaseHostPort hostFn enc.toQueryEncoder url errs hostPort afterAuth = ⟨some u, errs'⟩ →
      BaseURLInvariant u := by
  intro u errs' hp
  have hlist' : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true :=
    ⟨[], hlist, fun _ hm => by cases hm⟩
  unfold phaseHostPort at hp
  cases hsp : splitHostPort false hostPort with
  | mk hChars p? =>
      simp only [hsp] at hp
      cases p? with
      | some pChars =>
          dsimp only at hp
          split at hp
          · simp at hp
          · next hne_chars =>
            have hne_str : String.ofList hChars ≠ "" := by
              intro heq
              have := congrArg String.toList heq
              simp only [String.toList_ofList, String.toList_empty] at this
              exact hne_chars (List.isEmpty_iff.mpr this)
            cases hres : hostFn (String.ofList hChars) (!url.isSpecial) with
            | mk hv herrs =>
                simp only [hres] at hp
                cases hv with
                | none => simp at hp
                | some h =>
                    have hf := hostValid_from_fn hfn url.scheme (String.ofList hChars) h herrs hres
                    exact phasePort_preserves enc { url with host := some h } _ pChars afterAuth
                      hsch hne_file hf.1 ⟨h, rfl, hf.2 hne_str⟩
                      (fun p hpo' => by simp [hpo] at hpo') hlist' u errs' hp
      | none =>
          dsimp only at hp
          split at hp
          · simp at hp
          · cases hres : hostFn (String.ofList hChars) (!url.isSpecial) with
            | mk hv herrs =>
                simp only [hres] at hp
                cases hv with
                | none => simp at hp
                | some h =>
                    have hf := hostValid_from_fn hfn url.scheme (String.ofList hChars) h herrs hres
                    have hcr' : (some h = none ∨ some h = some .empty ∨ url.scheme.val = "file") →
                        url.username.val = "" ∧ url.password.val = "" := by
                      intro hbad
                      rcases hbad with h1 | h2 | h3
                      · cases h1
                      · simp only [Option.some.injEq] at h2
                        subst h2
                        rcases hcr_empty with hne_hp | hup
                        · exfalso
                          have hne_hc : hChars ≠ [] := by
                            intro hnil
                            rcases splitHostPort_fst_nil_iff hostPort hChars none hsp hnil with he | hso
                            · exact hne_hp he
                            · cases hso
                          have hne_str : String.ofList hChars ≠ "" := fun heq =>
                            hne_hc (by simpa using congrArg String.toList heq)
                          exact hf.2 hne_str rfl
                        · exact hup
                      · exact False.elim (hne_file h3)
                    have hinv' : BaseURLInvariant { url with host := some h } :=
                      ⟨urlRecord_invariant_mk { url with host := some h } hsch hf.1 hcr'
                        (fun p hpo' => by simp [hpo] at hpo')
                        (by unfold ValidPathForURLPriv; simp [hlist]),
                        fun hfl => False.elim (hne_file hfl)⟩
                    exact phasePathStart_preserves enc { url with host := some h } _ afterAuth
                      hinv' (by simpa using hlist') u errs' hp

private theorem phaseAuthority_preserves (hostFn : String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (enc : CheckedQueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (cs : List Char)
    (hsch : isURLSchemeString url.scheme.val = true ∧ url.scheme.val = asciiLowercase url.scheme.val)
    (hne_file : url.scheme.val ≠ "file")
    (hus : url.username.val = "") (hpw : url.password.val = "")
    (hpo : url.port = none) (hlist : url.path = .list []) :
    ∀ u errs', phaseAuthority hostFn enc.toQueryEncoder url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  unfold phaseAuthority at hp
  dsimp only at hp
  cases hsp : splitLastChar (· == '@') (splitFirstChar (isAuthDelim url.isSpecial) cs).1 with
  | none =>
      simp only [hsp] at hp
      exact phaseHostPort_preserves hostFn hfn enc url errs _ _ hsch hne_file
        (Or.inr ⟨hus, hpw⟩) hpo hlist u errs' hp
  | some triple =>
      rcases triple with ⟨pre, d, hostPort⟩
      simp only [hsp] at hp
      let up := foldUserinfoSegments false false url.username url.password (splitOnChar '@' pre)
      split at hp
      · simp at hp
      · next hne_hp =>
        have hne_list : hostPort ≠ [] := fun heq => hne_hp (by simp [heq])
        let uAuth : URLRecord := { url with username := up.2.1, password := up.2.2 }
        exact phaseHostPort_preserves hostFn hfn enc uAuth _ hostPort _ hsch hne_file
          (Or.inl hne_list) hpo hlist u errs' hp

private theorem phaseFileHost_preserves (hostFn : String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (enc : CheckedQueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (cs : List Char)
    (hsch : url.scheme.val = "file")
    (hus : url.username.val = "") (hpw : url.password.val = "")
    (hho : ValidSchemeHostPriv url.scheme url.host)
    (hpo : url.port = none) (hlist : url.path = .list []) :
    ∀ u errs', phaseFileHost hostFn enc.toQueryEncoder url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  have hsch_v : isURLSchemeString url.scheme.val = true ∧ url.scheme.val = asciiLowercase url.scheme.val := by
    rw [hsch]; constructor <;> decide
  have hlist' : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true :=
    ⟨[], hlist, fun _ hm => by cases hm⟩
  unfold phaseFileHost at hp
  dsimp only at hp
  split at hp
  · next hwd =>
    have hfh_asc : ∀ ch ∈ (splitFirstChar isFileHostDelim cs).1, isASCII ch = true := by
      have ha := isWindowsDriveLetter_ascii hwd
      simpa [isASCIIString, Infra.isASCIIString, String.toList_ofList, List.all_eq_true] using ha
    exact phasePath_preserves enc url _ _ _ hsch_v hho (fun _ => ⟨hus, hpw⟩)
      (fun p h => by simp [hpo] at h) hlist' hfh_asc u errs' hp
  · split at hp
    · have hho' : ValidSchemeHostPriv url.scheme (some .empty) := Or.inl hsch
      let uE : URLRecord := { url with host := some .empty }
      have hissp : uE.isSpecial = true := by simp [uE, URLRecord.isSpecial, isSpecialScheme, hsch]
      change phasePathStart enc.toQueryEncoder uE errs _ = ⟨some u, errs'⟩ at hp
      simp only [phasePathStart, hissp, ↓reduceIte] at hp
      split at hp <;>
        exact phasePath_preserves enc uE _ [] _ hsch_v hho'
          (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [uE, hpo] at h) hlist'
          (fun _ hm => by cases hm) u errs' hp
    · have hns : (!url.isSpecial) = false := by simp [URLRecord.isSpecial, isSpecialScheme, hsch]
      simp only [hns] at hp
      cases hres : hostFn (String.ofList (splitFirstChar isFileHostDelim cs).1) false with
      | mk hv herrs =>
          simp only [hres] at hp
          split at hp
          · simp at hp
          · next h =>
              have hvh : ValidSchemeHostPriv url.scheme (some h) := by
                rcases hfn _ false h herrs (by rw [hres]) with ⟨hinv_h, hnf, _, _⟩
                have := hnf rfl
                cases h with
                | domain d => exact ⟨by simp [isSpecialScheme, hsch], hinv_h⟩
                | ipv4 a => exact ⟨by simp [isSpecialScheme, hsch], hinv_h⟩
                | ipv6 ps => exact hinv_h
                | «opaque» v => exact False.elim (this.1 v rfl)
                | empty => exact False.elim (this.2 rfl)
              have hissp : isSpecialScheme url.scheme = true := by simp [isSpecialScheme, hsch]
              split at hp
              · next d =>
                split at hp
                · simp only [phasePathStart, URLRecord.isSpecial, hissp, ↓reduceIte] at hp
                  split at hp <;>
                    exact phasePath_preserves enc { url with host := some .empty } _ [] _ hsch_v
                      (Or.inl hsch) (fun _ => ⟨hus, hpw⟩)
                      (fun p hp' => by simp [hpo] at hp') hlist'
                      (fun _ hm => by cases hm) u errs' hp
                · simp only [phasePathStart, URLRecord.isSpecial, hissp, ↓reduceIte] at hp
                  split at hp <;>
                    exact phasePath_preserves enc { url with host := some (.domain d) } _ [] _ hsch_v
                      hvh (fun _ => ⟨hus, hpw⟩)
                      (fun p hp' => by simp [hpo] at hp') hlist'
                      (fun _ hm => by cases hm) u errs' hp
              · simp only [phasePathStart, URLRecord.isSpecial, hissp, ↓reduceIte] at hp
                split at hp <;>
                  exact phasePath_preserves enc { url with host := some h } _ [] _ hsch_v
                    hvh (fun _ => ⟨hus, hpw⟩)
                    (fun p hp' => by simp [hpo] at hp') hlist'
                    (fun _ hm => by cases hm) u errs' hp

private theorem phaseFileSlash_preserves (hostFn : String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (enc : CheckedQueryEncoder) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char)
    (hsch : url.scheme.val = "file")
    (hus : url.username.val = "") (hpw : url.password.val = "")
    (hho : ValidSchemeHostPriv url.scheme url.host)
    (hpo : url.port = none) (hlist : url.path = .list []) :
    ∀ u errs', phaseFileSlash hostFn enc.toQueryEncoder base url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  have hsch_v : isURLSchemeString url.scheme.val = true ∧ url.scheme.val = asciiLowercase url.scheme.val := by
    rw [hsch]; constructor <;> decide
  have hlist0 : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true :=
    ⟨[], hlist, fun _ hm => by cases hm⟩
  unfold phaseFileSlash at hp
  split at hp
  · exact phaseFileHost_preserves hostFn hfn enc url errs _ hsch hus hpw hho hpo hlist u errs' hp
  · exact phaseFileHost_preserves hostFn hfn enc url _ _ hsch hus hpw hho hpo hlist u errs' hp
  · cases base with
    | none =>
        exact phasePath_preserves enc url errs [] cs hsch_v hho
          (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0
          (fun _ hm => by cases hm) u errs' hp
    | some b =>
        by_cases hbf : b.scheme.val = "file"
        · have hbi := urlRecord_invariant_elim (hbase b rfl).1
          have hsch_eq : url.scheme = b.scheme := Infra.ASCIIString.ext (hsch.trans hbf.symm)
          have hho' : ValidSchemeHostPriv url.scheme b.host := by rw [hsch_eq]; exact hbi.2.1
          simp only [hbf, beq_self_eq_true, ↓reduceIte] at hp
          split at hp
          · cases hbp : b.path with
            | «opaque» op =>
                simp only [hbp] at hp
                exact phasePath_preserves enc { url with host := b.host } errs [] cs hsch_v hho'
                  (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0
                  (fun _ hm => by cases hm) u errs' hp
            | list segs =>
                cases segs with
                | nil =>
                    simp only [hbp] at hp
                    exact phasePath_preserves enc { url with host := b.host } errs [] cs hsch_v hho'
                      (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0
                      (fun _ hm => by cases hm) u errs' hp
                | cons p0 rest0 =>
                    simp only [hbp] at hp
                    split at hp
                    · let uBase := { url with host := b.host }
                      let uNext := { uBase with path := appendPathSegment uBase.path p0 }
                      have hlist1 : ∃ segs, uNext.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true :=
                        ⟨[p0], by simp [uNext, uBase, appendPathSegment, hlist], fun s _ => s.valid⟩
                      exact phasePath_preserves enc uNext errs [] cs hsch_v hho'
                        (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [uNext, uBase, hpo] at h)
                        hlist1 (fun _ hm => by cases hm) u errs' hp
                    · exact phasePath_preserves enc { url with host := b.host } errs [] cs hsch_v hho'
                        (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0
                        (fun _ hm => by cases hm) u errs' hp
          · exact phasePath_preserves enc { url with host := b.host } errs [] cs hsch_v hho'
              (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0
              (fun _ hm => by cases hm) u errs' hp
        · have hbf' : (b.scheme.val == "file") = false := beq_false_of_ne hbf
          simp only [hbf', Bool.false_eq_true, ↓reduceIte] at hp
          exact phasePath_preserves enc url errs [] cs hsch_v hho
            (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0
            (fun _ hm => by cases hm) u errs' hp

private theorem phaseFile_preserves (hostFn : String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (enc : CheckedQueryEncoder) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char)
    (hus : url.username.val = "") (hpw : url.password.val = "")
    (hpo : url.port = none) (hlist : url.path = .list []) :
    ∀ u errs', phaseFile hostFn enc.toQueryEncoder base url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  have hsch_v : isURLSchemeString asciiFile.val = true ∧ asciiFile.val = asciiLowercase asciiFile.val := ⟨by decide, by decide⟩
  have hho1 : ValidSchemeHostPriv asciiFile (some .empty) := Or.inl rfl
  have hlist0 : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true :=
    ⟨[], hlist, fun _ hm => by cases hm⟩
  let u1 : URLRecord := { url with scheme := asciiFile, host := some .empty }
  unfold phaseFile at hp
  dsimp only at hp
  split at hp
  · exact phaseFileSlash_preserves hostFn hfn enc base hbase u1 errs _ rfl hus hpw hho1 hpo hlist u errs' hp
  · exact phaseFileSlash_preserves hostFn hfn enc base hbase u1 _ _ rfl hus hpw hho1 hpo hlist u errs' hp
  · cases base with
    | none =>
        exact phasePath_preserves enc u1 errs [] cs
          hsch_v hho1 (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [u1, hpo] at h)
          hlist0 (fun _ hm => by cases hm) u errs' hp
    | some b =>
        by_cases hbf : b.scheme.val = "file"
        · rcases hbase b rfl with ⟨hbi_raw, hbf_segs⟩
          have hbi := urlRecord_invariant_elim hbi_raw
          rcases hbf_segs hbf with ⟨bsegs, hbpath, hbne⟩
          have hb_asc : ∀ s ∈ bsegs, isASCIIString s.val = true := fun s _ => s.valid
          have hsch_eq : asciiFile = b.scheme := Infra.ASCIIString.ext hbf.symm
          have hho' : ValidSchemeHostPriv asciiFile b.host := by rw [hsch_eq]; exact hbi.2.1
          simp only [hbf, beq_self_eq_true, ↓reduceIte] at hp
          let u2 : URLRecord := { u1 with host := b.host, path := b.path, query := b.query }
          have hu2_inv : URLRecord.Invariant u2 :=
            urlRecord_invariant_mk u2 hsch_v hho' (fun _ => ⟨hus, hpw⟩)
              (fun p h => by simp [u2, u1, hpo] at h)
              (by unfold ValidPathForURLPriv; simp [u2, hbpath])
          split at hp
          · simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
            rcases hp with ⟨rfl, _⟩
            exact ⟨hu2_inv, fun _ => ⟨bsegs, hbpath, hbne⟩⟩
          · let u2q : URLRecord := { u2 with query := some Infra.ASCIIString.empty }
            have hu2q : BaseURLInvariant u2q :=
              ⟨urlRecord_invariant_with_query _ hu2_inv, fun _ => ⟨bsegs, hbpath, hbne⟩⟩
            exact phaseQuery_preserves enc u2q errs _ hu2q u errs' hp
          · let u2f : URLRecord := { u2 with fragment := some Infra.ASCIIString.empty }
            have hu2f : BaseURLInvariant u2f :=
              ⟨urlRecord_invariant_with_fragment _ hu2_inv, fun _ => ⟨bsegs, hbpath, hbne⟩⟩
            exact phaseFragment_preserves u2f errs _ hu2f u errs' hp
          · let u3 : URLRecord := { u2 with query := none }
            have hsh_sc : (shortenPathModel u3).scheme = asciiFile := by
              unfold shortenPathModel; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            have hsh_un : (shortenPathModel u3).username = url.username := by
              unfold shortenPathModel; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            have hsh_pw : (shortenPathModel u3).password = url.password := by
              unfold shortenPathModel; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            have hsh_ho : (shortenPathModel u3).host = b.host := by
              unfold shortenPathModel; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            have hsh_po : (shortenPathModel u3).port = url.port := by
              unfold shortenPathModel; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            split at hp
            · have hsh := shortenPathModel_preserves_list u3 ⟨bsegs, hbpath, hb_asc⟩
              exact phasePath_preserves enc (shortenPathModel u3) errs [] _
                (by rw [hsh_sc]; exact hsch_v)
                (by rw [hsh_sc, hsh_ho]; exact hho') (fun _ => ⟨by rw [hsh_un]; exact hus, by rw [hsh_pw]; exact hpw⟩)
                (fun p h => by rw [hsh_po] at h; simp [hpo] at h)
                hsh (fun _ hm => by cases hm) u errs' hp
            · let u3e : URLRecord := { u3 with path := .list [] }
              exact phasePath_preserves enc u3e (errs ++ [.fileInvalidWindowsDriveLetter]) [] _
                hsch_v hho' (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [u3e, u3, u2, u1, hpo] at h)
                ⟨[], rfl, fun _ hm => by cases hm⟩
                (fun _ hm => by cases hm) u errs' hp
        · have hbf' : (b.scheme.val == "file") = false := beq_false_of_ne hbf
          simp only [hbf', Bool.false_eq_true, ↓reduceIte] at hp
          exact phasePath_preserves enc u1 errs [] cs
            hsch_v hho1 (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [u1, hpo] at h)
            hlist0 (fun _ hm => by cases hm) u errs' hp

private theorem phaseRelativeSlash_preserves (hostFn : String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (enc : CheckedQueryEncoder) (b url : URLRecord)
    (hbsch : isURLSchemeString b.scheme.val = true ∧ b.scheme.val = asciiLowercase b.scheme.val)
    (hbnf : b.scheme.val ≠ "file")
    (hbho : ValidSchemeHostPriv b.scheme b.host)
    (hbcr : (b.host = none ∨ b.host = some .empty ∨ b.scheme.val = "file") → b.username.val = "" ∧ b.password.val = "")
    (hbpo : ∀ p, b.port = some p → b.host.isSome ∧ b.host ≠ some .empty ∧ b.scheme.val ≠ "file" ∧
      ¬ b.opaquePath ∧ defaultPort b.scheme ≠ some p)
    (errs : List ValidationError) (cs : List Char)
    (hsch_eq : url.scheme = b.scheme)
    (hus : url.username.val = "") (hpw : url.password.val = "")
    (hpo : url.port = none) (hlist : url.path = .list []) :
    ∀ u errs', phaseRelativeSlash hostFn enc.toQueryEncoder b url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  have hsch_v : isURLSchemeString url.scheme.val = true ∧ url.scheme.val = asciiLowercase url.scheme.val := by
    rw [hsch_eq]; exact hbsch
  have hnf_u : url.scheme.val ≠ "file" := by rw [hsch_eq]; exact hbnf
  let uP : URLRecord := { url with username := b.username, password := b.password, host := b.host, port := b.port }
  have hsch_p : isURLSchemeString uP.scheme.val = true ∧ uP.scheme.val = asciiLowercase uP.scheme.val := hsch_v
  have hho_p : ValidSchemeHostPriv uP.scheme uP.host := by simp only [uP, hsch_eq]; exact hbho
  have hcr_p : (uP.host = none ∨ uP.host = some .empty ∨ uP.scheme.val = "file") → uP.username.val = "" ∧ uP.password.val = "" := by
    simp only [uP, hsch_eq]; exact hbcr
  have hpo_p : ∀ p, uP.port = some p →
      uP.host.isSome ∧ uP.host ≠ some .empty ∧ uP.scheme.val ≠ "file" ∧ ¬ uP.opaquePath ∧ defaultPort uP.scheme ≠ some p := by
    intro p hp'
    have hg := hbpo p hp'
    exact ⟨hg.1, hg.2.1, hnf_u, by simp [uP, URLRecord.opaquePath, URLPath.isOpaque, hlist], by simp only [uP, hsch_eq]; exact hg.2.2.2.2⟩
  unfold phaseRelativeSlash at hp
  split at hp
  · split at hp
    · exact phaseAuthority_preserves hostFn hfn enc url _ _ hsch_v hnf_u hus hpw hpo hlist u errs' hp
    · exact phaseAuthority_preserves hostFn hfn enc url errs _ hsch_v hnf_u hus hpw hpo hlist u errs' hp
  · split at hp
    · exact phaseAuthority_preserves hostFn hfn enc url _ _ hsch_v hnf_u hus hpw hpo hlist u errs' hp
    · exact phasePath_preserves enc uP errs [] _ hsch_p hho_p hcr_p hpo_p
        ⟨[], hlist, fun _ hm => by cases hm⟩
        (fun _ hm => by cases hm) u errs' hp
  · exact phasePath_preserves enc uP errs [] _ hsch_p hho_p hcr_p hpo_p
      ⟨[], hlist, fun _ hm => by cases hm⟩
      (fun _ hm => by cases hm) u errs' hp

private theorem phaseRelative_preserves (hostFn : String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (enc : CheckedQueryEncoder) (b : URLRecord)
    (hb : BaseURLInvariant b) (hbnf : b.scheme.val ≠ "file") (hbno : ¬ b.opaquePath)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char)
    (hus : url.username.val = "") (hpw : url.password.val = "")
    (hpo : url.port = none) (hlist : url.path = .list []) :
    ∀ u errs', phaseRelative hostFn enc.toQueryEncoder b url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  rcases urlRecord_invariant_elim hb.1 with ⟨hbsch, hbho, hbcr, hbpo, hbpa⟩
  have hblist : ∃ segs, b.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s.val = true := by
    cases hbp : b.path with
    | «opaque» op => simp [URLRecord.opaquePath, URLPath.isOpaque, hbp] at hbno
    | list segs => exact ⟨segs, rfl, fun s _ => s.valid⟩
  let u1 : URLRecord := { url with scheme := b.scheme }
  let u2 : URLRecord := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := none }
  have hsh_sc : (shortenPathModel u2).scheme = b.scheme := by
    unfold shortenPathModel; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  have hsh_un : (shortenPathModel u2).username = b.username := by
    unfold shortenPathModel; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  have hsh_pw : (shortenPathModel u2).password = b.password := by
    unfold shortenPathModel; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  have hsh_ho : (shortenPathModel u2).host = b.host := by
    unfold shortenPathModel; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  have hsh_po : (shortenPathModel u2).port = b.port := by
    unfold shortenPathModel; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  unfold phaseRelative at hp
  dsimp only at hp
  split at hp
  · exact phaseRelativeSlash_preserves hostFn hfn enc b u1 hbsch hbnf hbho hbcr hbpo
      errs _ rfl hus hpw hpo hlist u errs' hp
  · split at hp
    · exact phaseRelativeSlash_preserves hostFn hfn enc b u1 hbsch hbnf hbho hbcr hbpo
        _ _ rfl hus hpw hpo hlist u errs' hp
    · have hsh := shortenPathModel_preserves_list u2 hblist
      exact phasePath_preserves enc (shortenPathModel u2) errs [] _
        (by rw [hsh_sc]; exact hbsch)
        (by rw [hsh_sc, hsh_ho]; exact hbho) (by rw [hsh_sc, hsh_ho, hsh_un, hsh_pw]; exact hbcr)
        (fun p h => by
          rw [hsh_po] at h
          have hbp_none : (shortenPathModel u2).opaquePath = false := by
            rcases hsh with ⟨s', hs', _⟩; simp [URLRecord.opaquePath, URLPath.isOpaque, hs']
          have hg := hbpo p h
          exact ⟨by rw [hsh_ho]; exact hg.1, by rw [hsh_ho]; exact hg.2.1,
            by rw [hsh_sc]; exact hg.2.2.1, by simp [hbp_none], by rw [hsh_sc]; exact hg.2.2.2.2⟩)
        hsh (fun _ hm => by cases hm) u errs' hp
  · let u2q : URLRecord := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := some Infra.ASCIIString.empty }
    have hinv_q : BaseURLInvariant u2q :=
      ⟨urlRecord_invariant_mk u2q hbsch hbho hbcr hbpo hbpa, fun hf => False.elim (hbnf hf)⟩
    exact phaseQuery_preserves enc u2q errs _ hinv_q u errs' hp
  · let u2f : URLRecord := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := b.query, fragment := some Infra.ASCIIString.empty }
    have hinv_f : BaseURLInvariant u2f :=
      ⟨urlRecord_invariant_mk u2f hbsch hbho hbcr hbpo hbpa, fun hf => False.elim (hbnf hf)⟩
    exact phaseFragment_preserves u2f errs _ hinv_f u errs' hp
  · simp only [Bikeshed2Lean.ParseOutcome.mk.injEq, Option.some.injEq] at hp
    rcases hp with ⟨rfl, _⟩
    exact ⟨urlRecord_invariant_mk _ hbsch hbho hbcr hbpo hbpa, fun hf => False.elim (hbnf hf)⟩
  · have hsh := shortenPathModel_preserves_list u2 hblist
    exact phasePath_preserves enc (shortenPathModel u2) errs [] _
      (by rw [hsh_sc]; exact hbsch)
      (by rw [hsh_sc, hsh_ho]; exact hbho) (by rw [hsh_sc, hsh_ho, hsh_un, hsh_pw]; exact hbcr)
      (fun p h => by
        rw [hsh_po] at h
        have hbp_none : (shortenPathModel u2).opaquePath = false := by
          rcases hsh with ⟨s', hs', _⟩; simp [URLRecord.opaquePath, URLPath.isOpaque, hs']
        have hg := hbpo p h
        exact ⟨by rw [hsh_ho]; exact hg.1, by rw [hsh_ho]; exact hg.2.1,
          by rw [hsh_sc]; exact hg.2.2.1, by simp [hbp_none], by rw [hsh_sc]; exact hg.2.2.2.2⟩)
      hsh (fun _ hm => by cases hm) u errs' hp

private theorem base_non_opaque_of_special (b : URLRecord) (hb : URLRecord.Invariant b)
    (hsp : b.isSpecial = true) : ¬ b.opaquePath := by
  have hlist := hb.2.2.2.2.2.2.2.1 hsp
  simp only [URLRecord.opaquePath]
  simp only [URLPath.isList_eq_not_isOpaque, Bool.not_eq_true'] at hlist
  simp [hlist]

/-- **Main Invariant Preservation Theorem**: for any `hostFn` satisfying `HostFnValid`
(covering both `hostParser_patched` and `hostParser_unmodified`), any valid base URL (or `none`),
and ALL non-failure parses — even when validation errors occur — `phasedParserWith` produces a
record satisfying `BaseURLInvariant` (and hence `URLRecord.Invariant`). -/
theorem phasedParserWith_preserves_invariants
    (hostFn : String → Bool → ParseOutcome Host) (hfn : HostFnValid hostFn)
    (enc : CheckedQueryEncoder) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h : phasedParserWith hostFn enc.toQueryEncoder input base = ⟨some u, errs⟩) :
    BaseURLInvariant u := by
  unfold phasedParserWith at h
  dsimp only at h
  cases hsc : scanSchemePrefixList (preprocessInputList input.toList).1 with
  | none =>
      rw [hsc] at h
      unfold phaseNoScheme at h
      cases base with
      | none => simp at h
      | some b =>
          by_cases hop : b.opaquePath
          · simp only [hop, ↓reduceIte] at h
            split at h
            · rcases urlRecord_invariant_elim (hbase b rfl).1 with ⟨hbsch, _, _, _, hbpa⟩
              cases hbp : b.path with
              | list _ => simp [URLRecord.opaquePath, URLPath.isOpaque, hbp] at hop
              | «opaque» op =>
                  unfold ValidPathForURLPriv at hbpa
                  rw [hbp] at hbpa
                  let uf : URLRecord := { scheme := b.scheme, path := b.path, query := b.query, fragment := some Infra.ASCIIString.empty }
                  have hns : isSpecialScheme b.scheme = false := by
                    simpa [URLRecord.isSpecial] using hbpa.1
                  have huf_inv : BaseURLInvariant uf := by
                    refine ⟨urlRecord_invariant_mk uf hbsch ?_ (fun _ => ⟨rfl, rfl⟩)
                      (fun p hp => by simp [uf] at hp) ?_,
                      fun hfile => by
                        have hbf : b.scheme.val = "file" := hfile
                        simp [hbf, isSpecialScheme] at hns⟩
                    · simp [uf, ValidSchemeHostPriv, hns]
                    · simp [uf, ValidPathForURLPriv, hbp, URLRecord.isSpecial, hns]
                  exact phaseFragment_preserves uf _ _ huf_inv u errs h
            · simp at h
          · have hopf : b.opaquePath = false := Bool.eq_false_iff.mpr hop
            simp only [hopf, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hnf : b.scheme.val ≠ "file"
            · have hbf : (b.scheme.val != "file") = true := by simp [bne_iff_ne, hnf]
              simp only [hbf, ↓reduceIte] at h
              exact phaseRelative_preserves hostFn hfn enc b (hbase b rfl) hnf hop {} _ _
                rfl rfl rfl rfl u errs h
            · have hfeq : b.scheme.val = "file" := by
                cases Decidable.em (b.scheme.val = "file") <;> simp_all
              have hbf : (b.scheme.val != "file") = false := by simp [hfeq]
              simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
              exact phaseFile_preserves hostFn hfn enc (some b) hbase {} _ _ rfl rfl rfl rfl u errs h
  | some pair =>
      rcases pair with ⟨schemeStr, afterColon⟩
      rw [hsc] at h
      have hsch := scanSchemePrefixList_scheme_valid hsc
      have hsch_asc : isASCIIString schemeStr = true := isURLSchemeString_isASCII hsch.1
      let schemeASCII : Infra.ASCIIString := ⟨schemeStr, hsch_asc⟩
      have hto : toASCIIStringOrEmpty schemeStr = schemeASCII := toASCIIStringOrEmpty_of_isASCII hsch_asc
      dsimp only at h
      rw [hto] at h
      have hsch' : isURLSchemeString schemeASCII.val = true ∧ schemeASCII.val = asciiLowercase schemeASCII.val := hsch
      by_cases hfile : schemeASCII.val = "file"
      · simp only [hfile, beq_self_eq_true, ↓reduceIte] at h
        exact phaseFile_preserves hostFn hfn enc base hbase { scheme := schemeASCII } _ afterColon
          rfl rfl rfl rfl u errs h
      · have hfile_f : (schemeASCII.val == "file") = false := beq_false_of_ne hfile
        simp only [hfile_f, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hsp : isSpecialScheme schemeASCII
        · simp only [URLRecord.isSpecial, hsp, ↓reduceIte] at h
          cases base with
          | none =>
              simp only at h
              split at h
              · exact phaseAuthority_preserves hostFn hfn enc { scheme := schemeASCII } _ _ hsch' hfile
                  rfl rfl rfl rfl u errs h
              · exact phaseAuthority_preserves hostFn hfn enc { scheme := schemeASCII } _ _ hsch' hfile
                  rfl rfl rfl rfl u errs h
          | some b =>
              by_cases hbs : b.scheme = schemeASCII
              · simp only [hbs, beq_self_eq_true, ↓reduceIte] at h
                have hspb : b.isSpecial = true := by simp [URLRecord.isSpecial, hbs, hsp]
                have hbno := base_non_opaque_of_special b (hbase b rfl).1 hspb
                split at h
                · exact phaseAuthority_preserves hostFn hfn enc { scheme := schemeASCII } _ _ hsch' hfile
                    rfl rfl rfl rfl u errs h
                · exact phaseRelative_preserves hostFn hfn enc b (hbase b rfl)
                    (by rw [hbs]; exact hfile) hbno { scheme := schemeASCII } _ _ rfl rfl rfl rfl u errs h
              · have hbs' : (b.scheme == schemeASCII) = false := beq_false_of_ne hbs
                simp only [hbs', Bool.false_eq_true, ↓reduceIte] at h
                split at h
                · exact phaseAuthority_preserves hostFn hfn enc { scheme := schemeASCII } _ _ hsch' hfile
                    rfl rfl rfl rfl u errs h
                · exact phaseAuthority_preserves hostFn hfn enc { scheme := schemeASCII } _ _ hsch' hfile
                    rfl rfl rfl rfl u errs h
        · have hspf : isSpecialScheme schemeASCII = false := Bool.eq_false_iff.mpr hsp
          simp only [URLRecord.isSpecial, hspf, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · exact phaseAuthority_preserves hostFn hfn enc { scheme := schemeASCII } _ _ hsch' hfile
              rfl rfl rfl rfl u errs h
          · exact phasePath_preserves enc { scheme := schemeASCII } _ [] _ hsch'
              (by simp [ValidSchemeHostPriv, hspf])
              (fun _ => ⟨rfl, rfl⟩) (fun p hp => by simp at hp)
              ⟨[], rfl, fun _ hm => by cases hm⟩
              (fun _ hm => by cases hm) u errs h
          · exact phaseOpaquePath_preserves enc { scheme := schemeASCII, path := .opaque Infra.ASCIIString.empty } _ _ hsch'
              (by simp [URLRecord.isSpecial, hspf]) rfl rfl rfl rfl ⟨Infra.ASCIIString.empty, rfl⟩ u errs h

/-- State-machine invariant preservation for `basicURLParserWith`. -/
theorem basicURLParserWith_preserves_invariants
    (hostFn : String → Bool → ParseOutcome Host) (hfn : HostFnValid hostFn)
    (enc : CheckedQueryEncoder) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h : basicURLParserWith hostFn enc.toQueryEncoder input base = ⟨some u, errs⟩) :
    BaseURLInvariant u := by
  rw [basicURLParserWith_eq_phasedParserWith hostFn enc.toQueryEncoder input base] at h
  exact phasedParserWith_preserves_invariants hostFn hfn enc input base hbase h

theorem basicURLParser_patched_preserves_invariants
    (enc : CheckedQueryEncoder) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h : basicURLParser_patched enc.toQueryEncoder input base = ⟨some u, errs⟩) :
    BaseURLInvariant u :=
  basicURLParserWith_preserves_invariants hostParser_patched hostParser_patched_valid
    enc input base hbase h

theorem urlInvariant_non_opaque_of_special {b : URLRecord} (hb : URLRecord.Invariant b)
    (hsp : b.isSpecial = true) : b.opaquePath = false := by
  have hlist := hb.2.2.2.2.2.2.2.1 hsp
  simp only [URLRecord.opaquePath]
  simp only [URLPath.isList_eq_not_isOpaque, Bool.not_eq_true'] at hlist
  exact hlist

theorem basicURLParserFull_preserves_base_url_invariant
    (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h_base_inv : Option.elim base True URLRecord.Invariant :=
      base_invariant_of_all (fun b hb => (hbase b hb).1))
    (h : URLStepResult.toParseOutcome (basicURLParserFull input base encoding none none
        (by simp) (by simp) h_base_inv (by trivial) (by trivial)) = ⟨some u, errs⟩) :
    BaseURLInvariant u := by
  have hp := basicURLParserFull_no_override hostParser_patched (urlMachineInvWitness hostParser_patched)
    encoding input base h_base_inv
  change URLStepResult.toParseOutcome (basicURLParserFull input base encoding none none
      (by simp) (by simp) h_base_inv (by trivial) (by trivial)) =
      basicURLParser_patched (Encoding.getOutputEncoding encoding).toQueryEncoder input base at hp
  rw [h] at hp
  exact basicURLParser_patched_preserves_invariants (Encoding.getOutputEncoding encoding).toCheckedQueryEncoder
    input base hbase hp.symm

end

end URL.Proofs
