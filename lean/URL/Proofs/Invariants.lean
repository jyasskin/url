import URL.Spec.Setters
import URL.Proofs.UTS46
import URL.Proofs.PhaseParser

/-!
# URL Representation Invariants and Parser Preservation

Formalizes:
1. `HostInvariant` (`url/url.bs:761-804`)
2. `ValidSchemeHost` (the scheme/host compatibility table at `url/url.bs:1838-1873`)
3. `URLInvariant` (the minimal `#url-representation` invariant at `url/url.bs:1811-1900`)
4. `BaseURLInvariant` (`URLInvariant` plus the `file` non-empty path invariant relied on by
   `file slash state`, `url/url.bs:2858`)
5. `basicURLParserWith_preserves_invariants` for ALL non-failure parses (with or without
   validation errors) of both `basicURLParser_patched` and `basicURLParser_unmodified`.
-/

namespace URL

/-! ## Invariant Definitions -/

/-- Host representation invariant (`url/url.bs:761-804`). -/
def HostInvariant : Host → Prop
  | .domain d => d ≠ "" ∧ ∀ c ∈ d.toList, isForbiddenDomainCP c = false
  | .ipv4 _ => True
  | .ipv6 pieces => pieces.length = 8
  | .opaque v => v ≠ "" ∧ isASCIIString v = true ∧ ∀ c ∈ v.toList, isForbiddenHostCP c = false
  | .empty => True

/-- Scheme/host compatibility table (`url/url.bs:1838-1873`) coupled with `HostInvariant`. -/
def ValidSchemeHost (scheme : String) : Option Host → Prop
  | none => ¬ isSpecialScheme scheme
  | some .empty => scheme = "file" ∨ ¬ isSpecialScheme scheme
  | some (.domain d) => isSpecialScheme scheme ∧ HostInvariant (.domain d)
  | some (.ipv4 a) => isSpecialScheme scheme ∧ HostInvariant (.ipv4 a)
  | some (.ipv6 ps) => HostInvariant (.ipv6 ps)
  | some (.opaque v) => ¬ isSpecialScheme scheme ∧ HostInvariant (.opaque v)

theorem validSchemeHost_hostInvariant {scheme : String} {h : Host}
    (hv : ValidSchemeHost scheme (some h)) : HostInvariant h := by
  cases h with
  | domain d => exact hv.2
  | ipv4 a => exact hv.2
  | ipv6 ps => exact hv
  | «opaque» v => exact hv.2
  | empty => trivial

/-- Path representation invariant (`url/url.bs:1880-1884`). -/
def ValidPathForURL (u : URLRecord) : Prop :=
  match u.path with
  | .opaque op =>
      ¬ u.isSpecial ∧ isASCIIString op = true ∧
        u.host = none ∧ u.username = "" ∧ u.password = "" ∧ u.port = none
  | .list segs => ∀ s ∈ segs, isASCIIString s = true

/-- Minimal URL representation invariant from `#url-representation` (`url/url.bs:1811-1900`).
Note that `#url-representation` permits `scheme = "file"` with `path = .list []`. -/
structure URLInvariant (u : URLRecord) : Prop where
  scheme_valid : isURLSchemeString u.scheme = true ∧ u.scheme = asciiLowercase u.scheme
  username_ascii : isASCIIString u.username = true
  password_ascii : isASCIIString u.password = true
  host_valid : ValidSchemeHost u.scheme u.host
  credentials_guard :
    (u.host = none ∨ u.host = some .empty ∨ u.scheme = "file") →
      u.username = "" ∧ u.password = ""
  port_guard : ∀ p, u.port = some p →
    u.host.isSome ∧ u.host ≠ some .empty ∧ u.scheme ≠ "file" ∧
      ¬ u.opaquePath ∧ defaultPort u.scheme ≠ some p
  path_valid : ValidPathForURL u
  query_ascii : ∀ q, u.query = some q → isASCIIString q = true
  fragment_ascii : ∀ f, u.fragment = some f → isASCIIString f = true

/-- Extended base-URL invariant (`BaseURLInvariant`): `URLInvariant` together with non-emptiness
of `file:` paths, which `file slash state` assumes when indexing `base.path[0]` (`url/url.bs:2858`). -/
def BaseURLInvariant (u : URLRecord) : Prop :=
  URLInvariant u ∧ (u.scheme = "file" → ∃ segs, u.path = .list segs ∧ segs ≠ [])

/-! ## Host Parser Invariant Preservation -/

/-- Contract satisfied by both `hostParser_patched` and `hostParser_unmodified`. -/
def HostFnValid (hostFn : UTS46 → String → Bool → ParseOutcome Host) : Prop :=
  ∀ uts inp isOpaque h errs,
    hostFn uts inp isOpaque = ⟨some h, errs⟩ →
      HostInvariant h ∧
      (isOpaque = false → (∀ v, h ≠ .opaque v) ∧ h ≠ .empty) ∧
      (isOpaque = true → (∀ d, h ≠ .domain d) ∧ (∀ a, h ≠ .ipv4 a)) ∧
      (inp ≠ "" → h ≠ .empty)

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
              split at h
              · cases h
              · next hno => rw [hres] at hno; cases hno
          | some p =>
              rcases p with ⟨ipv4Piece, nextPtr⟩
              simp only [hres] at h
              split at h
              · next hno => rw [hres] at hno; cases hno
              · next ipv4Piece' nextPtr' hno =>
                rw [hres] at hno
                cases hno
                have hoct : (if numbersSeen > 0 then ptr + 1 else ptr) ≤ cs.length := by
                  split <;> omega
                have hbd := (scanIPv4InIPv6Octet_bounds cs (if numbersSeen > 0 then ptr + 1 else ptr)
                  none hoct (fun _ hb => by cases hb) ipv4Piece nextPtr (by rw [hres])).1 rfl
                have hnext : ptr < nextPtr := by split at hbd <;> omega
                let curVal := (address[pieceIndex]?.getD 0).toNat
                let address' := address.set pieceIndex (UInt16.ofNat (curVal * 0x100 + ipv4Piece))
                let numbersSeen' := numbersSeen + 1
                let pieceIndex' := if numbersSeen' == 2 || numbersSeen' == 4 then pieceIndex + 1 else pieceIndex
                have hlen' : address'.length = 8 := by simp [address', hlen]
                have _hterm : cs.length - nextPtr < cs.length - ptr := by omega
                exact ipv4InIPv6Loop_length cs nextPtr address' pieceIndex' numbersSeen' errs hlen' h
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
            have hbd := scanHex4Aux_bounds cs ptr 0 0 (Nat.le_of_lt hlt)
            rw [hscan] at hbd
            have hnp_ge : ptr ≤ nextPtr := hbd.1
            have hnp_le : nextPtr ≤ cs.length := hbd.2.1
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
                  · have _hterm : cs.length - (nextPtr + 1) < cs.length - ptr := by omega
                    let address' := address.set pieceIndex (UInt16.ofNat val)
                    have hlen' : address'.length = 8 := by simp [address', hlen]
                    exact ipv6Loop_length cs (nextPtr + 1) address' (pieceIndex + 1) compress _ hlen' h
                · simp at h
            · next hnot =>
              have hnp_eq : nextPtr = cs.length := by omega
              have _hterm : cs.length - nextPtr < cs.length - ptr := by omega
              let address' := address.set pieceIndex (UInt16.ofNat val)
              have hlen' : address'.length = 8 := by simp [address', hlen]
              exact ipv6Loop_length cs nextPtr address' (pieceIndex + 1) compress _ hlen' h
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
  unfold ipv6Parser at h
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
                simp only [ParseOutcome.mk.injEq, Option.some.injEq] at h
                rcases h with ⟨rfl, _⟩
                exact ipv6CompressSwapLoop_length addr1 cIdx 7 (pi1 - cIdx) hlen1

private theorem upperHexDigitChar_no_forbidden_cases : ∀ n < 16,
    isForbiddenHostCP (upperHexDigitChar n) = false := by
  intro n hn
  match n with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | 9 => decide | 10 => decide | 11 => decide
  | 12 => decide | 13 => decide | 14 => decide | 15 => decide
  | k + 16 => omega

private theorem percentEncodeByteList_not_forbiddenHostCP (b : UInt8) :
    ∀ c ∈ percentEncodeByteList b, isForbiddenHostCP c = false := by
  intro c hc
  simp only [percentEncodeByteList, List.mem_cons, List.not_mem_nil, or_false] at hc
  have h16a : b.toNat / 16 < 16 := by have := b.toNat_lt; omega
  have h16b : b.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
  rcases hc with rfl | rfl | rfl
  · decide
  · exact upperHexDigitChar_no_forbidden_cases _ h16a
  · exact upperHexDigitChar_no_forbidden_cases _ h16b

private theorem utf8PercentEncodeCharList_not_forbiddenHostCP {c x : Char}
    (hc : isForbiddenHostCP c = false)
    (hx : x ∈ utf8PercentEncodeCharList inC0EncodeSet c) :
    isForbiddenHostCP x = false := by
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
      · exact False.elim (Bool.false_ne_true (by simp [inC0EncodeSet_nonASCII b hgt] at hset))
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
    (hno : ∀ c ∈ cs, isForbiddenHostCP c = false) :
    ∀ x ∈ utf8PercentEncodeList inC0EncodeSet cs, isForbiddenHostCP x = false := by
  intro x hx
  induction cs with
  | nil => simp [utf8PercentEncodeList, utf8PercentEncodeBytes, utf8EncodeList] at hx
  | cons c rest ih =>
      rw [utf8PercentEncodeList_cons, List.mem_append] at hx
      rcases hx with hx1 | hx2
      · exact utf8PercentEncodeCharList_not_forbiddenHostCP (hno c (by simp)) hx1
      · exact ih (fun y hy => hno y (by simp [hy])) hx2

private theorem utf8EncodeCharList_ne_nil (c : Char) : utf8EncodeCharList c ≠ [] :=
  (utf8EncodeCharList_nonempty_and_range c).1

private theorem domainParser_eq (uts : UTS46) (domain : String) (beStrict : Bool) :
    domainParser uts domain beStrict =
      (let strictRes := uts.toASCII domain true
       let errs := if strictRes.isNone then [ValidationError.domainToASCII] else []
       if beStrict then ⟨strictRes, errs⟩
       else
         let res? :=
           if isASCIIString domain then some (asciiLowercase domain)
           else uts.toASCII domain false
         match res? with
         | none => ⟨none, errs⟩
         | some r =>
             if r == "" || r.toList.any isForbiddenDomainCP then ⟨none, errs⟩
             else ⟨some r, errs⟩) := by
  unfold domainParser domainParserSpec
  simp only [evalDomainSteps, List.nil_append]
  cases uts.toASCII domain true <;> try dsimp only
  · by_cases hbs : beStrict = true
    · simp [hbs]
    · have hbf : beStrict = false := Bool.eq_false_iff.mpr hbs
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      cases (if isASCIIString domain then some (asciiLowercase domain) else uts.toASCII domain false) with
      | none => rfl
      | some r =>
          dsimp only [evalDomainSteps]
          by_cases he : r == ""
          · simp [he]
          · by_cases hf : r.toList.any isForbiddenDomainCP <;> simp [he, hf]
  · by_cases hbs : beStrict = true
    · simp [hbs]
    · have hbf : beStrict = false := Bool.eq_false_iff.mpr hbs
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      cases (if isASCIIString domain then some (asciiLowercase domain) else uts.toASCII domain false) with
      | none => rfl
      | some r =>
          dsimp only [evalDomainSteps]
          by_cases he : r == ""
          · simp [he]
          · by_cases hf : r.toList.any isForbiddenDomainCP <;> simp [he, hf]

private theorem opaqueHostParser_eq (inp : String) :
    opaqueHostParser inp =
      (if inp.toList.any isForbiddenHostCP then
        ⟨none, [.hostInvalidCodePoint]⟩
      else
        let errs := opaqueHostUnitsErrors inp.toList
        let encoded := utf8PercentEncodeString inp inC0EncodeSet
        if encoded == "" then ⟨some .empty, errs⟩
        else ⟨some (.opaque encoded), errs⟩) := by
  unfold opaqueHostParser opaqueHostParserSpec
  dsimp only [evalOpaqueHostSteps]
  by_cases hfb : inp.toList.any isForbiddenHostCP = true
  · simp [hfb]
  · have hfb_f : inp.toList.any isForbiddenHostCP = false := Bool.eq_false_iff.mpr hfb
    have hc0 : inC0EncodeSet = evalEncodeSet .c0Control := rfl
    simp only [hfb_f, Bool.false_eq_true, ↓reduceIte, opaqueHostUnitsErrors, hc0]
    by_cases h1 : hasNonURLUnitChar inp.toList = true <;>
      by_cases h2 : hasInvalidPctUnit inp.toList = true <;>
      by_cases he : (utf8PercentEncodeString inp (evalEncodeSet .c0Control) == "") = true <;>
      simp [h1, h2, he]

private theorem hostParser_eq (checkBomInInput : Bool) (uts : UTS46) (inp : String) (isOpaque : Bool) :
    hostParser checkBomInInput uts inp isOpaque =
      (match inp.toList with
      | '[' :: rest =>
          if rest.getLast? != some ']' then ⟨none, [.ipv6Unclosed]⟩
          else
            let res := ipv6Parser (String.ofList rest.dropLast)
            ⟨res.value.map .ipv6, res.errors⟩
      | _ =>
          if isOpaque then opaqueHostParser inp
          else
            let errs1 := if hasPercentEncodedByte inp then [ValidationError.domainPercentEncoded] else []
            let domain := utf8DecodeWithoutBOM (percentDecodeString inp)
            let domRes := domainParser uts domain false
            let errs2 := errs1 ++ domRes.errors
            match domRes.value with
            | none => ⟨none, errs2⟩
            | some asciiDomain =>
                if endsInNumber asciiDomain then
                  let checkedStr := if checkBomInInput then inp else domain
                  let errs3 := if !isASCIIString checkedStr then errs2 ++ [.ipv4NonASCIIInput] else errs2
                  let v4Res := ipv4Parser asciiDomain
                  ⟨v4Res.value.map .ipv4, errs3 ++ v4Res.errors⟩
                else
                  ⟨some (.domain asciiDomain), errs2⟩) := by
  have rest_eq :
      evalHostParserSteps uts inp isOpaque "" "" []
        [ HostParserStep.ifOpaqueRunOpaqueHostParser
        , HostParserStep.assertNotEmpty
        , HostParserStep.ifContainsPercentByteError ValidationError.domainPercentEncoded
        , HostParserStep.letDomainUTF8DecodePercentDecode
        , HostParserStep.letAsciiDomainDomainParser false
        , HostParserStep.ifAsciiDomainFailureReturnFailure
        , HostParserStep.ifEndsInNumberParseIPv4 checkBomInInput ValidationError.ipv4NonASCIIInput
        , HostParserStep.returnDomain ] =
      if isOpaque then opaqueHostParser inp
      else
        let errs1 := if hasPercentEncodedByte inp then [ValidationError.domainPercentEncoded] else []
        let domain := utf8DecodeWithoutBOM (percentDecodeString inp)
        let domRes := domainParser uts domain false
        let errs2 := errs1 ++ domRes.errors
        match domRes.value with
        | none => ⟨none, errs2⟩
        | some asciiDomain =>
            if endsInNumber asciiDomain then
              let checkedStr := if checkBomInInput then inp else domain
              let errs3 := if !isASCIIString checkedStr then errs2 ++ [.ipv4NonASCIIInput] else errs2
              let v4Res := ipv4Parser asciiDomain
              ⟨v4Res.value.map .ipv4, errs3 ++ v4Res.errors⟩
            else ⟨some (.domain asciiDomain), errs2⟩ := by
    by_cases hop : isOpaque = true
    · simp [hop, evalHostParserSteps]
    · have hopf : isOpaque = false := Bool.eq_false_iff.mpr hop
      simp only [hopf, Bool.false_eq_true, ↓reduceIte, evalHostParserSteps]
      cases domainParser uts (utf8DecodeWithoutBOM (percentDecodeString inp)) false with
      | mk dv de =>
          cases dv with
          | none => simp
          | some a =>
              dsimp only [evalHostParserSteps]
              by_cases hend : endsInNumber a = true
              · simp only [hend, ↓reduceIte]
                by_cases hpct : hasPercentEncodedByte inp = true <;> simp [hpct]
              · have hendf : endsInNumber a = false := Bool.eq_false_iff.mpr hend
                simp only [hendf, Bool.false_eq_true, ↓reduceIte]
                by_cases hpct : hasPercentEncodedByte inp = true <;> simp [hpct]
  unfold hostParser hostParserSpec
  rw [evalHostParserSteps]
  dsimp only
  cases hcs : inp.toList with
  | nil => exact rest_eq
  | cons c rest =>
      dsimp only
      by_cases hlb : c = '['
      · subst hlb
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hlast : (rest.getLast? != some ']') = true
        · simp [hlast]
        · have hlastf : (rest.getLast? != some ']') = false := Bool.eq_false_iff.mpr hlast
          simp [hlastf]
      · have hlbf : (c == '[') = false := beq_false_of_ne hlb
        simp only [hlbf, Bool.false_eq_true, ↓reduceIte]
        split
        · next _ hEq => exact False.elim (hlb (List.cons.inj hEq).1)
        · exact rest_eq


private theorem opaqueHostParser_valid {inp : String} {h : Host} {errs : List ValidationError}
    (ho : opaqueHostParser inp = ⟨some h, errs⟩) :
    HostInvariant h ∧ (∀ d, h ≠ .domain d) ∧ (∀ a, h ≠ .ipv4 a) ∧ (inp ≠ "" → h ≠ .empty) := by
  rw [opaqueHostParser_eq] at ho
  split at ho
  · simp at ho
  · next hforb =>
    have hno : ∀ c ∈ inp.toList, isForbiddenHostCP c = false := by
      intro c hc
      cases hf : isForbiddenHostCP c
      · rfl
      · exact False.elim (hforb (List.any_eq_true.mpr ⟨c, hc, hf⟩))
    have hascii : isASCIIString (utf8PercentEncodeString inp inC0EncodeSet) = true := by
      simp only [utf8PercentEncodeString, isASCIIString, String.toList_ofList, List.all_eq_true]
      exact utf8PercentEncodeBytes_isASCII inC0EncodeSet_nonASCII _
    have hnoforb : ∀ x ∈ (utf8PercentEncodeString inp inC0EncodeSet).toList,
        isForbiddenHostCP x = false := by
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
      simp only [ParseOutcome.mk.injEq, Option.some.injEq] at ho
      rcases ho with ⟨rfl, _⟩
      refine ⟨trivial, (fun d hd => by cases hd), (fun a ha => by cases ha), (fun hne => False.elim (hne hemp))⟩
    · next hne =>
      have hne' : utf8PercentEncodeString inp inC0EncodeSet ≠ "" := fun hEq => hne (beq_iff_eq.mpr hEq)
      simp only [ParseOutcome.mk.injEq, Option.some.injEq] at ho
      rcases ho with ⟨rfl, _⟩
      exact ⟨⟨hne', hascii, hnoforb⟩, (fun d hd => by cases hd), (fun a ha => by cases ha), (fun _ hEq => by cases hEq)⟩

private theorem domainParser_valid (uts : UTS46) (domain : String) {res : String} {errs : List ValidationError}
    (hd : domainParser uts domain false = ⟨some res, errs⟩) :
    res ≠ "" ∧ ∀ c ∈ res.toList, isForbiddenDomainCP c = false := by
  rw [domainParser_eq] at hd
  dsimp only at hd
  simp only [Bool.false_eq_true, ↓reduceIte] at hd
  cases hres : (if isASCIIString domain then some (asciiLowercase domain) else uts.toASCII domain false) with
  | none => simp [hres] at hd
  | some r =>
      simp only [hres] at hd
      split at hd
      · simp at hd
      · next hbad =>
        simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, not_or] at hbad
        simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hd
        rcases hd with ⟨rfl, _⟩
        refine ⟨hbad.1, fun c hc => ?_⟩
        cases hf : isForbiddenDomainCP c
        · rfl
        · exact False.elim (hbad.2 ⟨c, hc, hf⟩)

/-- Both `hostParser_patched` and `hostParser_unmodified` satisfy `HostFnValid`. -/
theorem hostParser_valid (checkBom : Bool) : HostFnValid (hostParser checkBom) := by
  intro uts inp isOpaque h errs hp
  rw [hostParser_eq] at hp
  cases hinp : inp.toList with
  | nil =>
      rw [hinp] at hp
      dsimp only at hp
      split at hp
      · next hop =>
        have hemp : inp = "" := String.ext (by simp [hinp])
        rcases opaqueHostParser_valid hp with ⟨hinv, hnd, hna, _⟩
        exact ⟨hinv, (fun hf => False.elim (Bool.false_ne_true (hf ▸ hop))), (fun _ => ⟨hnd, hna⟩),
          (fun hne => False.elim (hne hemp))⟩
      · next hopf =>
        have hop : isOpaque = false := Bool.eq_false_iff.mpr hopf
        cases heq : domainParser uts (utf8DecodeWithoutBOM (percentDecodeString inp)) false with
        | mk dv herrs =>
            cases dv with
            | none => simp [heq] at hp
            | some asciiDom =>
                have ⟨hne, hnof⟩ := domainParser_valid uts _ heq
                simp only [heq] at hp
                split at hp
                · cases hv4 : (ipv4Parser asciiDom).value with
                  | none => simp [hv4] at hp
                  | some a =>
                      simp only [hv4, Option.map_some, ParseOutcome.mk.injEq, Option.some.injEq] at hp
                      rcases hp with ⟨rfl, _⟩
                      exact ⟨trivial, (fun _ => ⟨(fun _ hh => by cases hh), (fun hh => by cases hh)⟩),
                        (fun ht => by simp [hop] at ht), (fun _ hh => by cases hh)⟩
                · simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hp
                  rcases hp with ⟨rfl, _⟩
                  exact ⟨⟨hne, hnof⟩, (fun _ => ⟨(fun _ hh => by cases hh), (fun hh => by cases hh)⟩),
                    (fun ht => by simp [hop] at ht), (fun _ hh => by cases hh)⟩
  | cons c rest =>
      rw [hinp] at hp
      split at hp
      · next _ rest' _ =>
        split at hp
        · simp at hp
        · cases heq : ipv6Parser (String.ofList rest'.dropLast) with
          | mk v6 es6 =>
              cases v6 with
              | none => simp [heq] at hp
              | some ps =>
                  have hlen : ps.length = 8 := ipv6Parser_length _ heq
                  simp only [heq, Option.map_some, ParseOutcome.mk.injEq, Option.some.injEq] at hp
                  rcases hp with ⟨rfl, _⟩
                  exact ⟨hlen, (fun _ => ⟨(fun _ hh => by cases hh), (fun hh => by cases hh)⟩),
                    (fun _ => ⟨(fun _ hh => by cases hh), (fun _ hh => by cases hh)⟩), (fun _ hh => by cases hh)⟩
      · by_cases hop : isOpaque
        · simp only [hop, ↓reduceIte] at hp
          rcases opaqueHostParser_valid hp with ⟨hinv, hnd, hna, hne⟩
          exact ⟨hinv, (fun hf => False.elim (Bool.false_ne_true (hf ▸ hop))), (fun _ => ⟨hnd, hna⟩), hne⟩
        · have hopf : isOpaque = false := Bool.eq_false_iff.mpr hop
          simp only [hopf, Bool.false_eq_true, ↓reduceIte] at hp
          cases heq : domainParser uts (utf8DecodeWithoutBOM (percentDecodeString inp)) false with
          | mk dv herrs =>
              cases dv with
              | none => simp [heq] at hp
              | some asciiDom =>
                  have ⟨hne, hnof⟩ := domainParser_valid uts _ heq
                  simp only [heq] at hp
                  split at hp
                  · cases hv4 : (ipv4Parser asciiDom).value with
                    | none => simp [hv4] at hp
                    | some a =>
                        simp only [hv4, Option.map_some, ParseOutcome.mk.injEq, Option.some.injEq] at hp
                        rcases hp with ⟨rfl, _⟩
                        exact ⟨trivial, (fun _ => ⟨(fun _ hh => by cases hh), (fun hh => by cases hh)⟩),
                          (fun ht => by simp [hopf] at ht), (fun _ hh => by cases hh)⟩
                  · simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hp
                    rcases hp with ⟨rfl, _⟩
                    exact ⟨⟨hne, hnof⟩, (fun _ => ⟨(fun _ hh => by cases hh), (fun hh => by cases hh)⟩),
                      (fun ht => by simp [hopf] at ht), (fun _ hh => by cases hh)⟩

/-! ## ASCII & URL Helper Invariants -/

private theorem beq_false_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false :=
  Bool.eq_false_iff.mpr (fun heq => h (eq_of_beq heq))

private theorem opaquePath_with_query (u : URLRecord) (q : Option String) :
    ({ u with query := q } : URLRecord).opaquePath = u.opaquePath := rfl

private theorem opaquePath_with_fragment (u : URLRecord) (f : Option String) :
    ({ u with fragment := f } : URLRecord).opaquePath = u.opaquePath := rfl

private theorem validPath_with_query (u : URLRecord) (q : Option String)
    (h : ValidPathForURL u) : ValidPathForURL { u with query := q } := by
  unfold ValidPathForURL at h ⊢
  cases hup : u.path <;> simp [hup] at h ⊢ <;> exact h

private theorem validPath_with_fragment (u : URLRecord) (f : Option String)
    (h : ValidPathForURL u) : ValidPathForURL { u with fragment := f } := by
  unfold ValidPathForURL at h ⊢
  cases hup : u.path <;> simp [hup] at h ⊢ <;> exact h

private theorem asciiLowerChar_idem (c : Char) :
    asciiLowerChar (asciiLowerChar c) = asciiLowerChar c := by
  unfold asciiLowerChar
  split
  · next hu =>
    simp only [isASCIIUpperAlpha, Bool.and_eq_true, decide_eq_true_eq] at hu
    have hlt : c.toNat + 32 < 0xD800 := by omega
    have hlow : isASCIIUpperAlpha (Char.ofNat (c.toNat + 32)) = false := by
      simp only [isASCIIUpperAlpha, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
      rw [char_ofNat_toNat_lt (Or.inl hlt)]
      right; omega
    simp [hlow]
  · simp

private theorem isASCIIAlpha_asciiLowerChar {c : Char} (h : isASCIIAlpha c = true) :
    isASCIIAlpha (asciiLowerChar c) = true := by
  unfold asciiLowerChar
  split
  · next hu =>
    simp only [isASCIIUpperAlpha, Bool.and_eq_true, decide_eq_true_eq] at hu
    have hlt : c.toNat + 32 < 0xD800 := by omega
    simp only [isASCIIAlpha, isASCIIUpperAlpha, isASCIILowerAlpha, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [char_ofNat_toNat_lt (Or.inl hlt)]
    right; omega
  · exact h

private theorem isSchemeContChar_asciiLowerChar {c : Char} (h : isSchemeContChar c = true) :
    isSchemeContChar (asciiLowerChar c) = true := by
  unfold asciiLowerChar
  split
  · next hu =>
    simp only [isASCIIUpperAlpha, Bool.and_eq_true, decide_eq_true_eq] at hu
    have hlt : c.toNat + 32 < 0xD800 := by omega
    have hlow : isASCIILowerAlpha (Char.ofNat (c.toNat + 32)) = true := by
      simp only [isASCIILowerAlpha, Bool.and_eq_true, decide_eq_true_eq]
      rw [char_ofNat_toNat_lt (Or.inl hlt)]
      omega
    simp [isSchemeContChar, isASCIIAlnum, isASCIIAlpha, hlow]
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
        cases hsp : splitFirstChar (fun c => !isSchemeContChar c) rest with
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
                  have htail := (splitFirstChar_eq_some_iff (fun c => !isSchemeContChar c) rest
                    tail ':' rest').mp hsp |>.2.2
                  constructor
                  · simp only [isURLSchemeString, String.toList_ofList, List.map_cons]
                    rw [isASCIIAlpha_asciiLowerChar ha, Bool.true_and, List.all_eq_true]
                    intro x hx
                    rw [List.mem_map] at hx
                    rcases hx with ⟨y, hy, rfl⟩
                    have hyc : isSchemeContChar y = true := by
                      have := htail y hy
                      cases hs : isSchemeContChar y <;> simp_all
                    exact isSchemeContChar_asciiLowerChar hyc
                  · simp only [asciiLowercase, String.toList_ofList, List.map_map]
                    apply congrArg String.ofList
                    symm
                    apply List.map_congr_left
                    intro x _
                    exact asciiLowerChar_idem x
                · simp [hcol] at h
      · simp at h

private theorem utf8PercentEncodeString_isASCII {set : UInt8 → Bool}
    (hNonASCII : ∀ b : UInt8, b > 0x7E → set b = true) (s : String) :
    isASCIIString (utf8PercentEncodeString s set) = true := by
  simp only [utf8PercentEncodeString, isASCIIString, String.toList_ofList, List.all_eq_true]
  exact utf8PercentEncodeBytes_isASCII hNonASCII _

private theorem encodeOpaquePathChars_isASCII (fbd : Bool) (cs : List Char) :
    isASCIIString (encodeOpaquePathChars fbd cs) = true := by
  induction cs with
  | nil => simp [encodeOpaquePathChars, isASCIIString]
  | cons c rest ih =>
      cases rest with
      | nil =>
          by_cases hsp : c = ' '
          · subst hsp
            unfold encodeOpaquePathChars
            cases fbd <;> decide
          · have hmat : encodeOpaquePathChars fbd [c] =
                String.ofList (utf8PercentEncodeCharList inC0EncodeSet c) := by
              unfold encodeOpaquePathChars
              split
              · next heq => cases heq
              · next heq => cases heq; exact False.elim (hsp rfl)
              · next heq => cases heq; rfl
              · next heq => cases heq; exact False.elim (hsp rfl)
              · next heq => cases heq; simp [encodeOpaquePathChars]
            rw [hmat]
            simp only [isASCIIString, String.toList_ofList, List.all_eq_true]
            exact utf8PercentEncodeBytes_isASCII inC0EncodeSet_nonASCII _
      | cons c2 rest2 =>
          have ih' : isASCIIString (encodeOpaquePathChars fbd (c2 :: rest2)) = true := ih
          simp only [isASCIIString] at ih'
          by_cases hsp : c = ' '
          · subst hsp
            simp only [encodeOpaquePathChars, isASCIIString, String.toList_append, List.all_append]
            simp [show ([' '] : List Char).all isASCII = true from by decide, ih']
          · have hmat : encodeOpaquePathChars fbd (c :: c2 :: rest2) =
                String.ofList (utf8PercentEncodeCharList inC0EncodeSet c) ++
                  encodeOpaquePathChars fbd (c2 :: rest2) := by
              conv => lhs; unfold encodeOpaquePathChars
              split
              · next heq => cases heq
              · next heq => cases heq
              · next heq => cases heq
              · next heq => cases heq; exact False.elim (hsp rfl)
              · next heq => cases heq; rfl
            rw [hmat]
            simp only [isASCIIString, String.toList_append, String.toList_ofList, List.all_append]
            have hc_asc : (utf8PercentEncodeCharList inC0EncodeSet c).all isASCII = true :=
              List.all_eq_true.mpr (utf8PercentEncodeBytes_isASCII inC0EncodeSet_nonASCII _)
            simp [hc_asc, ih']

private theorem foldUserinfoBuffer_ascii (atSeen pwdSeen : Bool) (u p : String) (buf : List Char)
    (hu : isASCIIString u = true) (hp : isASCIIString p = true) :
    let (_, u', p') := foldUserinfoBuffer atSeen pwdSeen u p buf
    isASCIIString u' = true ∧ isASCIIString p' = true := by
  unfold foldUserinfoBuffer
  have hraw : ∀ (xs : List Char) (b : Bool) (su sp : String),
      isASCIIString su = true → isASCIIString sp = true →
      let res := xs.foldl
        (fun (ps, su', sp') cp =>
          if cp == ':' && !ps then (true, su', sp')
          else
            let enc := String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp)
            if ps then (true, su', sp' ++ enc) else (false, su' ++ enc, sp'))
        (b, su, sp)
      isASCIIString res.2.1 = true ∧ isASCIIString res.2.2 = true := by
    intro xs
    induction xs with
    | nil => intro b su sp hsu hsp; exact ⟨hsu, hsp⟩
    | cons x xs ih =>
        intro b su sp hsu hsp
        simp only [List.foldl_cons]
        split
        · exact ih true su sp hsu hsp
        · have henc : isASCIIString (String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet x)) = true := by
            simp only [isASCIIString, String.toList_ofList, List.all_eq_true]
            exact utf8PercentEncodeBytes_isASCII inUserinfoEncodeSet_nonASCII _
          simp only [isASCIIString] at hsu hsp henc
          split
          · apply ih true su (sp ++ _) hsu
            simp only [isASCIIString, String.toList_append, List.all_append, hsp, henc, Bool.and_self]
          · apply ih false (su ++ _) sp
            · simp only [isASCIIString, String.toList_append, List.all_append, hsu, henc, Bool.and_self]
            · exact hsp
  exact hraw _ pwdSeen u p hu hp

private theorem foldUserinfoSegments_ascii (atSeen pwdSeen : Bool) (u p : String)
    (segs : List (List Char)) (hu : isASCIIString u = true) (hp : isASCIIString p = true) :
    let (_, u', p') := foldUserinfoSegments atSeen pwdSeen u p segs
    isASCIIString u' = true ∧ isASCIIString p' = true := by
  induction segs generalizing atSeen pwdSeen u p with
  | nil => simp [foldUserinfoSegments, hu, hp]
  | cons seg rest ih =>
      unfold foldUserinfoSegments
      have h1 := foldUserinfoBuffer_ascii atSeen pwdSeen u p seg hu hp
      cases hf : foldUserinfoBuffer atSeen pwdSeen u p seg with
      | mk pw1 rest1 =>
          rcases rest1 with ⟨u1, p1⟩
          rw [hf] at h1
          exact ih true pw1 u1 p1 h1.1 h1.2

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
              have hc1 : isASCII c1 = true := by
                have := h.1
                simp only [isASCIIAlpha, isASCIIUpperAlpha, isASCIILowerAlpha, isASCII,
                  Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
                omega
              have hc2 : isASCII c2 = true := by
                rcases h.2 with rfl | rfl <;> decide
              simp [isASCIIString, hs, hc1, hc2]
          | cons _ _ => simp at h

private theorem normalizeWindowsDriveLetter_ascii {s : String} (h : isASCIIString s = true) :
    isASCIIString (normalizeWindowsDriveLetter s) = true := by
  unfold normalizeWindowsDriveLetter
  cases hs : s.toList with
  | nil => exact h
  | cons c1 rest =>
      cases rest with
      | nil => exact h
      | cons c2 tail =>
          cases tail with
          | nil =>
              simp only [isASCIIString, hs, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true] at h
              simp [isASCIIString, h.1, show isASCII ':' = true from by decide]
          | cons _ _ => exact h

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

private theorem shortenPath_preserves_list (u : URLRecord)
    (hlist : ∃ segs, u.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true) :
    ∃ segs, u.shortenPath.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true := by
  rcases hlist with ⟨segs, hp, hasc⟩
  rw [URLRecord.shortenPath, hp]
  dsimp only
  split
  · exact ⟨segs, hp, hasc⟩
  · exact ⟨segs.dropLast, rfl, fun s hs => hasc s (dropLast_mem hs)⟩

private theorem applyPathSegment_preserves (u : URLRecord) (buf : List Char) (c : Option Char)
    (hlist : ∃ segs, u.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true)
    (hbuf : ∀ ch ∈ buf, isASCII ch = true) :
    (∃ segs, (applyPathSegment u buf c).1.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true) ∧
      ((c ≠ some '/' ∧ !(u.isSpecial && c == some '\\')) →
        ∃ segs, (applyPathSegment u buf c).1.path = .list segs ∧ segs ≠ []) := by
  rcases hlist with ⟨segs, hp, hasc⟩
  have hseg_asc : isASCIIString (String.ofList buf) = true := by
    simp only [isASCIIString, String.toList_ofList, List.all_eq_true]
    exact hbuf
  unfold applyPathSegment
  dsimp only
  split
  · have hsh := shortenPath_preserves_list u ⟨segs, hp, hasc⟩
    rcases hsh with ⟨s1, hp1, ha1⟩
    split
    · refine ⟨⟨s1 ++ [""], by simp [appendPathSegment, hp1], fun s hs => ?_⟩,
        fun _ => ⟨s1 ++ [""], by simp [appendPathSegment, hp1], by simp⟩⟩
      rcases List.mem_append.mp hs with h1 | h2
      · exact ha1 s h1
      · simp at h2; subst h2; rfl
    · next hsb =>
      refine ⟨⟨s1, hp1, ha1⟩, fun hcond => False.elim ?_⟩
      simp only [Bool.not_eq_true'] at hsb
      rcases hcond with ⟨hne, hns⟩
      cases hcc : c == some '/' <;> cases hcb : (u.isSpecial && c == some '\\') <;> simp_all [beq_iff_eq]
  · split
    · exact ⟨⟨segs ++ [""], by simp [appendPathSegment, hp], fun s hs => by
        rcases List.mem_append.mp hs with h1 | h2
        · exact hasc s h1
        · simp at h2; subst h2; rfl⟩,
        fun _ => ⟨segs ++ [""], by simp [appendPathSegment, hp], by simp⟩⟩
    · split
      · let normSeg :=
          if u.scheme == "file" && u.path == .list [] && isWindowsDriveLetter (String.ofList buf)
          then normalizeWindowsDriveLetter (String.ofList buf)
          else String.ofList buf
        have hnorm : isASCIIString normSeg = true := by
          dsimp only [normSeg]
          split
          · exact normalizeWindowsDriveLetter_ascii hseg_asc
          · exact hseg_asc
        refine ⟨⟨segs ++ [normSeg], by simp [normSeg, appendPathSegment, hp], fun s hs => ?_⟩,
          fun _ => ⟨segs ++ [normSeg], by simp [normSeg, appendPathSegment, hp], by simp⟩⟩
        rcases List.mem_append.mp hs with h1 | h2
        · exact hasc s h1
        · simp at h2; subst h2; exact hnorm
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
  · unfold URLRecord.shortenPath
    cases u.path with
    | «opaque» _ =>
        dsimp only
        split <;> simp
    | list _ =>
        dsimp only
        split <;> (try split) <;> simp
  · split
    · simp
    · split <;> simp

private theorem phasePathBody_invariants (url : URLRecord) (errs : List ValidationError)
    (buf : List Char) (endDelim : Option Char) (cs : List Char)
    (hlist : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true)
    (hbuf : ∀ ch ∈ buf, isASCII ch = true)
    (hed : endDelim ≠ some '/' ∧ !(url.isSpecial && endDelim == some '\\')) :
    let u1 := (phasePathBody url errs buf endDelim cs).1
    u1.scheme = url.scheme ∧ u1.username = url.username ∧ u1.password = url.password ∧
      u1.host = url.host ∧ u1.port = url.port ∧ u1.query = url.query ∧ u1.fragment = url.fragment ∧
      (∃ segs, u1.path = .list segs ∧ segs ≠ [] ∧ ∀ s ∈ segs, isASCIIString s = true) := by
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
    (cs : List Char) (hinv : BaseURLInvariant url)
    (hfrag_asc : ∀ f, url.fragment = some f → isASCIIString f = true) :
    ∀ u errs', phaseFragment url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  unfold phaseFragment at hp
  simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hp
  rcases hp with ⟨rfl, _⟩
  have henc_asc : isASCIIString (utf8PercentEncodeString (String.ofList cs) inFragmentEncodeSet) = true :=
    utf8PercentEncodeString_isASCII inFragmentEncodeSet_nonASCII _
  have hcur_asc : isASCIIString (url.fragment.getD "") = true := by
    cases hfr : url.fragment with
    | none => decide
    | some f => exact hfrag_asc f hfr
  have hnew_asc : isASCIIString (url.fragment.getD "" ++ utf8PercentEncodeString (String.ofList cs) inFragmentEncodeSet) = true := by
    simp only [isASCIIString, String.toList_append, List.all_append]
    simp only [isASCIIString] at hcur_asc henc_asc
    simp [hcur_asc, henc_asc]
  rcases hinv with ⟨⟨hsch, hus, hpw, hho, hcr, hpo, hpa, hqu, _⟩, hfile⟩
  refine ⟨⟨hsch, hus, hpw, hho, hcr, ?_, ?_, hqu, ?_⟩, hfile⟩
  · intro p hp
    rw [opaquePath_with_fragment]
    exact hpo p hp
  · exact validPath_with_fragment url _ hpa
  · intro f hf
    simp only [Option.some.injEq] at hf
    subst hf
    exact hnew_asc

private theorem phaseQuery_preserves (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (cs : List Char) (hinv : BaseURLInvariant url)
    (hq_asc : ∀ q, url.query = some q → isASCIIString q = true) :
    ∀ u errs', phaseQuery enc url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  unfold phaseQuery at hp
  cases hsp : splitFirstChar (· == '#') cs with
  | mk qChars tail? =>
      simp only [hsp] at hp
      have henc_asc : isASCIIString (encodeQueryForScheme enc url.scheme (String.ofList qChars)) = true :=
        encodeQueryForScheme_isASCII enc url.scheme _
      have hcur_asc : isASCIIString (url.query.getD "") = true := by
        cases hq : url.query with
        | none => decide
        | some q => exact hq_asc q hq
      have hnew_asc : isASCIIString (url.query.getD "" ++ encodeQueryForScheme enc url.scheme (String.ofList qChars)) = true := by
        simp only [isASCIIString, String.toList_append, List.all_append]
        simp only [isASCIIString] at hcur_asc henc_asc
        simp [hcur_asc, henc_asc]
      rcases hinv with ⟨⟨hsch, hus, hpw, hho, hcr, hpo, hpa, _, hfr⟩, hfile⟩
      let uq : URLRecord := { url with query := some (url.query.getD "" ++ encodeQueryForScheme enc url.scheme (String.ofList qChars)) }
      cases tail? with
      | none =>
          simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          refine ⟨⟨hsch, hus, hpw, hho, hcr, ?_, ?_, ?_, hfr⟩, hfile⟩
          · intro p hp; rw [opaquePath_with_query]; exact hpo p hp
          · exact validPath_with_query url _ hpa
          · intro q hq; simp only [Option.some.injEq] at hq; subst hq; exact hnew_asc
      | some p =>
          let uf : URLRecord := { uq with fragment := some "" }
          have huf : BaseURLInvariant uf := by
            refine ⟨⟨hsch, hus, hpw, hho, hcr, ?_, ?_, ?_, fun f hf => by simp [uf] at hf; subst hf; decide⟩, hfile⟩
            · intro pr hpr; simp only [uf]; rw [opaquePath_with_fragment, opaquePath_with_query]; exact hpo pr hpr
            · exact validPath_with_fragment _ _ (validPath_with_query url _ hpa)
            · intro q hq; simp only [uf, uq, Option.some.injEq] at hq; subst hq; exact hnew_asc
          exact phaseFragment_preserves uf _ p.2 huf (fun f hf => by simp [uf] at hf; subst hf; decide) u errs' hp

private theorem phasePath_preserves (enc : QueryEncoder) (url : URLRecord) (errs : List ValidationError)
    (initBuf cs : List Char)
    (hsch : isURLSchemeString url.scheme = true ∧ url.scheme = asciiLowercase url.scheme)
    (hus : isASCIIString url.username = true)
    (hpw : isASCIIString url.password = true)
    (hho : ValidSchemeHost url.scheme url.host)
    (hcr : (url.host = none ∨ url.host = some .empty ∨ url.scheme = "file") →
      url.username = "" ∧ url.password = "")
    (hpo : ∀ p, url.port = some p →
      url.host.isSome ∧ url.host ≠ some .empty ∧ url.scheme ≠ "file" ∧
        ¬ url.opaquePath ∧ defaultPort url.scheme ≠ some p)
    (hlist : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true)
    (hqu : ∀ q, url.query = some q → isASCIIString q = true)
    (hfr : ∀ f, url.fragment = some f → isASCIIString f = true)
    (hbuf : ∀ ch ∈ initBuf, isASCII ch = true) :
    ∀ u errs', phasePath enc url errs initBuf cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  unfold phasePath at hp
  cases hsp : splitFirstChar (fun c => c == '?' || c == '#') cs with
  | mk pChars tail? =>
      simp only [hsp] at hp
      have hed : tail?.map (·.1) ≠ some '/' ∧ !(url.isSpecial && tail?.map (·.1) == some '\\') := by
        cases tail? with
        | none => simp
        | some p =>
            have hdelim := (splitFirstChar_eq_some_iff (fun c => c == '?' || c == '#') cs pChars p.1 p.2).mp hsp |>.2.1
            simp only [Bool.or_eq_true, beq_iff_eq] at hdelim
            rcases hdelim with hd | hd <;> simp [hd]
      have hbody := phasePathBody_invariants url errs initBuf (tail?.map (·.1)) pChars hlist hbuf hed
      rcases hbody with ⟨hs1, hu1, hp1, hh1, hpo1, hq1, hfr1, segs, hpath1, hne1, hasc1⟩
      let u1 := (phasePathBody url errs initBuf (tail?.map (·.1)) pChars).1
      change u1.scheme = url.scheme at hs1
      change u1.username = url.username at hu1
      change u1.password = url.password at hp1
      change u1.host = url.host at hh1
      change u1.port = url.port at hpo1
      change u1.query = url.query at hq1
      change u1.fragment = url.fragment at hfr1
      change u1.path = .list segs at hpath1
      have hpa1 : ValidPathForURL u1 := by
        unfold ValidPathForURL
        rw [hpath1]
        exact hasc1
      have hinv1 : BaseURLInvariant u1 := by
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hpa1, ?_, ?_⟩, ?_⟩
        · rwa [hs1]
        · rwa [hu1]
        · rwa [hp1]
        · rw [hs1, hh1]; exact hho
        · rw [hh1, hs1, hu1, hp1]; exact hcr
        · intro p hp
          rw [hpo1] at hp
          have hg := hpo p hp
          refine ⟨by rw [hh1]; exact hg.1, by rw [hh1]; exact hg.2.1,
            by rw [hs1]; exact hg.2.2.1, by simp [URLRecord.opaquePath, hpath1],
            by rw [hs1]; exact hg.2.2.2.2⟩
        · rwa [hq1]
        · rwa [hfr1]
        · intro _; exact ⟨segs, hpath1, hne1⟩
      cases tail? with
      | none =>
          simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          exact hinv1
      | some p =>
          dsimp only at hp
          split at hp
          · apply phaseQuery_preserves enc { u1 with query := some "" } _ p.2 ?_
              (fun q hq => by simp at hq; subst hq; decide) u errs' hp
            rcases hinv1 with ⟨⟨hs', hu', hpw', hh', hcr', hpo', hpa', _, hfr'⟩, hfi'⟩
            refine ⟨⟨hs', hu', hpw', hh', hcr', ?_, validPath_with_query u1 _ hpa',
              fun q hq => by simp at hq; subst hq; decide, hfr'⟩, hfi'⟩
            intro pr hpr; rw [opaquePath_with_query]; exact hpo' pr hpr
          · apply phaseFragment_preserves { u1 with fragment := some "" } _ p.2 ?_
              (fun f hf => by simp at hf; subst hf; decide) u errs' hp
            rcases hinv1 with ⟨⟨hs', hu', hpw', hh', hcr', hpo', hpa', hqu', _⟩, hfi'⟩
            refine ⟨⟨hs', hu', hpw', hh', hcr', ?_, validPath_with_fragment u1 _ hpa', hqu',
              fun f hf => by simp at hf; subst hf; decide⟩, hfi'⟩
            intro pr hpr; rw [opaquePath_with_fragment]; exact hpo' pr hpr

private theorem phasePathStart_preserves (enc : QueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (cs : List Char) (hinv : BaseURLInvariant url)
    (hlist : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true) :
    ∀ u errs', phasePathStart enc url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  rcases hinv with ⟨⟨hsch, hus, hpw, hho, hcr, hpo, hpa, hqu, hfr⟩, hfile⟩
  unfold phasePathStart at hp
  split at hp
  · split at hp
    · exact phasePath_preserves enc url errs [] _ hsch hus hpw hho hcr hpo hlist hqu hfr
        (fun _ h => by cases h) u errs' hp
    · exact phasePath_preserves enc url _ [] _ hsch hus hpw hho hcr hpo hlist hqu hfr
        (fun _ h => by cases h) u errs' hp
    · exact phasePath_preserves enc url errs [] _ hsch hus hpw hho hcr hpo hlist hqu hfr
        (fun _ h => by cases h) u errs' hp
  · split at hp
    · apply phaseQuery_preserves enc { url with query := some "" } errs _ ?_
        (fun q h => by simp at h; subst h; decide) u errs' hp
      refine ⟨⟨hsch, hus, hpw, hho, hcr, ?_, validPath_with_query url _ hpa,
        fun q h => by simp at h; subst h; decide, hfr⟩, hfile⟩
      intro p h; rw [opaquePath_with_query]; exact hpo p h
    · apply phaseFragment_preserves { url with fragment := some "" } errs _ ?_
        (fun f h => by simp at h; subst h; decide) u errs' hp
      refine ⟨⟨hsch, hus, hpw, hho, hcr, ?_, validPath_with_fragment url _ hpa, hqu,
        fun f h => by simp at h; subst h; decide⟩, hfile⟩
      intro p h; rw [opaquePath_with_fragment]; exact hpo p h
    · exact phasePath_preserves enc url errs [] _ hsch hus hpw hho hcr hpo hlist hqu hfr
        (fun _ h => by cases h) u errs' hp
    · simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hp
      rcases hp with ⟨rfl, _⟩
      exact ⟨⟨hsch, hus, hpw, hho, hcr, hpo, hpa, hqu, hfr⟩, hfile⟩
    · exact phasePath_preserves enc url errs [] _ hsch hus hpw hho hcr hpo hlist hqu hfr
        (fun _ h => by cases h) u errs' hp

private theorem phaseOpaquePath_preserves (enc : QueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (cs : List Char)
    (hsch : isURLSchemeString url.scheme = true ∧ url.scheme = asciiLowercase url.scheme)
    (hnsp : ¬ url.isSpecial)
    (hus : url.username = "") (hpw : url.password = "")
    (hho : url.host = none) (hpo : url.port = none)
    (hop : ∃ op, url.path = .opaque op ∧ isASCIIString op = true)
    (hqu : ∀ q, url.query = some q → isASCIIString q = true)
    (hfr : ∀ f, url.fragment = some f → isASCIIString f = true) :
    ∀ u errs', phaseOpaquePath enc url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  rcases hop with ⟨op, hpath, hop_asc⟩
  have hfile_ne : url.scheme ≠ "file" := by
    intro hEq
    exact hnsp (by simp only [URLRecord.isSpecial, isSpecialScheme, hEq]; decide)
  unfold phaseOpaquePath at hp
  cases hsp : splitFirstChar (fun c => c == '?' || c == '#') cs with
  | mk opChars tail? =>
      simp only [hsp] at hp
      have mk_inv : ∀ (fbd : Bool),
          BaseURLInvariant { url with path := appendOpaquePath url.path (encodeOpaquePathChars fbd opChars) } := by
        intro fbd
        have hbody_asc : isASCIIString (encodeOpaquePathChars fbd opChars) = true :=
          encodeOpaquePathChars_isASCII fbd opChars
        have hnew_asc : isASCIIString (op ++ encodeOpaquePathChars fbd opChars) = true := by
          simp only [isASCIIString, String.toList_append, List.all_append]
          simp only [isASCIIString] at hop_asc hbody_asc
          simp [hop_asc, hbody_asc]
        refine ⟨⟨hsch, by simp [hus]; decide, by simp [hpw]; decide, ?_, ?_, ?_, ?_, hqu, hfr⟩,
          fun hf => False.elim (hfile_ne hf)⟩
        · simp only [hho, ValidSchemeHost]
          simpa [URLRecord.isSpecial] using hnsp
        · intro _; exact ⟨hus, hpw⟩
        · intro p hp; simp [hpo] at hp
        · simp only [ValidPathForURL, appendOpaquePath, hpath]
          exact ⟨hnsp, hnew_asc, hho, hus, hpw, hpo⟩
      cases tail? with
      | none =>
          simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          exact mk_inv false
      | some p =>
          dsimp only at hp
          let uBase := { url with path := appendOpaquePath url.path (encodeOpaquePathChars true opChars) }
          have hbase_inv := mk_inv true
          rcases hbase_inv with ⟨⟨hs', hu', hpw', hh', hcr', hpo', hpa', hqu', hfr'⟩, hfi'⟩
          split at hp
          · apply phaseQuery_preserves enc { uBase with query := some "" } _ p.2 ?_
              (fun q h => by simp at h; subst h; decide) u errs' hp
            refine ⟨⟨hs', hu', hpw', hh', hcr', ?_, validPath_with_query uBase _ hpa',
              fun q h => by simp at h; subst h; decide, hfr'⟩, hfi'⟩
            intro pr hpr; rw [opaquePath_with_query]; exact hpo' pr hpr
          · apply phaseFragment_preserves { uBase with fragment := some "" } _ p.2 ?_
              (fun f h => by simp at h; subst h; decide) u errs' hp
            refine ⟨⟨hs', hu', hpw', hh', hcr', ?_, validPath_with_fragment uBase _ hpa',
              hqu', fun f h => by simp at h; subst h; decide⟩, hfi'⟩
            intro pr hpr; rw [opaquePath_with_fragment]; exact hpo' pr hpr

private theorem phasePort_preserves (enc : QueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (pChars afterAuth : List Char)
    (hsch : isURLSchemeString url.scheme = true ∧ url.scheme = asciiLowercase url.scheme)
    (hne_file : url.scheme ≠ "file")
    (hus : isASCIIString url.username = true)
    (hpw : isASCIIString url.password = true)
    (hho : ValidSchemeHost url.scheme url.host)
    (hhost_ne : ∃ h, url.host = some h ∧ h ≠ .empty)
    (hpo : ∀ p, url.port = some p →
      url.host.isSome ∧ url.host ≠ some .empty ∧ url.scheme ≠ "file" ∧
        ¬ url.opaquePath ∧ defaultPort url.scheme ≠ some p)
    (hlist : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true)
    (hqu : ∀ q, url.query = some q → isASCIIString q = true)
    (hfr : ∀ f, url.fragment = some f → isASCIIString f = true) :
    ∀ u errs', phasePort enc url errs pChars afterAuth = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  rcases hhost_ne with ⟨h0, hh0, hhne⟩
  have hcr : (url.host = none ∨ url.host = some .empty ∨ url.scheme = "file") →
      url.username = "" ∧ url.password = "" := by
    intro hbad
    rcases hbad with h1 | h2 | h3
    · simp [hh0] at h1
    · simp [hh0] at h2; exact False.elim (hhne h2)
    · exact False.elim (hne_file h3)
  have hpa : ValidPathForURL url := by
    rcases hlist with ⟨segs, hp', ha'⟩
    unfold ValidPathForURL; rw [hp']; exact ha'
  have hinv_base : BaseURLInvariant url :=
    ⟨⟨hsch, hus, hpw, hho, hcr, hpo, hpa, hqu, hfr⟩, fun hf => False.elim (hne_file hf)⟩
  unfold phasePort at hp
  split at hp
  · split at hp
    · exact phasePathStart_preserves enc url errs afterAuth hinv_base hlist u errs' hp
    · cases hpb : parsePortBuffer url.scheme pChars with
      | error e => simp [hpb] at hp
      | ok portVal =>
          simp only [hpb] at hp
          have hpo' : ∀ p, portVal = some p →
              url.host.isSome ∧ url.host ≠ some .empty ∧ url.scheme ≠ "file" ∧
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
                refine ⟨by simp [hh0], by simp [hh0, hhne], hne_file, by simp [URLRecord.opaquePath, hps], ?_⟩
                intro heq; exact hnd (by simpa using heq)
          have hinv' : BaseURLInvariant { url with port := portVal } :=
            ⟨⟨hsch, hus, hpw, hho, hcr, hpo', by
              rcases hlist with ⟨segs, hp', ha'⟩
              unfold ValidPathForURL; simp [hp']; exact ha', hqu, hfr⟩,
              fun hf => False.elim (hne_file hf)⟩
          exact phasePathStart_preserves enc { url with port := portVal } errs afterAuth hinv'
            (by simpa using hlist) u errs' hp
  · simp at hp

private theorem hostValid_from_fn {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    (hfn : HostFnValid hostFn) (uts : UTS46) (scheme inp : String) (h : Host)
    (errs : List ValidationError)
    (hp : hostFn uts inp (!isSpecialScheme scheme) = ⟨some h, errs⟩) :
    ValidSchemeHost scheme (some h) ∧ (inp ≠ "" → h ≠ .empty) := by
  rcases hfn uts inp (!isSpecialScheme scheme) h errs hp with ⟨hinv, hsp, hnsp, hne⟩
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

private theorem phaseHostPort_preserves (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (uts : UTS46) (enc : QueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (hostPort afterAuth : List Char)
    (hsch : isURLSchemeString url.scheme = true ∧ url.scheme = asciiLowercase url.scheme)
    (hne_file : url.scheme ≠ "file")
    (hus : isASCIIString url.username = true)
    (hpw : isASCIIString url.password = true)
    (hcr_empty : hostPort ≠ [] ∨ (url.username = "" ∧ url.password = ""))
    (hpo : url.port = none)
    (hlist : url.path = .list [])
    (hqu : url.query = none) (hfr : url.fragment = none) :
    ∀ u errs', phaseHostPort hostFn uts enc url errs hostPort afterAuth = ⟨some u, errs'⟩ →
      BaseURLInvariant u := by
  intro u errs' hp
  have hlist' : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true :=
    ⟨[], hlist, fun _ hm => by cases hm⟩
  have hqu' : ∀ q, url.query = some q → isASCIIString q = true := fun q hq => by simp [hqu] at hq
  have hfr' : ∀ f, url.fragment = some f → isASCIIString f = true := fun f hf => by simp [hfr] at hf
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
            cases hres : hostFn uts (String.ofList hChars) (!url.isSpecial) with
            | mk hv herrs =>
                simp only [hres] at hp
                cases hv with
                | none => simp at hp
                | some h =>
                    have hf := hostValid_from_fn hfn uts url.scheme (String.ofList hChars) h herrs hres
                    exact phasePort_preserves enc { url with host := some h } _ pChars afterAuth
                      hsch hne_file hus hpw hf.1 ⟨h, rfl, hf.2 hne_str⟩
                      (fun p hpo' => by simp [hpo] at hpo') hlist' hqu' hfr' u errs' hp
      | none =>
          dsimp only at hp
          split at hp
          · simp at hp
          · cases hres : hostFn uts (String.ofList hChars) (!url.isSpecial) with
            | mk hv herrs =>
                simp only [hres] at hp
                cases hv with
                | none => simp at hp
                | some h =>
                    have hf := hostValid_from_fn hfn uts url.scheme (String.ofList hChars) h herrs hres
                    have hcr' : (some h = none ∨ some h = some .empty ∨ url.scheme = "file") →
                        url.username = "" ∧ url.password = "" := by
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
                      ⟨⟨hsch, hus, hpw, hf.1, hcr', fun p hpo' => by simp [hpo] at hpo',
                        by unfold ValidPathForURL; simp [hlist], hqu', hfr'⟩,
                        fun hfl => False.elim (hne_file hfl)⟩
                    exact phasePathStart_preserves enc { url with host := some h } _ afterAuth
                      hinv' (by simpa using hlist') u errs' hp

private theorem phaseAuthority_preserves (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (uts : UTS46) (enc : QueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (cs : List Char)
    (hsch : isURLSchemeString url.scheme = true ∧ url.scheme = asciiLowercase url.scheme)
    (hne_file : url.scheme ≠ "file")
    (hus : url.username = "") (hpw : url.password = "")
    (hpo : url.port = none) (hlist : url.path = .list [])
    (hqu : url.query = none) (hfr : url.fragment = none) :
    ∀ u errs', phaseAuthority hostFn uts enc url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  unfold phaseAuthority at hp
  dsimp only at hp
  cases hsp : splitLastChar (· == '@') (splitFirstChar (isAuthDelim url.isSpecial) cs).1 with
  | none =>
      simp only [hsp] at hp
      exact phaseHostPort_preserves hostFn hfn uts enc url errs _ _ hsch hne_file
        (by simp [hus]; decide) (by simp [hpw]; decide) (Or.inr ⟨hus, hpw⟩)
        hpo hlist hqu hfr u errs' hp
  | some triple =>
      rcases triple with ⟨pre, d, hostPort⟩
      simp only [hsp] at hp
      have hus_asc : isASCIIString url.username = true := by simp [hus]; decide
      have hpw_asc : isASCIIString url.password = true := by simp [hpw]; decide
      let up := foldUserinfoSegments false false url.username url.password (splitOnChar '@' pre)
      have hup_asc := foldUserinfoSegments_ascii false false url.username url.password (splitOnChar '@' pre) hus_asc hpw_asc
      change isASCIIString up.2.1 = true ∧ isASCIIString up.2.2 = true at hup_asc
      split at hp
      · simp at hp
      · next hne_hp =>
        have hne_list : hostPort ≠ [] := fun heq => hne_hp (by simp [heq])
        let uAuth : URLRecord := { url with username := up.2.1, password := up.2.2 }
        exact phaseHostPort_preserves hostFn hfn uts enc uAuth _ hostPort _ hsch hne_file
          hup_asc.1 hup_asc.2 (Or.inl hne_list) hpo hlist hqu hfr u errs' hp

private theorem validSchemeHost_file_normalize {s : String} (hs : s = "file") (h : Host)
    (hvh : ValidSchemeHost s (some h)) :
    ValidSchemeHost s (some (match h with | .domain "localhost" => Host.empty | _ => h)) := by
  subst hs
  cases h with
  | domain d =>
      split
      · exact Or.inl rfl
      · exact hvh
  | ipv4 _ => exact hvh
  | ipv6 _ => exact hvh
  | «opaque» _ => exact hvh
  | empty => exact hvh

private theorem phaseFileHost_preserves (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (uts : UTS46) (enc : QueryEncoder) (url : URLRecord)
    (errs : List ValidationError) (cs : List Char)
    (hsch : url.scheme = "file")
    (hus : url.username = "") (hpw : url.password = "")
    (hho : ValidSchemeHost url.scheme url.host)
    (hpo : url.port = none) (hlist : url.path = .list [])
    (hqu : url.query = none) (hfr : url.fragment = none) :
    ∀ u errs', phaseFileHost hostFn uts enc url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  have hsch_v : isURLSchemeString url.scheme = true ∧ url.scheme = asciiLowercase url.scheme := by
    rw [hsch]; constructor <;> decide
  have hus_a : isASCIIString url.username = true := by simp [hus]; decide
  have hpw_a : isASCIIString url.password = true := by simp [hpw]; decide
  have hqu' : ∀ q, url.query = some q → isASCIIString q = true := fun q hq => by simp [hqu] at hq
  have hfr' : ∀ f, url.fragment = some f → isASCIIString f = true := fun f hf => by simp [hfr] at hf
  have hlist' : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true :=
    ⟨[], hlist, fun _ hm => by cases hm⟩
  unfold phaseFileHost at hp
  dsimp only at hp
  split at hp
  · next hwd =>
    have hfh_asc : ∀ ch ∈ (splitFirstChar isFileHostDelim cs).1, isASCII ch = true := by
      have ha := isWindowsDriveLetter_ascii hwd
      simpa [isASCIIString, String.toList_ofList, List.all_eq_true] using ha
    exact phasePath_preserves enc url _ _ _ hsch_v hus_a hpw_a hho (fun _ => ⟨hus, hpw⟩)
      (fun p h => by simp [hpo] at h) hlist' hqu' hfr' hfh_asc u errs' hp
  · split at hp
    · have hho' : ValidSchemeHost url.scheme (some .empty) := by rw [hsch]; exact Or.inl rfl
      let uE : URLRecord := { url with host := some .empty }
      have hissp : uE.isSpecial = true := by simp only [uE, URLRecord.isSpecial, isSpecialScheme, hsch]; decide
      change phasePathStart enc uE errs _ = ⟨some u, errs'⟩ at hp
      simp only [phasePathStart, hissp, ↓reduceIte] at hp
      split at hp <;>
        exact phasePath_preserves enc uE _ [] _ hsch_v hus_a hpw_a hho'
          (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [uE, hpo] at h) hlist' hqu' hfr'
          (fun _ hm => by cases hm) u errs' hp
    · cases hres : hostFn uts (String.ofList (splitFirstChar isFileHostDelim cs).1) false with
      | mk hv herrs =>
          simp only [hres] at hp
          split at hp
          · simp at hp
          · next h =>
              have hvh : ValidSchemeHost url.scheme (some h) := by
                rcases hfn uts _ false h herrs (by rw [hres]) with ⟨hinv_h, hnf, _, _⟩
                have := hnf rfl
                cases h with
                | domain d => exact ⟨by simp only [isSpecialScheme, hsch]; decide, hinv_h⟩
                | ipv4 a => exact ⟨by simp only [isSpecialScheme, hsch]; decide, hinv_h⟩
                | ipv6 ps => exact hinv_h
                | «opaque» v => exact False.elim (this.1 v rfl)
                | empty => exact False.elim (this.2 rfl)
              have hissp : isSpecialScheme url.scheme = true := by rw [hsch]; decide
              split at hp
              · simp only [phasePathStart, URLRecord.isSpecial, hissp, ↓reduceIte] at hp
                split at hp <;>
                  exact phasePath_preserves enc { url with host := some .empty } _ [] _ hsch_v
                    hus_a hpw_a (Or.inl hsch) (fun _ => ⟨hus, hpw⟩)
                    (fun p hp' => by simp [hpo] at hp') hlist' hqu' hfr'
                    (fun _ hm => by cases hm) u errs' hp
              · simp only [phasePathStart, URLRecord.isSpecial, hissp, ↓reduceIte] at hp
                split at hp <;>
                  exact phasePath_preserves enc { url with host := some h } _ [] _ hsch_v
                    hus_a hpw_a hvh (fun _ => ⟨hus, hpw⟩)
                    (fun p hp' => by simp [hpo] at hp') hlist' hqu' hfr'
                    (fun _ hm => by cases hm) u errs' hp

private theorem phaseFileSlash_preserves (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (uts : UTS46) (enc : QueryEncoder) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char)
    (hsch : url.scheme = "file")
    (hus : url.username = "") (hpw : url.password = "")
    (hho : ValidSchemeHost url.scheme url.host)
    (hpo : url.port = none) (hlist : url.path = .list [])
    (hqu : url.query = none) (hfr : url.fragment = none) :
    ∀ u errs', phaseFileSlash hostFn uts enc base url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  have hsch_v : isURLSchemeString url.scheme = true ∧ url.scheme = asciiLowercase url.scheme := by
    rw [hsch]; constructor <;> decide
  have hus_a : isASCIIString url.username = true := by simp [hus]; decide
  have hpw_a : isASCIIString url.password = true := by simp [hpw]; decide
  have hlist0 : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true :=
    ⟨[], hlist, fun _ hm => by cases hm⟩
  have hqu0 : ∀ q, url.query = some q → isASCIIString q = true := fun q hq => by simp [hqu] at hq
  have hfr0 : ∀ f, url.fragment = some f → isASCIIString f = true := fun f hf => by simp [hfr] at hf
  unfold phaseFileSlash at hp
  split at hp
  · exact phaseFileHost_preserves hostFn hfn uts enc url errs _ hsch hus hpw hho hpo hlist hqu hfr u errs' hp
  · exact phaseFileHost_preserves hostFn hfn uts enc url _ _ hsch hus hpw hho hpo hlist hqu hfr u errs' hp
  · cases base with
    | none =>
        exact phasePath_preserves enc url errs [] cs hsch_v hus_a hpw_a hho
          (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0 hqu0 hfr0
          (fun _ hm => by cases hm) u errs' hp
    | some b =>
        by_cases hbf : b.scheme = "file"
        · have hbi := (hbase b rfl).1
          have hho' : ValidSchemeHost url.scheme b.host := by rw [hsch, ← hbf]; exact hbi.host_valid
          simp only [hbf, beq_self_eq_true, ↓reduceIte] at hp
          split at hp
          · cases hbp : b.path with
            | «opaque» op =>
                simp only [hbp] at hp
                exact phasePath_preserves enc { url with host := b.host } errs [] cs hsch_v hus_a hpw_a hho'
                  (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0 hqu0 hfr0
                  (fun _ hm => by cases hm) u errs' hp
            | list segs =>
                cases segs with
                | nil =>
                    simp only [hbp] at hp
                    exact phasePath_preserves enc { url with host := b.host } errs [] cs hsch_v hus_a hpw_a hho'
                      (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0 hqu0 hfr0
                      (fun _ hm => by cases hm) u errs' hp
                | cons p0 rest0 =>
                    have hp0_asc : isASCIIString p0 = true := by
                      have hv := hbi.path_valid
                      unfold ValidPathForURL at hv
                      rw [hbp] at hv
                      exact hv p0 (by simp)
                    simp only [hbp] at hp
                    split at hp
                    · let uBase := { url with host := b.host }
                      let uNext := { uBase with path := appendPathSegment uBase.path p0 }
                      have hlist1 : ∃ segs, uNext.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true :=
                        ⟨[p0], by simp [uNext, uBase, appendPathSegment, hlist],
                          fun s hs => by simp at hs; subst hs; exact hp0_asc⟩
                      exact phasePath_preserves enc uNext errs [] cs hsch_v hus_a hpw_a hho'
                        (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [uNext, uBase, hpo] at h)
                        hlist1 hqu0 hfr0 (fun _ hm => by cases hm) u errs' hp
                    · exact phasePath_preserves enc { url with host := b.host } errs [] cs hsch_v hus_a hpw_a hho'
                        (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0 hqu0 hfr0
                        (fun _ hm => by cases hm) u errs' hp
          · exact phasePath_preserves enc { url with host := b.host } errs [] cs hsch_v hus_a hpw_a hho'
              (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0 hqu0 hfr0
              (fun _ hm => by cases hm) u errs' hp
        · have hbf' : (b.scheme == "file") = false := beq_false_of_ne hbf
          simp only [hbf', Bool.false_eq_true, ↓reduceIte] at hp
          exact phasePath_preserves enc url errs [] cs hsch_v hus_a hpw_a hho
            (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [hpo] at h) hlist0 hqu0 hfr0
            (fun _ hm => by cases hm) u errs' hp

private theorem phaseFile_preserves (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (uts : UTS46) (enc : QueryEncoder) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char)
    (hus : url.username = "") (hpw : url.password = "")
    (hpo : url.port = none) (hlist : url.path = .list [])
    (hqu : url.query = none) (hfr : url.fragment = none) :
    ∀ u errs', phaseFile hostFn uts enc base url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  have hsch_v : isURLSchemeString "file" = true ∧ "file" = asciiLowercase "file" := ⟨by decide, by decide⟩
  have hho1 : ValidSchemeHost "file" (some .empty) := Or.inl rfl
  have hus_a : isASCIIString url.username = true := by simp [hus]; decide
  have hpw_a : isASCIIString url.password = true := by simp [hpw]; decide
  have hlist0 : ∃ segs, url.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true :=
    ⟨[], hlist, fun _ hm => by cases hm⟩
  have hqu0 : ∀ q, url.query = some q → isASCIIString q = true := fun q hq => by simp [hqu] at hq
  have hfr0 : ∀ f, url.fragment = some f → isASCIIString f = true := fun f hf => by simp [hfr] at hf
  let u1 : URLRecord := { url with scheme := "file", host := some .empty }
  unfold phaseFile at hp
  dsimp only at hp
  split at hp
  · exact phaseFileSlash_preserves hostFn hfn uts enc base hbase u1 errs _ rfl hus hpw hho1 hpo hlist hqu hfr u errs' hp
  · exact phaseFileSlash_preserves hostFn hfn uts enc base hbase u1 _ _ rfl hus hpw hho1 hpo hlist hqu hfr u errs' hp
  · cases base with
    | none =>
        exact phasePath_preserves enc u1 errs [] cs
          hsch_v hus_a hpw_a hho1 (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [u1, hpo] at h)
          hlist0 hqu0 hfr0 (fun _ hm => by cases hm) u errs' hp
    | some b =>
        by_cases hbf : b.scheme = "file"
        · rcases hbase b rfl with ⟨hbi, hbf_segs⟩
          rcases hbf_segs hbf with ⟨bsegs, hbpath, hbne⟩
          have hb_asc : ∀ s ∈ bsegs, isASCIIString s = true := by
            have hv := hbi.path_valid
            unfold ValidPathForURL at hv; rw [hbpath] at hv; exact hv
          have hho' : ValidSchemeHost "file" b.host := by rw [← hbf]; exact hbi.host_valid
          simp only [hbf, beq_self_eq_true, ↓reduceIte] at hp
          let u2 : URLRecord := { u1 with host := b.host, path := b.path, query := b.query }
          split at hp
          · simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hp
            rcases hp with ⟨rfl, _⟩
            refine ⟨⟨hsch_v, hus_a, hpw_a, hho', fun _ => ⟨hus, hpw⟩,
              fun p h => by simp [hpo] at h, by unfold ValidPathForURL; simp [hbpath]; exact hb_asc,
              hbi.query_ascii, hfr0⟩, fun _ => ⟨bsegs, hbpath, hbne⟩⟩
          · let u2q : URLRecord := { u2 with query := some "" }
            have hu2q : BaseURLInvariant u2q :=
              ⟨⟨hsch_v, hus_a, hpw_a, hho', fun _ => ⟨hus, hpw⟩,
                fun p h => by simp [u2q, u2, u1, hpo] at h, by unfold ValidPathForURL; simp [u2q, u2, hbpath]; exact hb_asc,
                fun q h => by simp [u2q] at h; subst h; decide, hfr0⟩, fun _ => ⟨bsegs, hbpath, hbne⟩⟩
            exact phaseQuery_preserves enc u2q errs _ hu2q (fun q h => by simp [u2q] at h; subst h; decide) u errs' hp
          · let u2f : URLRecord := { u2 with fragment := some "" }
            have hu2f : BaseURLInvariant u2f :=
              ⟨⟨hsch_v, hus_a, hpw_a, hho', fun _ => ⟨hus, hpw⟩,
                fun p h => by simp [u2f, u2, u1, hpo] at h, by unfold ValidPathForURL; simp [u2f, u2, hbpath]; exact hb_asc,
                hbi.query_ascii, fun f h => by simp [u2f] at h; subst h; decide⟩, fun _ => ⟨bsegs, hbpath, hbne⟩⟩
            exact phaseFragment_preserves u2f errs _ hu2f (fun f h => by simp [u2f] at h; subst h; decide) u errs' hp
          · let u3 : URLRecord := { u2 with query := none }
            have hsh_sc : u3.shortenPath.scheme = "file" := by
              unfold URLRecord.shortenPath; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            have hsh_un : u3.shortenPath.username = url.username := by
              unfold URLRecord.shortenPath; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            have hsh_pw : u3.shortenPath.password = url.password := by
              unfold URLRecord.shortenPath; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            have hsh_ho : u3.shortenPath.host = b.host := by
              unfold URLRecord.shortenPath; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            have hsh_po : u3.shortenPath.port = url.port := by
              unfold URLRecord.shortenPath; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            have hsh_qu : u3.shortenPath.query = none := by
              unfold URLRecord.shortenPath; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            have hsh_fr : u3.shortenPath.fragment = url.fragment := by
              unfold URLRecord.shortenPath; cases u3.path <;> dsimp only [u3, u2, u1] <;> first | rfl | (split <;> rfl)
            split at hp
            · have hsh := shortenPath_preserves_list u3 ⟨bsegs, hbpath, hb_asc⟩
              exact phasePath_preserves enc u3.shortenPath errs [] _
                (by rw [hsh_sc]; exact hsch_v) (by rw [hsh_un]; exact hus_a) (by rw [hsh_pw]; exact hpw_a)
                (by rw [hsh_sc, hsh_ho]; exact hho') (fun _ => ⟨by rw [hsh_un]; exact hus, by rw [hsh_pw]; exact hpw⟩)
                (fun p h => by rw [hsh_po] at h; simp [hpo] at h)
                hsh (fun q h => by rw [hsh_qu] at h; cases h) (fun f h => by rw [hsh_fr] at h; exact hfr0 f h)
                (fun _ hm => by cases hm) u errs' hp
            · let u3e : URLRecord := { u3 with path := .list [] }
              exact phasePath_preserves enc u3e (errs ++ [.fileInvalidWindowsDriveLetter]) [] _
                hsch_v hus_a hpw_a hho' (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [u3e, u3, u2, u1, hpo] at h)
                ⟨[], rfl, fun _ hm => by cases hm⟩ (fun q h => by simp [u3e, u3] at h) hfr0
                (fun _ hm => by cases hm) u errs' hp
        · have hbf' : (b.scheme == "file") = false := beq_false_of_ne hbf
          simp only [hbf', Bool.false_eq_true, ↓reduceIte] at hp
          exact phasePath_preserves enc u1 errs [] cs
            hsch_v hus_a hpw_a hho1 (fun _ => ⟨hus, hpw⟩) (fun p h => by simp [u1, hpo] at h)
            hlist0 hqu0 hfr0 (fun _ hm => by cases hm) u errs' hp

private theorem phaseRelativeSlash_preserves (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (uts : UTS46) (enc : QueryEncoder) (b url : URLRecord)
    (hbsch : isURLSchemeString b.scheme = true ∧ b.scheme = asciiLowercase b.scheme)
    (hbnf : b.scheme ≠ "file")
    (hbus : isASCIIString b.username = true) (hbpw : isASCIIString b.password = true)
    (hbho : ValidSchemeHost b.scheme b.host)
    (hbcr : (b.host = none ∨ b.host = some .empty ∨ b.scheme = "file") → b.username = "" ∧ b.password = "")
    (hbpo : ∀ p, b.port = some p → b.host.isSome ∧ b.host ≠ some .empty ∧ b.scheme ≠ "file" ∧
      ¬ b.opaquePath ∧ defaultPort b.scheme ≠ some p)
    (errs : List ValidationError) (cs : List Char)
    (hsch_eq : url.scheme = b.scheme)
    (hus : url.username = "") (hpw : url.password = "")
    (hpo : url.port = none) (hlist : url.path = .list [])
    (hqu : url.query = none) (hfr : url.fragment = none) :
    ∀ u errs', phaseRelativeSlash hostFn uts enc b url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  have hsch_v : isURLSchemeString url.scheme = true ∧ url.scheme = asciiLowercase url.scheme := by
    rw [hsch_eq]; exact hbsch
  have hnf_u : url.scheme ≠ "file" := by rw [hsch_eq]; exact hbnf
  let uP : URLRecord := { url with username := b.username, password := b.password, host := b.host, port := b.port }
  have hsch_p : isURLSchemeString uP.scheme = true ∧ uP.scheme = asciiLowercase uP.scheme := hsch_v
  have hho_p : ValidSchemeHost uP.scheme uP.host := by simp only [uP, hsch_eq]; exact hbho
  have hcr_p : (uP.host = none ∨ uP.host = some .empty ∨ uP.scheme = "file") → uP.username = "" ∧ uP.password = "" := by
    simp only [uP, hsch_eq]; exact hbcr
  have hpo_p : ∀ p, uP.port = some p →
      uP.host.isSome ∧ uP.host ≠ some .empty ∧ uP.scheme ≠ "file" ∧ ¬ uP.opaquePath ∧ defaultPort uP.scheme ≠ some p := by
    intro p hp'
    have hg := hbpo p hp'
    exact ⟨hg.1, hg.2.1, hnf_u, by simp [uP, URLRecord.opaquePath, hlist], by simp only [uP, hsch_eq]; exact hg.2.2.2.2⟩
  unfold phaseRelativeSlash at hp
  split at hp
  · split at hp
    · exact phaseAuthority_preserves hostFn hfn uts enc url _ _ hsch_v hnf_u hus hpw hpo hlist hqu hfr u errs' hp
    · exact phaseAuthority_preserves hostFn hfn uts enc url errs _ hsch_v hnf_u hus hpw hpo hlist hqu hfr u errs' hp
  · split at hp
    · exact phaseAuthority_preserves hostFn hfn uts enc url _ _ hsch_v hnf_u hus hpw hpo hlist hqu hfr u errs' hp
    · exact phasePath_preserves enc uP errs [] _ hsch_p hbus hbpw hho_p hcr_p hpo_p
        ⟨[], hlist, fun _ hm => by cases hm⟩
        (fun q hq => by simp [uP, hqu] at hq) (fun f hf => by simp [uP, hfr] at hf)
        (fun _ hm => by cases hm) u errs' hp
  · exact phasePath_preserves enc uP errs [] _ hsch_p hbus hbpw hho_p hcr_p hpo_p
      ⟨[], hlist, fun _ hm => by cases hm⟩
      (fun q hq => by simp [uP, hqu] at hq) (fun f hf => by simp [uP, hfr] at hf)
      (fun _ hm => by cases hm) u errs' hp

private theorem phaseRelative_preserves (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (hfn : HostFnValid hostFn) (uts : UTS46) (enc : QueryEncoder) (b : URLRecord)
    (hb : BaseURLInvariant b) (hbnf : b.scheme ≠ "file") (hbno : ¬ b.opaquePath)
    (url : URLRecord) (errs : List ValidationError) (cs : List Char)
    (hus : url.username = "") (hpw : url.password = "")
    (hpo : url.port = none) (hlist : url.path = .list [])
    (hqu : url.query = none) (hfr : url.fragment = none) :
    ∀ u errs', phaseRelative hostFn uts enc b url errs cs = ⟨some u, errs'⟩ → BaseURLInvariant u := by
  intro u errs' hp
  rcases hb with ⟨⟨hbsch, hbus, hbpw, hbho, hbcr, hbpo, hbpa, hbqu, hbfr⟩, _⟩
  have hblist : ∃ segs, b.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true := by
    cases hbp : b.path with
    | «opaque» op => simp [URLRecord.opaquePath, hbp] at hbno
    | list segs =>
        unfold ValidPathForURL at hbpa
        rw [hbp] at hbpa
        exact ⟨segs, rfl, hbpa⟩
  let u1 : URLRecord := { url with scheme := b.scheme }
  let u2 : URLRecord := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := none }
  have hsh_sc : u2.shortenPath.scheme = b.scheme := by
    unfold URLRecord.shortenPath; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  have hsh_un : u2.shortenPath.username = b.username := by
    unfold URLRecord.shortenPath; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  have hsh_pw : u2.shortenPath.password = b.password := by
    unfold URLRecord.shortenPath; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  have hsh_ho : u2.shortenPath.host = b.host := by
    unfold URLRecord.shortenPath; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  have hsh_po : u2.shortenPath.port = b.port := by
    unfold URLRecord.shortenPath; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  have hsh_qu : u2.shortenPath.query = none := by
    unfold URLRecord.shortenPath; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  have hsh_fr : u2.shortenPath.fragment = url.fragment := by
    unfold URLRecord.shortenPath; cases u2.path <;> dsimp only [u2, u1] <;> first | rfl | (split <;> rfl)
  unfold phaseRelative at hp
  dsimp only at hp
  split at hp
  · exact phaseRelativeSlash_preserves hostFn hfn uts enc b u1 hbsch hbnf hbus hbpw hbho hbcr hbpo
      errs _ rfl hus hpw hpo hlist hqu hfr u errs' hp
  · split at hp
    · exact phaseRelativeSlash_preserves hostFn hfn uts enc b u1 hbsch hbnf hbus hbpw hbho hbcr hbpo
        _ _ rfl hus hpw hpo hlist hqu hfr u errs' hp
    · have hsh := shortenPath_preserves_list u2 hblist
      exact phasePath_preserves enc u2.shortenPath errs [] _
        (by rw [hsh_sc]; exact hbsch) (by rw [hsh_un]; exact hbus) (by rw [hsh_pw]; exact hbpw)
        (by rw [hsh_sc, hsh_ho]; exact hbho) (by rw [hsh_sc, hsh_ho, hsh_un, hsh_pw]; exact hbcr)
        (fun p h => by
          rw [hsh_po] at h
          have hbp_none : u2.shortenPath.opaquePath = false := by
            rcases hsh with ⟨s', hs', _⟩; simp [URLRecord.opaquePath, hs']
          have hg := hbpo p h
          exact ⟨by rw [hsh_ho]; exact hg.1, by rw [hsh_ho]; exact hg.2.1,
            by rw [hsh_sc]; exact hg.2.2.1, by simp [hbp_none], by rw [hsh_sc]; exact hg.2.2.2.2⟩)
        hsh (fun q hq => by rw [hsh_qu] at hq; cases hq)
        (fun f hf => by rw [hsh_fr] at hf; simp [hfr] at hf)
        (fun _ hm => by cases hm) u errs' hp
  · let u2q : URLRecord := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := some "" }
    have hinv_q : BaseURLInvariant u2q :=
      ⟨⟨hbsch, hbus, hbpw, hbho, hbcr, hbpo, hbpa, fun q h => by simp [u2q] at h; subst h; decide,
        fun f hf => by simp [u2q, u1, hfr] at hf⟩, fun hf => False.elim (hbnf hf)⟩
    exact phaseQuery_preserves enc u2q errs _ hinv_q (fun q h => by simp [u2q] at h; subst h; decide) u errs' hp
  · let u2f : URLRecord := { u1 with username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := b.query, fragment := some "" }
    have hinv_f : BaseURLInvariant u2f :=
      ⟨⟨hbsch, hbus, hbpw, hbho, hbcr, hbpo, hbpa, hbqu, fun f h => by simp [u2f] at h; subst h; decide⟩,
        fun hf => False.elim (hbnf hf)⟩
    exact phaseFragment_preserves u2f errs _ hinv_f (fun f h => by simp [u2f] at h; subst h; decide) u errs' hp
  · simp only [ParseOutcome.mk.injEq, Option.some.injEq] at hp
    rcases hp with ⟨rfl, _⟩
    exact ⟨⟨hbsch, hbus, hbpw, hbho, hbcr, hbpo, hbpa, hbqu, fun f hf => by simp [hfr] at hf⟩,
      fun hf => False.elim (hbnf hf)⟩
  · have hsh := shortenPath_preserves_list u2 hblist
    exact phasePath_preserves enc u2.shortenPath errs [] _
      (by rw [hsh_sc]; exact hbsch) (by rw [hsh_un]; exact hbus) (by rw [hsh_pw]; exact hbpw)
      (by rw [hsh_sc, hsh_ho]; exact hbho) (by rw [hsh_sc, hsh_ho, hsh_un, hsh_pw]; exact hbcr)
      (fun p h => by
        rw [hsh_po] at h
        have hbp_none : u2.shortenPath.opaquePath = false := by
          rcases hsh with ⟨s', hs', _⟩; simp [URLRecord.opaquePath, hs']
        have hg := hbpo p h
        exact ⟨by rw [hsh_ho]; exact hg.1, by rw [hsh_ho]; exact hg.2.1,
          by rw [hsh_sc]; exact hg.2.2.1, by simp [hbp_none], by rw [hsh_sc]; exact hg.2.2.2.2⟩)
      hsh (fun q hq => by rw [hsh_qu] at hq; cases hq)
      (fun f hf => by rw [hsh_fr] at hf; simp [hfr] at hf)
      (fun _ hm => by cases hm) u errs' hp

private theorem base_non_opaque_of_special (b : URLRecord) (hb : URLInvariant b)
    (hsp : b.isSpecial = true) : ¬ b.opaquePath := by
  cases hbp : b.path with
  | «opaque» op =>
      have hpa := hb.path_valid
      unfold ValidPathForURL at hpa
      rw [hbp] at hpa
      exact False.elim (hpa.1 hsp)
  | list _ => simp [URLRecord.opaquePath, hbp]

/-- **Main Invariant Preservation Theorem**: for any `hostFn` satisfying `HostFnValid`
(covering both `hostParser_patched` and `hostParser_unmodified`), any valid base URL (or `none`),
and ALL non-failure parses — even when validation errors occur — `phasedParserWith` produces a
record satisfying `BaseURLInvariant` (and hence `URLInvariant`). -/
theorem phasedParserWith_preserves_invariants
    (hostFn : UTS46 → String → Bool → ParseOutcome Host) (hfn : HostFnValid hostFn)
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h : phasedParserWith hostFn uts enc input base = ⟨some u, errs⟩) :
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
            · rcases hbase b rfl with ⟨⟨hbsch, _, _, _, _, _, hbpa, hbqu, _⟩, _⟩
              cases hbp : b.path with
              | list _ => simp [URLRecord.opaquePath, hbp] at hop
              | «opaque» op =>
                  unfold ValidPathForURL at hbpa
                  rw [hbp] at hbpa
                  let uf : URLRecord := { scheme := b.scheme, path := b.path, query := b.query, fragment := some "" }
                  have hu_emp : isASCIIString "" = true := by decide
                  have hns : isSpecialScheme b.scheme = false := by
                    simpa [URLRecord.isSpecial] using hbpa.1
                  have huf_inv : BaseURLInvariant uf := by
                    refine ⟨⟨hbsch, hu_emp, hu_emp, ?_, fun _ => ⟨rfl, rfl⟩,
                      fun p hp => by simp [uf] at hp, ?_, hbqu, fun f hf => by simp [uf] at hf; subst hf; exact hu_emp⟩,
                      fun hfile => by
                        have hbf : b.scheme = "file" := hfile
                        have hfsp : isSpecialScheme "file" = true := by decide
                        rw [hbf] at hns; rw [hfsp] at hns; cases hns⟩
                    · simp [uf, ValidSchemeHost, hns]
                    · simp [uf, ValidPathForURL, hbp, URLRecord.isSpecial, hns, hbpa.2.1]
                  exact phaseFragment_preserves uf _ _ huf_inv
                    (fun f hf => by simp [uf] at hf; subst hf; decide) u errs h
            · simp at h
          · have hopf : b.opaquePath = false := Bool.eq_false_iff.mpr hop
            simp only [hopf, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hnf : b.scheme ≠ "file"
            · have hbf : (b.scheme != "file") = true := by simp [bne_iff_ne, hnf]
              simp only [hbf, ↓reduceIte] at h
              exact phaseRelative_preserves hostFn hfn uts enc b (hbase b rfl) hnf hop {} _ _
                rfl rfl rfl rfl rfl rfl u errs h
            · have hfeq : b.scheme = "file" := by
                cases Decidable.em (b.scheme = "file") <;> simp_all
              have hbf : (b.scheme != "file") = false := by simp [hfeq]
              simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
              exact phaseFile_preserves hostFn hfn uts enc (some b) hbase {} _ _ rfl rfl rfl rfl rfl rfl u errs h
  | some pair =>
      rcases pair with ⟨schemeStr, afterColon⟩
      rw [hsc] at h
      have hsch := scanSchemePrefixList_scheme_valid hsc
      dsimp only at h
      by_cases hfile : schemeStr = "file"
      · simp only [hfile, beq_self_eq_true, ↓reduceIte] at h
        exact phaseFile_preserves hostFn hfn uts enc base hbase { scheme := "file" } _ afterColon
          rfl rfl rfl rfl rfl rfl u errs h
      · have hfile_f : (schemeStr == "file") = false := beq_false_of_ne hfile
        simp only [hfile_f, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hsp : isSpecialScheme schemeStr
        · simp only [URLRecord.isSpecial, hsp, ↓reduceIte] at h
          cases base with
          | none =>
              simp only at h
              split at h
              · exact phaseAuthority_preserves hostFn hfn uts enc { scheme := schemeStr } _ _ hsch hfile
                  rfl rfl rfl rfl rfl rfl u errs h
              · exact phaseAuthority_preserves hostFn hfn uts enc { scheme := schemeStr } _ _ hsch hfile
                  rfl rfl rfl rfl rfl rfl u errs h
          | some b =>
              by_cases hbs : b.scheme = schemeStr
              · simp only [hbs, beq_self_eq_true, ↓reduceIte] at h
                have hspb : b.isSpecial = true := by simp [URLRecord.isSpecial, hbs, hsp]
                have hbno := base_non_opaque_of_special b (hbase b rfl).1 hspb
                split at h
                · exact phaseAuthority_preserves hostFn hfn uts enc { scheme := schemeStr } _ _ hsch hfile
                    rfl rfl rfl rfl rfl rfl u errs h
                · exact phaseRelative_preserves hostFn hfn uts enc b (hbase b rfl)
                    (by rw [hbs]; exact hfile) hbno { scheme := schemeStr } _ _ rfl rfl rfl rfl rfl rfl u errs h
              · have hbs' : (b.scheme == schemeStr) = false := beq_false_of_ne hbs
                simp only [hbs', Bool.false_eq_true, ↓reduceIte] at h
                split at h
                · exact phaseAuthority_preserves hostFn hfn uts enc { scheme := schemeStr } _ _ hsch hfile
                    rfl rfl rfl rfl rfl rfl u errs h
                · exact phaseAuthority_preserves hostFn hfn uts enc { scheme := schemeStr } _ _ hsch hfile
                    rfl rfl rfl rfl rfl rfl u errs h
        · have hspf : isSpecialScheme schemeStr = false := Bool.eq_false_iff.mpr hsp
          simp only [URLRecord.isSpecial, hspf, Bool.false_eq_true, ↓reduceIte] at h
          have hemp_asc : isASCIIString "" = true := by decide
          split at h
          · exact phaseAuthority_preserves hostFn hfn uts enc { scheme := schemeStr } _ _ hsch hfile
              rfl rfl rfl rfl rfl rfl u errs h
          · exact phasePath_preserves enc { scheme := schemeStr } _ [] _ hsch
              hemp_asc hemp_asc (by simp [ValidSchemeHost, hspf])
              (fun _ => ⟨rfl, rfl⟩) (fun p hp => by simp at hp)
              ⟨[], rfl, fun _ hm => by cases hm⟩
              (fun q hq => by simp at hq) (fun f hf => by simp at hf)
              (fun _ hm => by cases hm) u errs h
          · exact phaseOpaquePath_preserves enc { scheme := schemeStr, path := .opaque "" } _ _ hsch
              (by simp [URLRecord.isSpecial, hspf]) rfl rfl rfl rfl ⟨"", rfl, hemp_asc⟩
              (fun q hq => by simp at hq) (fun f hf => by simp at hf) u errs h

/-- State-machine invariant preservation for `basicURLParserWith`. -/
theorem basicURLParserWith_preserves_invariants
    (hostFn : UTS46 → String → Bool → ParseOutcome Host) (hfn : HostFnValid hostFn)
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h : basicURLParserWith hostFn uts enc input base = ⟨some u, errs⟩) :
    BaseURLInvariant u := by
  rw [basicURLParserWith_eq_phasedParserWith hostFn uts enc input base] at h
  exact phasedParserWith_preserves_invariants hostFn hfn uts enc input base hbase h

theorem basicURLParser_patched_preserves_invariants
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h : basicURLParser_patched uts enc input base = ⟨some u, errs⟩) :
    BaseURLInvariant u :=
  basicURLParserWith_preserves_invariants hostParser_patched (hostParser_valid true)
    uts enc input base hbase h

theorem basicURLParser_unmodified_preserves_invariants
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h : basicURLParser_unmodified uts enc input base = ⟨some u, errs⟩) :
    BaseURLInvariant u :=
  basicURLParserWith_preserves_invariants hostParser_unmodified (hostParser_valid false)
    uts enc input base hbase h

/-! ## Full Parser (`stateOverride`) and `URL` Setter Invariants -/

open URL.Proofs.ParserSteps in
private theorem fullLoop_done {stateOverride : Option ParserState}
    {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .done u errs) :
    basicURLParserFullLoop stateOverride hostFn uts enc cs base s hptr = (u, errs, false) := by
  rw [basicURLParserFullLoop.eq_def]; split <;> simp_all

private theorem fullLoop_fail {stateOverride : Option ParserState}
    {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s : URLMachineState} {hptr : s.ptr ≤ cs.length} {u : URLRecord} {errs : List ValidationError}
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .fail u errs) :
    basicURLParserFullLoop stateOverride hostFn uts enc cs base s hptr = (u, errs, true) := by
  rw [basicURLParserFullLoop.eq_def]; split <;> simp_all

private theorem fullLoop_next {stateOverride : Option ParserState}
    {hostFn : UTS46 → String → Bool → ParseOutcome Host}
    {uts : UTS46} {enc : QueryEncoder} {cs : List Char} {base : Option URLRecord}
    {s s' : URLMachineState} {hptr : s.ptr ≤ cs.length}
    (hstep : urlStepFull stateOverride hostFn uts enc cs base s = .next s') (hptr' : s'.ptr ≤ cs.length) :
    basicURLParserFullLoop stateOverride hostFn uts enc cs base s hptr =
      basicURLParserFullLoop stateOverride hostFn uts enc cs base s' hptr' := by
  rw [basicURLParserFullLoop.eq_def]; split <;> simp_all

theorem basicURLParserFullWith_preserves_invariants
    (hostFn : UTS46 → String → Bool → ParseOutcome Host) (hfn : HostFnValid hostFn)
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h : basicURLParserFullWith hostFn uts enc input base none none = (u, errs, false)) :
    BaseURLInvariant u := by
  have hno := basicURLParserFull_no_override hostFn uts enc input base
  rw [h] at hno
  exact basicURLParserWith_preserves_invariants hostFn hfn uts enc input base hbase hno.symm

theorem basicURLParserFull_preserves_invariants
    (uts : UTS46) (enc : QueryEncoder) (input : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → BaseURLInvariant b)
    {u : URLRecord} {errs : List ValidationError}
    (h : basicURLParserFull uts enc input base none none = (u, errs, false)) :
    BaseURLInvariant u :=
  basicURLParserFullWith_preserves_invariants hostParser_patched (hostParser_valid true)
    uts enc input base hbase h

theorem setUsername_preserves_invariants (u : URLRecord) (username : String)
    (hinv : BaseURLInvariant u) (hno : cannotHaveUsernamePasswordPort u = false) :
    BaseURLInvariant (setUsername u username) := by
  have husc : isASCIIString (utf8PercentEncodeString username inUserinfoEncodeSet) = true :=
    utf8PercentEncodeString_isASCII inUserinfoEncodeSet_nonASCII username
  have hnbad : ¬ (u.host = none ∨ u.host = some .empty ∨ u.scheme = "file") := by
    simp only [cannotHaveUsernamePasswordPort, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hno
    rintro (h1 | h2 | h3)
    · rw [h1] at hno; exact absurd rfl hno.1.1
    · exact hno.1.2 h2
    · exact hno.2 h3
  rcases hinv with ⟨⟨hsch, _, hpw, hho, _, hpo, hpa, hqu, hfr⟩, hf⟩
  refine ⟨⟨hsch, husc, hpw, hho, fun hbad => False.elim (hnbad hbad), ?_, ?_, hqu, hfr⟩, hf⟩
  · intro p hp
    have hg := hpo p hp
    exact ⟨hg.1, hg.2.1, hg.2.2.1, by simpa [setUsername, URLRecord.opaquePath] using hg.2.2.2.1, hg.2.2.2.2⟩
  · unfold ValidPathForURL at hpa ⊢
    cases hpath : u.path with
    | list _ => simp [hpath] at hpa; simpa [setUsername, hpath] using hpa
    | «opaque» op =>
        simp [hpath] at hpa
        exfalso; exact hnbad (Or.inl hpa.2.2.1)

theorem setPassword_preserves_invariants (u : URLRecord) (password : String)
    (hinv : BaseURLInvariant u) (hno : cannotHaveUsernamePasswordPort u = false) :
    BaseURLInvariant (setPassword u password) := by
  have hpasc : isASCIIString (utf8PercentEncodeString password inUserinfoEncodeSet) = true :=
    utf8PercentEncodeString_isASCII inUserinfoEncodeSet_nonASCII password
  have hnbad : ¬ (u.host = none ∨ u.host = some .empty ∨ u.scheme = "file") := by
    simp only [cannotHaveUsernamePasswordPort, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hno
    rintro (h1 | h2 | h3)
    · rw [h1] at hno; exact absurd rfl hno.1.1
    · exact hno.1.2 h2
    · exact hno.2 h3
  rcases hinv with ⟨⟨hsch, hus, _, hho, _, hpo, hpa, hqu, hfr⟩, hf⟩
  refine ⟨⟨hsch, hus, hpasc, hho, fun hbad => False.elim (hnbad hbad), ?_, ?_, hqu, hfr⟩, hf⟩
  · intro p hp
    have hg := hpo p hp
    exact ⟨hg.1, hg.2.1, hg.2.2.1, by simpa [setPassword, URLRecord.opaquePath] using hg.2.2.2.1, hg.2.2.2.2⟩
  · unfold ValidPathForURL at hpa ⊢
    cases hpath : u.path with
    | list _ => simp [hpath] at hpa; simpa [setPassword, hpath] using hpa
    | «opaque» op =>
        simp [hpath] at hpa
        exfalso; exact hnbad (Or.inl hpa.2.2.1)

section OverrideInvariants

open URL.Proofs.ParserSteps

private theorem fullLoop_override_fragment (ov : Option ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .fragment)
    (hinv : URLInvariant s.url) (hfile : s.url.scheme = "file" → ∃ segs, s.url.path = .list segs ∧ segs ≠ []) :
    let res := (basicURLParserFullLoop ov hostFn uts enc cs base s hptr).1
    URLInvariant res ∧ (res.scheme = "file" → ∃ segs, res.path = .list segs ∧ segs ≠ []) := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hstep : urlStepFull ov hostFn uts enc cs base s = .done s.url s.errors := by
        simp [urlStepFull_eq_dispatch, hst, stepFragment, h0, StepOutcome.toFull]
      rw [fullLoop_done hstep]
      exact ⟨hinv, hfile⟩
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      let piece := String.ofList (utf8PercentEncodeCharList inFragmentEncodeSet ch)
      let u1 := { s.url with fragment := some (s.url.fragment.getD "" ++ piece) }
      let s' : URLMachineState :=
        { s with url := u1, ptr := s.ptr + 1, errors := s.errors ++ validateURLUnitAt cs s.ptr ch }
      have hstep : urlStepFull ov hostFn uts enc cs base s = .next s' := by
        simp [urlStepFull_eq_dispatch, hst, stepFragment, h0, StepOutcome.toFull, s', u1, piece]
      rw [fullLoop_next hstep (by dsimp [s']; omega)]
      have henc_asc : isASCIIString piece = true := by
        simp only [piece, isASCIIString, String.toList_ofList, List.all_eq_true]
        exact utf8PercentEncodeBytes_isASCII inFragmentEncodeSet_nonASCII _
      have hcur_asc : isASCIIString (s.url.fragment.getD "") = true := by
        cases hfr : s.url.fragment with
        | none => decide
        | some f => exact hinv.fragment_ascii f hfr
      have hnew_asc : isASCIIString (s.url.fragment.getD "" ++ piece) = true := by
        simp only [isASCIIString, String.toList_append, List.all_append]
        simp only [isASCIIString] at hcur_asc henc_asc
        simp [hcur_asc, henc_asc]
      have hinv' : URLInvariant u1 := by
        rcases hinv with ⟨hsch, hus, hpw, hho, hcr, hpo, hpa, hqu, _⟩
        refine ⟨hsch, hus, hpw, hho, hcr, ?_, validPath_with_fragment s.url _ hpa, hqu, ?_⟩
        · intro p hp; rw [opaquePath_with_fragment]; exact hpo p hp
        · intro f hf; simp only [u1, Option.some.injEq] at hf; subst hf; exact hnew_asc
      have hfile' : u1.scheme = "file" → ∃ segs, u1.path = .list segs ∧ segs ≠ [] := hfile
      exact fullLoop_override_fragment ov hostFn uts enc cs base s' (by dsimp [s']; omega) hst hinv' hfile'
termination_by cs.length - s.ptr

private theorem fullLoop_override_query (pov : ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .query)
    (hinv : URLInvariant s.url) (hfile : s.url.scheme = "file" → ∃ segs, s.url.path = .list segs ∧ segs ≠ []) :
    let res := (basicURLParserFullLoop (some pov) hostFn uts enc cs base s hptr).1
    URLInvariant res ∧ (res.scheme = "file" → ∃ segs, res.path = .list segs ∧ segs ≠ []) := by
  cases h0 : cs[s.ptr]? with
  | none =>
      let encoded := encodeQueryForScheme enc s.url.scheme (String.ofList s.buffer)
      let u1 := { s.url with query := some (s.url.query.getD "" ++ encoded) }
      have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .done u1 s.errors := by
        simp [urlStepFull_eq_dispatch, hst, stepQueryFull, h0, u1, encoded]
      rw [fullLoop_done hstep]
      have henc_asc : isASCIIString encoded = true := encodeQueryForScheme_isASCII enc s.url.scheme _
      have hcur_asc : isASCIIString (s.url.query.getD "") = true := by
        cases hq : s.url.query with
        | none => decide
        | some q => exact hinv.query_ascii q hq
      have hnew_asc : isASCIIString (s.url.query.getD "" ++ encoded) = true := by
        simp only [isASCIIString, String.toList_append, List.all_append]
        simp only [isASCIIString] at hcur_asc henc_asc
        simp [hcur_asc, henc_asc]
      refine ⟨?_, hfile⟩
      rcases hinv with ⟨hsch, hus, hpw, hho, hcr, hpo, hpa, _, hfr⟩
      refine ⟨hsch, hus, hpw, hho, hcr, ?_, validPath_with_query s.url _ hpa, ?_, hfr⟩
      · intro p hp; rw [opaquePath_with_query]; exact hpo p hp
      · intro q hq; simp only [u1, Option.some.injEq] at hq; subst hq; exact hnew_asc
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      let s' : URLMachineState :=
        { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1, errors := s.errors ++ validateURLUnitAt cs s.ptr ch }
      have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
        simp [urlStepFull_eq_dispatch, hst, stepQueryFull, h0, s']
      rw [fullLoop_next hstep (by dsimp [s']; omega)]
      exact fullLoop_override_query pov hostFn uts enc cs base s' (by dsimp [s']; omega) hst hinv hfile
termination_by cs.length - s.ptr

private theorem fullLoop_override_path (pov : ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .path)
    (hsch : isURLSchemeString s.url.scheme = true ∧ s.url.scheme = asciiLowercase s.url.scheme)
    (hus : isASCIIString s.url.username = true) (hpw : isASCIIString s.url.password = true)
    (hho : ValidSchemeHost s.url.scheme s.url.host)
    (hcr : (s.url.host = none ∨ s.url.host = some .empty ∨ s.url.scheme = "file") →
      s.url.username = "" ∧ s.url.password = "")
    (hpo : ∀ p, s.url.port = some p →
      s.url.host.isSome ∧ s.url.host ≠ some .empty ∧ s.url.scheme ≠ "file" ∧
        ¬ s.url.opaquePath ∧ defaultPort s.url.scheme ≠ some p)
    (hlist : ∃ segs, s.url.path = .list segs ∧ ∀ seg ∈ segs, isASCIIString seg = true)
    (hqu : ∀ q, s.url.query = some q → isASCIIString q = true)
    (hfr : ∀ f, s.url.fragment = some f → isASCIIString f = true)
    (hbuf : ∀ ch ∈ s.buffer, isASCII ch = true) :
    BaseURLInvariant (basicURLParserFullLoop (some pov) hostFn uts enc cs base s hptr).1 := by
  cases h0 : cs[s.ptr]? with
  | none =>
      let ap := applyPathSegment s.url s.buffer none
      have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .done ap.1 (s.errors ++ ap.2) := by
        simp [urlStepFull_eq_dispatch, hst, stepPathFull, h0, ap]
      rw [fullLoop_done hstep]
      have hf := applyPathSegment_fields s.url s.buffer none
      have hp := applyPathSegment_preserves s.url s.buffer none hlist hbuf
      rcases hp.1 with ⟨segs1, hpath1, hasc1⟩
      rcases hp.2 (by simp) with ⟨segs2, hpath2, hne2⟩
      rw [hpath1] at hpath2; cases hpath2
      refine ⟨⟨by rw [hf.1]; exact hsch, by rw [hf.2.1]; exact hus, by rw [hf.2.2.1]; exact hpw,
        by rw [hf.1, hf.2.2.2.1]; exact hho,
        by rw [hf.1, hf.2.2.2.1, hf.2.1, hf.2.2.1]; exact hcr, ?_, ?_,
        by rw [hf.2.2.2.2.2.1]; exact hqu, by rw [hf.2.2.2.2.2.2]; exact hfr⟩,
        fun _ => ⟨segs1, hpath1, hne2⟩⟩
      · intro p hpe
        rw [hf.2.2.2.2.1] at hpe
        have hg := hpo p hpe
        exact ⟨by rw [hf.2.2.2.1]; exact hg.1, by rw [hf.2.2.2.1]; exact hg.2.1,
          by rw [hf.1]; exact hg.2.2.1, by dsimp only [ap]; simp [URLRecord.opaquePath, hpath1],
          by rw [hf.1]; exact hg.2.2.2.2⟩
      · unfold ValidPathForURL; rw [hpath1]; exact hasc1
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      by_cases hdel : ch == '/' || (s.url.isSpecial && ch == '\\')
      · let ap := applyPathSegment s.url s.buffer (some ch)
        have hqh : ch ≠ '?' ∧ ch ≠ '#' := by
          rcases Bool.or_eq_true_iff.mp hdel with hc | hc
          · have heq := eq_of_beq hc; subst heq; constructor <;> decide
          · simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨_, rfl⟩; constructor <;> decide
        let s' : URLMachineState :=
          { s with url := ap.1, buffer := [], ptr := s.ptr + 1, errors := s.errors ++ ap.2 }
        have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
          simp [urlStepFull_eq_dispatch, hst, stepPathFull, h0, hdel, hqh.1, hqh.2, s', ap]
        rw [fullLoop_next hstep (by dsimp [s']; omega)]
        have hf := applyPathSegment_fields s.url s.buffer (some ch)
        have hp := (applyPathSegment_preserves s.url s.buffer (some ch) hlist hbuf).1
        rcases hp with ⟨segs1, hpath1, hasc1⟩
        exact fullLoop_override_path pov hostFn uts enc cs base s' (by dsimp [s']; omega) hst
          (by rw [hf.1]; exact hsch) (by rw [hf.2.1]; exact hus) (by rw [hf.2.2.1]; exact hpw)
          (by rw [hf.1, hf.2.2.2.1]; exact hho)
          (by rw [hf.1, hf.2.2.2.1, hf.2.1, hf.2.2.1]; exact hcr)
          (fun p hpe => by
            rw [hf.2.2.2.2.1] at hpe
            have hg := hpo p hpe
            exact ⟨by rw [hf.2.2.2.1]; exact hg.1, by rw [hf.2.2.2.1]; exact hg.2.1,
              by rw [hf.1]; exact hg.2.2.1, by dsimp only [s', ap]; simp [URLRecord.opaquePath, hpath1],
              by rw [hf.1]; exact hg.2.2.2.2⟩)
          ⟨segs1, hpath1, hasc1⟩
          (by rw [hf.2.2.2.2.2.1]; exact hqu) (by rw [hf.2.2.2.2.2.2]; exact hfr)
          (fun _ hm => by cases hm)
      · have hdel_f : (ch == '/' || (s.url.isSpecial && ch == '\\')) = false := Bool.eq_false_iff.mpr hdel
        let s' : URLMachineState :=
          { s with
            buffer := s.buffer ++ utf8PercentEncodeCharList inPathEncodeSet ch,
            ptr := s.ptr + 1,
            errors := s.errors ++ validateURLUnitAt cs s.ptr ch }
        have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
          simp [urlStepFull_eq_dispatch, hst, stepPathFull, h0, hdel_f, s']
        rw [fullLoop_next hstep (by dsimp [s']; omega)]
        have hbuf' : ∀ x ∈ s'.buffer, isASCII x = true := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hbuf x h1
          · exact utf8PercentEncodeBytes_isASCII inPathEncodeSet_nonASCII _ x h2
        exact fullLoop_override_path pov hostFn uts enc cs base s' (by dsimp [s']; omega) hst
          hsch hus hpw hho hcr hpo hlist hqu hfr hbuf'
termination_by cs.length - s.ptr

private theorem fullLoop_override_pathStart (pov : ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .pathStart)
    (hbuf : s.buffer = [])
    (hsch : isURLSchemeString s.url.scheme = true ∧ s.url.scheme = asciiLowercase s.url.scheme)
    (hus : isASCIIString s.url.username = true) (hpw : isASCIIString s.url.password = true)
    (hho : ValidSchemeHost s.url.scheme s.url.host)
    (hcr : (s.url.host = none ∨ s.url.host = some .empty ∨ s.url.scheme = "file") →
      s.url.username = "" ∧ s.url.password = "")
    (hpo : ∀ p, s.url.port = some p →
      s.url.host.isSome ∧ s.url.host ≠ some .empty ∧ s.url.scheme ≠ "file" ∧
        ¬ s.url.opaquePath ∧ defaultPort s.url.scheme ≠ some p)
    (hlist : ∃ segs, s.url.path = .list segs ∧ ∀ seg ∈ segs, isASCIIString seg = true)
    (hqu : ∀ q, s.url.query = some q → isASCIIString q = true)
    (hfr : ∀ f, s.url.fragment = some f → isASCIIString f = true) :
    BaseURLInvariant (basicURLParserFullLoop (some pov) hostFn uts enc cs base s hptr).1 := by
  have hbuf' : ∀ ch ∈ s.buffer, isASCII ch = true := fun ch hc => by simp [hbuf] at hc
  by_cases hsp : s.url.isSpecial
  · cases h0 : cs[s.ptr]? with
    | none =>
        let s' : URLMachineState := { s with state := .path }
        have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
          simp [urlStepFull_eq_dispatch, hst, stepPathStartFull, hsp, h0, s']
        rw [fullLoop_next hstep hptr]
        exact fullLoop_override_path pov hostFn uts enc cs base s' hptr rfl
          hsch hus hpw hho hcr hpo hlist hqu hfr hbuf'
    | some ch =>
        have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
        by_cases hs : ch = '/'
        · subst hs
          let s' : URLMachineState := { s with state := .path, ptr := s.ptr + 1 }
          have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
            simp [urlStepFull_eq_dispatch, hst, stepPathStartFull, hsp, h0, s']
          rw [fullLoop_next hstep (by dsimp [s']; omega)]
          exact fullLoop_override_path pov hostFn uts enc cs base s' (by dsimp [s']; omega) rfl
            hsch hus hpw hho hcr hpo hlist hqu hfr hbuf'
        · by_cases hbs : ch = '\\'
          · subst hbs
            let s' : URLMachineState :=
              { s with state := .path, ptr := s.ptr + 1, errors := s.errors ++ [.invalidReverseSolidus] }
            have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
              simp [urlStepFull_eq_dispatch, hst, stepPathStartFull, hsp, h0, s']
            rw [fullLoop_next hstep (by dsimp [s']; omega)]
            exact fullLoop_override_path pov hostFn uts enc cs base s' (by dsimp [s']; omega) rfl
              hsch hus hpw hho hcr hpo hlist hqu hfr hbuf'
          · let s' : URLMachineState := { s with state := .path }
            have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
              simp [urlStepFull_eq_dispatch, hst, stepPathStartFull, hsp, h0, hs, hbs, s']
            rw [fullLoop_next hstep hptr]
            exact fullLoop_override_path pov hostFn uts enc cs base s' hptr rfl
              hsch hus hpw hho hcr hpo hlist hqu hfr hbuf'
  · have hspf : s.url.isSpecial = false := Bool.eq_false_iff.mpr hsp
    have hnf : s.url.scheme ≠ "file" := by
      intro hf; have ht : isSpecialScheme "file" = true := by decide
      simp [URLRecord.isSpecial, hf, ht] at hspf
    cases h0 : cs[s.ptr]? with
    | none =>
        let u1 :=
          if (some pov).isSome && s.url.host.isNone then
            { s.url with path := appendPathSegment s.url.path "" }
          else s.url
        have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .done u1 s.errors := by
          simp [urlStepFull_eq_dispatch, hst, stepPathStartFull, hspf, h0, u1]
        rw [fullLoop_done hstep]
        rcases hlist with ⟨segs, hp, hasc⟩
        by_cases hhn : s.url.host.isNone
        · simp only [u1, hhn, Option.isSome_some, Bool.and_self, ↓reduceIte]
          refine ⟨⟨hsch, hus, hpw, hho, hcr, ?_, ?_, hqu, hfr⟩, fun hf => absurd hf hnf⟩
          · intro p hpe; have hg := hpo p hpe
            exact ⟨hg.1, hg.2.1, hg.2.2.1, by simp [URLRecord.opaquePath, appendPathSegment, hp], hg.2.2.2.2⟩
          · unfold ValidPathForURL; simp only [appendPathSegment, hp]
            intro s' hs'; rcases List.mem_append.mp hs' with h1 | h2
            · exact hasc s' h1
            · simp at h2; subst h2; decide
        · have hhnf : s.url.host.isNone = false := Bool.eq_false_iff.mpr hhn
          simp only [u1, hhnf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨⟨hsch, hus, hpw, hho, hcr, hpo, ?_, hqu, hfr⟩, fun hf => absurd hf hnf⟩
          unfold ValidPathForURL; rw [hp]; exact hasc
    | some ch =>
        have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
        by_cases hs : ch = '/'
        · subst hs
          let s' : URLMachineState := { s with state := .path, ptr := s.ptr + 1 }
          have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
            simp [urlStepFull_eq_dispatch, hst, stepPathStartFull, hspf, h0, s']
          rw [fullLoop_next hstep (by dsimp [s']; omega)]
          exact fullLoop_override_path pov hostFn uts enc cs base s' (by dsimp [s']; omega) rfl
            hsch hus hpw hho hcr hpo hlist hqu hfr hbuf'
        · let s' : URLMachineState := { s with state := .path }
          have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
            simp [urlStepFull_eq_dispatch, hst, stepPathStartFull, hspf, h0, hs, s']
          rw [fullLoop_next hstep hptr]
          exact fullLoop_override_path pov hostFn uts enc cs base s' hptr rfl
            hsch hus hpw hho hcr hpo hlist hqu hfr hbuf'

private theorem fullLoop_override_port (pov : ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .port)
    (hinv : BaseURLInvariant s.url)
    (hnf : s.url.scheme ≠ "file")
    (hhne : ∃ h, s.url.host = some h ∧ h ≠ .empty)
    (hnop : ¬ s.url.opaquePath)
    (hbuf : ∀ ch ∈ s.buffer, isASCIIDigit ch = true) :
    BaseURLInvariant (basicURLParserFullLoop (some pov) hostFn uts enc cs base s hptr).1 := by
  have finish_ok :
      BaseURLInvariant
        (match finishPortFull (some pov) s with
        | .done u _ | .fail u _ => u
        | .next s' => s'.url) := by
    unfold finishPortFull
    by_cases hemp : s.buffer.isEmpty
    · simp [hemp, hinv]
    · simp only [hemp, Bool.not_false, ↓reduceIte]
      cases hpb : parsePortBuffer s.url.scheme s.buffer with
      | error e => simp [hinv]
      | ok portVal =>
          dsimp only
          simp only [Option.isSome_some, ↓reduceIte]
          have hpo' : ∀ p, portVal = some p →
              s.url.host.isSome ∧ s.url.host ≠ some .empty ∧ s.url.scheme ≠ "file" ∧
                ¬ s.url.opaquePath ∧ defaultPort s.url.scheme ≠ some p := by
            intro p hpeq
            unfold parsePortBuffer at hpb
            dsimp only at hpb
            split at hpb
            · simp at hpb
            · split at hpb
              · simp [hpeq] at hpb
              · next hnd =>
                simp only [Except.ok.injEq] at hpb; subst hpb; cases hpeq
                rcases hhne with ⟨h0, hh0, hhne0⟩
                refine ⟨by simp [hh0], by simp [hh0, hhne0], hnf, hnop, ?_⟩
                intro heq; exact hnd (by simpa using heq)
          rcases hinv with ⟨⟨hsch, hus, hpw, hho, hcr, _, hpa, hqu, hfr⟩, hf⟩
          refine ⟨⟨hsch, hus, hpw, hho, hcr, hpo', ?_, hqu, hfr⟩, hf⟩
          unfold ValidPathForURL at hpa ⊢
          cases hpath : s.url.path with
          | list _ => simp [hpath] at hpa ⊢; exact hpa
          | «opaque» op => simp [URLRecord.opaquePath, hpath] at hnop
  cases h0 : cs[s.ptr]? with
  | none =>
      cases hfp : finishPortFull (some pov) s with
      | done u errs =>
          have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .done u errs := by
            simp [urlStepFull_eq_dispatch, hst, stepPortFull, h0, hfp]
          rw [fullLoop_done hstep]
          simpa [hfp] using finish_ok
      | fail u errs =>
          have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail u errs := by
            simp [urlStepFull_eq_dispatch, hst, stepPortFull, h0, hfp]
          rw [fullLoop_fail hstep]
          simpa [hfp] using finish_ok
      | next s' =>
          exfalso
          unfold finishPortFull at hfp
          simp only [Option.isSome_some, ↓reduceIte] at hfp
          split at hfp
          · cases hpb : parsePortBuffer s.url.scheme s.buffer <;> rw [hpb] at hfp <;> cases hfp
          · cases hfp
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      by_cases hdig : isASCIIDigit ch
      · let s' : URLMachineState := { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
        have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
          simp [urlStepFull_eq_dispatch, hst, stepPortFull, h0, hdig, s']
        rw [fullLoop_next hstep (by dsimp [s']; omega)]
        have hbuf' : ∀ x ∈ s'.buffer, isASCIIDigit x = true := by
          intro x hx; rcases List.mem_append.mp hx with h1 | h2
          · exact hbuf x h1
          · simp at h2; subst h2; exact hdig
        exact fullLoop_override_port pov hostFn uts enc cs base s' (by dsimp [s']; omega) hst hinv hnf hhne hnop hbuf'
      · cases hfp : finishPortFull (some pov) s with
        | done u errs =>
            have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .done u errs := by
              simp [urlStepFull_eq_dispatch, hst, stepPortFull, h0, hdig, hfp]
            rw [fullLoop_done hstep]
            simpa [hfp] using finish_ok
        | fail u errs =>
            have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail u errs := by
              simp [urlStepFull_eq_dispatch, hst, stepPortFull, h0, hdig, hfp]
            rw [fullLoop_fail hstep]
            simpa [hfp] using finish_ok
        | next s' =>
            exfalso
            unfold finishPortFull at hfp
            simp only [Option.isSome_some, ↓reduceIte] at hfp
            split at hfp
            · cases hpb : parsePortBuffer s.url.scheme s.buffer <;> rw [hpb] at hfp <;> cases hfp
            · cases hfp
termination_by cs.length - s.ptr

private theorem fullLoop_override_fileHost (pov : ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host) (hfn : HostFnValid hostFn)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .fileHost)
    (hinv : BaseURLInvariant s.url) (hfile : s.url.scheme = "file") :
    BaseURLInvariant (basicURLParserFullLoop (some pov) hostFn uts enc cs base s hptr).1 := by
  have hissp : (!s.url.isSpecial) = false := by
    have ht : isSpecialScheme "file" = true := by decide
    simp [URLRecord.isSpecial, hfile, ht]
  have finish_ok :
      BaseURLInvariant
        (match finishFileHostFull (some pov) hostFn uts s with
        | .done u _ | .fail u _ => u
        | .next s' => s'.url) := by
    unfold finishFileHostFull
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_some]
    by_cases hemp : s.buffer.isEmpty
    · simp only [hemp, ↓reduceIte]
      rcases hinv with ⟨⟨hsch, hus, hpw, _, hcr, hpo, hpa, hqu, hfr⟩, hf⟩
      have hcred := hcr (Or.inr (Or.inr hfile))
      refine ⟨⟨hsch, hus, hpw, by rw [hfile]; exact Or.inl rfl,
        fun _ => hcred, fun p hp => by have := (hpo p hp).2.2.1 hfile; contradiction,
        ?_, hqu, hfr⟩, hf⟩
      unfold ValidPathForURL at hpa ⊢
      cases hpath : s.url.path with
      | list _ => simp [hpath] at hpa ⊢; exact hpa
      | «opaque» op =>
          simp [hpath] at hpa
          have ht : isSpecialScheme "file" = true := by decide
          exfalso; have := hpa.1; simp [URLRecord.isSpecial, hfile, ht] at this
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      cases hres : hostFn uts (String.ofList s.buffer) (!s.url.isSpecial) with
      | mk hv herrs =>
          cases hv with
          | none => simp [hinv]
          | some h =>
              dsimp only
              rw [hissp] at hres
              rcases hfn uts _ false h herrs hres with ⟨hinv_h, hnf, _, _⟩
              have := hnf rfl
              rcases hinv with ⟨⟨hsch, hus, hpw, _, hcr, hpo, hpa, hqu, hfr⟩, hf⟩
              have hcred := hcr (Or.inr (Or.inr hfile))
              refine ⟨⟨hsch, hus, hpw, ?_, fun _ => hcred,
                fun p hp => by have := (hpo p hp).2.2.1 hfile; contradiction,
                ?_, hqu, hfr⟩, hf⟩
              · cases h with
                | domain d =>
                    split
                    · rw [hfile]; exact Or.inl rfl
                    · exact ⟨by simp only [hfile, isSpecialScheme]; decide, hinv_h⟩
                | ipv4 a => exact ⟨by simp only [hfile, isSpecialScheme]; decide, hinv_h⟩
                | ipv6 ps => exact hinv_h
                | «opaque» v => exact False.elim (this.1 v rfl)
                | empty => exact False.elim (this.2 rfl)
              unfold ValidPathForURL at hpa ⊢
              cases hpath : s.url.path with
              | list _ => simp [hpath] at hpa ⊢; exact hpa
              | «opaque» op =>
                  simp [hpath] at hpa
                  have ht : isSpecialScheme "file" = true := by decide
                  exfalso; have := hpa.1; simp [URLRecord.isSpecial, hfile, ht] at this
  cases h0 : cs[s.ptr]? with
  | none =>
      cases hfp : finishFileHostFull (some pov) hostFn uts s with
      | done u errs =>
          have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .done u errs := by
            simp [urlStepFull_eq_dispatch, hst, stepFileHostFull, h0, hfp]
          rw [fullLoop_done hstep]; simpa [hfp] using finish_ok
      | fail u errs =>
          have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail u errs := by
            simp [urlStepFull_eq_dispatch, hst, stepFileHostFull, h0, hfp]
          rw [fullLoop_fail hstep]; simpa [hfp] using finish_ok
      | next s' =>
          exfalso
          unfold finishFileHostFull at hfp
          simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Option.isSome_some] at hfp
          split at hfp
          · cases hfp
          · cases hfp' : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
              simp [hfp'] at hfp
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      by_cases hd : ch == '/' || ch == '\\' || ch == '?' || ch == '#'
      · cases hfp : finishFileHostFull (some pov) hostFn uts s with
        | done u errs =>
            have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .done u errs := by
              simp [urlStepFull_eq_dispatch, hst, stepFileHostFull, h0, hd, hfp]
            rw [fullLoop_done hstep]; simpa [hfp] using finish_ok
        | fail u errs =>
            have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail u errs := by
              simp [urlStepFull_eq_dispatch, hst, stepFileHostFull, h0, hd, hfp]
            rw [fullLoop_fail hstep]; simpa [hfp] using finish_ok
        | next s' =>
            exfalso
            unfold finishFileHostFull at hfp
            simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Option.isSome_some] at hfp
            split at hfp
            · cases hfp
            · cases hfp' : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
                simp [hfp'] at hfp
      · let s' : URLMachineState := { s with buffer := s.buffer ++ [ch], ptr := s.ptr + 1 }
        have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
          simp [urlStepFull_eq_dispatch, hst, stepFileHostFull, h0, hd, s']
        rw [fullLoop_next hstep (by dsimp [s']; omega)]
        exact fullLoop_override_fileHost pov hostFn hfn uts enc cs base s' (by dsimp [s']; omega) hst hinv hfile
termination_by cs.length - s.ptr

private theorem fullLoop_override_host (pov : ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host) (hfn : HostFnValid hostFn)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .host ∨ s.state = .hostname)
    (hinv : BaseURLInvariant s.url) (hnop : ¬ s.url.opaquePath) :
    BaseURLInvariant (basicURLParserFullLoop (some pov) hostFn uts enc cs base s hptr).1 := by
  by_cases hfile : s.url.scheme = "file"
  · let s' : URLMachineState := { s with state := .fileHost }
    have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
      rcases hst with h | h <;> simp [urlStepFull_eq_dispatch, h, stepHostFull, hfile, s']
    rw [fullLoop_next hstep hptr]
    exact fullLoop_override_fileHost pov hostFn hfn uts enc cs base s' hptr rfl hinv hfile
  · have finish_ok :
        BaseURLInvariant
          (match finishHostFull (some pov) hostFn uts s with
          | .done u _ | .fail u _ => u
          | .next s' => s'.url) := by
      unfold finishHostFull
      simp only [Option.isSome_some, Bool.true_and, ↓reduceIte]
      by_cases hsp_emp : s.url.isSpecial && s.buffer.isEmpty
      · simp [hsp_emp, hinv]
      · simp only [hsp_emp, Bool.false_eq_true, ↓reduceIte]
        by_cases hcred_emp : s.buffer.isEmpty && (s.url.includesCredentials || s.url.port.isSome)
        · simp [hcred_emp, hinv]
        · simp only [hcred_emp, Bool.false_eq_true, ↓reduceIte]
          cases hres : hostFn uts (String.ofList s.buffer) (!s.url.isSpecial) with
          | mk hv herrs =>
              cases hv with
              | none => simp [hinv]
              | some h =>
                  dsimp only
                  have hf := hostValid_from_fn hfn uts s.url.scheme (String.ofList s.buffer) h herrs
                    (by simpa [URLRecord.isSpecial] using hres)
                  have hcr' : (some h = none ∨ some h = some .empty ∨ s.url.scheme = "file") →
                      s.url.username = "" ∧ s.url.password = "" := by
                    rintro (h1 | h2 | h3)
                    · cases h1
                    · simp only [Option.some.injEq] at h2; subst h2
                      have hemp : s.buffer = [] := by
                        cases hbf : s.buffer with
                        | nil => rfl
                        | cons c cs' =>
                            exfalso
                            have hstr : String.ofList (c :: cs') ≠ "" := fun he => by
                              have := congrArg String.toList he; simp at this
                            rw [hbf] at hf
                            exact hf.2 hstr rfl
                      have hc : (s.url.includesCredentials || s.url.port.isSome) = false := by
                        simpa [hemp] using hcred_emp
                      simp only [Bool.or_eq_false_iff, URLRecord.includesCredentials] at hc
                      exact ⟨by simpa [bne] using hc.1.1, by simpa [bne] using hc.1.2⟩
                    · exact False.elim (hfile h3)
                  have hpo' : ∀ p, s.url.port = some p →
                      (some h).isSome ∧ some h ≠ some .empty ∧ s.url.scheme ≠ "file" ∧
                        ¬ ({ s.url with host := some h } : URLRecord).opaquePath ∧ defaultPort s.url.scheme ≠ some p := by
                    intro p hp
                    have hp_some : s.url.port.isSome = true := by simp [hp]
                    have hne_buf : s.buffer ≠ [] := by
                      intro hemp
                      simp [hemp, hp_some] at hcred_emp
                    have hstr : String.ofList s.buffer ≠ "" := fun he =>
                      hne_buf (by simpa using congrArg String.toList he)
                    have hg := hinv.1.port_guard p hp
                    refine ⟨rfl, by simp [hf.2 hstr], hfile, by simpa [URLRecord.opaquePath] using hnop, hg.2.2.2.2⟩
                  rcases hinv with ⟨⟨hsch, hus, hpw, _, _, _, hpa, hqu, hfr⟩, hf_file⟩
                  refine ⟨⟨hsch, hus, hpw, hf.1, hcr', hpo', ?_, hqu, hfr⟩, fun hfe => False.elim (hfile hfe)⟩
                  unfold ValidPathForURL at hpa ⊢
                  cases hpath : s.url.path with
                  | list _ => simp [hpath] at hpa ⊢; exact hpa
                  | «opaque» op => simp [URLRecord.opaquePath, hpath] at hnop
    cases h0 : cs[s.ptr]? with
    | none =>
        cases hfp : finishHostFull (some pov) hostFn uts s with
        | done u errs =>
            have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .done u errs := by
              rcases hst with h | h <;> simp [urlStepFull_eq_dispatch, h, stepHostFull, hfile, h0, hfp]
            rw [fullLoop_done hstep]; simpa [hfp] using finish_ok
        | fail u errs =>
            have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail u errs := by
              rcases hst with h | h <;> simp [urlStepFull_eq_dispatch, h, stepHostFull, hfile, h0, hfp]
            rw [fullLoop_fail hstep]; simpa [hfp] using finish_ok
        | next s' =>
            exfalso
            unfold finishHostFull at hfp
            simp only [Option.isSome_some, Bool.true_and] at hfp
            split at hfp
            · cases hfp
            · split at hfp
              · cases hfp
              · cases hfp' : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
                  rw [hfp'] at hfp <;> cases hfp
    | some ch =>
        have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
        by_cases hcb : ch == ':' && !s.insideBrackets
        · by_cases hemp : s.buffer.isEmpty
          · have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail s.url (s.errors ++ [.hostMissing]) := by
              rcases hst with h | h <;> simp [urlStepFull_eq_dispatch, h, stepHostFull, hfile, h0, hcb, hemp]
            rw [fullLoop_fail hstep]; exact hinv
          · by_cases hhn : some pov == some ParserState.hostname
            · have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail s.url s.errors := by
                rcases hst with h | h <;> simp [urlStepFull_eq_dispatch, h, stepHostFull, hfile, h0, hcb, hemp, hhn]
              rw [fullLoop_fail hstep]; exact hinv
            · cases hres : hostFn uts (String.ofList s.buffer) (!s.url.isSpecial) with
              | mk hv herrs =>
                  cases hv with
                  | none =>
                      have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail s.url (s.errors ++ herrs) := by
                        rcases hst with h | h <;> simp [urlStepFull_eq_dispatch, h, stepHostFull, hfile, h0, hcb, hemp, hhn, hres]
                      rw [fullLoop_fail hstep]; exact hinv
                  | some h =>
                      let u' := { s.url with host := some h }
                      let s' : URLMachineState :=
                        { s with url := u', buffer := [], state := .port, ptr := s.ptr + 1, errors := s.errors ++ herrs }
                      have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
                        rcases hst with h_st | h_st <;>
                          simp [urlStepFull_eq_dispatch, h_st, stepHostFull, hfile, h0, hcb, hemp, hhn, hres, s', u']
                      rw [fullLoop_next hstep (by dsimp [s']; omega)]
                      have hf := hostValid_from_fn hfn uts s.url.scheme (String.ofList s.buffer) h herrs
                        (by simpa [URLRecord.isSpecial] using hres)
                      have hstr : String.ofList s.buffer ≠ "" := fun he =>
                        hemp (by simp [List.isEmpty_iff]; simpa using congrArg String.toList he)
                      have hhne : h ≠ .empty := hf.2 hstr
                      have hinv' : BaseURLInvariant u' := by
                        rcases hinv with ⟨⟨hsch, hus, hpw, _, hcr, hpo, hpa, hqu, hfr⟩, hf_file⟩
                        refine ⟨⟨hsch, hus, hpw, hf.1, ?_, ?_, ?_, hqu, hfr⟩, fun hfe => False.elim (hfile hfe)⟩
                        · rintro (h1 | h2 | h3)
                          · cases h1
                          · cases h2; exact False.elim (hhne rfl)
                          · exact False.elim (hfile h3)
                        · intro p hp
                          have hg := hpo p hp
                          exact ⟨rfl, fun he => hhne (Option.some.inj he), hfile,
                            by simpa [URLRecord.opaquePath] using hnop, hg.2.2.2.2⟩
                        · unfold ValidPathForURL at hpa ⊢
                          cases hpath : s.url.path with
                          | list _ => simp [hpath] at hpa ⊢; exact hpa
                          | «opaque» op => simp [URLRecord.opaquePath, hpath] at hnop
                      exact fullLoop_override_port pov hostFn uts enc cs base s' (by dsimp [s']; omega) rfl hinv' hfile
                        ⟨h, rfl, hhne⟩ (by simpa [u', URLRecord.opaquePath] using hnop) (fun _ hm => by cases hm)
        · by_cases hd : ch == '/' || ch == '?' || ch == '#' || (s.url.isSpecial && ch == '\\')
          · cases hfp : finishHostFull (some pov) hostFn uts s with
            | done u errs =>
                have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .done u errs := by
                  rcases hst with h | h <;> simp [urlStepFull_eq_dispatch, h, stepHostFull, hfile, h0, hcb, hd, hfp]
                rw [fullLoop_done hstep]; simpa [hfp] using finish_ok
            | fail u errs =>
                have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail u errs := by
                  rcases hst with h | h <;> simp [urlStepFull_eq_dispatch, h, stepHostFull, hfile, h0, hcb, hd, hfp]
                rw [fullLoop_fail hstep]; simpa [hfp] using finish_ok
            | next s' =>
                exfalso
                unfold finishHostFull at hfp
                simp only [Option.isSome_some, Bool.true_and] at hfp
                split at hfp
                · cases hfp
                · split at hfp
                  · cases hfp
                  · cases hfp' : (hostFn uts (String.ofList s.buffer) (!s.url.isSpecial)).value <;>
                      rw [hfp'] at hfp <;> cases hfp
          · let inside' := if ch == '[' then true else if ch == ']' then false else s.insideBrackets
            let s' : URLMachineState := { s with buffer := s.buffer ++ [ch], insideBrackets := inside', ptr := s.ptr + 1 }
            have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
              rcases hst with h | h <;> simp [urlStepFull_eq_dispatch, h, stepHostFull, hfile, h0, hcb, hd, s', inside']
            rw [fullLoop_next hstep (by dsimp [s']; omega)]
            exact fullLoop_override_host pov hostFn hfn uts enc cs base s' (by dsimp [s']; omega) hst hinv hnop
termination_by cs.length - s.ptr

private theorem fullLoop_override_scheme (pov : ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .scheme)
    (hinv : BaseURLInvariant s.url)
    (hbuf : ∃ c0 rest, s.buffer = c0 :: rest ∧ isASCIIAlpha c0 = true ∧ asciiLowerChar c0 = c0 ∧
      ∀ c ∈ rest, isSchemeContChar c = true ∧ asciiLowerChar c = c) :
    let res := (basicURLParserFullLoop (some pov) hostFn uts enc cs base s hptr).1
    URLInvariant res ∧
      ((s.url.isSpecial → ∃ segs, s.url.path = .list segs ∧ segs ≠ []) →
        BaseURLInvariant res ∧ (res.isSpecial → ∃ segs, res.path = .list segs ∧ segs ≠ [])) := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail s.url s.errors := by
        simp [urlStepFull_eq_dispatch, hst, stepSchemeFull, h0]
      rw [fullLoop_fail hstep]
      exact ⟨hinv.1, fun hsp => ⟨hinv, hsp⟩⟩
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      by_cases hcont : isSchemeContChar ch
      · have hcont' : (isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.') = true := hcont
        let s' : URLMachineState := { s with buffer := s.buffer ++ [asciiLowerChar ch], ptr := s.ptr + 1 }
        have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
          simp [urlStepFull_eq_dispatch, hst, stepSchemeFull, h0, hcont', s']
        rw [fullLoop_next hstep (by dsimp [s']; omega)]
        rcases hbuf with ⟨c0, rest, hbeq, hc0, hc0_low, hrest⟩
        have hbuf' : ∃ c0' rest', s'.buffer = c0' :: rest' ∧ isASCIIAlpha c0' = true ∧
            asciiLowerChar c0' = c0' ∧ ∀ c ∈ rest', isSchemeContChar c = true ∧ asciiLowerChar c = c := by
          refine ⟨c0, rest ++ [asciiLowerChar ch], by simp [s', hbeq], hc0, hc0_low, fun c hc => ?_⟩
          rcases List.mem_append.mp hc with h1 | h2
          · exact hrest c h1
          · simp at h2; subst h2
            exact ⟨isSchemeContChar_asciiLowerChar hcont, asciiLowerChar_idem ch⟩
        exact fullLoop_override_scheme pov hostFn uts enc cs base s' (by dsimp [s']; omega) hst hinv hbuf'
      · have hnc' : (isASCIIAlnum ch || ch == '+' || ch == '-' || ch == '.') = false := Bool.eq_false_iff.mpr hcont
        by_cases hcol : ch = ':'
        · subst hcol
          let schemeStr := String.ofList s.buffer
          let u1 := { s.url with scheme := schemeStr }
          let port1 := if defaultPort u1.scheme == u1.port then none else u1.port
          have hcol_alnum : isASCIIAlnum ':' = false := rfl
          by_cases hbad :
              (s.url.isSpecial && !isSpecialScheme schemeStr) ||
              (!s.url.isSpecial && isSpecialScheme schemeStr) ||
              ((s.url.includesCredentials || s.url.port.isSome) && schemeStr == "file") ||
              (s.url.scheme == "file" && s.url.host == some .empty)
          · have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .done s.url s.errors := by
              simp [urlStepFull_eq_dispatch, hst, stepSchemeFull, h0, hcol_alnum, hbad, schemeStr]
            rw [fullLoop_done hstep]
            exact ⟨hinv.1, fun hsp => ⟨hinv, hsp⟩⟩
          · have hstep : urlStepFull (some pov) hostFn uts enc cs base s =
                .done { u1 with port := port1 } s.errors := by
              simp [urlStepFull_eq_dispatch, hst, stepSchemeFull, h0, hcol_alnum, hbad, schemeStr, u1, port1]
            rw [fullLoop_done hstep]
            have hsch : isURLSchemeString schemeStr = true ∧ schemeStr = asciiLowercase schemeStr := by
              rcases hbuf with ⟨c0, rest, hbeq, hc0, hc0_low, hrest⟩
              refine ⟨?_, ?_⟩
              · simp [schemeStr, isURLSchemeString, hbeq, hc0, List.all_eq_true]
                exact fun c hc => by simpa [isSchemeContChar] using (hrest c hc).1
              · simp only [schemeStr, asciiLowercase, String.toList_ofList]
                apply congrArg String.ofList
                symm
                rw [hbeq]
                simp only [List.map_cons, hc0_low]
                congr 1
                calc
                  List.map asciiLowerChar rest = List.map id rest :=
                    List.map_congr_left (fun x hx => (hrest x hx).2)
                  _ = rest := List.map_id _
            have hbad_f : ((s.url.isSpecial && !isSpecialScheme schemeStr) ||
                (!s.url.isSpecial && isSpecialScheme schemeStr) ||
                ((s.url.includesCredentials || s.url.port.isSome) && schemeStr == "file") ||
                (s.url.scheme == "file" && s.url.host == some .empty)) = false := Bool.eq_false_iff.mpr hbad
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at hbad_f
            have hsp_eq : isSpecialScheme schemeStr = s.url.isSpecial := by
              cases hs1 : s.url.isSpecial <;> cases hs2 : isSpecialScheme schemeStr
              · rfl
              · rcases hbad_f.1.1.2 with h1 | h2
                · rw [hs1] at h1; cases h1
                · rw [hs2] at h2; cases h2
              · rcases hbad_f.1.1.1 with h1 | h2
                · rw [hs1] at h1; cases h1
                · rw [hs2] at h2; cases h2
              · rfl
            have hinv_u1 : URLInvariant { u1 with port := port1 } := by
              rcases hinv with ⟨⟨_, hus, hpw, hho, hcr, hpo, hpa, hqu, hfr⟩, _⟩
              have hhost_v : ValidSchemeHost schemeStr s.url.host := by
                cases hh : s.url.host with
                | none =>
                    rw [hh] at hho; simp only [ValidSchemeHost] at hho ⊢
                    rw [hsp_eq]; exact hho
                | some hv =>
                    rw [hh] at hho
                    cases hv with
                    | empty =>
                        simp only [ValidSchemeHost] at hho ⊢
                        rcases hho with hsf | hns
                        · exfalso
                          rcases hbad_f.2 with hsf_f | hhf_f
                          · simp [hsf] at hsf_f
                          · simp [hh] at hhf_f
                        · right; rw [hsp_eq]; exact hns
                    | domain d =>
                        simp only [ValidSchemeHost] at hho ⊢
                        exact ⟨by rw [hsp_eq]; exact hho.1, hho.2⟩
                    | ipv4 a =>
                        simp only [ValidSchemeHost] at hho ⊢
                        exact ⟨by rw [hsp_eq]; exact hho.1, hho.2⟩
                    | ipv6 ps => exact hho
                    | «opaque» v =>
                        simp only [ValidSchemeHost] at hho ⊢
                        exact ⟨by rw [hsp_eq]; exact hho.1, hho.2⟩
              have hcred_v : (s.url.host = none ∨ s.url.host = some .empty ∨ schemeStr = "file") →
                  s.url.username = "" ∧ s.url.password = "" := by
                rintro (h1 | h2 | h3)
                · exact hcr (Or.inl h1)
                · exact hcr (Or.inr (Or.inl h2))
                · have hno : s.url.includesCredentials = false := by
                    rcases hbad_f.1.2 with ⟨h1', _⟩ | h2'
                    · exact h1'
                    · simp [h3] at h2'
                  simp only [URLRecord.includesCredentials, Bool.or_eq_false_iff] at hno
                  exact ⟨by simpa [bne] using hno.1, by simpa [bne] using hno.2⟩
              have hport_v : ∀ p, port1 = some p →
                  s.url.host.isSome ∧ s.url.host ≠ some .empty ∧ schemeStr ≠ "file" ∧
                    ¬ ({ u1 with port := port1 } : URLRecord).opaquePath ∧ defaultPort schemeStr ≠ some p := by
                intro p hp
                have hp_eq : port1 = some p := hp
                have hdef_ne : defaultPort schemeStr ≠ some p := by
                  dsimp only [port1, u1] at hp_eq
                  split at hp_eq
                  · cases hp_eq
                  · next hne =>
                    intro heq; apply hne
                    simp [hp_eq, heq]
                have hport_orig : s.url.port = some p := by
                  dsimp only [port1] at hp_eq
                  split at hp_eq <;> first | cases hp_eq | exact hp_eq
                have hg := hpo p hport_orig
                have hnf : schemeStr ≠ "file" := by
                  intro hfe
                  rcases hbad_f.1.2 with h1' | h2'
                  · simp [hport_orig] at h1'
                  · simp [hfe] at h2'
                exact ⟨hg.1, hg.2.1, hnf, by simpa [URLRecord.opaquePath] using hg.2.2.2.1, hdef_ne⟩
              have hpath_v : ValidPathForURL { u1 with port := port1 } := by
                unfold ValidPathForURL at hpa ⊢
                cases hpath : s.url.path with
                | list _ => simp [hpath] at hpa ⊢; exact hpa
                | «opaque» op =>
                    simp [hpath] at hpa
                    have hpo_none : s.url.port = none := hpa.2.2.2.2.2
                    have hp1_none : port1 = none := by simp [port1, u1, hpo_none]
                    have hns' : ¬ ({ u1 with port := port1 } : URLRecord).isSpecial := by
                      simp only [URLRecord.isSpecial]; rw [hsp_eq]; exact Bool.eq_false_iff.mp hpa.1
                    exact ⟨hns', hpa.2.1, hpa.2.2.1, hpa.2.2.2.1, hpa.2.2.2.2.1, hp1_none⟩
              exact ⟨hsch, hus, hpw, hhost_v, hcred_v, hport_v, hpath_v, hqu, hfr⟩
            refine ⟨hinv_u1, fun hsp => ⟨⟨hinv_u1, fun hfe => ?_⟩, fun hres_sp => ?_⟩⟩
            · have hfe' : schemeStr = "file" := hfe
              have hsp_old : s.url.isSpecial = true := by
                rw [← hsp_eq, hfe']; decide
              exact hsp hsp_old
            · have hres_sp' : isSpecialScheme schemeStr = true := hres_sp
              exact hsp (hsp_eq ▸ hres_sp')
        · have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail s.url s.errors := by
            simp [urlStepFull_eq_dispatch, hst, stepSchemeFull, h0, hnc', hcol]
          rw [fullLoop_fail hstep]
          exact ⟨hinv.1, fun hsp => ⟨hinv, hsp⟩⟩
termination_by cs.length - s.ptr

private theorem fullLoop_override_schemeStart (pov : ParserState)
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (cs : List Char) (base : Option URLRecord)
    (s : URLMachineState) (hptr : s.ptr ≤ cs.length) (hst : s.state = .schemeStart)
    (hbuf : s.buffer = []) (hinv : BaseURLInvariant s.url) :
    let res := (basicURLParserFullLoop (some pov) hostFn uts enc cs base s hptr).1
    URLInvariant res ∧
      ((s.url.isSpecial → ∃ segs, s.url.path = .list segs ∧ segs ≠ []) →
        BaseURLInvariant res ∧ (res.isSpecial → ∃ segs, res.path = .list segs ∧ segs ≠ [])) := by
  cases h0 : cs[s.ptr]? with
  | none =>
      have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail s.url s.errors := by
        simp [urlStepFull_eq_dispatch, hst, stepSchemeStartFull, h0]
      rw [fullLoop_fail hstep]
      exact ⟨hinv.1, fun hsp => ⟨hinv, hsp⟩⟩
  | some ch =>
      have hlt : s.ptr < cs.length := (List.getElem?_eq_some_iff.mp h0).1
      by_cases ha : isASCIIAlpha ch
      · let s' : URLMachineState :=
          { s with buffer := s.buffer ++ [asciiLowerChar ch], state := .scheme, ptr := s.ptr + 1 }
        have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .next s' := by
          simp [urlStepFull_eq_dispatch, hst, stepSchemeStartFull, h0, ha, s']
        rw [fullLoop_next hstep (by dsimp [s']; omega)]
        have hbuf' : ∃ c0 rest, s'.buffer = c0 :: rest ∧ isASCIIAlpha c0 = true ∧
            asciiLowerChar c0 = c0 ∧ ∀ c ∈ rest, isSchemeContChar c = true ∧ asciiLowerChar c = c :=
          ⟨asciiLowerChar ch, [], by simp [s', hbuf], isASCIIAlpha_asciiLowerChar ha,
            asciiLowerChar_idem ch, fun _ hm => by cases hm⟩
        exact fullLoop_override_scheme pov hostFn uts enc cs base s' (by dsimp [s']; omega) rfl hinv hbuf'
      · have hstep : urlStepFull (some pov) hostFn uts enc cs base s = .fail s.url s.errors := by
          simp [urlStepFull_eq_dispatch, hst, stepSchemeStartFull, h0, ha]
        rw [fullLoop_fail hstep]
        exact ⟨hinv.1, fun hsp => ⟨hinv, hsp⟩⟩

theorem basicURLParserFullWith_pathStart_preserves_invariants
    (hostFn : UTS46 → String → Bool → ParseOutcome Host)
    (uts : UTS46) (enc : QueryEncoder) (input : String) (u0 : URLRecord)
    (hinv : URLInvariant u0)
    (hlist : ∃ segs, u0.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true) :
    BaseURLInvariant (basicURLParserFullWith hostFn uts enc input none (some u0) (some .pathStart)).1 := by
  unfold basicURLParserFullWith
  dsimp only [Option.isNone_some, Option.getD_some]
  let p := preprocessInputListWith false input.toList
  let init : URLMachineState := {
    url := u0, state := .pathStart, buffer := [], atSignSeen := false, insideBrackets := false,
    passwordTokenSeen := false, ptr := 0, errors := p.snd
  }
  exact fullLoop_override_pathStart .pathStart hostFn uts enc p.fst none init (Nat.zero_le _) rfl rfl
    hinv.scheme_valid hinv.username_ascii hinv.password_ascii hinv.host_valid
    hinv.credentials_guard hinv.port_guard hlist hinv.query_ascii hinv.fragment_ascii

theorem basicURLParserFullWith_setter_preserves_urlInvariant
    (hostFn : UTS46 → String → Bool → ParseOutcome Host) (hfn : HostFnValid hostFn)
    (uts : UTS46) (enc : QueryEncoder) (input : String) (u0 : URLRecord) (ov : ParserState)
    (hinv : BaseURLInvariant u0)
    (hpre :
      ov = .schemeStart ∨
      ((ov = .host ∨ ov = .hostname) ∧ ¬ u0.opaquePath) ∨
      (ov = .port ∧ cannotHaveUsernamePasswordPort u0 = false) ∨
      (ov = .pathStart ∧ ∃ segs, u0.path = .list segs ∧ ∀ s ∈ segs, isASCIIString s = true) ∨
      ov = .query ∨ ov = .fragment) :
    URLInvariant (basicURLParserFullWith hostFn uts enc input none (some u0) (some ov)).1 := by
  unfold basicURLParserFullWith
  dsimp only [Option.isNone_some, Option.getD_some]
  let p := preprocessInputListWith false input.toList
  let init : URLMachineState := {
    url := u0, state := ov, buffer := [], atSignSeen := false, insideBrackets := false,
    passwordTokenSeen := false, ptr := 0, errors := p.snd
  }
  rcases hpre with rfl | ⟨hst, hnop⟩ | ⟨rfl, hnport⟩ | ⟨rfl, hlist⟩ | rfl | rfl
  · exact (fullLoop_override_schemeStart .schemeStart hostFn uts enc p.fst none init (Nat.zero_le _) rfl rfl hinv).1
  · rcases hst with rfl | rfl
    · exact (fullLoop_override_host .host hostFn hfn uts enc p.fst none init (Nat.zero_le _) (Or.inl rfl) hinv hnop).1
    · exact (fullLoop_override_host .hostname hostFn hfn uts enc p.fst none init (Nat.zero_le _) (Or.inr rfl) hinv hnop).1
  · have hnbad : ¬ (u0.host = none ∨ u0.host = some .empty ∨ u0.scheme = "file") := by
      simp only [cannotHaveUsernamePasswordPort, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hnport
      rintro (h1 | h2 | h3)
      · rw [h1] at hnport; exact absurd rfl hnport.1.1
      · exact hnport.1.2 h2
      · exact hnport.2 h3
    have hnf : u0.scheme ≠ "file" := fun h => hnbad (Or.inr (Or.inr h))
    have hhne : ∃ h, u0.host = some h ∧ h ≠ .empty := by
      cases hh : u0.host with
      | none => exact False.elim (hnbad (Or.inl hh))
      | some h => exact ⟨h, rfl, fun he => hnbad (Or.inr (Or.inl (by simp [hh, he])))⟩
    have hnop : ¬ u0.opaquePath := by
      cases hpath : u0.path with
      | list _ => simp [URLRecord.opaquePath, hpath]
      | «opaque» op =>
          have hpa := hinv.1.path_valid
          unfold ValidPathForURL at hpa; rw [hpath] at hpa
          exact False.elim (hnbad (Or.inl hpa.2.2.1))
    exact (fullLoop_override_port .port hostFn uts enc p.fst none init (Nat.zero_le _) rfl hinv hnf hhne hnop
      (fun _ hm => by cases hm)).1
  · exact (fullLoop_override_pathStart .pathStart hostFn uts enc p.fst none init (Nat.zero_le _) rfl rfl
      hinv.1.scheme_valid hinv.1.username_ascii hinv.1.password_ascii hinv.1.host_valid
      hinv.1.credentials_guard hinv.1.port_guard hlist hinv.1.query_ascii hinv.1.fragment_ascii).1
  · exact (fullLoop_override_query .query hostFn uts enc p.fst none init (Nat.zero_le _) rfl hinv.1 hinv.2).1
  · exact (fullLoop_override_fragment (some .fragment) hostFn uts enc p.fst none init (Nat.zero_le _) rfl hinv.1 hinv.2).1

theorem applyURLSetter_preserves_urlInvariant (uts : UTS46) (enc : QueryEncoder)
    (setter newValue : String) (u0 u1 : URLRecord) (errs : List ValidationError)
    (hinv : BaseURLInvariant u0)
    (hset : applyURLSetter uts enc setter newValue u0 = .ok (u1, errs)) :
    URLInvariant u1 := by
  unfold applyURLSetter at hset
  cases hfind : urlSettersSpec.find? (fun d => d.attrName == setter) with
  | none => rw [hfind] at hset; cases hset
  | some defn =>
      rw [hfind] at hset
      have hmem : defn ∈ urlSettersSpec := List.mem_of_find?_eq_some hfind
      simp only [urlSettersSpec, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [evalSetterSteps.eq_def] at hset
        cases hres : basicURLParser_patched uts enc newValue none with
        | mk hv herrs =>
            cases hv with
            | none => simp [hres] at hset
            | some u =>
                simp only [hres] at hset
                have hbi := basicURLParser_patched_preserves_invariants uts enc newValue none (fun _ h => by cases h) hres
                simp only [Except.ok.injEq, Prod.mk.injEq] at hset
                rcases hset with ⟨rfl, _⟩; exact hbi.1
      · simp only [evalSetterSteps.eq_def, Except.ok.injEq, Prod.mk.injEq] at hset
        rcases hset with ⟨rfl, _⟩
        exact basicURLParserFullWith_setter_preserves_urlInvariant hostParser_patched (hostParser_valid true)
          uts enc (newValue ++ ":") u0 .schemeStart hinv (Or.inl rfl)
      · simp only [evalSetterSteps.eq_def, evalGuard] at hset
        cases hno : cannotHaveUsernamePasswordPort u0
        · simp only [hno, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩
          exact (setUsername_preserves_invariants u0 newValue hinv hno).1
        · simp only [hno, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩; exact hinv.1
      · simp only [evalSetterSteps.eq_def, evalGuard] at hset
        cases hno : cannotHaveUsernamePasswordPort u0
        · simp only [hno, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩
          exact (setPassword_preserves_invariants u0 newValue hinv hno).1
        · simp only [hno, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩; exact hinv.1
      · simp only [evalSetterSteps.eq_def, evalGuard] at hset
        cases hnop : u0.opaquePath
        · have hnop' : ¬ u0.opaquePath := by simp [hnop]
          simp only [hnop, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩
          exact basicURLParserFullWith_setter_preserves_urlInvariant hostParser_patched (hostParser_valid true)
            uts enc newValue u0 .host hinv (Or.inr (Or.inl ⟨Or.inl rfl, hnop'⟩))
        · simp only [hnop, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩; exact hinv.1
      · simp only [evalSetterSteps.eq_def, evalGuard] at hset
        cases hnop : u0.opaquePath
        · have hnop' : ¬ u0.opaquePath := by simp [hnop]
          simp only [hnop, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩
          exact basicURLParserFullWith_setter_preserves_urlInvariant hostParser_patched (hostParser_valid true)
            uts enc newValue u0 .hostname hinv (Or.inr (Or.inl ⟨Or.inr rfl, hnop'⟩))
        · simp only [hnop, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩; exact hinv.1
      · simp only [evalSetterSteps.eq_def, evalGuard] at hset
        cases hno : cannotHaveUsernamePasswordPort u0
        · simp only [hno, Bool.false_eq_true, ↓reduceIte] at hset
          cases heq : (newValue == "")
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
            rcases hset with ⟨rfl, _⟩
            exact basicURLParserFullWith_setter_preserves_urlInvariant hostParser_patched (hostParser_valid true)
              uts enc newValue u0 .port hinv (Or.inr (Or.inr (Or.inl ⟨rfl, hno⟩)))
          · simp only [heq, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
            rcases hset with ⟨rfl, _⟩
            rcases hinv with ⟨⟨hsch, hus, hpw, hho, hcr, _, hpa, hqu, hfr⟩, _⟩
            refine ⟨hsch, hus, hpw, hho, hcr, (fun _ h => by cases h), ?_, hqu, hfr⟩
            unfold ValidPathForURL at hpa ⊢
            cases hpath : u0.path with
            | list _ => simp [hpath] at hpa ⊢; exact hpa
            | «opaque» op =>
                simp [hpath] at hpa
                exact ⟨Bool.eq_false_iff.mp hpa.1, hpa.2.1, hpa.2.2.1, hpa.2.2.2.1, hpa.2.2.2.2.1, rfl⟩
        · simp only [hno, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩; exact hinv.1
      · simp only [evalSetterSteps.eq_def, evalGuard] at hset
        cases hnop : u0.opaquePath
        · simp only [hnop, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩
          let ue : URLRecord := { u0 with path := .list [] }
          have hue : URLInvariant ue := by
            rcases hinv with ⟨⟨hsch, hus, hpw, hho, hcr, hpo, _, hqu, hfr⟩, _⟩
            refine ⟨hsch, hus, hpw, hho, hcr, fun p hp => ?_, by unfold ValidPathForURL; simp [ue], hqu, hfr⟩
            have hg := hpo p hp
            exact ⟨hg.1, hg.2.1, hg.2.2.1, by simp [ue, URLRecord.opaquePath], hg.2.2.2.2⟩
          exact (basicURLParserFullWith_pathStart_preserves_invariants hostParser_patched uts enc newValue ue hue
            ⟨[], rfl, fun _ hm => by cases hm⟩).1
        · simp only [hnop, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩; exact hinv.1
      · simp only [evalSetterSteps.eq_def] at hset
        cases heq : (newValue == "")
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩
          let uq : URLRecord := { u0 with query := some "" }
          have huq : BaseURLInvariant uq := by
            rcases hinv with ⟨⟨hsch, hus, hpw, hho, hcr, hpo, hpa, _, hfr⟩, hfi⟩
            exact ⟨⟨hsch, hus, hpw, hho, hcr, fun p hp => by rw [opaquePath_with_query]; exact hpo p hp,
              validPath_with_query u0 _ hpa, fun q hq => by simp [uq] at hq; subst hq; decide, hfr⟩, hfi⟩
          exact basicURLParserFullWith_setter_preserves_urlInvariant hostParser_patched (hostParser_valid true)
            uts enc (stripLeadingChar '?' newValue) uq .query huq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · simp only [heq, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩
          rcases hinv with ⟨⟨hsch, hus, hpw, hho, hcr, hpo, hpa, _, hfr⟩, _⟩
          exact ⟨hsch, hus, hpw, hho, hcr, fun p hp => by rw [opaquePath_with_query]; exact hpo p hp,
            validPath_with_query u0 _ hpa, fun q hq => by simp at hq, hfr⟩
      · simp only [evalSetterSteps.eq_def] at hset
        cases heq : (newValue == "")
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩
          let uf : URLRecord := { u0 with fragment := some "" }
          have huf : BaseURLInvariant uf := by
            rcases hinv with ⟨⟨hsch, hus, hpw, hho, hcr, hpo, hpa, hqu, _⟩, hfi⟩
            exact ⟨⟨hsch, hus, hpw, hho, hcr, fun p hp => by rw [opaquePath_with_fragment]; exact hpo p hp,
              validPath_with_fragment u0 _ hpa, hqu, fun f hf => by simp [uf] at hf; subst hf; decide⟩, hfi⟩
          exact basicURLParserFullWith_setter_preserves_urlInvariant hostParser_patched (hostParser_valid true)
            uts enc (stripLeadingChar '#' newValue) uf .fragment huf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        · simp only [heq, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hset
          rcases hset with ⟨rfl, _⟩
          rcases hinv with ⟨⟨hsch, hus, hpw, hho, hcr, hpo, hpa, hqu, _⟩, _⟩
          exact ⟨hsch, hus, hpw, hho, hcr, fun p hp => by rw [opaquePath_with_fragment]; exact hpo p hp,
            validPath_with_fragment u0 _ hpa, hqu, fun f hf => by simp at hf⟩

end OverrideInvariants

end URL
