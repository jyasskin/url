import URL.Proofs.Parser

/-!
# URL Representation Invariants (`url/url.bs` lines 1811-1958)

Formalizes `URLInvariant` from `#url-representation` together with the documented
`file` non-empty path invariant (`u.scheme = "file" → ¬ u.pathList.isEmpty`), and proves
`basicURLParser_preserves_invariants`: every non-failing parse result (even when validation
errors occur!) satisfies `URLInvariant`.
-/

namespace URL

/-! ## Core URL Invariant Definition -/

/-- Host/scheme compatibility matching the `#url-representation` table (`url.bs` lines 1838-1873). -/
def HostKindValid (u : URLRecord) : Prop :=
  if u.scheme == "file" then
    ∃ h, u.host = some h ∧ (match h with | .opaque _ => False | _ => True)
  else if u.isSpecial then
    ∃ h, u.host = some h ∧ (match h with | .opaque _ | .empty => False | _ => True)
  else
    match u.host with
    | none => True
    | some (.domain _) | some (.ipv4 _) => False
    | some _ => True

/-- Minimal `URLInvariant` from `#url-representation` (`url.bs` lines 1811-1958) plus the
    documented `file` non-empty path invariant (`u.scheme = "file" → ¬ u.pathList.isEmpty`). -/
structure URLInvariant (u : URLRecord) : Prop where
  scheme_valid : isValidLowerScheme u.scheme = true
  username_ascii : isAsciiString u.username = true
  password_ascii : isAsciiString u.password = true
  host_valid : ∀ h, u.host = some h → Host.IsValidProps h
  host_kind_valid : HostKindValid u
  port_valid : ∀ p, u.port = some p → p < 65536 ∧ defaultPort u.scheme ≠ some p
  path_valid :
    match u.path with
    | .opaque p => !u.isSpecial ∧ isAsciiString p = true
    | .segments segs => ∀ seg ∈ segs, isAsciiString seg = true ∧ '/' ∉ seg.toList
  file_path_nonempty : u.scheme = "file" → ¬ u.pathList.isEmpty
  query_ascii : ∀ q, u.query = some q → isAsciiString q = true
  fragment_ascii : ∀ f, u.fragment = some f → isAsciiString f = true

/-! ## Small String / Scheme / Host / Path Invariant Helpers -/

theorem isAsciiString_empty : isAsciiString "" = true := by decide

theorem isAsciiString_append {a b : String} (ha : isAsciiString a = true)
    (hb : isAsciiString b = true) : isAsciiString (a ++ b) = true := by
  unfold isAsciiString at ha hb ⊢
  rw [String.toList_append]
  simp only [List.all_append, ha, hb, Bool.and_self]

theorem isAsciiString_singleton {c : Char} (hc : isAsciiChar c = true) :
    isAsciiString (String.singleton c) = true := by
  unfold isAsciiString
  rw [String.toList_singleton]
  simp [hc]

theorem isAsciiString_space : isAsciiString " " = true := by decide
theorem isAsciiString_pct20 : isAsciiString "%20" = true := by decide
theorem isAsciiString_file : isAsciiString "file" = true := by decide

theorem isValidLowerScheme_file : isValidLowerScheme "file" = true := by decide

theorem isValidLowerScheme_singleton_alpha {c : Char} (h : isAsciiAlpha c = true) :
    isValidLowerScheme (String.singleton (asciiLowerChar c)) = true := by
  have hle : c.toNat ≤ 127 := by
    have ha := isAsciiChar_of_isAsciiAlpha h
    simp only [isAsciiChar, decide_eq_true_eq] at ha
    exact ha
  have hlow : isAsciiAlpha (asciiLowerChar c) = true := by
    have htbl : (List.range 128).all (fun n =>
        let ch := Char.ofNat n
        !isAsciiAlpha ch || isAsciiAlpha (asciiLowerChar ch)) = true := by decide
    have ht := List.all_eq_true.mp htbl c.toNat (List.mem_range.mpr (Nat.lt_succ_of_le hle))
    have hch : Char.ofNat c.toNat = c := Char.toNat_inj.mp (char_ofNat_toNat_eq c.valid)
    rw [hch] at ht
    simpa [h] using ht
  have hsch : isURLSchemeString (String.singleton (asciiLowerChar c)) = true := by
    unfold isURLSchemeString
    rw [String.toList_singleton]
    simp [hlow]
  have hlo : asciiLowercase (String.singleton (asciiLowerChar c)) =
      String.singleton (asciiLowerChar c) := by
    apply String.toList_inj.mp
    unfold asciiLowercase
    rw [String.toList_ofList, String.toList_singleton]
    simp [asciiLowerChar_idempotent]
  simp [isValidLowerScheme, hsch, hlo]

theorem isValidLowerScheme_append {s : String} {c : Char}
    (hs : isValidLowerScheme s = true) (hc : isSchemeContChar c = true) :
    isValidLowerScheme (s ++ String.singleton (asciiLowerChar c)) = true := by
  simp only [isValidLowerScheme, Bool.and_eq_true, beq_iff_eq] at hs ⊢
  rcases hs with ⟨hurl, hlow⟩
  have hurl' : isURLSchemeString (s ++ String.singleton (asciiLowerChar c)) = true := by
    unfold isURLSchemeString at hurl ⊢
    rw [String.toList_append, String.toList_singleton]
    cases hsl : s.toList with
    | nil => rw [hsl] at hurl; contradiction
    | cons a tl =>
      rw [hsl] at hurl
      simp only [List.cons_append, Bool.and_eq_true, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true] at hurl ⊢
      exact ⟨hurl.1, hurl.2, isSchemeContChar_asciiLowerChar hc⟩
  have hlow' : asciiLowercase (s ++ String.singleton (asciiLowerChar c)) =
      s ++ String.singleton (asciiLowerChar c) := by
    apply String.toList_inj.mp
    have hl : (asciiLowercase s).toList = s.toList := by rw [← hlow]
    unfold asciiLowercase at hl ⊢
    rw [String.toList_ofList, String.toList_append, List.map_append, String.toList_singleton,
      List.map_cons, List.map_nil, asciiLowerChar_idempotent]
    rw [String.toList_ofList] at hl
    rw [hl]
  exact ⟨hurl', hlow'.symm⟩

private theorem utf8PercentEncodeChar_userinfo_ascii (c : Char) :
    isAsciiString (utf8PercentEncodeChar c inUserinfoEncodeSet) = true := by
  simp only [isAsciiString, utf8PercentEncodeChar, String.toList_ofList]
  exact percentEncodeBytes_isAscii (fun _ hb => inUserinfoEncodeSet_gt_7E hb) (String.utf8EncodeChar c)

private theorem encodeUserinfoLoop_ascii (chars : List Char) (pwSeen : Bool) (u p : String)
    (hu : isAsciiString u = true) (hp : isAsciiString p = true) :
    let (_, u', p') := encodeUserinfoLoop chars pwSeen u p
    isAsciiString u' = true ∧ isAsciiString p' = true := by
  induction chars generalizing pwSeen u p with
  | nil => exact ⟨hu, hp⟩
  | cons ch rest ih =>
    unfold encodeUserinfoLoop
    by_cases hcolon : ch == ':' && !pwSeen
    · simp only [hcolon, ↓reduceIte]
      exact ih true u p hu hp
    · simp only [hcolon, Bool.false_eq_true, ↓reduceIte]
      have henc := utf8PercentEncodeChar_userinfo_ascii ch
      cases pwSeen
      · exact ih false (u ++ utf8PercentEncodeChar ch inUserinfoEncodeSet) p
          (isAsciiString_append hu henc) hp
      · exact ih true u (p ++ utf8PercentEncodeChar ch inUserinfoEncodeSet)
          hu (isAsciiString_append hp henc)

def IsSpecialHostKind (h : Host) : Prop :=
  match h with | .opaque _ | .empty => False | _ => True

def IsOpaqueHostKind (h : Host) : Prop :=
  match h with | .domain _ | .ipv4 _ => False | _ => True

private theorem hostParserNonBracket_kind_special {u : UTS46} {chk : Bool} {buf : String}
    {h : Host} {errs : List ValidationError}
    (hok : hostParserNonBracket u chk buf false = .ok (h, errs)) :
    IsSpecialHostKind h := by
  unfold hostParserNonBracket at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  cases hdom : domainParser u (utf8DecodeWithoutBOM (percentDecodeString buf)) false with
  | error _ => rw [hdom] at hok; contradiction
  | ok pair =>
    rcases pair with ⟨ad, de⟩
    simp only [hdom] at hok
    by_cases hend : endsInNumber ad = true
    · simp only [hend, ↓reduceIte] at hok
      cases hv4 : ipv4Parser ad with
      | error _ => rw [hv4] at hok; contradiction
      | ok _ => simp only [hv4, Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩; trivial
    · have hf : endsInNumber ad = false := Bool.eq_false_iff.mpr hend
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, _⟩; trivial

private theorem hostParserCore_kind_special {u : UTS46} {chk : Bool} {buf : String}
    {h : Host} {errs : List ValidationError}
    (hok : hostParserCore u chk buf false = .ok (h, errs)) :
    IsSpecialHostKind h := by
  unfold hostParserCore at hok
  cases hlist : buf.toList with
  | nil => simp only [hlist] at hok; exact hostParserNonBracket_kind_special hok
  | cons c rest =>
    simp only [hlist] at hok
    by_cases hbr : c == '['
    · simp only [hbr, ↓reduceIte] at hok
      by_cases hclose : rest.getLast? != some ']'
      · simp [hclose] at hok
      · simp only [hclose, Bool.false_eq_true, ↓reduceIte] at hok
        cases hv6 : ipv6Parser (String.ofList rest.dropLast) with
        | error _ => rw [hv6] at hok; contradiction
        | ok _ => simp only [hv6, Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩; trivial
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hok
      exact hostParserNonBracket_kind_special hok

private theorem hostParserNonBracket_kind_opaque {u : UTS46} {chk : Bool} {buf : String}
    {h : Host} {errs : List ValidationError}
    (hok : hostParserNonBracket u chk buf true = .ok (h, errs)) :
    IsOpaqueHostKind h := by
  unfold hostParserNonBracket at hok
  simp only [↓reduceIte] at hok
  rcases opaqueHostParser_ok_props hok with ⟨rfl, _⟩ | ⟨s, rfl, _⟩ <;> trivial

private theorem hostParserCore_kind_opaque {u : UTS46} {chk : Bool} {buf : String}
    {h : Host} {errs : List ValidationError}
    (hok : hostParserCore u chk buf true = .ok (h, errs)) :
    IsOpaqueHostKind h := by
  unfold hostParserCore at hok
  cases hlist : buf.toList with
  | nil => simp only [hlist] at hok; exact hostParserNonBracket_kind_opaque hok
  | cons c rest =>
    simp only [hlist] at hok
    by_cases hbr : c == '['
    · simp only [hbr, ↓reduceIte] at hok
      by_cases hclose : rest.getLast? != some ']'
      · simp [hclose] at hok
      · simp only [hclose, Bool.false_eq_true, ↓reduceIte] at hok
        cases hv6 : ipv6Parser (String.ofList rest.dropLast) with
        | error _ => rw [hv6] at hok; contradiction
        | ok _ => simp only [hv6, Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩; trivial
    · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hok
      exact hostParserNonBracket_kind_opaque hok

private theorem mem_of_mem_dropLast {α : Type _} {x : α} {xs : List α}
    (h : x ∈ xs.dropLast) : x ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a tl ih =>
    cases tl with
    | nil => contradiction
    | cons b tl2 =>
      simp only [List.dropLast_cons_cons] at h
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · simp [ih h]

private theorem shortenPath_preserves_segs {u : URLRecord}
    (h : ∀ seg ∈ u.pathList, isAsciiString seg = true ∧ '/' ∉ seg.toList) :
    ∀ seg ∈ u.shortenPath.pathList, isAsciiString seg = true ∧ '/' ∉ seg.toList := by
  cases hp : u.path with
  | «opaque» p =>
    intro seg hmem
    simp [URLRecord.shortenPath, URLRecord.pathList, URLPath.segmentsList, hp] at hmem
  | segments segs =>
    intro seg hmem
    simp only [URLRecord.shortenPath, hp, URLRecord.pathList, URLPath.segmentsList] at hmem
    simp only [URLRecord.pathList, URLPath.segmentsList, hp] at h
    cases segs with
    | nil => simp [URLRecord.shortenPathList] at hmem
    | cons a tl =>
      cases tl with
      | nil =>
        unfold URLRecord.shortenPathList at hmem
        by_cases hcond : (u.scheme == "file" && isNormalizedWindowsDriveLetter a) = true
        · simp only [hcond, ↓reduceIte, List.mem_singleton] at hmem
          subst hmem
          exact h seg (by simp)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.mem_nil_iff] at hmem
      | cons b tl2 =>
        simp only [URLRecord.shortenPathList] at hmem
        exact h seg (mem_of_mem_dropLast hmem)

private theorem normalizeWindowsDriveLetter_props {s : String}
    (h : isWindowsDriveLetter s = true) :
    isAsciiString (normalizeWindowsDriveLetter s) = true ∧
    '/' ∉ (normalizeWindowsDriveLetter s).toList := by
  unfold isWindowsDriveLetter at h
  cases hs : s.toList with
  | nil => simp [hs] at h
  | cons a rest =>
    cases rest with
    | nil => simp [hs] at h
    | cons b tl =>
      cases tl with
      | cons _ _ => simp [hs] at h
      | nil =>
        simp only [hs, Bool.and_eq_true] at h
        have ha_asc := isAsciiChar_of_isAsciiAlpha h.1
        have hcol_asc : isAsciiChar ':' = true := by decide
        have ha_ns : a ≠ '/' := by
          intro h0; subst h0
          have hslash : isAsciiAlpha '/' = false := by decide
          have h01 := h.1
          rw [hslash] at h01
          contradiction
        unfold normalizeWindowsDriveLetter
        rw [hs]
        constructor
        · unfold isAsciiString
          rw [String.toList_ofList]
          simp [ha_asc, hcol_asc]
        · rw [String.toList_ofList]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h1 | h2)
          · exact ha_ns h1.symm
          · revert h2; decide

/-! ## Loop Invariant Over All 20 Parser States -/

/-- Basic field invariants valid across every intermediate `URLRecord`. -/
def URLFieldsValid (u : URLRecord) : Prop :=
  isAsciiString u.username = true ∧
  isAsciiString u.password = true ∧
  (∀ h, u.host = some h → Host.IsValidProps h) ∧
  (∀ p, u.port = some p → p < 65536 ∧ defaultPort u.scheme ≠ some p) ∧
  (match u.path with
   | .opaque p => !u.isSpecial ∧ isAsciiString p = true
   | .segments segs => ∀ seg ∈ segs, isAsciiString seg = true ∧ '/' ∉ seg.toList) ∧
  (∀ q, u.query = some q → isAsciiString q = true) ∧
  (∀ f, u.fragment = some f → isAsciiString f = true)

private theorem urlInvariant_of_fields {u : URLRecord}
    (hsch : isValidLowerScheme u.scheme = true)
    (hf : URLFieldsValid u)
    (hhk : HostKindValid u)
    (hfile : u.scheme = "file" → ¬ u.pathList.isEmpty) : URLInvariant u :=
  { scheme_valid := hsch
    username_ascii := hf.1
    password_ascii := hf.2.1
    host_valid := hf.2.2.1
    host_kind_valid := hhk
    port_valid := hf.2.2.2.1
    path_valid := hf.2.2.2.2.1
    file_path_nonempty := hfile
    query_ascii := hf.2.2.2.2.2.1
    fragment_ascii := hf.2.2.2.2.2.2 }

private theorem urlFieldsValid_of_invariant {u : URLRecord} (hu : URLInvariant u) :
    URLFieldsValid u :=
  ⟨hu.username_ascii, hu.password_ascii, hu.host_valid, hu.port_valid,
   hu.path_valid, hu.query_ascii, hu.fragment_ascii⟩

private theorem urlFieldsValid_init : URLFieldsValid ({} : URLRecord) := by
  refine ⟨isAsciiString_empty, isAsciiString_empty, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ hm; cases hm
  · intro _ h; cases h
  · intro _ h; cases h

/-- Per-state machine invariant preserved by every `parserStep` when `base` satisfies `URLInvariant`. -/
def StateInvariant (base : Option URLRecord) (st : ParserMachineState) : Prop :=
  URLFieldsValid st.url ∧
  match st.state with
  | .schemeStart =>
    st.url = {} ∧ st.buffer = ""
  | .scheme =>
    st.url = {} ∧ isValidLowerScheme st.buffer = true
  | .noScheme =>
    st.url = {} ∧ st.buffer = ""
  | .specialRelativeOrAuthority =>
    isValidLowerScheme st.url.scheme = true ∧ st.url.isSpecial = true ∧ st.url.scheme ≠ "file" ∧
    (∃ b, base = some b ∧ b.scheme = st.url.scheme) ∧
    st.url.host = none ∧ st.url.path = .segments [] ∧ st.url.port = none ∧ st.buffer = ""
  | .pathOrAuthority =>
    isValidLowerScheme st.url.scheme = true ∧ st.url.isSpecial = false ∧
    st.url.host = none ∧ st.url.path = .segments [] ∧ st.url.port = none ∧ st.buffer = ""
  | .relative =>
    (∃ b, base = some b ∧ b.scheme ≠ "file" ∧ !b.hasOpaquePath) ∧
    (st.url.scheme = "" ∨ ∃ b, base = some b ∧ st.url.scheme = b.scheme) ∧
    st.url.host = none ∧ st.url.path = .segments [] ∧ st.url.port = none ∧ st.buffer = ""
  | .relativeSlash =>
    (∃ b, base = some b ∧ b.scheme ≠ "file" ∧ !b.hasOpaquePath) ∧
    (∃ b, base = some b ∧ st.url.scheme = b.scheme) ∧
    st.url.host = none ∧ st.url.path = .segments [] ∧ st.url.port = none ∧ st.buffer = ""
  | .specialAuthoritySlashes | .specialAuthorityIgnoreSlashes =>
    isValidLowerScheme st.url.scheme = true ∧ st.url.isSpecial = true ∧ st.url.scheme ≠ "file" ∧
    st.url.host = none ∧ st.url.path = .segments [] ∧ st.url.port = none ∧ st.buffer = ""
  | .authority | .host | .hostname =>
    isValidLowerScheme st.url.scheme = true ∧ st.url.scheme ≠ "file" ∧
    st.url.host = none ∧ st.url.path = .segments [] ∧ st.url.port = none
  | .port =>
    isValidLowerScheme st.url.scheme = true ∧ st.url.scheme ≠ "file" ∧
    HostKindValid st.url ∧ st.url.port = none ∧
    st.url.path = .segments [] ∧ (st.buffer.toList.all isAsciiDigit = true)
  | .file =>
    (st.url.scheme = "" ∨ st.url.scheme = "file") ∧
    st.url.path = .segments [] ∧ st.url.port = none ∧ st.url.query = none ∧
    st.url.fragment = none ∧ st.url.username = "" ∧ st.url.password = "" ∧ st.buffer = ""
  | .fileSlash =>
    st.url.scheme = "file" ∧ st.url.host = some .empty ∧
    st.url.path = .segments [] ∧ st.url.port = none ∧ st.buffer = ""
  | .fileHost =>
    st.url.scheme = "file" ∧ st.url.host = some .empty ∧
    st.url.path = .segments [] ∧ st.url.port = none
  | .pathStart =>
    isValidLowerScheme st.url.scheme = true ∧ HostKindValid st.url ∧
    !st.url.hasOpaquePath ∧ st.buffer = ""
  | .path =>
    isValidLowerScheme st.url.scheme = true ∧ HostKindValid st.url ∧
    !st.url.hasOpaquePath ∧ isAsciiString st.buffer = true ∧ '/' ∉ st.buffer.toList
  | .opaquePath =>
    isValidLowerScheme st.url.scheme = true ∧ st.url.isSpecial = false ∧
    HostKindValid st.url ∧ st.url.hasOpaquePath ∧ st.buffer = ""
  | .query =>
    URLInvariant st.url
  | .fragment =>
    URLInvariant st.url

/-! ## Step Preservation Lemma (`parserStep`) -/

private theorem checkNonSpecial_startsWithSlash_lt {remaining : List Char} {ptr : Nat} {cs : List Char}
    (hrem : remaining = cs.drop (ptr + 1)) (hsw : startsWithSlash remaining = true) :
    ptr + 1 < cs.length := by
  cases h : cs.drop (ptr + 1) with
  | nil => rw [hrem, h] at hsw; contradiction
  | cons x xs =>
    have hlen : (cs.drop (ptr + 1)).length ≥ 1 := by rw [h]; simp
    rw [List.length_drop] at hlen
    omega

private theorem checkDoubleSlash_lt {remaining : List Char} {ptr : Nat} {cs : List Char}
    (hrem : remaining = cs.drop (ptr + 1)) (hsw : startsWithDoubleSlash remaining = true) :
    ptr + 1 < cs.length := by
  cases h : cs.drop (ptr + 1) with
  | nil => rw [hrem, h] at hsw; contradiction
  | cons x xs =>
    have hlen : (cs.drop (ptr + 1)).length ≥ 1 := by rw [h]; simp
    rw [List.length_drop] at hlen
    omega

private theorem urlFieldsValid_appendPath {u : URLRecord} (hf : URLFieldsValid u)
    {seg : String} (ha : isAsciiString seg = true) (hns : '/' ∉ seg.toList) :
    URLFieldsValid (appendPathSegment u seg) := by
  cases hp : u.path with
  | «opaque» _ => simpa [appendPathSegment, hp] using hf
  | segments segs =>
    dsimp only [appendPathSegment]
    rw [hp]
    refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
    intro s hm
    have h0 := hf.2.2.2.2.1
    rw [hp] at h0
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact h0 s hm
    · exact ⟨ha, hns⟩

private theorem hostKindValid_congr {a b : URLRecord}
    (hs : a.scheme = b.scheme) (hh : a.host = b.host) (hb : HostKindValid b) :
    HostKindValid a := by
  have hsp : a.isSpecial = b.isSpecial := by simp [URLRecord.isSpecial, hs]
  unfold HostKindValid at hb ⊢
  rw [hs, hh, hsp]
  exact hb

private theorem urlFieldsValid_shortenPath {u : URLRecord} (hf : URLFieldsValid u) :
    URLFieldsValid u.shortenPath := by
  cases hp : u.path with
  | «opaque» _ => simpa [URLRecord.shortenPath, hp] using hf
  | segments segs =>
    have h4 := hf.2.2.2.2.1
    rw [hp] at h4
    have hsp := shortenPath_preserves_segs (u := u) (by
      intro s hs
      simp only [URLRecord.pathList, URLPath.segmentsList, hp] at hs
      exact h4 s hs)
    dsimp only [URLRecord.shortenPath, URLRecord.pathList, URLPath.segmentsList] at hsp ⊢
    rw [hp] at hsp ⊢
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hsp, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩

def StepInvariantPost (base : Option URLRecord) (cs : List Char) (ptr : Nat)
    (res : ParserMachineState × PtrAction) : Prop :=
  let (st', act) := res
  match act with
  | .fail => True
  | .stop failed => if failed then True else URLInvariant st'.url
  | .advance =>
    (ptr < cs.length → StateInvariant base { st' with ptr := ptr + 1 }) ∧
    (¬ ptr < cs.length → URLInvariant st'.url)
  | .reconsume => StateInvariant base { st' with ptr := ptr }
  | .skipOne =>
    (ptr + 1 < cs.length → StateInvariant base { st' with ptr := ptr + 2 }) ∧
    (¬ ptr + 1 < cs.length → URLInvariant st'.url)
  | .rewind n => StateInvariant base { st' with ptr := ptr - n }
  | .resetToStart => StateInvariant base { st' with ptr := 0 }

private theorem stepSchemeStart_preserves_invariant
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hf : URLFieldsValid st.url) (hurl : st.url = {}) (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepSchemeStart cs[st.ptr]? st) := by
  unfold stepSchemeStart StepInvariantPost
  cases hc : cs[st.ptr]? with
  | none =>
    dsimp only [StateInvariant]
    exact ⟨hf, hurl, hbuf⟩
  | some ch =>
    dsimp only
    by_cases ha : isAsciiAlpha ch
    · simp only [ha, ↓reduceIte]
      constructor
      · intro _
        dsimp only [StateInvariant]
        refine ⟨hf, hurl, ?_⟩
        rw [hbuf]
        simpa using isValidLowerScheme_singleton_alpha ha
      · intro hne
        exfalso
        exact absurd (List.getElem?_eq_some_iff.mp hc |>.1) hne
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      dsimp only [StateInvariant]
      exact ⟨hf, hurl, hbuf⟩

private theorem stepScheme_preserves_invariant
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hst : st.state = .scheme)
    (hf : URLFieldsValid st.url) (hurl : st.url = {}) (hbuf : isValidLowerScheme st.buffer = true) :
    StepInvariantPost base cs st.ptr (stepScheme cs[st.ptr]? (cs.drop (st.ptr + 1)) base st) := by
  unfold stepScheme StepInvariantPost
  cases hc : cs[st.ptr]? with
  | none =>
    dsimp only [StateInvariant]
    exact ⟨hf, hurl, rfl⟩
  | some ch =>
    dsimp only
    by_cases hcont : isSchemeContChar ch
    · simp only [hcont, ↓reduceIte]
      constructor
      · intro _
        dsimp only [StateInvariant]
        rw [hst]
        exact ⟨hf, hurl, isValidLowerScheme_append hbuf hcont⟩
      · intro hne
        exfalso
        exact absurd (List.getElem?_eq_some_iff.mp hc |>.1) hne
    · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
      by_cases hcol : ch == ':'
      · simp only [hcol, ↓reduceIte]
        rw [hurl]
        dsimp only
        dsimp only [URLRecord.isSpecial]
        have hsch_v : isValidLowerScheme st.buffer = true := hbuf
        by_cases hf1 : st.buffer == "file"
        · simp only [hf1, ↓reduceIte]
          constructor
          · intro _
            dsimp only [StateInvariant]
            have hf_eq : st.buffer = "file" := by simpa using hf1
            refine ⟨?_, Or.inr hf_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            refine ⟨isAsciiString_empty, isAsciiString_empty, ?_, ?_, ?_, ?_, ?_⟩ <;>
              intro _ hh <;> simp at hh
          · intro hne
            exfalso
            exact absurd (List.getElem?_eq_some_iff.mp hc |>.1) hne
        · simp only [hf1, Bool.false_eq_true, ↓reduceIte]
          have hf_ne : st.buffer ≠ "file" := fun h0 => by
            have : (st.buffer == "file") = true := by simp [h0]
            rw [this] at hf1; contradiction
          have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp hc).1
          cases hbase' : base with
          | none =>
            dsimp only
            by_cases hsp : isSpecialScheme st.buffer
            · simp only [hsp, Bool.and_false, ↓reduceIte]
              constructor
              · intro _
                dsimp only [StateInvariant]
                refine ⟨?_, hsch_v, hsp, hf_ne, rfl, rfl, rfl, rfl⟩
                refine ⟨isAsciiString_empty, isAsciiString_empty, ?_, ?_, ?_, ?_, ?_⟩ <;>
                  intro _ hh <;> simp at hh
              · intro hne; exact absurd hc_lt hne
            · simp only [hsp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              have hspf : isSpecialScheme st.buffer = false := Bool.eq_false_iff.mpr hsp
              by_cases hsw : startsWithSlash (cs.drop (st.ptr + 1))
              · simp only [hsw, ↓reduceIte]
                have hlt1 := checkNonSpecial_startsWithSlash_lt rfl hsw
                constructor
                · intro _
                  dsimp only [StateInvariant]
                  have hf' : URLFieldsValid { scheme := st.buffer } := by
                    refine ⟨isAsciiString_empty, isAsciiString_empty, ?_, ?_, ?_, ?_, ?_⟩ <;>
                      intro _ hh <;> simp at hh
                  exact ⟨hf', hsch_v, by simp [URLRecord.isSpecial, hspf], rfl, rfl, rfl, rfl⟩
                · intro hne; exact absurd hlt1 hne
              · simp only [hsw, Bool.false_eq_true, ↓reduceIte]
                constructor
                · intro _
                  dsimp only [StateInvariant]
                  have hf' : URLFieldsValid { scheme := st.buffer, path := URLPath.opaque "" } := by
                    refine ⟨isAsciiString_empty, isAsciiString_empty, ?_, ?_, ?_, ?_, ?_⟩
                    · intro _ hh; simp at hh
                    · intro _ hh; simp at hh
                    · exact ⟨by simp [URLRecord.isSpecial, hspf], isAsciiString_empty⟩
                    · intro _ hh; simp at hh
                    · intro _ hh; simp at hh
                  have hhk' : HostKindValid { scheme := st.buffer, path := URLPath.opaque "" } := by
                    unfold HostKindValid
                    have hf0 : (st.buffer == "file") = false := beq_false_of_ne hf_ne
                    simp [hf0, URLRecord.isSpecial, hspf]
                  refine ⟨hf', hsch_v, by simp [URLRecord.isSpecial, hspf], hhk',
                    by simp [URLRecord.hasOpaquePath, URLPath.isOpaque], rfl⟩
                · intro hne; exact absurd hc_lt hne
          | some b =>
            dsimp only
            by_cases hsr : isSpecialScheme st.buffer && (b.scheme == st.buffer)
            · simp only [hsr, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hsr
              rcases hsr with ⟨hsp, hbm⟩
              constructor
              · intro _
                dsimp only [StateInvariant]
                have hf' : URLFieldsValid { scheme := st.buffer } := by
                  refine ⟨isAsciiString_empty, isAsciiString_empty, ?_, ?_, ?_, ?_, ?_⟩ <;>
                    intro _ hh <;> simp at hh
                exact ⟨hf', hsch_v, hsp, hf_ne, ⟨b, rfl, hbm⟩, rfl, rfl, rfl, rfl⟩
              · intro hne; exact absurd hc_lt hne
            · simp only [hsr, Bool.false_eq_true, ↓reduceIte]
              by_cases hsp : isSpecialScheme st.buffer
              · simp only [hsp, ↓reduceIte]
                constructor
                · intro _
                  dsimp only [StateInvariant]
                  refine ⟨?_, hsch_v, hsp, hf_ne, rfl, rfl, rfl, rfl⟩
                  refine ⟨isAsciiString_empty, isAsciiString_empty, ?_, ?_, ?_, ?_, ?_⟩ <;>
                    intro _ hh <;> simp at hh
                · intro hne; exact absurd hc_lt hne
              · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
                have hspf : isSpecialScheme st.buffer = false := Bool.eq_false_iff.mpr hsp
                by_cases hsw : startsWithSlash (cs.drop (st.ptr + 1))
                · simp only [hsw, ↓reduceIte]
                  have hlt1 := checkNonSpecial_startsWithSlash_lt rfl hsw
                  constructor
                  · intro _
                    dsimp only [StateInvariant]
                    have hf' : URLFieldsValid { scheme := st.buffer } := by
                      refine ⟨isAsciiString_empty, isAsciiString_empty, ?_, ?_, ?_, ?_, ?_⟩ <;>
                        intro _ hh <;> simp at hh
                    exact ⟨hf', hsch_v, by simp [URLRecord.isSpecial, hspf], rfl, rfl, rfl, rfl⟩
                  · intro hne; exact absurd hlt1 hne
                · simp only [hsw, Bool.false_eq_true, ↓reduceIte]
                  constructor
                  · intro _
                    dsimp only [StateInvariant]
                    have hf' : URLFieldsValid { scheme := st.buffer, path := URLPath.opaque "" } := by
                      refine ⟨isAsciiString_empty, isAsciiString_empty, ?_, ?_, ?_, ?_, ?_⟩
                      · intro _ hh; simp at hh
                      · intro _ hh; simp at hh
                      · exact ⟨by simp [URLRecord.isSpecial, hspf], isAsciiString_empty⟩
                      · intro _ hh; simp at hh
                      · intro _ hh; simp at hh
                    have hhk' : HostKindValid { scheme := st.buffer, path := URLPath.opaque "" } := by
                      unfold HostKindValid
                      have hf0 : (st.buffer == "file") = false := beq_false_of_ne hf_ne
                      simp [hf0, URLRecord.isSpecial, hspf]
                    refine ⟨hf', hsch_v, by simp [URLRecord.isSpecial, hspf], hhk',
                      by simp [URLRecord.hasOpaquePath, URLPath.isOpaque], rfl⟩
                  · intro hne; exact absurd hc_lt hne
      · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
        dsimp only [StateInvariant]
        exact ⟨hf, hurl, rfl⟩

private theorem stepNoScheme_preserves_invariant
    (cs : List Char) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (st : ParserMachineState)
    (hf : URLFieldsValid st.url) (hurl : st.url = {}) (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepNoScheme cs[st.ptr]? base st) := by
  unfold stepNoScheme StepInvariantPost
  cases hba : base with
  | none => simp
  | some b =>
    dsimp only
    have hb := hbase b hba
    by_cases h1 : b.hasOpaquePath && cs[st.ptr]? != some '#'
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : b.hasOpaquePath && cs[st.ptr]? == some '#'
      · simp only [h2, ↓reduceIte]
        simp only [Bool.and_eq_true] at h2
        have hc_lt : st.ptr < cs.length := by
          have hc' : cs[st.ptr]? = some '#' := by simpa using h2.2
          exact (List.getElem?_eq_some_iff.mp hc').1
        have hb_nsp : b.isSpecial = false := by
          have hpv := hb.path_valid
          cases hp : b.path with
          | segments _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp] at h2
          | «opaque» _ => rw [hp] at hpv; simpa using hpv.1
        have hb_nf : b.scheme ≠ "file" := by
          intro hfe
          have : b.isSpecial = true := by simp [URLRecord.isSpecial, hfe, isSpecialScheme]
          rw [this] at hb_nsp; contradiction
        have hu_inv : URLInvariant { st.url with scheme := b.scheme, path := b.path, query := b.query, fragment := some "" } := by
          refine urlInvariant_of_fields hb.scheme_valid ?_ ?_ ?_
          · refine ⟨by simp [hurl, isAsciiString_empty], by simp [hurl, isAsciiString_empty],
              by intro _ hh; simp [hurl] at hh, by intro _ hp; simp [hurl] at hp, ?_,
              by intro q hq; exact hb.query_ascii q hq,
              by intro f hf'; simp at hf'; subst hf'; exact isAsciiString_empty⟩
            have hpv := hb.path_valid
            cases hp : b.path with
            | segments _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp] at h2
            | «opaque» p =>
              rw [hp] at hpv
              simpa [URLRecord.isSpecial] using hpv
          · unfold HostKindValid
            have hf0 : (b.scheme == "file") = false := beq_false_of_ne hb_nf
            have hsp0 : isSpecialScheme b.scheme = false := by simpa [URLRecord.isSpecial] using hb_nsp
            simp [hf0, URLRecord.isSpecial, hsp0, hurl]
          · intro hfe; exact absurd hfe hb_nf
        constructor
        · intro _
          dsimp only [StateInvariant]
          exact ⟨urlFieldsValid_of_invariant hu_inv, hu_inv⟩
        · intro hne; exact absurd hc_lt hne
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        have hno : b.hasOpaquePath = false := by
          cases hop : b.hasOpaquePath with
          | false => rfl
          | true =>
            cases hq : (cs[st.ptr]? == some '#') with
            | true => simp [hop, hq] at h2
            | false => simp [hop, bne, hq] at h1
        by_cases hf0 : b.scheme != "file"
        · simp only [hf0, ↓reduceIte]
          dsimp only [StateInvariant]
          have hne_f : b.scheme ≠ "file" := by simpa using hf0
          refine ⟨hf, ⟨b, rfl, hne_f, by simp [hno]⟩, Or.inl (by simp [hurl]),
            by simp [hurl], by simp [hurl], by simp [hurl], hbuf⟩
        · simp only [hf0, Bool.false_eq_true, ↓reduceIte]
          dsimp only [StateInvariant]
          refine ⟨hf, Or.inl (by simp [hurl]), by simp [hurl], by simp [hurl],
            by simp [hurl], by simp [hurl], by simp [hurl], by simp [hurl], hbuf⟩

private theorem stepSpecialRelativeOrAuthority_preserves_invariant
    (cs : List Char) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (st : ParserMachineState)
    (hf : URLFieldsValid st.url) (hsch : isValidLowerScheme st.url.scheme = true)
    (hsp : st.url.isSpecial = true) (hnf : st.url.scheme ≠ "file")
    (hbase' : ∃ b, base = some b ∧ b.scheme = st.url.scheme)
    (hhost : st.url.host = none) (hpath : st.url.path = .segments [])
    (hport : st.url.port = none) (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepSpecialRelativeOrAuthority cs[st.ptr]? (cs.drop (st.ptr + 1)) st) := by
  unfold stepSpecialRelativeOrAuthority StepInvariantPost
  by_cases h1 : cs[st.ptr]? == some '/' && startsWithSlash (cs.drop (st.ptr + 1))
  · simp only [h1, ↓reduceIte]
    have hlt1 := checkNonSpecial_startsWithSlash_lt rfl (by simp only [Bool.and_eq_true] at h1; exact h1.2)
    constructor
    · intro _
      dsimp only [StateInvariant]
      exact ⟨hf, hsch, hsp, hnf, hhost, hpath, hport, hbuf⟩
    · intro hne; exact absurd hlt1 hne
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    dsimp only [StateInvariant]
    rcases hbase' with ⟨b, hba, hbsch⟩
    have hb := hbase b hba
    have hb_nsp : (!b.hasOpaquePath) = true := by
      have hpv := hb.path_valid
      cases hp : b.path with
      | segments _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp]
      | «opaque» _ =>
        rw [hp] at hpv
        have hbsp : b.isSpecial = true := by simpa [URLRecord.isSpecial, hbsch] using hsp
        rw [hbsp] at hpv; simp at hpv
    exact ⟨hf, ⟨b, hba, hbsch ▸ hnf, hb_nsp⟩, Or.inr ⟨b, hba, hbsch.symm⟩, hhost, hpath, hport, hbuf⟩

private theorem stepPathOrAuthority_preserves_invariant
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hf : URLFieldsValid st.url) (hsch : isValidLowerScheme st.url.scheme = true)
    (hnsp : st.url.isSpecial = false) (hhost : st.url.host = none)
    (hpath : st.url.path = .segments []) (hport : st.url.port = none) (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepPathOrAuthority cs[st.ptr]? st) := by
  unfold stepPathOrAuthority StepInvariantPost
  have hnf : st.url.scheme ≠ "file" := by
    intro hfe; have : st.url.isSpecial = true := by simp [URLRecord.isSpecial, hfe, isSpecialScheme]
    rw [this] at hnsp; contradiction
  by_cases h1 : cs[st.ptr]? == some '/'
  · simp only [h1, ↓reduceIte]
    have hc_lt : st.ptr < cs.length := by
      have hc' : cs[st.ptr]? = some '/' := by simpa using h1
      exact (List.getElem?_eq_some_iff.mp hc').1
    constructor
    · intro _
      dsimp only [StateInvariant]
      exact ⟨hf, hsch, hnf, hhost, hpath, hport⟩
    · intro hne; exact absurd hc_lt hne
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    dsimp only [StateInvariant]
    have hhk : HostKindValid st.url := by
      unfold HostKindValid
      simp [beq_false_of_ne hnf, hnsp, hhost]
    refine ⟨hf, hsch, hhk, ?_, ?_, ?_⟩
    · simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath]
    · simp [hbuf, isAsciiString_empty]
    · simp [hbuf]
private theorem stepRelative_preserves_invariant
    (cs : List Char) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (st : ParserMachineState)
    (hf : URLFieldsValid st.url)
    (hbase' : ∃ b, base = some b ∧ b.scheme ≠ "file" ∧ (!b.hasOpaquePath) = true)
    (hhost : st.url.host = none) (hpath : st.url.path = .segments [])
    (hport : st.url.port = none) (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepRelative cs[st.ptr]? base st) := by
  rcases hbase' with ⟨b, hba, hbnf, hbop⟩
  have hb := hbase b hba
  unfold stepRelative StepInvariantPost
  simp only [hba]
  by_cases h1 : cs[st.ptr]? == some '/'
  · simp only [h1, ↓reduceIte]
    have hc_lt : st.ptr < cs.length := by
      have hc' : cs[st.ptr]? = some '/' := by simpa using h1
      exact (List.getElem?_eq_some_iff.mp hc').1
    constructor
    · intro _
      dsimp only [StateInvariant]
      have hf' : URLFieldsValid { st.url with scheme := b.scheme } := by
        refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, ?_, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
        · intro p hp; simp [hport] at hp
        · simp [hpath]
      exact ⟨hf', ⟨b, rfl, hbnf, hbop⟩, ⟨b, rfl, rfl⟩, hhost, hpath, hport, hbuf⟩
    · intro hne; exact absurd hc_lt hne
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ({ st.url with scheme := b.scheme } : URLRecord).isSpecial && cs[st.ptr]? == some '\\'
    · simp only [h2, ↓reduceIte]
      simp only [Bool.and_eq_true] at h2
      have hc_lt : st.ptr < cs.length := by
        have hc' : cs[st.ptr]? = some '\\' := by simpa using h2.2
        exact (List.getElem?_eq_some_iff.mp hc').1
      constructor
      · intro _
        dsimp only [StateInvariant]
        have hf' : URLFieldsValid { st.url with scheme := b.scheme } := by
          refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, ?_, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
          · intro p hp; simp [hport] at hp
          · simp [hpath]
        exact ⟨hf', ⟨b, rfl, hbnf, hbop⟩, ⟨b, rfl, rfl⟩, hhost, hpath, hport, hbuf⟩
      · intro hne; exact absurd hc_lt hne
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      let u2 : URLRecord := { st.url with scheme := b.scheme, username := b.username, password := b.password, host := b.host, port := b.port, path := b.path, query := b.query }
      have hu2_inv : URLInvariant u2 := by
        refine urlInvariant_of_fields hb.scheme_valid ?_ ?_ ?_
        · exact ⟨hb.username_ascii, hb.password_ascii, hb.host_valid,
            hb.port_valid, hb.path_valid, hb.query_ascii, hf.2.2.2.2.2.2⟩
        · exact hostKindValid_congr rfl rfl hb.host_kind_valid
        · intro hfe; exact absurd hfe hbnf
      by_cases h3 : cs[st.ptr]? == some '?'
      · simp only [h3, ↓reduceIte]
        have hc_lt : st.ptr < cs.length := by
          have hc' : cs[st.ptr]? = some '?' := by simpa using h3
          exact (List.getElem?_eq_some_iff.mp hc').1
        constructor
        · intro _
          dsimp only [StateInvariant]
          have hq_inv : URLInvariant { u2 with query := some "" } :=
            { hu2_inv with
                query_ascii := fun q hq => by simp at hq; subst hq; exact isAsciiString_empty }
          exact ⟨urlFieldsValid_of_invariant hq_inv, hq_inv⟩
        · intro hne; exact absurd hc_lt hne
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : cs[st.ptr]? == some '#'
        · simp only [h4, ↓reduceIte]
          have hc_lt : st.ptr < cs.length := by
            have hc' : cs[st.ptr]? = some '#' := by simpa using h4
            exact (List.getElem?_eq_some_iff.mp hc').1
          constructor
          · intro _
            dsimp only [StateInvariant]
            have hf_inv : URLInvariant { u2 with fragment := some "" } :=
              { hu2_inv with
                  fragment_ascii := fun f hfr => by simp at hfr; subst hfr; exact isAsciiString_empty }
            exact ⟨urlFieldsValid_of_invariant hf_inv, hf_inv⟩
          · intro hne; exact absurd hc_lt hne
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (cs[st.ptr]?).isSome
          · simp only [h5, ↓reduceIte]
            dsimp only [StateInvariant]
            let u3 : URLRecord := { u2 with query := none }
            have hfields3 : URLFieldsValid u3.shortenPath := by
              apply urlFieldsValid_shortenPath
              exact ⟨hb.username_ascii, hb.password_ascii, hb.host_valid,
                hb.port_valid, hb.path_valid, (fun _ hq => by cases hq), hf.2.2.2.2.2.2⟩
            have hsch_eq : u3.shortenPath.scheme = b.scheme := by
              dsimp only [u3, u2, URLRecord.shortenPath]; cases b.path <;> rfl
            have hhost_eq : u3.shortenPath.host = b.host := by
              dsimp only [u3, u2, URLRecord.shortenPath]; cases b.path <;> rfl
            have hhk3 : HostKindValid u3.shortenPath :=
              hostKindValid_congr hsch_eq hhost_eq hb.host_kind_valid
            have hnsp : (!u3.shortenPath.hasOpaquePath) = true := by
              cases hp : b.path with
              | «opaque» _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp] at hbop
              | segments _ => simp [u3, u2, URLRecord.hasOpaquePath, URLRecord.shortenPath, URLPath.isOpaque, hp]
            refine ⟨hfields3, ?_, hhk3, hnsp, by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
            rw [hsch_eq]; exact hb.scheme_valid
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro hlt; exfalso
              rcases List.getElem?_eq_none_iff.mp (by cases hx : cs[st.ptr]? with | none => rfl | some _ => simp [hx] at h5) with hge
              omega
            · intro _; exact hu2_inv

private theorem stepRelativeSlash_preserves_invariant
    (cs : List Char) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (st : ParserMachineState)
    (hf : URLFieldsValid st.url)
    (hbase' : ∃ b, base = some b ∧ b.scheme ≠ "file" ∧ (!b.hasOpaquePath) = true)
    (hbsch : ∃ b, base = some b ∧ st.url.scheme = b.scheme)
    (hhost : st.url.host = none) (hpath : st.url.path = .segments [])
    (hport : st.url.port = none) (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepRelativeSlash cs[st.ptr]? base st) := by
  rcases hbase' with ⟨b, hba, hbnf, hbop⟩
  rcases hbsch with ⟨b', hba', hschb⟩
  rw [hba] at hba'; injection hba' with heqb; subst heqb
  have hb := hbase b hba
  unfold stepRelativeSlash StepInvariantPost
  by_cases h1 : st.url.isSpecial && (cs[st.ptr]? == some '/' || cs[st.ptr]? == some '\\')
  · simp only [h1, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
    have hc_lt : st.ptr < cs.length := by
      rcases h1.2 with hsl | hbs
      · have hc' : cs[st.ptr]? = some '/' := by simpa using hsl
        exact (List.getElem?_eq_some_iff.mp hc').1
      · have hc' : cs[st.ptr]? = some '\\' := by simpa using hbs
        exact (List.getElem?_eq_some_iff.mp hc').1
    constructor
    · intro _
      dsimp only [StateInvariant]
      refine ⟨hf, ?_, h1.1, ?_, hhost, hpath, hport, hbuf⟩
      · rw [hschb]; exact hb.scheme_valid
      · rw [hschb]; exact hbnf
    · intro hne; exact absurd hc_lt hne
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : cs[st.ptr]? == some '/'
    · simp only [h2, ↓reduceIte]
      have hc_lt : st.ptr < cs.length := by
        have hc' : cs[st.ptr]? = some '/' := by simpa using h2
        exact (List.getElem?_eq_some_iff.mp hc').1
      constructor
      · intro _
        dsimp only [StateInvariant]
        exact ⟨hf, hschb ▸ hb.scheme_valid, hschb ▸ hbnf, hhost, hpath, hport⟩
      · intro hne; exact absurd hc_lt hne
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, hba]
      dsimp only [StateInvariant]
      refine ⟨?_, hschb ▸ hb.scheme_valid, ?_, ?_, by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
      · refine ⟨hb.username_ascii, hb.password_ascii, hb.host_valid,
          (fun p hp => by rw [hschb]; exact hb.port_valid p hp), ?_, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
        simp [hpath]
      · exact hostKindValid_congr hschb rfl hb.host_kind_valid
      · simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath]

private theorem stepSpecialAuthoritySlashes_preserves_invariant
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hf : URLFieldsValid st.url) (hsch : isValidLowerScheme st.url.scheme = true)
    (hsp : st.url.isSpecial = true) (hnf : st.url.scheme ≠ "file")
    (hhost : st.url.host = none) (hpath : st.url.path = .segments [])
    (hport : st.url.port = none) (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepSpecialAuthoritySlashes cs[st.ptr]? (cs.drop (st.ptr + 1)) st) := by
  unfold stepSpecialAuthoritySlashes StepInvariantPost
  by_cases h1 : cs[st.ptr]? == some '/' && startsWithSlash (cs.drop (st.ptr + 1))
  · simp only [h1, ↓reduceIte]
    have hlt1 := checkNonSpecial_startsWithSlash_lt rfl (by simp only [Bool.and_eq_true] at h1; exact h1.2)
    constructor
    · intro _
      dsimp only [StateInvariant]
      exact ⟨hf, hsch, hsp, hnf, hhost, hpath, hport, hbuf⟩
    · intro hne; exact absurd hlt1 hne
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    dsimp only [StateInvariant]
    exact ⟨hf, hsch, hsp, hnf, hhost, hpath, hport, hbuf⟩

private theorem stepSpecialAuthorityIgnoreSlashes_preserves_invariant
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hst : st.state = .specialAuthorityIgnoreSlashes)
    (hf : URLFieldsValid st.url) (hsch : isValidLowerScheme st.url.scheme = true)
    (hsp : st.url.isSpecial = true) (hnf : st.url.scheme ≠ "file")
    (hhost : st.url.host = none) (hpath : st.url.path = .segments [])
    (hport : st.url.port = none) (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepSpecialAuthorityIgnoreSlashes cs[st.ptr]? st) := by
  unfold stepSpecialAuthorityIgnoreSlashes StepInvariantPost
  by_cases h1 : cs[st.ptr]? != some '/' && cs[st.ptr]? != some '\\'
  · simp only [h1, ↓reduceIte]
    dsimp only [StateInvariant]
    exact ⟨hf, hsch, hnf, hhost, hpath, hport⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hc_lt : st.ptr < cs.length := by
      cases hq : cs[st.ptr]? with
      | none => simp [hq] at h1
      | some _ => exact (List.getElem?_eq_some_iff.mp hq).1
    constructor
    · intro _
      dsimp only [StateInvariant]
      rw [hst]
      exact ⟨hf, hsch, hsp, hnf, hhost, hpath, hport, hbuf⟩
    · intro hne; exact absurd hc_lt hne

private theorem stepAuthority_preserves_invariant
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hst : st.state = .authority)
    (hf : URLFieldsValid st.url) (hsch : isValidLowerScheme st.url.scheme = true)
    (hnf : st.url.scheme ≠ "file") (hhost : st.url.host = none)
    (hpath : st.url.path = .segments []) (hport : st.url.port = none) :
    StepInvariantPost base cs st.ptr (stepAuthority cs[st.ptr]? st) := by
  unfold stepAuthority StepInvariantPost
  by_cases h1 : cs[st.ptr]? == some '@'
  · simp only [h1, ↓reduceIte]
    have hc_lt : st.ptr < cs.length := by
      have hc' : cs[st.ptr]? = some '@' := by simpa using h1
      exact (List.getElem?_eq_some_iff.mp hc').1
    have henc := encodeUserinfoLoop_ascii
      (if st.atSignSeen then "%40".toList ++ st.buffer.toList else st.buffer.toList)
      st.passwordTokenSeen st.url.username st.url.password hf.1 hf.2.1
    constructor
    · intro _
      dsimp only [StateInvariant]
      rw [hst]
      refine ⟨?_, hsch, hnf, hhost, hpath, hport⟩
      exact ⟨henc.1, henc.2, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
    · intro hne; exact absurd hc_lt hne
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : cs[st.ptr]? == none || cs[st.ptr]? == some '/' || cs[st.ptr]? == some '?' ||
        cs[st.ptr]? == some '#' || (st.url.isSpecial && cs[st.ptr]? == some '\\')
    · simp only [h2, ↓reduceIte]
      by_cases h3 : st.atSignSeen && st.buffer == ""
      · simp [h3]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        dsimp only [StateInvariant]
        exact ⟨hf, hsch, hnf, hhost, hpath, hport⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases hc : cs[st.ptr]? with
      | none => simp [hc] at h2
      | some ch =>
        constructor
        · intro _
          dsimp only [StateInvariant]
          rw [hst]
          exact ⟨hf, hsch, hnf, hhost, hpath, hport⟩
        · intro hne; exact absurd (List.getElem?_eq_some_iff.mp hc).1 hne
private theorem stepHost_preserves_invariant
    (u : UTS46) (chk : Bool) (cs : List Char) (base : Option URLRecord)
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true)
    (st : ParserMachineState) (hst : st.state = .host ∨ st.state = .hostname)
    (hf : URLFieldsValid st.url) (hsch : isValidLowerScheme st.url.scheme = true)
    (hnf : st.url.scheme ≠ "file") (hhost : st.url.host = none)
    (hpath : st.url.path = .segments []) (hport : st.url.port = none) :
    StepInvariantPost base cs st.ptr (stepHost u chk cs[st.ptr]? st) := by
  unfold stepHost StepInvariantPost
  by_cases h1 : cs[st.ptr]? == some ':' && !st.insideBrackets
  · simp only [h1, ↓reduceIte]
    have hc_lt : st.ptr < cs.length := by
      simp only [Bool.and_eq_true] at h1
      have hc' : cs[st.ptr]? = some ':' := by simpa using h1.1
      exact (List.getElem?_eq_some_iff.mp hc').1
    by_cases h2 : st.buffer == ""
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases hres : hostParserCore u chk st.buffer (!st.url.isSpecial) with
      | error _ => simp
      | ok pair =>
        rcases pair with ⟨h', errs'⟩
        dsimp only
        have hp := hostParserCore_ok_props hres hToASCIIAscii
        have hhk : HostKindValid { st.url with host := some h' } := by
          unfold HostKindValid
          have hf0 : (st.url.scheme == "file") = false := beq_false_of_ne hnf
          simp only [hf0, Bool.false_eq_true, ↓reduceIte, URLRecord.isSpecial]
          by_cases hsp : isSpecialScheme st.url.scheme = true
          · simp only [hsp, ↓reduceIte]
            have hsp' : (!st.url.isSpecial) = false := by simp [URLRecord.isSpecial, hsp]
            rw [hsp'] at hres
            have hk := hostParserCore_kind_special hres
            simp only [IsSpecialHostKind] at hk
            exact ⟨h', rfl, hk⟩
          · have hspf : isSpecialScheme st.url.scheme = false := Bool.eq_false_iff.mpr hsp
            simp only [hspf, Bool.false_eq_true, ↓reduceIte]
            have hsp' : (!st.url.isSpecial) = true := by simp [URLRecord.isSpecial, hspf]
            rw [hsp'] at hres
            have hk := hostParserCore_kind_opaque hres
            simp only [IsOpaqueHostKind] at hk
            cases h' with
            | domain _ => exact absurd hk id
            | ipv4 _ => exact absurd hk id
            | ipv6 _ => trivial
            | «opaque» _ => trivial
            | empty => trivial
        constructor
        · intro _
          dsimp only [StateInvariant]
          refine ⟨⟨hf.1, hf.2.1, ?_, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩,
            hsch, hnf, hhk, hport, hpath, rfl⟩
          intro hx hsome; simp at hsome; subst hsome; exact hp
        · intro hne; exact absurd hc_lt hne
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : cs[st.ptr]? == none || cs[st.ptr]? == some '/' || cs[st.ptr]? == some '?' ||
        cs[st.ptr]? == some '#' || (st.url.isSpecial && cs[st.ptr]? == some '\\')
    · simp only [h2, ↓reduceIte]
      by_cases h3 : st.url.isSpecial && st.buffer == ""
      · simp [h3]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        cases hres : hostParserCore u chk st.buffer (!st.url.isSpecial) with
        | error _ => simp
        | ok pair =>
          rcases pair with ⟨h', errs'⟩
          dsimp only
          have hp := hostParserCore_ok_props hres hToASCIIAscii
          have hhk : HostKindValid { st.url with host := some h' } := by
            unfold HostKindValid
            have hf0 : (st.url.scheme == "file") = false := beq_false_of_ne hnf
            simp only [hf0, Bool.false_eq_true, ↓reduceIte, URLRecord.isSpecial]
            by_cases hsp : isSpecialScheme st.url.scheme = true
            · simp only [hsp, ↓reduceIte]
              have hsp' : (!st.url.isSpecial) = false := by simp [URLRecord.isSpecial, hsp]
              rw [hsp'] at hres
              have hk := hostParserCore_kind_special hres
              simp only [IsSpecialHostKind] at hk
              exact ⟨h', rfl, hk⟩
            · have hspf : isSpecialScheme st.url.scheme = false := Bool.eq_false_iff.mpr hsp
              simp only [hspf, Bool.false_eq_true, ↓reduceIte]
              have hsp' : (!st.url.isSpecial) = true := by simp [URLRecord.isSpecial, hspf]
              rw [hsp'] at hres
              have hk := hostParserCore_kind_opaque hres
              simp only [IsOpaqueHostKind] at hk
              cases h' with
              | domain _ => exact absurd hk id
              | ipv4 _ => exact absurd hk id
              | ipv6 _ => trivial
              | «opaque» _ => trivial
              | empty => trivial
          dsimp only [StateInvariant]
          refine ⟨⟨hf.1, hf.2.1, ?_, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩,
            hsch, hhk, ?_, rfl⟩
          · intro hx hsome; simp at hsome; subst hsome; exact hp
          · simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases hc : cs[st.ptr]? with
      | none => simp [hc] at h2
      | some ch =>
        constructor
        · intro _
          dsimp only [StateInvariant]
          rcases hst with h | h <;> (rw [h]; dsimp only; exact ⟨hf, hsch, hnf, hhost, hpath, hport⟩)
        · intro hne; exact absurd (List.getElem?_eq_some_iff.mp hc).1 hne

private theorem stepPort_preserves_invariant
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hst : st.state = .port)
    (hf : URLFieldsValid st.url) (hsch : isValidLowerScheme st.url.scheme = true)
    (hnf : st.url.scheme ≠ "file")
    (hhk : HostKindValid st.url) (hport : st.url.port = none) (hpath : st.url.path = .segments [])
    (hbuf : st.buffer.toList.all isAsciiDigit = true) :
    StepInvariantPost base cs st.ptr (stepPort cs[st.ptr]? st) := by
  unfold stepPort StepInvariantPost
  have hfin_nonempty : (st.buffer != "") = true → parseDecimalDigits st.buffer.toList < 65536 →
      StateInvariant base { st with
        url := { st.url with
          port := if defaultPort st.url.scheme == some (parseDecimalDigits st.buffer.toList) then none
                  else some (parseDecimalDigits st.buffer.toList) }
        buffer := "", state := .pathStart } := by
    intro _ hlt
    dsimp only [StateInvariant]
    refine ⟨⟨hf.1, hf.2.1, hf.2.2.1, ?_, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩,
      hsch, ?_, ?_, rfl⟩
    · intro p hp
      dsimp only at hp
      split at hp
      · cases hp
      · rcases (Option.some.inj hp).symm with rfl
        refine ⟨hlt, ?_⟩
        rename_i hne_dp
        intro hdp
        exact hne_dp (by simp [hdp])
    · exact hostKindValid_congr rfl rfl hhk
    · simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath]
  have hfin_empty : (st.buffer != "") = false →
      StateInvariant base { st with state := .pathStart } := by
    intro hbe
    dsimp only [StateInvariant]
    exact ⟨hf, hsch, hhk, by simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath], by simpa using hbe⟩
  cases hc : cs[st.ptr]? with
  | none =>
    dsimp only
    by_cases hbe : (st.buffer != "") = true
    · simp only [hbe, ↓reduceIte]
      by_cases hge : parseDecimalDigits st.buffer.toList ≥ 65536
      · simp [hge]
      · simp only [hge, ↓reduceIte]
        exact hfin_nonempty hbe (by omega)
    · have hbef : (st.buffer != "") = false := Bool.eq_false_iff.mpr hbe
      simp only [hbef, Bool.false_eq_true, ↓reduceIte]
      exact hfin_empty hbef
  | some ch =>
    dsimp only
    by_cases hd : isAsciiDigit ch
    · simp only [hd, ↓reduceIte]
      constructor
      · intro _
        dsimp only [StateInvariant]
        rw [hst]
        refine ⟨hf, hsch, hnf, hhk, hport, hpath, ?_⟩
        rw [String.toList_append, String.toList_singleton]
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
        exact ⟨hbuf, hd⟩
      · intro hne; exact absurd (List.getElem?_eq_some_iff.mp hc).1 hne
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      by_cases hdelim : ch == '/' || ch == '?' || ch == '#' || (st.url.isSpecial && ch == '\\')
      · simp only [hdelim, ↓reduceIte]
        by_cases hbe : (st.buffer != "") = true
        · simp only [hbe, ↓reduceIte]
          by_cases hge : parseDecimalDigits st.buffer.toList ≥ 65536
          · simp [hge]
          · simp only [hge, ↓reduceIte]
            exact hfin_nonempty hbe (by omega)
        · have hbef : (st.buffer != "") = false := Bool.eq_false_iff.mpr hbe
          simp only [hbef, Bool.false_eq_true, ↓reduceIte]
          exact hfin_empty hbef
      · simp [hdelim]

private theorem stepFile_preserves_invariant
    (cs : List Char) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (st : ParserMachineState)
    (hf : URLFieldsValid st.url) (hpath : st.url.path = .segments [])
    (hport : st.url.port = none) (hfrag : st.url.fragment = none)
    (huser : st.url.username = "") (hpass : st.url.password = "") (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepFile cs[st.ptr]? (cs.drop st.ptr) base st) := by
  unfold stepFile StepInvariantPost
  dsimp only
  by_cases h1 : cs[st.ptr]? == some '/' || cs[st.ptr]? == some '\\'
  · simp only [h1, ↓reduceIte]
    have hc_lt : st.ptr < cs.length := by
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hsl | hbs
      · exact (List.getElem?_eq_some_iff.mp (by simpa using hsl)).1
      · exact (List.getElem?_eq_some_iff.mp (by simpa using hbs)).1
    constructor
    · intro _
      dsimp only [StateInvariant]
      refine ⟨?_, rfl, rfl, hpath, hport, hbuf⟩
      refine ⟨hf.1, hf.2.1, ?_, ?_, ?_, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
      · intro hx hsome; simp at hsome; subst hsome; trivial
      · intro p hp; simp [hport] at hp
      · simp [hpath]
    · intro hne; exact absurd hc_lt hne
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases hba : base with
    | none =>
      dsimp only [StateInvariant]
      refine ⟨?_, isValidLowerScheme_file, ?_, ?_, by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
      · refine ⟨hf.1, hf.2.1, ?_, ?_, ?_, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
        · intro hx hsome; simp at hsome; subst hsome; trivial
        · intro p hp; simp [hport] at hp
        · simp [hpath]
      · simp [HostKindValid]
      · simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath]
    | some b =>
      dsimp only
      have hb := hbase b hba
      by_cases hbf : b.scheme == "file"
      · simp only [hbf, ↓reduceIte]
        have hbs : b.scheme = "file" := by simpa using hbf
        have hbh : ∃ h, b.host = some h ∧ (match h with | Host.opaque _ => False | _ => True) := by
          have hkh := hb.host_kind_valid
          simpa [HostKindValid, hbs] using hkh
        let uf2 : URLRecord := { st.url with scheme := "file", host := b.host, path := b.path, query := b.query }
        have hfields2 : URLFieldsValid uf2 := by
          refine ⟨by simp [uf2, huser, isAsciiString_empty], by simp [uf2, hpass, isAsciiString_empty],
            hb.host_valid, (fun p hp => by simp [uf2, hport] at hp), ?_,
            hb.query_ascii, (fun f hfr => by simp [uf2, hfrag] at hfr)⟩
          have hpv := hb.path_valid
          cases hp : b.path with
          | «opaque» _ =>
            rw [hp] at hpv
            have : b.isSpecial = true := by simp [URLRecord.isSpecial, hbs, isSpecialScheme]
            rw [this] at hpv; simp at hpv
          | segments segs =>
            rw [hp] at hpv
            simpa [uf2, hp] using hpv
        have hhk2 : HostKindValid uf2 := by
          simpa [uf2, HostKindValid] using hbh
        have hu2_inv : URLInvariant uf2 :=
          urlInvariant_of_fields isValidLowerScheme_file hfields2 hhk2 (fun _ => hb.file_path_nonempty hbs)
        by_cases hq : cs[st.ptr]? == some '?'
        · simp only [hq, ↓reduceIte]
          have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp (by simpa using hq)).1
          constructor
          · intro _
            dsimp only [StateInvariant]
            have hqi : URLInvariant { uf2 with query := some "" } :=
              { hu2_inv with
                  query_ascii := fun q hq' => by simp at hq'; subst hq'; exact isAsciiString_empty }
            exact ⟨urlFieldsValid_of_invariant hqi, hqi⟩
          · intro hne; exact absurd hc_lt hne
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          by_cases hfr : cs[st.ptr]? == some '#'
          · simp only [hfr, ↓reduceIte]
            have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp (by simpa using hfr)).1
            constructor
            · intro _
              dsimp only [StateInvariant]
              have hfi : URLInvariant { uf2 with fragment := some "" } :=
                { hu2_inv with
                    fragment_ascii := fun f hf' => by simp at hf'; subst hf'; exact isAsciiString_empty }
              exact ⟨urlFieldsValid_of_invariant hfi, hfi⟩
            · intro hne; exact absurd hc_lt hne
          · simp only [hfr, Bool.false_eq_true, ↓reduceIte]
            by_cases hs : (cs[st.ptr]?).isSome
            · simp only [hs, ↓reduceIte]
              dsimp only [StateInvariant]
              by_cases hw : !startsWithWindowsDriveLetterChars (cs.drop st.ptr)
              · simp only [hw, ↓reduceIte]
                let uf3 : URLRecord := { uf2 with query := none }
                have hf3 := urlFieldsValid_shortenPath (u := uf3) ⟨hu2_inv.username_ascii,
                  hu2_inv.password_ascii, hu2_inv.host_valid, hu2_inv.port_valid,
                  hu2_inv.path_valid, (fun _ hq' => by simp at hq'), hu2_inv.fragment_ascii⟩
                have hsch3 : uf3.shortenPath.scheme = "file" := by
                  dsimp only [uf3, uf2, URLRecord.shortenPath]; cases b.path <;> rfl
                have hhost3 : uf3.shortenPath.host = b.host := by
                  dsimp only [uf3, uf2, URLRecord.shortenPath]; cases b.path <;> rfl
                have hhk3 : HostKindValid uf3.shortenPath := by
                  simpa [HostKindValid, hsch3, hhost3] using hbh
                have hop3 : (!uf3.shortenPath.hasOpaquePath) = true := by
                  cases hp : b.path with
                  | «opaque» _ =>
                    have hpv := hb.path_valid; rw [hp] at hpv
                    have : b.isSpecial = true := by simp [URLRecord.isSpecial, hbs, isSpecialScheme]
                    rw [this] at hpv; simp at hpv
                  | segments _ => simp [uf3, uf2, URLRecord.shortenPath, URLRecord.hasOpaquePath, URLPath.isOpaque, hp]
                refine ⟨hf3, ?_, hhk3, hop3, by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
                rw [hsch3]; exact isValidLowerScheme_file
              · simp only [hw, Bool.false_eq_true, ↓reduceIte]
                refine ⟨⟨hu2_inv.username_ascii, hu2_inv.password_ascii, hu2_inv.host_valid,
                  hu2_inv.port_valid, (fun _ hm => by simp at hm), (fun _ hq' => by simp at hq'),
                  hu2_inv.fragment_ascii⟩, isValidLowerScheme_file,
                  by simpa [HostKindValid] using hbh,
                  by simp [URLRecord.hasOpaquePath, URLPath.isOpaque],
                  by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
            · simp only [hs, Bool.false_eq_true, ↓reduceIte]
              constructor
              · intro hlt; exfalso
                rcases List.getElem?_eq_none_iff.mp (by cases hx : cs[st.ptr]? with | none => rfl | some _ => simp [hx] at hs) with hge
                omega
              · intro _; exact hu2_inv
      · simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        dsimp only [StateInvariant]
        refine ⟨?_, isValidLowerScheme_file, by simp [HostKindValid],
          by simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath],
          by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
        refine ⟨hf.1, hf.2.1, ?_, ?_, ?_, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
        · intro hx hsome; simp at hsome; subst hsome; trivial
        · intro p hp; simp [hport] at hp
        · simp [hpath]

private theorem stepFileSlash_preserves_invariant
    (cs : List Char) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (st : ParserMachineState)
    (hf : URLFieldsValid st.url) (hsch : st.url.scheme = "file")
    (hhost : st.url.host = some .empty) (hpath : st.url.path = .segments [])
    (hport : st.url.port = none) (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepFileSlash cs[st.ptr]? (cs.drop st.ptr) base st) := by
  unfold stepFileSlash StepInvariantPost
  by_cases h1 : cs[st.ptr]? == some '/' || cs[st.ptr]? == some '\\'
  · simp only [h1, ↓reduceIte]
    have hc_lt : st.ptr < cs.length := by
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hsl | hbs
      · exact (List.getElem?_eq_some_iff.mp (by simpa using hsl)).1
      · exact (List.getElem?_eq_some_iff.mp (by simpa using hbs)).1
    constructor
    · intro _
      dsimp only [StateInvariant]
      exact ⟨hf, hsch, hhost, hpath, hport⟩
    · intro hne; exact absurd hc_lt hne
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases hba : base with
    | none =>
      dsimp only [StateInvariant]
      refine ⟨hf, ?_, ?_,
        by simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath],
        by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
      · rw [hsch]; exact isValidLowerScheme_file
      · simp [HostKindValid, hsch, hhost]
    | some b =>
      dsimp only
      have hb := hbase b hba
      by_cases hbf : b.scheme == "file"
      · simp only [hbf, ↓reduceIte]
        have hbs : b.scheme = "file" := by simpa using hbf
        have hbh : ∃ h, b.host = some h ∧ (match h with | Host.opaque _ => False | _ => True) := by
          simpa [HostKindValid, hbs] using hb.host_kind_valid
        dsimp only [StateInvariant]
        refine ⟨?_, ?_, ?_, ?_, by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
        · refine ⟨hf.1, hf.2.1, hb.host_valid,
            (fun p hp => by simp [hport] at hp), ?_, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
          rw [hpath]
          intro seg hmem
          simp only [List.nil_append] at hmem
          by_cases hwd : !startsWithWindowsDriveLetterChars (cs.drop st.ptr)
          · simp only [hwd, ↓reduceIte] at hmem
            cases hhead : b.pathList.head? with
            | none => rw [hhead] at hmem; simp at hmem
            | some h0 =>
              rw [hhead] at hmem
              by_cases hnw : isNormalizedWindowsDriveLetter h0 = true
              · simp only [hnw, ↓reduceIte, List.mem_singleton] at hmem
                subst hmem
                have h0_mem : seg ∈ b.pathList := by
                  cases hpl : b.pathList with
                  | nil => simp [hpl] at hhead
                  | cons hd tl =>
                    simp only [hpl, List.head?_cons, Option.some.injEq] at hhead
                    subst hhead; simp
                have hpv := hb.path_valid
                cases hp : b.path with
                | «opaque» _ => simp [URLRecord.pathList, URLPath.segmentsList, hp] at h0_mem
                | segments segs =>
                  rw [hp] at hpv; simp only [URLRecord.pathList, URLPath.segmentsList, hp] at h0_mem
                  exact hpv seg h0_mem
              · have hnwf : isNormalizedWindowsDriveLetter h0 = false := Bool.eq_false_iff.mpr hnw
                simp only [hnwf, Bool.false_eq_true, ↓reduceIte, List.mem_nil_iff] at hmem
          · have hwdf : (!startsWithWindowsDriveLetterChars (cs.drop st.ptr)) = false := Bool.eq_false_iff.mpr hwd
            simp only [hwdf, Bool.false_eq_true, ↓reduceIte, List.mem_nil_iff] at hmem
        · rw [hsch]; exact isValidLowerScheme_file
        · simpa [HostKindValid, hsch] using hbh
        · simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath]
      · simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        dsimp only [StateInvariant]
        refine ⟨hf, ?_, by simp [HostKindValid, hsch, hhost],
          by simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath],
          by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
        rw [hsch]; exact isValidLowerScheme_file

private theorem stepFileHost_preserves_invariant
    (u : UTS46) (chk : Bool) (cs : List Char) (base : Option URLRecord)
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true)
    (st : ParserMachineState) (hst : st.state = .fileHost)
    (hf : URLFieldsValid st.url) (hsch : st.url.scheme = "file")
    (hhost : st.url.host = some .empty) (hpath : st.url.path = .segments [])
    (hport : st.url.port = none) :
    StepInvariantPost base cs st.ptr (stepFileHost u chk cs[st.ptr]? st) := by
  unfold stepFileHost StepInvariantPost
  by_cases h1 : cs[st.ptr]? == none || cs[st.ptr]? == some '/' || cs[st.ptr]? == some '\\' ||
      cs[st.ptr]? == some '?' || cs[st.ptr]? == some '#'
  · simp only [h1, ↓reduceIte]
    by_cases hw : isWindowsDriveLetter st.buffer
    · simp only [hw, ↓reduceIte]
      dsimp only [StateInvariant]
      have hwa := isWindowsDriveLetter_ascii hw
      refine ⟨hf, ?_, by simp [HostKindValid, hsch, hhost],
        by simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath], hwa.1, hwa.2⟩
      rw [hsch]; exact isValidLowerScheme_file
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      by_cases hbe : st.buffer == ""
      · simp only [hbe, ↓reduceIte]
        dsimp only [StateInvariant]
        refine ⟨⟨hf.1, hf.2.1, ?_, ?_, ?_, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩,
          ?_, by simp [HostKindValid, hsch],
          by simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath],
          by simpa using hbe⟩
        · intro hx hs; simp at hs; subst hs; trivial
        · intro p hp; simp [hport] at hp
        · simp [hpath]
        · rw [hsch]; exact isValidLowerScheme_file
      · simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        cases hres : hostParserCore u chk st.buffer false with
        | error _ => simp
        | ok pair =>
          rcases pair with ⟨h', errs'⟩
          dsimp only
          have hp := hostParserCore_ok_props hres hToASCIIAscii
          have hk := hostParserCore_kind_special hres
          simp only [IsSpecialHostKind] at hk
          have hfh_props : (match h' with | Host.domain "localhost" => Host.empty | _ => h').IsValidProps := by
            cases h' with
            | domain dom =>
              split
              · trivial
              · exact hp
            | ipv4 _ => exact hp
            | ipv6 _ => exact hp
            | «opaque» _ => exact absurd hk id
            | empty => exact absurd hk id
          have hfh_kind : match (match h' with | Host.domain "localhost" => Host.empty | _ => h') with
              | Host.opaque _ => False | _ => True := by
            cases h' with
            | domain dom =>
              split
              · rename_i _ heq; split at heq <;> cases heq
              · trivial
            | ipv4 _ => trivial
            | ipv6 _ => trivial
            | «opaque» _ => exact absurd hk id
            | empty => exact absurd hk id
          dsimp only [StateInvariant]
          refine ⟨⟨hf.1, hf.2.1, ?_, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩,
            ?_, ?_,
            by simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hpath], rfl⟩
          · intro hx hsome; simp at hsome; subst hsome; exact hfh_props
          · rw [hsch]; exact isValidLowerScheme_file
          · unfold HostKindValid; simp only [hsch, beq_self_eq_true, ↓reduceIte]
            exact ⟨_, rfl, hfh_kind⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases hc : cs[st.ptr]? with
    | none => simp [hc] at h1
    | some ch =>
      constructor
      · intro _
        dsimp only [StateInvariant]
        rw [hst]
        exact ⟨hf, hsch, hhost, hpath, hport⟩
      · intro hne; exact absurd (List.getElem?_eq_some_iff.mp hc).1 hne
private theorem stepPathStart_preserves_invariant
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hf : URLFieldsValid st.url) (hsch : isValidLowerScheme st.url.scheme = true)
    (hhk : HostKindValid st.url) (hop : (!st.url.hasOpaquePath) = true) (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepPathStart cs[st.ptr]? st) := by
  unfold stepPathStart StepInvariantPost
  by_cases hsp : st.url.isSpecial
  · simp only [hsp, ↓reduceIte]
    by_cases h1 : cs[st.ptr]? == some '/' || cs[st.ptr]? == some '\\'
    · simp only [h1, ↓reduceIte]
      have hc_lt : st.ptr < cs.length := by
        simp only [Bool.or_eq_true] at h1
        rcases h1 with hsl | hbs
        · exact (List.getElem?_eq_some_iff.mp (by simpa using hsl)).1
        · exact (List.getElem?_eq_some_iff.mp (by simpa using hbs)).1
      constructor
      · intro _
        dsimp only [StateInvariant]
        exact ⟨hf, hsch, hhk, hop, by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
      · intro hne; exact absurd hc_lt hne
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      dsimp only [StateInvariant]
      exact ⟨hf, hsch, hhk, hop, by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
    have hnf : st.url.scheme ≠ "file" := by
      intro hfe; have : st.url.isSpecial = true := by simp [URLRecord.isSpecial, hfe, isSpecialScheme]
      rw [this] at hsp; contradiction
    by_cases hq : cs[st.ptr]? == some '?'
    · simp only [hq, ↓reduceIte]
      have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp (by simpa using hq)).1
      have hqi : URLInvariant { st.url with query := some "" } := by
        refine urlInvariant_of_fields hsch
          ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
            fun q hq' => by simp at hq'; subst hq'; exact isAsciiString_empty, hf.2.2.2.2.2.2⟩
          hhk (fun hfe => absurd hfe hnf)
      constructor
      · intro _
        dsimp only [StateInvariant]
        exact ⟨urlFieldsValid_of_invariant hqi, hqi⟩
      · intro hne; exact absurd hc_lt hne
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      by_cases hfr : cs[st.ptr]? == some '#'
      · simp only [hfr, ↓reduceIte]
        have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp (by simpa using hfr)).1
        have hfi : URLInvariant { st.url with fragment := some "" } := by
          refine urlInvariant_of_fields hsch
            ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
              fun f hf' => by simp at hf'; subst hf'; exact isAsciiString_empty⟩
            hhk (fun hfe => absurd hfe hnf)
        constructor
        · intro _
          dsimp only [StateInvariant]
          exact ⟨urlFieldsValid_of_invariant hfi, hfi⟩
        · intro hne; exact absurd hc_lt hne
      · simp only [hfr, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : (cs[st.ptr]?).isSome
        · simp only [hs, ↓reduceIte]
          have hc_lt : st.ptr < cs.length := by
            cases hx : cs[st.ptr]? with
            | none => simp [hx] at hs
            | some _ => exact (List.getElem?_eq_some_iff.mp hx).1
          by_cases hsl : cs[st.ptr]? == some '/'
          · simp only [hsl, ↓reduceIte]
            constructor
            · intro _
              dsimp only [StateInvariant]
              exact ⟨hf, hsch, hhk, hop, by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
            · intro hne; exact absurd hc_lt hne
          · simp only [hsl, Bool.false_eq_true, ↓reduceIte]
            dsimp only [StateInvariant]
            exact ⟨hf, hsch, hhk, hop, by simp [hbuf, isAsciiString_empty], by simp [hbuf]⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro hlt; exfalso
            rcases List.getElem?_eq_none_iff.mp (by cases hx : cs[st.ptr]? with | none => rfl | some _ => simp [hx] at hs) with hge
            omega
          · intro _
            exact urlInvariant_of_fields hsch hf hhk (fun hfe => absurd hfe hnf)

private theorem stepPath_url1_props
    (st : ParserMachineState) (isSlashOrBS : Bool)
    (hf : URLFieldsValid st.url)
    (hop : (!st.url.hasOpaquePath) = true)
    (hbuf_asc : isAsciiString st.buffer = true) (hbuf_ns : '/' ∉ st.buffer.toList) :
    let url1 :=
      if isDoubleDotSegment st.buffer then
        let uShort := st.url.shortenPath
        if !isSlashOrBS then appendPathSegment uShort "" else uShort
      else if isSingleDotSegment st.buffer && !isSlashOrBS then
        appendPathSegment st.url ""
      else if !isSingleDotSegment st.buffer then
        let seg :=
          if st.url.scheme == "file" && st.url.pathList.isEmpty && isWindowsDriveLetter st.buffer then
            normalizeWindowsDriveLetter st.buffer
          else st.buffer
        appendPathSegment st.url seg
      else st.url
    URLFieldsValid url1 ∧ url1.scheme = st.url.scheme ∧ url1.host = st.url.host ∧
      (!url1.hasOpaquePath) = true ∧ ((!isSlashOrBS) = true → ¬ url1.pathList.isEmpty) := by
  dsimp only
  have hurl1_fields : URLFieldsValid
      (if isDoubleDotSegment st.buffer then
        let uShort := st.url.shortenPath
        if !isSlashOrBS then appendPathSegment uShort "" else uShort
      else if isSingleDotSegment st.buffer && !isSlashOrBS then
        appendPathSegment st.url ""
      else if !isSingleDotSegment st.buffer then
        let seg :=
          if st.url.scheme == "file" && st.url.pathList.isEmpty && isWindowsDriveLetter st.buffer then
            normalizeWindowsDriveLetter st.buffer
          else st.buffer
        appendPathSegment st.url seg
      else st.url) := by
    by_cases hdd : isDoubleDotSegment st.buffer
    · simp only [hdd, ↓reduceIte]
      have hs := urlFieldsValid_shortenPath hf
      by_cases hnsb : (!isSlashOrBS) = true
      · simp only [hnsb, ↓reduceIte]
        exact urlFieldsValid_appendPath hs isAsciiString_empty (by simp)
      · have hnsbf : (!isSlashOrBS) = false := Bool.eq_false_iff.mpr hnsb
        simp only [hnsbf, Bool.false_eq_true, ↓reduceIte]
        exact hs
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
      by_cases hsd : isSingleDotSegment st.buffer && !isSlashOrBS
      · simp only [hsd, ↓reduceIte]
        exact urlFieldsValid_appendPath hf isAsciiString_empty (by simp)
      · simp only [hsd, Bool.false_eq_true, ↓reduceIte]
        by_cases hnsd : (!isSingleDotSegment st.buffer) = true
        · simp only [hnsd, ↓reduceIte]
          by_cases hwd : st.url.scheme == "file" && st.url.pathList.isEmpty && isWindowsDriveLetter st.buffer
          · simp only [hwd, ↓reduceIte]
            have hwin := normalizeWindowsDriveLetter_props (by simp only [Bool.and_eq_true] at hwd; exact hwd.2)
            exact urlFieldsValid_appendPath hf hwin.1 hwin.2
          · simp only [hwd, Bool.false_eq_true, ↓reduceIte]
            exact urlFieldsValid_appendPath hf hbuf_asc hbuf_ns
        · have hnsdf : (!isSingleDotSegment st.buffer) = false := Bool.eq_false_iff.mpr hnsd
          simp only [hnsdf, Bool.false_eq_true, ↓reduceIte]
          exact hf
  have hsch_ap : ∀ (u' : URLRecord) (seg : String),
      ((appendPathSegment u' seg).scheme = u'.scheme) ∧
      ((appendPathSegment u' seg).host = u'.host) ∧
      ((!u'.hasOpaquePath) = true → (!(appendPathSegment u' seg).hasOpaquePath) = true) := by
    intro u' seg
    cases hp : u'.path with
    | segments _ => simp [appendPathSegment, URLRecord.hasOpaquePath, URLPath.isOpaque, hp]
    | «opaque» _ => simp [appendPathSegment, URLRecord.hasOpaquePath, URLPath.isOpaque, hp]
  have hsch_sh : ∀ (u' : URLRecord), (!u'.hasOpaquePath) = true →
      u'.shortenPath.scheme = u'.scheme ∧ u'.shortenPath.host = u'.host ∧
      (!u'.shortenPath.hasOpaquePath) = true := by
    intro u' hu'
    cases hp : u'.path with
    | segments _ => simp [URLRecord.shortenPath, URLRecord.hasOpaquePath, URLPath.isOpaque, hp]
    | «opaque» _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp] at hu'
  have hpres : (if isDoubleDotSegment st.buffer then
        let uShort := st.url.shortenPath
        if !isSlashOrBS then appendPathSegment uShort "" else uShort
      else if isSingleDotSegment st.buffer && !isSlashOrBS then
        appendPathSegment st.url ""
      else if !isSingleDotSegment st.buffer then
        let seg :=
          if st.url.scheme == "file" && st.url.pathList.isEmpty && isWindowsDriveLetter st.buffer then
            normalizeWindowsDriveLetter st.buffer
          else st.buffer
        appendPathSegment st.url seg
      else st.url).scheme = st.url.scheme ∧
      (if isDoubleDotSegment st.buffer then
        let uShort := st.url.shortenPath
        if !isSlashOrBS then appendPathSegment uShort "" else uShort
      else if isSingleDotSegment st.buffer && !isSlashOrBS then
        appendPathSegment st.url ""
      else if !isSingleDotSegment st.buffer then
        let seg :=
          if st.url.scheme == "file" && st.url.pathList.isEmpty && isWindowsDriveLetter st.buffer then
            normalizeWindowsDriveLetter st.buffer
          else st.buffer
        appendPathSegment st.url seg
      else st.url).host = st.url.host ∧
      (!(if isDoubleDotSegment st.buffer then
        let uShort := st.url.shortenPath
        if !isSlashOrBS then appendPathSegment uShort "" else uShort
      else if isSingleDotSegment st.buffer && !isSlashOrBS then
        appendPathSegment st.url ""
      else if !isSingleDotSegment st.buffer then
        let seg :=
          if st.url.scheme == "file" && st.url.pathList.isEmpty && isWindowsDriveLetter st.buffer then
            normalizeWindowsDriveLetter st.buffer
          else st.buffer
        appendPathSegment st.url seg
      else st.url).hasOpaquePath) = true := by
    by_cases hdd : isDoubleDotSegment st.buffer
    · simp only [hdd, ↓reduceIte]
      obtain ⟨hs1, hh1, ho1⟩ := hsch_sh st.url hop
      by_cases hnsb : (!isSlashOrBS) = true
      · simp only [hnsb, ↓reduceIte]
        have hap := hsch_ap st.url.shortenPath ""
        exact ⟨hap.1.trans hs1, hap.2.1.trans hh1, hap.2.2 ho1⟩
      · have hnsbf : (!isSlashOrBS) = false := Bool.eq_false_iff.mpr hnsb
        simp only [hnsbf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hs1, hh1, ho1⟩
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
      by_cases hsd : isSingleDotSegment st.buffer && !isSlashOrBS
      · simp only [hsd, ↓reduceIte]
        have hap := hsch_ap st.url ""
        exact ⟨hap.1, hap.2.1, hap.2.2 hop⟩
      · simp only [hsd, Bool.false_eq_true, ↓reduceIte]
        by_cases hnsd : (!isSingleDotSegment st.buffer) = true
        · simp only [hnsd, ↓reduceIte]
          have hap := hsch_ap st.url
            (if st.url.scheme == "file" && st.url.pathList.isEmpty && isWindowsDriveLetter st.buffer then
              normalizeWindowsDriveLetter st.buffer
            else st.buffer)
          exact ⟨hap.1, hap.2.1, hap.2.2 hop⟩
        · have hnsdf : (!isSingleDotSegment st.buffer) = false := Bool.eq_false_iff.mpr hnsd
          simp only [hnsdf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, trivial, hop⟩
  have hne : (!isSlashOrBS) = true → ¬ (if isDoubleDotSegment st.buffer then
        let uShort := st.url.shortenPath
        if !isSlashOrBS then appendPathSegment uShort "" else uShort
      else if isSingleDotSegment st.buffer && !isSlashOrBS then
        appendPathSegment st.url ""
      else if !isSingleDotSegment st.buffer then
        let seg :=
          if st.url.scheme == "file" && st.url.pathList.isEmpty && isWindowsDriveLetter st.buffer then
            normalizeWindowsDriveLetter st.buffer
          else st.buffer
        appendPathSegment st.url seg
      else st.url).pathList.isEmpty := by
    intro hnsb
    have hap_ne : ∀ (u' : URLRecord) (seg : String), (!u'.hasOpaquePath) = true →
        ¬ (appendPathSegment u' seg).pathList.isEmpty := by
      intro u' seg hu'
      cases hp : u'.path with
      | «opaque» _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp] at hu'
      | segments segs =>
        simp [appendPathSegment, hp, URLRecord.pathList, URLPath.segmentsList]
    by_cases hdd : isDoubleDotSegment st.buffer
    · simp only [hdd, hnsb, ↓reduceIte]
      apply hap_ne
      cases hp : st.url.path with
      | segments _ => simp [URLRecord.shortenPath, URLRecord.hasOpaquePath, URLPath.isOpaque, hp]
      | «opaque» _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp] at hop
    · simp only [hdd, Bool.false_eq_true, ↓reduceIte]
      by_cases hsd : isSingleDotSegment st.buffer = true
      · have hsd' : (isSingleDotSegment st.buffer && !isSlashOrBS) = true := by
          simp only [Bool.and_eq_true]; exact ⟨hsd, hnsb⟩
        simp only [hsd', ↓reduceIte]
        exact hap_ne st.url "" hop
      · have hsdf : isSingleDotSegment st.buffer = false := Bool.eq_false_iff.mpr hsd
        simp only [hsdf, Bool.false_eq_true, Bool.false_and, Bool.not_false, ↓reduceIte]
        exact hap_ne st.url _ hop
  exact ⟨hurl1_fields, hpres.1, hpres.2.1, hpres.2.2, hne⟩

private theorem stepPath_preserves_invariant
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hst : st.state = .path)
    (hf : URLFieldsValid st.url) (hsch : isValidLowerScheme st.url.scheme = true)
    (hhk : HostKindValid st.url) (hop : (!st.url.hasOpaquePath) = true)
    (hbuf_asc : isAsciiString st.buffer = true) (hbuf_ns : '/' ∉ st.buffer.toList) :
    StepInvariantPost base cs st.ptr (stepPath cs[st.ptr]? (cs.drop (st.ptr + 1)) st) := by
  unfold stepPath StepInvariantPost
  by_cases h1 : cs[st.ptr]? == none || cs[st.ptr]? == some '/' ||
      (st.url.isSpecial && cs[st.ptr]? == some '\\') || cs[st.ptr]? == some '?' || cs[st.ptr]? == some '#'
  · simp only [h1, ↓reduceIte]
    have hprops := stepPath_url1_props st (cs[st.ptr]? == some '/' || (st.url.isSpecial && cs[st.ptr]? == some '\\'))
      hf hop hbuf_asc hbuf_ns
    dsimp only at hprops
    generalize hurl1_eq : (if isDoubleDotSegment st.buffer then
        if !(cs[st.ptr]? == some '/' || st.url.isSpecial && cs[st.ptr]? == some '\\') then
          appendPathSegment st.url.shortenPath ""
        else st.url.shortenPath
      else if isSingleDotSegment st.buffer && !(cs[st.ptr]? == some '/' || st.url.isSpecial && cs[st.ptr]? == some '\\') then
        appendPathSegment st.url ""
      else if !isSingleDotSegment st.buffer then
        appendPathSegment st.url
          (if st.url.scheme == "file" && st.url.pathList.isEmpty && isWindowsDriveLetter st.buffer then
            normalizeWindowsDriveLetter st.buffer
          else st.buffer)
      else st.url) = uRes at hprops ⊢
    rcases hprops with ⟨hurl1_fields, hurl1_sch_eq, hurl1_host_eq, hurl1_nop, hurl1_nonempty⟩
    have hurl1_hk : HostKindValid uRes := hostKindValid_congr hurl1_sch_eq hurl1_host_eq hhk
    have hurl1_sch : isValidLowerScheme uRes.scheme = true := by rw [hurl1_sch_eq]; exact hsch
    by_cases hq : cs[st.ptr]? == some '?'
    · simp only [hq, ↓reduceIte]
      have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp (by simpa using hq)).1
      have hnsb : (!(cs[st.ptr]? == some '/' || st.url.isSpecial && cs[st.ptr]? == some '\\')) = true := by
        have hq' : cs[st.ptr]? = some '?' := by simpa using hq
        simp [hq']
      have hui : URLInvariant { uRes with query := some "" } := by
        refine urlInvariant_of_fields hurl1_sch
          ⟨hurl1_fields.1, hurl1_fields.2.1, hurl1_fields.2.2.1, hurl1_fields.2.2.2.1,
            hurl1_fields.2.2.2.2.1,
            (fun q hq' => by simp at hq'; subst hq'; exact isAsciiString_empty),
            hurl1_fields.2.2.2.2.2.2⟩
          (hostKindValid_congr rfl rfl hurl1_hk)
          (fun _ => hurl1_nonempty hnsb)
      constructor
      · intro _
        dsimp only [StateInvariant]
        exact ⟨urlFieldsValid_of_invariant hui, hui⟩
      · intro hne; exact absurd hc_lt hne
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      by_cases hfr : cs[st.ptr]? == some '#'
      · simp only [hfr, ↓reduceIte]
        have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp (by simpa using hfr)).1
        have hnsb : (!(cs[st.ptr]? == some '/' || st.url.isSpecial && cs[st.ptr]? == some '\\')) = true := by
          have hf' : cs[st.ptr]? = some '#' := by simpa using hfr
          simp [hf']
        have hui : URLInvariant { uRes with fragment := some "" } := by
          refine urlInvariant_of_fields hurl1_sch
            ⟨hurl1_fields.1, hurl1_fields.2.1, hurl1_fields.2.2.1, hurl1_fields.2.2.2.1,
              hurl1_fields.2.2.2.2.1, hurl1_fields.2.2.2.2.2.1,
              (fun f hf' => by simp at hf'; subst hf'; exact isAsciiString_empty)⟩
            (hostKindValid_congr rfl rfl hurl1_hk)
            (fun _ => hurl1_nonempty hnsb)
        constructor
        · intro _
          dsimp only [StateInvariant]
          exact ⟨urlFieldsValid_of_invariant hui, hui⟩
        · intro hne; exact absurd hc_lt hne
      · simp only [hfr, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro _
          dsimp only [StateInvariant]
          rw [hst]
          exact ⟨hurl1_fields, hurl1_sch, hurl1_hk, hurl1_nop, isAsciiString_empty, by simp⟩
        · intro heof
          have hcn : cs[st.ptr]? = none := List.getElem?_eq_none (by omega)
          have hnsb : (!(cs[st.ptr]? == some '/' || st.url.isSpecial && cs[st.ptr]? == some '\\')) = true := by
            simp [hcn]
          exact urlInvariant_of_fields hurl1_sch hurl1_fields hurl1_hk
            (fun _ => hurl1_nonempty hnsb)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases hc : cs[st.ptr]? with
    | none => simp [hc] at h1
    | some ch =>
      have hc_ns : ch ≠ '/' := by
        intro h0; subst h0; simp [hc] at h1
      have henc_asc : isAsciiString (utf8PercentEncodeChar ch inPathEncodeSet) = true := by
        simp only [isAsciiString, utf8PercentEncodeChar, String.toList_ofList]
        exact percentEncodeBytes_isAscii (fun _ hb => inPathEncodeSet_gt_7E hb) (String.utf8EncodeChar ch)
      have henc_ns : '/' ∉ (utf8PercentEncodeChar ch inPathEncodeSet).toList :=
        utf8PercentEncodeChar_no_slash hc_ns inPathEncodeSet
      constructor
      · intro _
        dsimp only [StateInvariant]
        rw [hst]
        refine ⟨hf, hsch, hhk, hop, isAsciiString_append hbuf_asc henc_asc, ?_⟩
        rw [String.toList_append]
        intro hm
        rcases List.mem_append.mp hm with h_left | h_right
        · exact hbuf_ns h_left
        · exact henc_ns h_right
      · intro hne; exact absurd (List.getElem?_eq_some_iff.mp hc).1 hne

private theorem stepOpaquePath_preserves_invariant
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hst : st.state = .opaquePath)
    (hf : URLFieldsValid st.url) (hsch : isValidLowerScheme st.url.scheme = true)
    (hnsp : st.url.isSpecial = false) (hhk : HostKindValid st.url)
    (hop : st.url.hasOpaquePath = true) (hbuf : st.buffer = "") :
    StepInvariantPost base cs st.ptr (stepOpaquePath cs[st.ptr]? (cs.drop (st.ptr + 1)) st) := by
  have hnf : st.url.scheme ≠ "file" := by
    intro hfe; have : st.url.isSpecial = true := by simp [URLRecord.isSpecial, hfe, isSpecialScheme]
    rw [this] at hnsp; contradiction
  unfold stepOpaquePath StepInvariantPost
  by_cases hq : cs[st.ptr]? == some '?'
  · simp only [hq, ↓reduceIte]
    have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp (by simpa using hq)).1
    have hui : URLInvariant { st.url with query := some "" } := by
      refine urlInvariant_of_fields hsch
        ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
          fun q hq' => by simp at hq'; subst hq'; exact isAsciiString_empty, hf.2.2.2.2.2.2⟩
        hhk (fun hfe => absurd hfe hnf)
    constructor
    · intro _
      dsimp only [StateInvariant]
      exact ⟨urlFieldsValid_of_invariant hui, hui⟩
    · intro hne; exact absurd hc_lt hne
  · simp only [hq, Bool.false_eq_true, ↓reduceIte]
    by_cases hfr : cs[st.ptr]? == some '#'
    · simp only [hfr, ↓reduceIte]
      have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp (by simpa using hfr)).1
      have hui : URLInvariant { st.url with fragment := some "" } := by
        refine urlInvariant_of_fields hsch
          ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
            fun f hf' => by simp at hf'; subst hf'; exact isAsciiString_empty⟩
          hhk (fun hfe => absurd hfe hnf)
      constructor
      · intro _
        dsimp only [StateInvariant]
        exact ⟨urlFieldsValid_of_invariant hui, hui⟩
      · intro hne; exact absurd hc_lt hne
    · simp only [hfr, Bool.false_eq_true, ↓reduceIte]
      have hop_append : ∀ add, isAsciiString add = true →
          URLFieldsValid (appendOpaquePath st.url add) ∧
          (appendOpaquePath st.url add).scheme = st.url.scheme ∧
          (appendOpaquePath st.url add).host = st.url.host ∧
          (appendOpaquePath st.url add).hasOpaquePath = true := by
        intro add hadd
        cases hp : st.url.path with
        | segments _ => simp [URLRecord.hasOpaquePath, URLPath.isOpaque, hp] at hop
        | «opaque» p =>
          have hpv := hf.2.2.2.2.1
          rw [hp] at hpv
          dsimp only [appendOpaquePath]
          rw [hp]
          refine ⟨⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩, rfl, rfl, ?_⟩
          · exact ⟨hpv.1, isAsciiString_append hpv.2 hadd⟩
          · simp [URLRecord.hasOpaquePath, URLPath.isOpaque]
      have hsch_all : ∀ add, (appendOpaquePath st.url add).scheme = st.url.scheme := fun _ => by
        cases hp : st.url.path <;> simp [appendOpaquePath, hp]
      have hhost_all : ∀ add, (appendOpaquePath st.url add).host = st.url.host := fun _ => by
        cases hp : st.url.path <;> simp [appendOpaquePath, hp]
      have hnsp0 : isSpecialScheme st.url.scheme = false := by
        simpa only [URLRecord.isSpecial] using hnsp
      by_cases hsp : cs[st.ptr]? == some ' '
      · simp only [hsp, ↓reduceIte]
        have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp (by simpa using hsp)).1
        have hadd : isAsciiString (match (cs.drop (st.ptr + 1)).head? with
            | some '?' => "%20" | some '#' => "%20" | _ => " ") = true := by
          cases (cs.drop (st.ptr + 1)).head? with
          | none => exact isAsciiString_space
          | some c' => by_cases c' = '?' <;> by_cases c' = '#' <;> simp [*, isAsciiString_pct20, isAsciiString_space]
        obtain ⟨hf', _, _, hop'⟩ := hop_append _ hadd
        constructor
        · intro _
          dsimp only [StateInvariant]
          rw [hst]
          exact ⟨hf', (by rw [hsch_all]; exact hsch),
            (by rw [URLRecord.isSpecial, hsch_all]; exact hnsp0),
            hostKindValid_congr (hsch_all _) (hhost_all _) hhk, hop', hbuf⟩
        · intro hne; exact absurd hc_lt hne
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        cases hc : cs[st.ptr]? with
        | none =>
          constructor
          · intro hlt; exfalso
            rcases List.getElem?_eq_none_iff.mp hc with hge; omega
          · intro _
            exact urlInvariant_of_fields hsch hf hhk (fun hfe => absurd hfe hnf)
        | some ch =>
          have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp hc).1
          have henc : isAsciiString (utf8PercentEncodeChar ch inC0ControlEncodeSet) = true := by
            simp only [isAsciiString, utf8PercentEncodeChar, String.toList_ofList]
            exact percentEncodeBytes_isAscii (fun _ hb => inC0ControlEncodeSet_gt_7E hb) (String.utf8EncodeChar ch)
          obtain ⟨hf', _, _, hop'⟩ := hop_append _ henc
          constructor
          · intro _
            dsimp only [StateInvariant]
            rw [hst]
            exact ⟨hf', (by rw [hsch_all]; exact hsch),
              (by rw [URLRecord.isSpecial, hsch_all]; exact hnsp0),
              hostKindValid_congr (hsch_all _) (hhost_all _) hhk, hop', hbuf⟩
          · intro hne; exact absurd hc_lt hne

private theorem stepQuery_preserves_invariant
    (q : QueryEncoder) (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hst : st.state = .query)
    (hf : URLFieldsValid st.url) (hui : URLInvariant st.url) :
    StepInvariantPost base cs st.ptr (stepQuery q cs[st.ptr]? (cs.drop (st.ptr + 1)) st) := by
  unfold stepQuery StepInvariantPost
  by_cases h1 : cs[st.ptr]? == some '#' || cs[st.ptr]? == none
  · simp only [h1, ↓reduceIte]
    let url1 := appendQuery st.url (q.encodeQuery st.url.isSpecial st.buffer)
    have hui1 : URLInvariant url1 := by
      refine { hui with query_ascii := fun qs hq => ?_ }
      simp only [url1, appendQuery, Option.some.injEq] at hq
      subst hq
      apply isAsciiString_append
      · cases hqs : st.url.query with
        | none => exact isAsciiString_empty
        | some q0 => simpa using hui.query_ascii q0 hqs
      · exact q.encode_ascii st.url.isSpecial st.buffer
    by_cases hfr : cs[st.ptr]? == some '#'
    · simp only [hfr, ↓reduceIte]
      have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp (by simpa using hfr)).1
      have hui2 : URLInvariant { url1 with fragment := some "" } :=
        { hui1 with fragment_ascii := fun f hf' => by simp at hf'; subst hf'; exact isAsciiString_empty }
      constructor
      · intro _
        dsimp only [StateInvariant]
        exact ⟨urlFieldsValid_of_invariant hui2, hui2⟩
      · intro hne; exact absurd hc_lt hne
    · simp only [hfr, Bool.false_eq_true, ↓reduceIte]
      have hcn : cs[st.ptr]? = none := by
        cases hq : cs[st.ptr]? with
        | none => rfl
        | some c' =>
          exfalso
          have hf' : (some c' == some '#') = false := by simpa [hq] using hfr
          simp [hq, hf'] at h1
      constructor
      · intro hlt; exfalso; rcases List.getElem?_eq_none_iff.mp hcn with hge; omega
      · intro _; exact hui1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases hc : cs[st.ptr]? with
    | none => simp [hc] at h1
    | some _ =>
      constructor
      · intro _
        dsimp only [StateInvariant]
        rw [hst]
        exact ⟨hf, hui⟩
      · intro hne; exact absurd (List.getElem?_eq_some_iff.mp hc).1 hne

private theorem stepFragment_preserves_invariant
    (cs : List Char) (base : Option URLRecord) (st : ParserMachineState)
    (hst : st.state = .fragment) (hui : URLInvariant st.url) :
    StepInvariantPost base cs st.ptr (stepFragment cs[st.ptr]? (cs.drop (st.ptr + 1)) st) := by
  unfold stepFragment StepInvariantPost
  cases hc : cs[st.ptr]? with
  | none =>
    constructor
    · intro hlt; exfalso; rcases List.getElem?_eq_none_iff.mp hc with hge; omega
    · intro _; exact hui
  | some ch =>
    have hc_lt : st.ptr < cs.length := (List.getElem?_eq_some_iff.mp hc).1
    have hui' : URLInvariant (appendFragment st.url (utf8PercentEncodeChar ch inFragmentEncodeSet)) := by
      refine { hui with fragment_ascii := fun f hf' => ?_ }
      simp only [appendFragment, Option.some.injEq] at hf'
      subst hf'
      apply isAsciiString_append
      · cases hfs : st.url.fragment with
        | none => exact isAsciiString_empty
        | some f0 => simpa using hui.fragment_ascii f0 hfs
      · simp only [isAsciiString, utf8PercentEncodeChar, String.toList_ofList]
        exact percentEncodeBytes_isAscii (fun _ hb => inFragmentEncodeSet_gt_7E hb) (String.utf8EncodeChar ch)
    constructor
    · intro _
      dsimp only [StateInvariant]
      rw [hst]
      exact ⟨urlFieldsValid_of_invariant hui', hui'⟩
    · intro hne; exact absurd hc_lt hne

private theorem parserStep_preserves_invariant
    (u : UTS46) (q : QueryEncoder) (chk : Bool) (cs : List Char) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true)
    (st : ParserMachineState) (hinv : StateInvariant base st) :
    StepInvariantPost base cs st.ptr (parserStep u q chk cs base st) := by
  unfold parserStep
  cases hst : st.state <;>
    (dsimp only [StateInvariant] at hinv; rw [hst] at hinv)
  · rcases hinv with ⟨hf, hurl, hbuf⟩
    exact stepSchemeStart_preserves_invariant cs base st hf hurl hbuf
  · rcases hinv with ⟨hf, hurl, hbuf⟩
    exact stepScheme_preserves_invariant cs base st hst hf hurl hbuf
  · rcases hinv with ⟨hf, hurl, hbuf⟩
    exact stepNoScheme_preserves_invariant cs base hbase st hf hurl hbuf
  · rcases hinv with ⟨hf, hsch, hsp, hnf, hbase', hhost, hpath, hport, hbuf⟩
    exact stepSpecialRelativeOrAuthority_preserves_invariant cs base hbase st hf hsch hsp hnf hbase' hhost hpath hport hbuf
  · rcases hinv with ⟨hf, hsch, hnsp, hhost, hpath, hport, hbuf⟩
    exact stepPathOrAuthority_preserves_invariant cs base st hf hsch hnsp hhost hpath hport hbuf
  · rcases hinv with ⟨hf, hbase', _, hhost, hpath, hport, hbuf⟩
    exact stepRelative_preserves_invariant cs base hbase st hf hbase' hhost hpath hport hbuf
  · rcases hinv with ⟨hf, hbase', hbsch, hhost, hpath, hport, hbuf⟩
    exact stepRelativeSlash_preserves_invariant cs base hbase st hf hbase' hbsch hhost hpath hport hbuf
  · rcases hinv with ⟨hf, hsch, hsp, hnf, hhost, hpath, hport, hbuf⟩
    exact stepSpecialAuthoritySlashes_preserves_invariant cs base st hf hsch hsp hnf hhost hpath hport hbuf
  · rcases hinv with ⟨hf, hsch, hsp, hnf, hhost, hpath, hport, hbuf⟩
    exact stepSpecialAuthorityIgnoreSlashes_preserves_invariant cs base st hst hf hsch hsp hnf hhost hpath hport hbuf
  · rcases hinv with ⟨hf, hsch, hnf, hhost, hpath, hport⟩
    exact stepAuthority_preserves_invariant cs base st hst hf hsch hnf hhost hpath hport
  · rcases hinv with ⟨hf, hsch, hnf, hhost, hpath, hport⟩
    exact stepHost_preserves_invariant u chk cs base hToASCIIAscii st (Or.inl hst) hf hsch hnf hhost hpath hport
  · rcases hinv with ⟨hf, hsch, hnf, hhost, hpath, hport⟩
    exact stepHost_preserves_invariant u chk cs base hToASCIIAscii st (Or.inr hst) hf hsch hnf hhost hpath hport
  · rcases hinv with ⟨hf, hsch, hnf, hhk, hport, hpath, hbuf⟩
    exact stepPort_preserves_invariant cs base st hst hf hsch hnf hhk hport hpath hbuf
  · rcases hinv with ⟨hf, _, hpath, hport, _, hfrag, huser, hpass, hbuf⟩
    exact stepFile_preserves_invariant cs base hbase st hf hpath hport hfrag huser hpass hbuf
  · rcases hinv with ⟨hf, hsch, hhost, hpath, hport, hbuf⟩
    exact stepFileSlash_preserves_invariant cs base hbase st hf hsch hhost hpath hport hbuf
  · rcases hinv with ⟨hf, hsch, hhost, hpath, hport⟩
    exact stepFileHost_preserves_invariant u chk cs base hToASCIIAscii st hst hf hsch hhost hpath hport
  · rcases hinv with ⟨hf, hsch, hhk, hop, hbuf⟩
    exact stepPathStart_preserves_invariant cs base st hf hsch hhk hop hbuf
  · rcases hinv with ⟨hf, hsch, hhk, hop, hbuf_asc, hbuf_ns⟩
    exact stepPath_preserves_invariant cs base st hst hf hsch hhk hop hbuf_asc hbuf_ns
  · rcases hinv with ⟨hf, hsch, hnsp, hhk, hop, hbuf⟩
    exact stepOpaquePath_preserves_invariant cs base st hst hf hsch hnsp hhk hop hbuf
  · rcases hinv with ⟨hf, hui⟩
    exact stepQuery_preserves_invariant q cs base st hst hf hui
  · rcases hinv with ⟨_, hui⟩
    exact stepFragment_preserves_invariant cs base st hst hui

/-! ## Loop and Parser Invariant Preservation Theorems -/

private theorem parserLoop_preserves_invariants_aux
    (u : UTS46) (q : QueryEncoder) (chk : Bool) (cs : List Char) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true) :
    ∀ (r rem : Nat) (st : ParserMachineState) (res : URLRecord) (errs : List ValidationError),
      st.state.rank = r → cs.length + 1 - st.ptr = rem →
      StateInvariant base st →
      parserLoop u q chk cs base st = .ok (res, errs) →
      URLInvariant res := by
  intro r
  refine Nat.strongRecOn r (fun r ihR rem => ?_)
  refine Nat.strongRecOn rem (fun rem ihRem st res errs hr hrem hinv hloop => ?_)
  have hpres := parserStep_preserves_invariant u q chk cs base hbase hToASCIIAscii st hinv
  have hprog := parserStep_rank_progress u q chk cs base st
  rcases hstep : parserStep u q chk cs base st with ⟨st', act⟩
  rw [hstep] at hpres hprog
  dsimp only [StepRankOK, StepInvariantPost] at hpres hprog
  cases act with
  | fail =>
    rw [parserLoop_fail hstep] at hloop
    contradiction
  | stop failed =>
    cases failed
    · rw [parserLoop_stop_false hstep] at hloop
      simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
      rcases hloop with ⟨rfl, _⟩
      exact hpres
    · rw [parserLoop_stop_true hstep] at hloop
      contradiction
  | advance =>
    by_cases hlt : st.ptr < cs.length
    · rw [parserLoop_advance_lt hstep hlt] at hloop
      have hinv' := hpres.1 hlt
      by_cases hltR : st'.state.rank < r
      · exact ihR st'.state.rank hltR (cs.length + 1 - (st.ptr + 1)) { st' with ptr := st.ptr + 1 }
          res errs rfl rfl hinv' hloop
      · have heqR : ({ st' with ptr := st.ptr + 1 } : ParserMachineState).state.rank = r := by
          change st'.state.rank = r
          omega
        exact ihRem (cs.length + 1 - (st.ptr + 1)) (by omega) { st' with ptr := st.ptr + 1 }
          res errs heqR rfl hinv' hloop
    · rw [parserLoop_advance_eof hstep hlt] at hloop
      simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
      rcases hloop with ⟨rfl, _⟩
      exact hpres.2 hlt
  | reconsume =>
    rw [parserLoop_reconsume hstep] at hloop
    exact ihR st'.state.rank (by omega) (cs.length + 1 - st.ptr) { st' with ptr := st.ptr }
      res errs rfl rfl hpres hloop
  | skipOne =>
    by_cases hlt : st.ptr + 1 < cs.length
    · rw [parserLoop_skipOne_lt hstep hlt] at hloop
      exact ihR st'.state.rank (by omega) (cs.length + 1 - (st.ptr + 2)) { st' with ptr := st.ptr + 2 }
        res errs rfl rfl (hpres.1 hlt) hloop
    · rw [parserLoop_skipOne_eof hstep hlt] at hloop
      simp only [Except.ok.injEq, Prod.mk.injEq] at hloop
      rcases hloop with ⟨rfl, _⟩
      exact hpres.2 hlt
  | rewind n =>
    rw [parserLoop_rewind hstep] at hloop
    exact ihR st'.state.rank (by omega) (cs.length + 1 - (st.ptr - n)) { st' with ptr := st.ptr - n }
      res errs rfl rfl hpres hloop
  | resetToStart =>
    rw [parserLoop_resetToStart hstep] at hloop
    exact ihR st'.state.rank (by omega) (cs.length + 1 - 0) { st' with ptr := 0 }
      res errs rfl rfl hpres hloop

/-- Every non-failing execution of `basicURLParserCore` from a valid `base` satisfies `URLInvariant`,
    even when validation errors occur (`errs ≠ []`). -/
theorem basicURLParserCore_preserves_invariants
    (u : UTS46) (q : QueryEncoder) (chk : Bool)
    (rawInput : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true)
    {res : URLRecord} {errs : List ValidationError}
    (h : basicURLParserCore u q chk rawInput base = .ok (res, errs)) :
    URLInvariant res := by
  unfold basicURLParserCore at h
  dsimp only at h
  have hinit : StateInvariant base { state := .schemeStart, ptr := 0, errs := (preprocessURLInput rawInput).2 } :=
    ⟨urlFieldsValid_init, rfl, rfl⟩
  exact parserLoop_preserves_invariants_aux u q chk (preprocessURLInput rawInput).1 base hbase
    hToASCIIAscii 19 _ { state := .schemeStart, ptr := 0, errs := (preprocessURLInput rawInput).2 }
    res errs rfl rfl hinit h

/-- Patched parser invariant preservation. -/
theorem basicURLParser_preserves_invariants
    (u : UTS46) (q : QueryEncoder)
    (rawInput : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true)
    {res : URLRecord} {errs : List ValidationError}
    (h : basicURLParser_patched u q rawInput base = .ok (res, errs)) :
    URLInvariant res :=
  basicURLParserCore_preserves_invariants u q true rawInput base hbase hToASCIIAscii h

/-- Unmodified parser invariant preservation. -/
theorem basicURLParser_unmodified_preserves_invariants
    (u : UTS46) (q : QueryEncoder)
    (rawInput : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true)
    {res : URLRecord} {errs : List ValidationError}
    (h : basicURLParser_unmodified u q rawInput base = .ok (res, errs)) :
    URLInvariant res :=
  basicURLParserCore_preserves_invariants u q false rawInput base hbase hToASCIIAscii h

/-- Full parser without `url`/`state override` preserves `URLInvariant`. -/
theorem basicURLParserFull_preserves_invariants
    (u : UTS46) (q : QueryEncoder) (chk : Bool)
    (rawInput : String) (base : Option URLRecord)
    (hbase : ∀ b, base = some b → URLInvariant b)
    (hToASCIIAscii : ∀ s t, u.toASCII s false = some t → isAsciiString t = true)
    {res : URLRecord} {errs : List ValidationError}
    (h : basicURLParserFull u q chk rawInput base none none = (res, errs, false)) :
    URLInvariant res := by
  have hno := basicURLParserFull_no_override u q chk rawInput base
  rw [h] at hno
  exact basicURLParserCore_preserves_invariants u q chk rawInput base hbase hToASCIIAscii hno.symm

end URL
