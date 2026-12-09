module

public import URL.Proofs.SpecBridge

/-!
# Evaluation Semantics and Step Helpers for `URL.Generated` Grammars

Provides:
1. Evaluation functions for the generated writing grammars in `URL.Generated`
   (`ValidIPv4Derivation.eval`, `ValidIPv6Derivation.eval`, `evalHostGrammar`,
   `evalOpaqueHostGrammar`, `ValidURLPort.eval`, `evalURLGrammar`).
2. Clean algebraic helpers (`shortenPathModel`, `foldUserinfoBuffer`, `parsePortBuffer`,
   `applyPathSegment`, `encodeOpaquePathChars`, `encodeQueryForSchemeRaw`) matching the
   generated state-machine steps.
-/

namespace URL.Proofs

open URL

@[expose] public section

/-! ## ASCII & Non-Emptiness Helpers for Proof Models -/

/-- The literal `"file"` as an `Infra.ASCIIString`. -/
def asciiFile : Infra.ASCIIString := ⟨"file", by decide⟩

@[simp] theorem asciiFile_val : asciiFile.val = "file" := rfl

/-- Total proof-model coercion into `Infra.ASCIIString`, falling back to `empty` on non-ASCII inputs
    (unreachable on all valid parser/grammar buffers). -/
def toASCIIStringOrEmpty (s : String) : Infra.ASCIIString :=
  if h : isASCIIString s = true then ⟨s, h⟩ else Infra.ASCIIString.empty

@[simp] theorem toASCIIStringOrEmpty_of_isASCII {s : String} (h : isASCIIString s = true) :
    toASCIIStringOrEmpty s = ⟨s, h⟩ := by
  simp [toASCIIStringOrEmpty, h]

@[simp] theorem toASCIIStringOrEmpty_val_of_isASCII {s : String} (h : isASCIIString s = true) :
    (toASCIIStringOrEmpty s).val = s := by
  simp [toASCIIStringOrEmpty, h]

/-- Total proof-model mirror of `URLRecord.shortenPath` (bridged via `shortenPath_eq_model`). -/
def shortenPathModel (url : URLRecord) : URLRecord :=
  match url.path with
  | .opaque _ => url
  | .list path =>
      if url.scheme.val == "file" && path.length == 1 &&
          isNormalizedWindowsDriveLetter (path[0]!).val then
        url
      else
        { url with path := .list path.dropLast }

theorem shortenPath_eq_model (url : URLRecord) (h : url.opaquePath = false) :
    url.shortenPath h = shortenPathModel url := by
  unfold URLRecord.shortenPath shortenPathModel
  rcases url with ⟨sch, u, pw, ho, po, path, q, f⟩
  cases path with
  | «opaque» _ => simp [URLRecord.opaquePath] at h
  | list _ => simp only [Infra.listRemove_last_snd]; rfl

private theorem utf8PercentEncodeByte_isASCII_of_superset {set : Char → Bool}
    (hsup : ∀ b : UInt8, b.toNat > 0x7E → set (Char.ofNat b.toNat) = true) (b : UInt8) :
    ∀ c ∈ utf8PercentEncodeByte set b, Infra.isASCIICodePoint c = true := by
  unfold utf8PercentEncodeByte
  split
  · intro c hc
    simp only [percentEncodeByteList, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · decide
    · have h1 := Bikeshed2Lean.upperHexDigitChar_toNat_le (b.toNat / 16) (by have := b.toNat_lt; omega)
      simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
        Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have h2 := Bikeshed2Lean.upperHexDigitChar_toNat_le (b.toNat % 16) (Nat.mod_lt _ (by omega))
      simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
        Bool.and_eq_true, decide_eq_true_eq]
      omega
  · next hnot =>
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    have hlt : b.toNat < 256 := b.toNat_lt
    have hle : b.toNat ≤ 0x7E :=
      Decidable.byContradiction fun hgt => hnot (hsup b (by omega))
    have hvalid : Nat.isValidChar b.toNat := Or.inl (by omega)
    have hto : (Char.ofNat b.toNat).toNat = b.toNat := by
      simp [Char.ofNat, hvalid, Char.toNat, Char.ofNatAux]
    simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true,
      decide_eq_true_eq, hto]
    omega

theorem utf8PercentEncodeList_isASCII_of_superset {set : Char → Bool}
    (hsup : ∀ b : UInt8, b.toNat > 0x7E → set (Char.ofNat b.toNat) = true) (cs : List Char) :
    isASCIIString (String.ofList (utf8PercentEncodeList set cs)) = true := by
  simp only [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
    String.toList_ofList, utf8PercentEncodeList, utf8PercentEncodeBytes,
    List.all_eq_true, List.mem_flatMap]
  intro c ⟨b, _, hc⟩
  exact utf8PercentEncodeByte_isASCII_of_superset hsup b c hc

theorem utf8PercentEncodeCharList_isASCII_of_superset {set : Char → Bool}
    (hsup : ∀ b : UInt8, b.toNat > 0x7E → set (Char.ofNat b.toNat) = true) (ch : Char) :
    isASCIIString (String.ofList (utf8PercentEncodeCharList set ch)) = true := by
  simp only [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
    String.toList_ofList, utf8PercentEncodeCharList, utf8PercentEncodeBytes,
    List.all_eq_true, List.mem_flatMap]
  intro c ⟨b, _, hc⟩
  exact utf8PercentEncodeByte_isASCII_of_superset hsup b c hc

private theorem inC0_gt_7E (b : UInt8) (h : b.toNat > 0x7E) :
    inC0EncodeSet (Char.ofNat b.toNat) = true := by
  have hlt : b.toNat < 256 := b.toNat_lt
  have hvalid : Nat.isValidChar b.toNat := Or.inl (by omega)
  have hto : (Char.ofNat b.toNat).toNat = b.toNat := by
    simp [Char.ofNat, hvalid, Char.toNat, Char.ofNatAux]
  simp only [inC0EncodeSet, Bool.or_eq_true, decide_eq_true_eq, hto]
  exact Or.inr h

theorem utf8PercentEncodeCharList_c0_isASCII (ch : Char) :
    isASCIIString (String.ofList (utf8PercentEncodeCharList inC0EncodeSet ch)) = true :=
  utf8PercentEncodeCharList_isASCII_of_superset inC0_gt_7E ch

theorem utf8PercentEncodeCharList_userinfo_isASCII (ch : Char) :
    isASCIIString (String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet ch)) = true :=
  utf8PercentEncodeCharList_isASCII_of_superset (fun b h => by
    simp [inUserinfoEncodeSet, inPathEncodeSet, inQueryEncodeSet, inC0_gt_7E b h]) ch

theorem utf8PercentEncodeString_fragment_isASCII (s : String) :
    isASCIIString (utf8PercentEncodeString s inFragmentEncodeSet) = true :=
  utf8PercentEncodeList_isASCII_of_superset (fun b h => by
    simp [inFragmentEncodeSet, inC0_gt_7E b h]) s.toList

theorem utf8PercentEncodeList_path_isASCII (cs : List Char) :
    isASCIIString (String.ofList (utf8PercentEncodeList inPathEncodeSet cs)) = true :=
  utf8PercentEncodeList_isASCII_of_superset (fun b h => by
    simp [inPathEncodeSet, inQueryEncodeSet, inC0_gt_7E b h]) cs

theorem utf8PercentEncodeList_ne_nil {set : Char → Bool} {cs : List Char} (hne : cs ≠ []) :
    utf8PercentEncodeList set cs ≠ [] := by
  cases cs with
  | nil => exact False.elim (hne rfl)
  | cons c rest =>
      intro hemp
      simp only [utf8PercentEncodeList, utf8PercentEncodeBytes, utf8EncodeList,
        List.flatMap_cons, List.flatMap_append, List.append_eq_nil_iff] at hemp
      have hbytes := (utf8EncodeCharList_nonempty_and_range c).1
      cases hb : utf8EncodeCharList c with
      | nil => exact hbytes hb
      | cons b bs =>
          rw [hb] at hemp
          simp only [List.flatMap_cons, List.append_eq_nil_iff] at hemp
          unfold utf8PercentEncodeByte at hemp
          split at hemp <;> simp [percentEncodeByteList] at hemp

theorem renderURLUnits_ne_empty_of_ne_nil {us : List URLUnit} (hne : us ≠ []) :
    (renderURLUnits us).toList ≠ [] := by
  cases us with
  | nil => exact False.elim (hne rfl)
  | cons u rest =>
      cases u <;> simp [renderURLUnits, renderURLUnitsList, URLUnit.renderList]

theorem utf8PercentEncodeString_ne_empty_of_toList_ne_nil {s : String} (hne : s.toList ≠ [])
    (set : Char → Bool) : utf8PercentEncodeString s set ≠ "" := by
  intro hemp
  have hl : (utf8PercentEncodeString s set).toList = [] := by rw [hemp]; rfl
  simp only [utf8PercentEncodeString, String.toList_ofList] at hl
  exact utf8PercentEncodeList_ne_nil hne hl

theorem _root_.URL.ValidURLScheme.lower_isASCII (s : ValidURLScheme) : isASCIIString s.lower = true := by
  have hv := s.valid
  unfold ValidURLScheme.lower Infra.asciiLowercase
  simp only [isASCIIString, Infra.isASCIIString, Bikeshed2Lean.StringLike.toChars_string,
    Bikeshed2Lean.StringLike.ofChars_string, String.toList_ofList, List.all_map,
    List.all_eq_true, Function.comp_apply]
  intro c hc
  apply Infra.isASCIICodePoint_asciiLowerChar
  cases hraw : s.raw.toList with
  | nil => simp [isURLSchemeString, hraw] at hv
  | cons c0 rest =>
      rw [hraw] at hc
      simp only [isURLSchemeString, hraw, Bool.and_eq_true, List.all_eq_true] at hv
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hmem
      · exact Infra.isASCIICodePoint_of_isASCIIAlpha c hv.1
      · have hsc := hv.2 c hmem
        simp only [isSchemeContChar, Bool.or_eq_true, beq_iff_eq] at hsc
        rcases hsc with ((hal | rfl) | rfl) | rfl
        · exact Infra.isASCIICodePoint_of_isASCIIAlphanumeric c hal
        · decide
        · decide
        · decide

def _root_.URL.ValidURLScheme.lowerASCII (s : ValidURLScheme) : Infra.ASCIIString :=
  ⟨s.lower, s.lower_isASCII⟩

@[simp] theorem _root_.URL.ValidURLScheme.lowerASCII_val (s : ValidURLScheme) :
    s.lowerASCII.val = s.lower := rfl

/-! ## Host Grammar Evaluation (`#host-writing`) -/

def _root_.URL.ValidIPv4Derivation.eval (d : ValidIPv4Derivation) : UInt32 :=
  UInt32.ofNat (d.p1.val * 16777216 + d.p2.val * 65536 + d.p3.val * 256 + d.p4.val)

def _root_.URL.ValidIPv4Derivation.highPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p1.val * 256 + d.p2.val)

def _root_.URL.ValidIPv4Derivation.lowPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p3.val * 256 + d.p4.val)

def _root_.URL.ValidIPv6PiecesAndIPv4Derivation.vals : ValidIPv6PiecesAndIPv4Derivation → List UInt16
  | .piecesAndIPv4 pre v4 => pre.vals ++ [v4.highPiece, v4.lowPiece]
  | .ipv4Only v4 => [v4.highPiece, v4.lowPiece]

def _root_.URL.IPv6CompressedTail.vals : IPv6CompressedTail → List UInt16
  | .none => []
  | .pieces ps => ps.vals
  | .piecesAndIPv4 pv4 => pv4.vals

def _root_.URL.ValidIPv6Derivation.eval : ValidIPv6Derivation → List UInt16
  | .fullPieces ps _ => ps.vals
  | .fullPiecesAndIPv4 pv4 _ => pv4.vals
  | .compressed pre post _ =>
      let preVals := pre.map (·.vals) |>.getD []
      let preLen := pre.map (·.effectivePieceCount) |>.getD 0
      preVals ++ List.replicate (8 - preLen - post.effectivePieceCount) 0 ++ post.vals

def evalHostGrammar : ValidHostDerivation → Host
  | .domain d => .domain d.ascii
  | .ipv4 v4 => .ipv4 v4.eval
  | .ipv6 v6 => .ipv6 v6.eval

def evalOpaqueHostGrammar : ValidOpaqueHostDerivation → Host
  | .units us nonEmpty _ =>
      .opaque ⟨⟨utf8PercentEncodeString (renderURLUnits us) inC0EncodeSet,
        utf8PercentEncodeString_c0_isASCII (renderURLUnits us)⟩,
        utf8PercentEncodeString_ne_empty_of_toList_ne_nil
          (renderURLUnits_ne_empty_of_ne_nil nonEmpty) inC0EncodeSet⟩
  | .ipv6 v6 => .ipv6 v6.eval

/-! ## Parser Algebraic Helpers Corresponding to Generated Step Bodies -/

/-- Folds the userinfo buffer emitted before `@` in `authority state`. -/
def foldUserinfoBuffer (atSignSeen passwordTokenSeen : Bool)
    (username password : Infra.ASCIIString) (buf : List Char) :
    Bool × Infra.ASCIIString × Infra.ASCIIString :=
  let raw := if atSignSeen then ['%', '4', '0'] ++ buf else buf
  raw.foldl
    (fun (pwdSeen, u, p) cp =>
      if cp == ':' && !pwdSeen then
        (true, u, p)
      else
        let enc : Infra.ASCIIString :=
          ⟨String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp),
           utf8PercentEncodeCharList_userinfo_isASCII cp⟩
        if pwdSeen then (true, u, p ++ enc) else (false, u ++ enc, p))
    (passwordTokenSeen, username, password)

/-- Parses a decimal port buffer in `port state`. -/
def parsePortBuffer (scheme : Infra.ASCIIString) (buf : List Char) :
    Except ValidationError (Option UInt16) :=
  let portVal := parseDecNatList buf
  if portVal ≥ 65536 then
    .error .portOutOfRange
  else
    let p16 := UInt16.ofNat portVal
    if some p16 == defaultPort scheme then
      .ok none
    else
      .ok (some p16)

/-- Applies `path state` segment finalization for delimiter `c`. -/
def applyPathSegment (url : URLRecord) (buf : List Char) (c : Option Char) :
    URLRecord × List ValidationError :=
  let isBackslash := url.isSpecial && c == some '\\'
  let errs := if isBackslash then [.invalidReverseSolidus] else []
  let isSlashOrBackslash := c == some '/' || isBackslash
  let segStr := String.ofList buf
  let url1 :=
    if isDoubleDotSegmentStr segStr then
      let shortened := shortenPathModel url
      if !isSlashOrBackslash then
        { shortened with path := appendPathSegment shortened.path Infra.ASCIIString.empty }
      else
        shortened
    else if isSingleDotSegmentStr segStr && !isSlashOrBackslash then
      { url with path := appendPathSegment url.path Infra.ASCIIString.empty }
    else if !isSingleDotSegmentStr segStr then
      let normalized :=
        if url.scheme.val == "file" && (pathList url).isEmpty && isWindowsDriveLetter segStr then
          normalizeWindowsDriveLetter segStr
        else
          segStr
      { url with path := appendPathSegment url.path (toASCIIStringOrEmpty normalized) }
    else
      url
  (url1, errs)

/-- Encodes an opaque-path slice; `followedByDelim` tracks `?` or `#` after the slice. -/
def encodeOpaquePathChars (followedByDelim : Bool) : List Char → String
  | [] => ""
  | [' '] => if followedByDelim then "%20" else " "
  | [c] => String.ofList (utf8PercentEncodeCharList inC0EncodeSet c)
  | ' ' :: rest => " " ++ encodeOpaquePathChars followedByDelim rest
  | c :: rest =>
      String.ofList (utf8PercentEncodeCharList inC0EncodeSet c) ++
        encodeOpaquePathChars followedByDelim rest

theorem encodeOpaquePathChars_isASCII (followedByDelim : Bool) (cs : List Char) :
    isASCIIString (encodeOpaquePathChars followedByDelim cs) = true := by
  induction cs with
  | nil => simp only [encodeOpaquePathChars]; decide
  | cons c rest ih =>
      cases rest with
      | nil =>
          by_cases hsp : c = ' '
          · subst hsp
            cases followedByDelim <;> (simp only [encodeOpaquePathChars]; decide)
          · simp only [encodeOpaquePathChars]
            exact utf8PercentEncodeCharList_c0_isASCII c
      | cons c2 rest2 =>
          by_cases hsp : c = ' '
          · subst hsp
            simp only [encodeOpaquePathChars, isASCIIString, Infra.isASCIIString_append,
              Bool.and_eq_true]
            exact ⟨by decide, ih⟩
          · simp only [encodeOpaquePathChars, isASCIIString, Infra.isASCIIString_append,
              Bool.and_eq_true]
            exact ⟨utf8PercentEncodeCharList_c0_isASCII c, ih⟩

/-- Query encoding helper directly matching `stepQueryFull`'s special/`ws`/`wss` dispatch. -/
def encodeQueryForSchemeRaw (enc : QueryEncoder) (scheme : Infra.ASCIIString) (q : String) :
    Infra.ASCIIString :=
  if !isSpecialScheme scheme || (scheme.val == "ws" || scheme.val == "wss") then
    utf8QueryEncoder.encodeQuery (isSpecialScheme scheme) q
  else
    enc.encodeQuery (isSpecialScheme scheme) q

theorem encodeQueryForScheme_eq_raw (enc : CheckedQueryEncoder) (scheme : Infra.ASCIIString) (q : String) :
    encodeQueryForScheme enc scheme q = encodeQueryForSchemeRaw enc.toQueryEncoder scheme q := by
  unfold encodeQueryForScheme encodeQueryForSchemeRaw
  by_cases hsp : isSpecialScheme scheme <;> by_cases hws : scheme.val = "ws" <;> by_cases hwss : scheme.val = "wss" <;>
    simp [hsp, hws, hwss]

theorem encodeQueryForSchemeRaw_isASCII (enc : CheckedQueryEncoder) (scheme : Infra.ASCIIString) (q : String) :
    isASCIIString (encodeQueryForSchemeRaw enc.toQueryEncoder scheme q).val = true :=
  (encodeQueryForSchemeRaw enc.toQueryEncoder scheme q).valid

/-! ## URL Writing Grammar Evaluation (`#url-writing`) -/

def _root_.URL.ValidURLPort.eval (scheme : Infra.ASCIIString) (p : ValidURLPort) : Option UInt16 :=
  if p.raw == "" then none
  else
    let p16 := UInt16.ofNat (parseDecNatList p.raw.toList)
    if defaultPort scheme == some p16 then none else some p16

def evalSegmentList (seg : ValidURLPathSegment) : List Char :=
  utf8PercentEncodeList inPathEncodeSet seg.renderList

def evalSegmentsAux (url : URLRecord) : List ValidURLPathSegment → URLRecord
  | [] => url
  | [last] => (applyPathSegment url (evalSegmentList last) none).1
  | s :: rest => evalSegmentsAux (applyPathSegment url (evalSegmentList s) (some '/')).1 rest

def evalSchemeRelativeSpecial (scheme : Infra.ASCIIString)
    (d : ValidSchemeRelativeSpecial) : URLRecord :=
  let port := d.port?.bind (·.eval scheme)
  let baseUrl : URLRecord := { scheme := scheme, host := some (evalHostGrammar d.host), port := port }
  match d.path? with
  | none => (applyPathSegment baseUrl [] none).1
  | some p => evalSegmentsAux baseUrl p.segs

def evalSchemeRelative (scheme : Infra.ASCIIString) (d : ValidSchemeRelative) : URLRecord :=
  let (h, port) :=
    match d.auth with
    | .empty => (Host.empty, none)
    | .hostPort oh p? => (evalOpaqueHostGrammar oh, p?.bind (·.eval scheme))
  let baseUrl : URLRecord := { scheme := scheme, host := some h, port := port }
  match d.path? with
  | none => baseUrl
  | some p => evalSegmentsAux baseUrl p.segs

def evalSchemeRelativeFile (d : ValidSchemeRelativeFile) : URLRecord :=
  match d.body with
  | .empty =>
      let u1 : URLRecord := { scheme := asciiFile, host := some .empty }
      (applyPathSegment u1 [] none).1
  | .hostAndPath h p? =>
      let h' :=
        match evalHostGrammar h with
        | .domain dom => if dom.val.val == "localhost" then .empty else .domain dom
        | hv => hv
      let u1 : URLRecord := { scheme := asciiFile, host := some h' }
      match p? with
      | none => (applyPathSegment u1 [] none).1
      | some p => evalSegmentsAux u1 p.segs
  | .pathOnly p =>
      let u1 : URLRecord := { scheme := asciiFile, host := some .empty }
      evalSegmentsAux u1 p.segs

def attachQueryFragment (enc : QueryEncoder) (u : URLRecord)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) : URLRecord :=
  let uq :=
    match q? with
    | none => u
    | some q =>
        { u with query := some (u.query.getD Infra.ASCIIString.empty ++
            encodeQueryForSchemeRaw enc u.scheme q.render) }
  match f? with
  | none => uq
  | some f =>
      { uq with fragment := some (uq.fragment.getD Infra.ASCIIString.empty ++
          ⟨utf8PercentEncodeString f.render inFragmentEncodeSet,
           utf8PercentEncodeString_fragment_isASCII f.render⟩) }

def evalAbsoluteURL (enc : QueryEncoder) (hasFrag : Bool := false) :
    ValidAbsoluteURL → URLRecord
  | .special s _ body q? =>
      attachQueryFragment enc (evalSchemeRelativeSpecial s.lowerASCII body) q? none
  | .file _ _ body q? =>
      attachQueryFragment enc (evalSchemeRelativeFile body) q? none
  | .nonSpecial s _ body q? =>
      let baseUrl :=
        match body with
        | .schemeRelative sr => evalSchemeRelative s.lowerASCII sr
        | .pathAbsoluteNonAuth pa => evalSegmentsAux { scheme := s.lowerASCII } pa.path.segs
        | .opaquePath op =>
            let bodyEnc := encodeOpaquePathChars (q?.isSome || hasFrag) op.render.toList
            { scheme := s.lowerASCII,
              path := .opaque ⟨bodyEnc, encodeOpaquePathChars_isASCII _ _⟩ }
      attachQueryFragment enc baseUrl q? none

def evalPathRelative (b : URLRecord) (pr : ValidPathRelativeSchemeLess) (hasQuery : Bool) : URLRecord :=
  match pr.path.segs, hasQuery with
  | [s0], false =>
      if s0.units.isEmpty then
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path, query := b.query }
      else
        let u2 : URLRecord :=
          { scheme := b.scheme, username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path }
        evalSegmentsAux (shortenPathModel u2) [s0]
  | [s0], true =>
      if s0.units.isEmpty then
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path, query := some Infra.ASCIIString.empty }
      else
        let u2 : URLRecord :=
          { scheme := b.scheme, username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path }
        { evalSegmentsAux (shortenPathModel u2) [s0] with query := some Infra.ASCIIString.empty }
  | segs, false =>
      let u2 : URLRecord :=
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path }
      evalSegmentsAux (shortenPathModel u2) segs
  | segs, true =>
      let u2 : URLRecord :=
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path }
      { evalSegmentsAux (shortenPathModel u2) segs with query := some Infra.ASCIIString.empty }

def evalPathAbsoluteNonAuth (b : URLRecord) (pa : ValidPathAbsoluteNonAuthority) : URLRecord :=
  if b.scheme.val == "file" then
    let uBase : URLRecord := { scheme := asciiFile, host := b.host }
    let u1 :=
      if !(startsWithWindowsDriveLetterList (List.intercalate ['/'] (pa.path.segs.map (·.renderList)))) then
        match b.path with
        | .list (p0 :: _) =>
            if isNormalizedWindowsDriveLetter p0.val then
              { uBase with path := appendPathSegment uBase.path p0 }
            else uBase
        | _ => uBase
      else uBase
    evalSegmentsAux u1 pa.path.segs
  else
    let u1 : URLRecord :=
      { scheme := b.scheme, username := b.username, password := b.password, host := b.host, port := b.port }
    evalSegmentsAux u1 pa.path.segs

def evalURLGrammar {base : Option URLRecord}
    (d : ValidURLDerivation base) (enc : QueryEncoder) : URLRecord :=
  match d with
  | .absolute abs f? => attachQueryFragment enc (evalAbsoluteURL enc f?.isSome abs) none f?
  | .relative (.opaqueBaseFrag b _ _ frag) =>
      { scheme := b.scheme, path := b.path, query := b.query,
        fragment := some ⟨utf8PercentEncodeString frag.render inFragmentEncodeSet,
                          utf8PercentEncodeString_fragment_isASCII frag.render⟩ }
  | .relative (.nonOpaque hbase body q? f?) =>
      match base with
      | none => False.elim (by cases hbase.1)
      | some b =>
          let uRel :=
            match body with
            | .schemeRelativeSpecial _ _ _ sr => evalSchemeRelativeSpecial b.scheme sr
            | .schemeRelativeFile _ _ _ sr => evalSchemeRelativeFile sr
            | .schemeRelative _ _ _ sr => evalSchemeRelative b.scheme sr
            | .pathAbsoluteNonAuth pa => evalPathAbsoluteNonAuth b pa
            | .pathRelativeSchemeLess pr => evalPathRelative b pr q?.isSome
          attachQueryFragment enc uRel q? f?

end

end URL.Proofs
