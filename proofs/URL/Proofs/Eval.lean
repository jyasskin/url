import URL.Types
import URL.Spec.Runtime
import URL.Spec.Generated
import URL.Proofs.Infra
import URL.UTS46

/-!
# Evaluation Semantics and Step Helpers for `URL.Spec.Generated` Grammars

Provides:
1. Evaluation functions for the generated writing grammars in `URL.Spec.Generated`
   (`ValidIPv4Derivation.eval`, `ValidIPv6Derivation.eval`, `evalHostGrammar`,
   `evalOpaqueHostGrammar`, `ValidURLPort.eval`, `evalURLGrammar`).
2. Clean algebraic helpers (`foldUserinfoBuffer`, `parsePortBuffer`, `applyPathSegment`,
   `encodeOpaquePathChars`, `encodeQueryForSchemeRaw`) matching the generated state-machine steps.
-/

namespace URL

/-! ## Host Grammar Evaluation (`#host-writing`) -/

def ValidIPv4Derivation.eval (d : ValidIPv4Derivation) : UInt32 :=
  UInt32.ofNat (d.p1.val * 16777216 + d.p2.val * 65536 + d.p3.val * 256 + d.p4.val)

def ValidIPv4Derivation.highPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p1.val * 256 + d.p2.val)

def ValidIPv4Derivation.lowPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p3.val * 256 + d.p4.val)

def ValidIPv6PiecesAndIPv4Derivation.vals : ValidIPv6PiecesAndIPv4Derivation → List UInt16
  | .piecesAndIPv4 pre v4 => pre.vals ++ [v4.highPiece, v4.lowPiece]
  | .ipv4Only v4 => [v4.highPiece, v4.lowPiece]

def IPv6CompressedTail.vals : IPv6CompressedTail → List UInt16
  | .none => []
  | .pieces ps => ps.vals
  | .piecesAndIPv4 pv4 => pv4.vals

def ValidIPv6Derivation.eval : ValidIPv6Derivation → List UInt16
  | .fullPieces ps _ => ps.vals
  | .fullPiecesAndIPv4 pv4 _ => pv4.vals
  | .compressed pre post _ =>
      let preVals := pre.map (·.vals) |>.getD []
      let preLen := pre.map (·.effLen) |>.getD 0
      preVals ++ List.replicate (8 - preLen - post.effLen) 0 ++ post.vals

def evalHostGrammar {uts : UTS46Oracle} : ValidHostDerivation uts → Host
  | .domain d => .domain d.ascii
  | .ipv4 v4 => .ipv4 v4.eval
  | .ipv6 v6 => .ipv6 v6.eval

def evalOpaqueHostGrammar : ValidOpaqueHostDerivation → Host
  | .units us _ _ => .opaque (utf8PercentEncodeString (renderURLUnits us) inC0EncodeSet)
  | .ipv6 v6 => .ipv6 v6.eval

/-! ## Parser Algebraic Helpers Corresponding to Generated Step Bodies -/

/-- Folds the userinfo buffer emitted before `@` in `authority state`. -/
def foldUserinfoBuffer (atSignSeen passwordTokenSeen : Bool) (username password : String)
    (buf : List Char) : Bool × String × String :=
  let raw := if atSignSeen then ['%', '4', '0'] ++ buf else buf
  raw.foldl
    (fun (pwdSeen, u, p) cp =>
      if cp == ':' && !pwdSeen then
        (true, u, p)
      else
        let enc := String.ofList (utf8PercentEncodeCharList inUserinfoEncodeSet cp)
        if pwdSeen then (true, u, p ++ enc) else (false, u ++ enc, p))
    (passwordTokenSeen, username, password)

/-- Parses a decimal port buffer in `port state`. -/
def parsePortBuffer (scheme : String) (buf : List Char) : Except ValidationError (Option UInt16) :=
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
    if isDoubleDotSegment segStr then
      let shortened := url.shortenPath
      if !isSlashOrBackslash then
        { shortened with path := appendPathSegment shortened.path "" }
      else
        shortened
    else if isSingleDotSegment segStr && !isSlashOrBackslash then
      { url with path := appendPathSegment url.path "" }
    else if !isSingleDotSegment segStr then
      let normalized :=
        if url.scheme == "file" && url.pathList.isEmpty && isWindowsDriveLetter segStr then
          normalizeWindowsDriveLetter segStr
        else
          segStr
      { url with path := appendPathSegment url.path normalized }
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

/-- Query encoding helper directly matching `stepQueryFull`'s special/`ws`/`wss` dispatch. -/
def encodeQueryForSchemeRaw (enc : QueryEncoder) (scheme q : String) : String :=
  if !isSpecialScheme scheme || (scheme == "ws" || scheme == "wss") then
    utf8QueryEncoder.encodeQuery (isSpecialScheme scheme) q
  else
    enc.encodeQuery (isSpecialScheme scheme) q

theorem encodeQueryForScheme_eq_raw (enc : CheckedQueryEncoder) (scheme q : String) :
    encodeQueryForScheme enc scheme q = encodeQueryForSchemeRaw enc.toQueryEncoder scheme q := by
  unfold encodeQueryForScheme encodeQueryForSchemeRaw
  by_cases hsp : isSpecialScheme scheme <;> by_cases hws : scheme = "ws" <;> by_cases hwss : scheme = "wss" <;>
    simp [hsp, hws, hwss]

theorem encodeQueryForSchemeRaw_isASCII (enc : CheckedQueryEncoder) (scheme q : String) :
    isASCIIString (encodeQueryForSchemeRaw enc.toQueryEncoder scheme q) = true := by
  rw [← encodeQueryForScheme_eq_raw]
  exact encodeQueryForScheme_isASCII enc scheme q

/-! ## URL Writing Grammar Evaluation (`#url-writing`) -/

def ValidURLPort.eval (scheme : String) (p : ValidURLPort) : Option UInt16 :=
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

def evalSchemeRelativeSpecial {uts : UTS46Oracle} (scheme : String)
    (d : ValidSchemeRelativeSpecial uts) : URLRecord :=
  let port := d.port?.bind (·.eval scheme)
  let baseUrl : URLRecord := { scheme := scheme, host := some (evalHostGrammar d.host), port := port }
  match d.path? with
  | none => (applyPathSegment baseUrl [] none).1
  | some p => evalSegmentsAux baseUrl p.segs

def evalSchemeRelative (scheme : String) (d : ValidSchemeRelative) : URLRecord :=
  let (h, port) :=
    match d.auth with
    | .empty => (Host.empty, none)
    | .hostPort oh p? => (evalOpaqueHostGrammar oh, p?.bind (·.eval scheme))
  let baseUrl : URLRecord := { scheme := scheme, host := some h, port := port }
  match d.path? with
  | none => baseUrl
  | some p => evalSegmentsAux baseUrl p.segs

def evalSchemeRelativeFile {uts : UTS46Oracle} (d : ValidSchemeRelativeFile uts) : URLRecord :=
  match d.body with
  | .empty =>
      let u1 : URLRecord := { scheme := "file", host := some .empty }
      (applyPathSegment u1 [] none).1
  | .hostAndPath h p? =>
      let h' :=
        match evalHostGrammar h with
        | .domain "localhost" => .empty
        | hv => hv
      let u1 : URLRecord := { scheme := "file", host := some h' }
      match p? with
      | none => (applyPathSegment u1 [] none).1
      | some p => evalSegmentsAux u1 p.segs
  | .pathOnly p =>
      let u1 : URLRecord := { scheme := "file", host := some .empty }
      evalSegmentsAux u1 p.segs

def attachQueryFragment (enc : QueryEncoder) (u : URLRecord)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) : URLRecord :=
  let uq :=
    match q? with
    | none => u
    | some q => { u with query := some (u.query.getD "" ++ encodeQueryForSchemeRaw enc u.scheme q.render) }
  match f? with
  | none => uq
  | some f => { uq with fragment := some (uq.fragment.getD "" ++ utf8PercentEncodeString f.render inFragmentEncodeSet) }

def evalAbsoluteURL {uts : UTS46Oracle} (enc : QueryEncoder) (hasFrag : Bool := false) :
    ValidAbsoluteURL uts → URLRecord
  | .special s _ body q? =>
      attachQueryFragment enc (evalSchemeRelativeSpecial s.lower body) q? none
  | .file _ _ body q? =>
      attachQueryFragment enc (evalSchemeRelativeFile body) q? none
  | .nonSpecial s _ body q? =>
      let baseUrl :=
        match body with
        | .schemeRelative sr => evalSchemeRelative s.lower sr
        | .pathAbsoluteNonAuth pa => evalSegmentsAux { scheme := s.lower } pa.path.segs
        | .opaquePath op =>
            let bodyEnc := encodeOpaquePathChars (q?.isSome || hasFrag) op.render.toList
            { scheme := s.lower, path := .opaque bodyEnc }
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
        evalSegmentsAux u2.shortenPath [s0]
  | [s0], true =>
      if s0.units.isEmpty then
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path, query := some "" }
      else
        let u2 : URLRecord :=
          { scheme := b.scheme, username := b.username, password := b.password,
            host := b.host, port := b.port, path := b.path }
        { evalSegmentsAux u2.shortenPath [s0] with query := some "" }
  | segs, false =>
      let u2 : URLRecord :=
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path }
      evalSegmentsAux u2.shortenPath segs
  | segs, true =>
      let u2 : URLRecord :=
        { scheme := b.scheme, username := b.username, password := b.password,
          host := b.host, port := b.port, path := b.path }
      { evalSegmentsAux u2.shortenPath segs with query := some "" }

def evalPathAbsoluteNonAuth (b : URLRecord) (pa : ValidPathAbsoluteNonAuthority) : URLRecord :=
  if b.scheme == "file" then
    let uBase : URLRecord := { scheme := "file", host := b.host }
    let u1 :=
      if !(startsWithWindowsDriveLetterList (List.intercalate ['/'] (pa.path.segs.map (·.renderList)))) then
        match b.path with
        | .list (p0 :: _) =>
            if isNormalizedWindowsDriveLetter p0 then
              { uBase with path := appendPathSegment uBase.path p0 }
            else uBase
        | _ => uBase
      else uBase
    evalSegmentsAux u1 pa.path.segs
  else
    let u1 : URLRecord :=
      { scheme := b.scheme, username := b.username, password := b.password, host := b.host, port := b.port }
    evalSegmentsAux u1 pa.path.segs

def evalURLGrammar {uts : UTS46Oracle} {base : Option URLRecord}
    (d : ValidURLDerivation uts base) (enc : QueryEncoder) : URLRecord :=
  match d with
  | .absolute abs f? => attachQueryFragment enc (evalAbsoluteURL enc f?.isSome abs) none f?
  | .relative (.opaqueBaseFrag b _ _ frag) =>
      { scheme := b.scheme, path := b.path, query := b.query,
        fragment := some (utf8PercentEncodeString frag.render inFragmentEncodeSet) }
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

end URL
