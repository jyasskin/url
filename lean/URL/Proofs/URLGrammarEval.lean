import URL.Proofs.ParserBridge
import URL.Proofs.HostEquiv

/-!
Component-aligned evaluation semantics `evalURLGrammar` for `#url-writing` (`URL.Spec.URLGrammar`)
together with `encodeOpaquePathChars` and `ValidURLDerivation_unmodified`.
-/

namespace URL.Proofs

open URL.Spec

/-- Encodes an opaque-path slice (`#cannot-be-a-base-url-path-state`).
    `followedByDelim` records whether `?` or `#` immediately follows the slice so a trailing
    space encodes as `"%20"` while interior/EOF spaces stay `" "`. -/
def encodeOpaquePathChars (followedByDelim : Bool) : List Char → String
  | [] => ""
  | [' '] => if followedByDelim then "%20" else " "
  | [c] => utf8PercentEncodeChar c inC0ControlEncodeSet
  | ' ' :: rest => " " ++ encodeOpaquePathChars followedByDelim rest
  | c :: rest =>
      utf8PercentEncodeChar c inC0ControlEncodeSet ++
        encodeOpaquePathChars followedByDelim rest

/-- Unmodified `#url-writing` derivation omitting `base ≠ none` for relative URLs. -/
inductive ValidURLDerivation_unmodified (oracle : DomainOracle) (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL oracle) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment false oracle base)
  deriving DecidableEq, Repr

def renderURLGrammar_unmodified {oracle : DomainOracle} {base : Option URLRecord} :
    ValidURLDerivation_unmodified oracle base → String
  | .absolute abs f? => abs.render ++ (f?.map (fun f => "#" ++ f.render) |>.getD "")
  | .relative rel => rel.render

/-- Encodes a single `URL-path-segment` cleanly for `applyPathSegment`. -/
def evalSegmentList (seg : ValidURLPathSegment) : List Char :=
  utf8PercentEncodeList inPathEncodeSet seg.renderList

/-- Folds non-empty path segments over `applyPathSegment`, applying `some '/'` to all segments
except the last, which receives `none` (since `?`/`#`/EOF all satisfy `!isSlashOrBackslash`). -/
def evalSegmentsAux (url : URLRecord) : List ValidURLPathSegment → URLRecord
  | [] => url
  | [last] => (applyPathSegment url (evalSegmentList last) none).1
  | s :: rest => evalSegmentsAux (applyPathSegment url (evalSegmentList s) (some '/')).1 rest

/-- Component-aligned evaluation of `scheme-relative-special-URL`. -/
def evalSchemeRelativeSpecial {oracle : DomainOracle} (scheme : String)
    (d : ValidSchemeRelativeSpecial oracle) : URLRecord :=
  let port := d.port?.bind (·.eval scheme)
  let baseUrl : URLRecord := { scheme := scheme, host := some (evalHostGrammar d.host), port := port }
  match d.path? with
  | none => (applyPathSegment baseUrl [] none).1
  | some p => evalSegmentsAux baseUrl p.segs

/-- Component-aligned evaluation of `scheme-relative-URL`. -/
def evalSchemeRelative (scheme : String) (d : ValidSchemeRelative) : URLRecord :=
  let (h, port) :=
    match d.auth with
    | .empty => (Host.empty, none)
    | .hostPort oh p? => (evalOpaqueHostGrammar oh, p?.bind (·.eval scheme))
  let baseUrl : URLRecord := { scheme := scheme, host := some h, port := port }
  match d.path? with
  | none => baseUrl
  | some p => evalSegmentsAux baseUrl p.segs

/-- Component-aligned evaluation of `scheme-relative-file-URL`. -/
def evalSchemeRelativeFile {oracle : DomainOracle} (d : ValidSchemeRelativeFile oracle) : URLRecord :=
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

/-- Attaches optional query & fragment using `QueryEncoder` and `inFragmentEncodeSet`. -/
def attachQueryFragment (enc : QueryEncoder) (u : URLRecord)
    (q? : Option ValidURLQuery) (f? : Option ValidURLFragment) : URLRecord :=
  let uq :=
    match q? with
    | none => u
    | some q => { u with query := some (u.query.getD "" ++ encodeQueryForScheme enc.toCodec u.scheme q.render) }
  match f? with
  | none => uq
  | some f => { uq with fragment := some (uq.fragment.getD "" ++ utf8PercentEncodeString f.render inFragmentEncodeSet) }

/-- Evaluates an `absolute-URL` derivation to its `URLRecord`. -/
def evalAbsoluteURL {oracle : DomainOracle} (enc : QueryEncoder) (hasFrag : Bool := false) :
    ValidAbsoluteURL oracle → URLRecord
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

/-- Evaluates a `relative-URL` path against a non-opaque `base`. -/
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

/-- Evaluates `path-absolute-non-authority-URL` against a non-opaque `base`. -/
def evalPathAbsoluteNonAuth (b : URLRecord) (pa : ValidPathAbsoluteNonAuthority) : URLRecord :=
  if b.scheme == "file" then
    let uBase : URLRecord := { scheme := "file", host := b.host }
    let u1 :=
      if !(startsWithWindowsDriveLetterList (List.intercalate ['/'] (pa.path.segs.map (·.renderList)))) then
        match b.path with
        | .list (p0 :: _) =>
            if isNormalizedWindowsDriveLetter p0 then
              { uBase with path := appendPathSegmentRef uBase.path p0 }
            else uBase
        | _ => uBase
      else uBase
    evalSegmentsAux u1 pa.path.segs
  else
    let u1 : URLRecord :=
      { scheme := b.scheme, username := b.username, password := b.password, host := b.host, port := b.port }
    evalSegmentsAux u1 pa.path.segs

/-- Evaluates a `ValidURLDerivation` to its exact `URLRecord`. -/
def evalURLGrammar {uts : UTS46} {base : Option URLRecord}
    (d : ValidURLDerivation uts.toOracle base) (enc : QueryEncoder) : URLRecord :=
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

end URL.Proofs
