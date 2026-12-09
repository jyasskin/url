module

public import URL.Prelude
public import URL.Generated

/-!
# Post-Generated WHATWG URL Specification Predicates, Invariants, Oracles & Serializers

Human-checked post-`URL.Generated` specification definitions cleanly separated from
`URL/Proofs/*` and `URL/Solution.lean` (ADR 0010):
1. Parser outcome adapters (`ParseOutcome`, `URLStepState`, `URLStepResult`,
   `URLStepResult.toParseOutcome`).
2. Host delimiter, IPv4 string, and URL scheme predicates (`isURLHostDelimiter`,
   `splitOnChar`, `isValidIPv4PartList`, `isValidIPv4String`, `isSchemeContChar`,
   `isURLSchemeString`).
3. WHATWG `Encoding` query-encoder adapters (`Encoding.Encoding.toQueryEncoder`,
   `utf8QueryEncoder`, `CheckedQueryEncoder`, `Encoding.Encoding.toCheckedQueryEncoder`,
   `utf8CheckedQueryEncoder`, `encodeQueryForScheme`).
4. Representation invariants (`BaseURLInvariant`, `HostFnValid`), complementing the
   compiled `Host.Invariant` and `URLRecord.Invariant` in `URL.Generated`.
5. Computational host and URL serializers (`ipv4Serializer`, `ipv6CompressedPieceIndex`,
   `ipv6Serializer`, `hostSerializer`, `urlPathSerializer`, `serializeAuthority`,
   `urlSerializer`) returning proof-carrying `Infra.ASCIIString`.
6. Writing-grammar derivation types and renderers (`ValidIPv4Derivation`,
   `ValidIPv6Derivation`, `ValidHostDerivation`, `ValidOpaqueHostDerivation`,
   `ValidURLDerivation`) for `#host-writing` and `#url-writing` uniqueness theorems.

Zero dependency on `URL/Proofs/*` or `URL/Solution.lean`.
-/

namespace URL

@[expose] public section

/-! ## Parser Outcome & State-Machine Result Adapters -/

abbrev ParseOutcome (α : Type) := Bikeshed2Lean.ParseOutcome ValidationError α

abbrev URLStepState := Bikeshed2Lean.StateMachineState URLParserState ValidationError URLParserEnv

abbrev URLStepResult := Bikeshed2Lean.StateMachineResult ValidationError URLParserEnv

/-- Adapter converting `Bikeshed2Lean.StateMachineResult` to `ParseOutcome URLRecord`. -/
def URLStepResult.toParseOutcome (r : URLStepResult) : ParseOutcome URLRecord :=
  ⟨if r.succeeded then some r.env.url else none, r.errors⟩

/-! ## Host Delimiter, IPv4 & Scheme String Predicates -/

/-- Host-delimiting characters rejected by strict UTS #46 `ToASCII` (`VerifyDnsLength`,
    `UseSTD3ASCIIRules`, `CheckHyphens`, etc.) that terminate or corrupt a URL host token. -/
def isURLHostDelimiter (c : Char) : Bool :=
  c == '/' || c == '\\' || c == '?' || c == '#' || c == ':' || c == '@' || c == '[' || c == ']' ||
  c == '%' || c == ' ' || c == '\t' || c == '\n' || c == '\r' || Infra.isC0Control c || c == '\x7F'

/-- Structural list splitter matching `Infra.strictlySplit`. -/
def splitOnChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c == sep then
        [] :: splitOnChar sep cs
      else
        match splitOnChar sep cs with
        | [] => [[c]]
        | p :: ps => (c :: p) :: ps

/-- Decidable check for one shortest decimal IPv4 octet (`0`..`255`, no leading zeros). -/
def isValidIPv4PartList (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all Infra.isASCIIDigit && (cs.length == 1 || cs.head? != some '0') &&
    Bikeshed2Lean.parseRadixNat 10 cs ≤ 255

/-- Decidable check for a canonical dotted-quad IPv4 address string (`url.bs` `#syntax-host-ipv4`). -/
def isValidIPv4String (s : String) : Bool :=
  let parts := splitOnChar '.' s.toList
  parts.length == 4 && parts.all isValidIPv4PartList

/-- Continuation code point for a `URL-scheme string` (`ASCII alphanumeric`, `+`, `-`, `.`). -/
def isSchemeContChar (c : Char) : Bool :=
  Infra.isASCIIAlphanumeric c || c == '+' || c == '-' || c == '.'

/-- Decidable check for a `URL-scheme string` (`url.bs` `#syntax-url-scheme`). -/
def isURLSchemeString (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => Infra.isASCIIAlpha c && rest.all isSchemeContChar

/-! ## Query Encoding Adapters -/

/-- `QueryEncoder` adapter for any WHATWG `Encoding`, backed by compiled `percentEncodeAfterEncoding`. -/
def _root_.Encoding.Encoding.toQueryEncoder (encoding : Encoding.Encoding) : QueryEncoder :=
  { encodeQuery := fun isSp q =>
      if isSp then
        percentEncodeAfterEncoding encoding q .specialQuery (Or.inr (Or.inl rfl))
      else
        percentEncodeAfterEncoding Encoding.utf8 q .query (Or.inl rfl) }

/-- UTF-8 `QueryEncoder` adapter backed by compiled `percentEncodeAfterEncoding`. -/
def utf8QueryEncoder : QueryEncoder :=
  Encoding.utf8.toQueryEncoder

/-- Checked query `Encoding` interface (`QueryEncoder.encodeQuery` already returns `Infra.ASCIIString`). -/
structure CheckedQueryEncoder extends QueryEncoder where
  encodeQuery_ascii : ∀ b s, Infra.isASCIIString (encodeQuery b s).val = true :=
    fun b s => (encodeQuery b s).valid

/-- Every WHATWG `Encoding`'s `QueryEncoder` adapter produces ASCII strings. -/
theorem encoding_toQueryEncoder_isASCII (encoding : Encoding.Encoding) (isSpecial : Bool) (s : String) :
    Infra.isASCIIString (encoding.toQueryEncoder.encodeQuery isSpecial s).val = true :=
  (encoding.toQueryEncoder.encodeQuery isSpecial s).valid

/-- Concrete checked query encoder for any WHATWG `Encoding`, backed by compiled
    `percentEncodeAfterEncoding`. -/
def _root_.Encoding.Encoding.toCheckedQueryEncoder (encoding : Encoding.Encoding) : CheckedQueryEncoder where
  toQueryEncoder := encoding.toQueryEncoder

/-- Verification that `utf8QueryEncoder` produces ASCII strings. -/
theorem utf8QueryEncoder_isASCII (isSpecial : Bool) (s : String) :
    Infra.isASCIIString (utf8QueryEncoder.encodeQuery isSpecial s).val = true :=
  (utf8QueryEncoder.encodeQuery isSpecial s).valid

/-- Concrete checked UTF-8 query encoder backed by `utf8QueryEncoder`. -/
def utf8CheckedQueryEncoder : CheckedQueryEncoder :=
  Encoding.utf8.toCheckedQueryEncoder

/-- Query encoding inside `query state`: non-special URLs and `ws`/`wss` URLs always
    use `utf8QueryEncoder` even if `enc` is a legacy encoding. -/
def encodeQueryForScheme (enc : CheckedQueryEncoder) (scheme : Infra.ASCIIString) (q : String) :
    Infra.ASCIIString :=
  if isSpecialScheme scheme && scheme.val != "ws" && scheme.val != "wss" then
    enc.encodeQuery true q
  else
    utf8QueryEncoder.encodeQuery (isSpecialScheme scheme) q

theorem encodeQueryForScheme_isASCII (enc : CheckedQueryEncoder) (scheme : Infra.ASCIIString) (q : String) :
    Infra.isASCIIString (encodeQueryForScheme enc scheme q).val = true :=
  (encodeQueryForScheme enc scheme q).valid

/-! ## Extended Base-URL Invariant & Host-Parser Contract -/

/-- Extended base-URL invariant (`BaseURLInvariant`): compiled `URLRecord.Invariant` together with
    non-emptiness of `file:` paths, which `file slash state` assumes when indexing `base.path[0]`. -/
def BaseURLInvariant (u : URLRecord) : Prop :=
  URLRecord.Invariant u ∧ (u.scheme.val = "file" → ∃ segs, u.path = .list segs ∧ segs ≠ [])

/-- Host-parser invariant contract (`url.bs` `#concept-host-parser`). -/
def HostFnValid (hostFn : String → Bool → ParseOutcome Host) : Prop :=
  ∀ inp isOpaque h errs,
    hostFn inp isOpaque = ⟨some h, errs⟩ →
      Host.Invariant h ∧
      (isOpaque = false → (∀ v, h ≠ .opaque v) ∧ h ≠ .empty) ∧
      (isOpaque = true → (∀ d, h ≠ .domain d) ∧ (∀ a, h ≠ .ipv4 a)) ∧
      (inp ≠ "" → h ≠ .empty)

/-! ## Host & URL Serializer Definitions (`#host-serializing`, `#url-serializing`) -/

private theorem char_ofNat_toNat_lt_ser {n : Nat} (h : n < 0xD800) :
    (Char.ofNat n).toNat = n := by
  have hvalid : Nat.isValidChar n := Or.inl h
  simp [Char.ofNat, hvalid, Char.toNat, Char.ofNatAux]

/-- Lowercase hex digit for `n < 16`. -/
def lowerHexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x61 + (n - 10))

private theorem lowerHexDigitChar_isASCII (n : Nat) (hn : n < 16) :
    Infra.isASCIICodePoint (lowerHexDigitChar n) = true := by
  unfold lowerHexDigitChar
  split <;> simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
    Bool.and_eq_true, decide_eq_true_eq]
  · rw [char_ofNat_toNat_lt_ser (by omega)]; omega
  · rw [char_ofNat_toNat_lt_ser (by omega)]; omega

def natToLowerHexAux (fuel n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => if acc.isEmpty then ['0'] else acc
  | fuel' + 1 =>
      let d := lowerHexDigitChar (n % 16)
      let q := n / 16
      if q == 0 then d :: acc
      else natToLowerHexAux fuel' q (d :: acc)

private theorem natToLowerHexAux_isASCII (fuel n : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, Infra.isASCIICodePoint c = true) :
    ∀ c ∈ natToLowerHexAux fuel n acc, Infra.isASCIICodePoint c = true := by
  induction fuel generalizing n acc with
  | zero =>
      unfold natToLowerHexAux
      split
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; decide
      · exact hacc
  | succ fuel' ih =>
      unfold natToLowerHexAux
      dsimp only
      have hd : Infra.isASCIICodePoint (lowerHexDigitChar (n % 16)) = true :=
        lowerHexDigitChar_isASCII (n % 16) (Nat.mod_lt _ (by omega))
      have hacc' : ∀ c ∈ lowerHexDigitChar (n % 16) :: acc, Infra.isASCIICodePoint c = true := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hd
        · exact hacc c hmem
      split
      · exact hacc'
      · exact ih (n / 16) _ hacc'

/-- Shortest lowercase hexadecimal representation of a natural number (`url.bs` `#concept-ipv6-serializer`). -/
def natToLowerHex (n : Nat) : Infra.ASCIIString :=
  Infra.ASCIIString.ofList (natToLowerHexAux (n + 1) n []) (by
    rw [List.all_eq_true]
    exact natToLowerHexAux_isASCII (n + 1) n [] (fun _ h => by cases h))

def natToDecAux (fuel n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => if acc.isEmpty then ['0'] else acc
  | fuel' + 1 =>
      let d := Char.ofNat (0x30 + n % 10)
      let q := n / 10
      if q == 0 then d :: acc
      else natToDecAux fuel' q (d :: acc)

private theorem natToDecAux_isASCII (fuel n : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, Infra.isASCIICodePoint c = true) :
    ∀ c ∈ natToDecAux fuel n acc, Infra.isASCIICodePoint c = true := by
  induction fuel generalizing n acc with
  | zero =>
      unfold natToDecAux
      split
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; decide
      · exact hacc
  | succ fuel' ih =>
      unfold natToDecAux
      dsimp only
      have hm : n % 10 < 10 := Nat.mod_lt _ (by omega)
      have hd : Infra.isASCIICodePoint (Char.ofNat (0x30 + n % 10)) = true := by
        simp only [Infra.isASCIICodePoint, Bikeshed2Lean.CharLike.toNat_char,
          Bool.and_eq_true, decide_eq_true_eq]
        rw [char_ofNat_toNat_lt_ser (by omega)]; omega
      have hacc' : ∀ c ∈ Char.ofNat (0x30 + n % 10) :: acc, Infra.isASCIICodePoint c = true := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hd
        · exact hacc c hmem
      split
      · exact hacc'
      · exact ih (n / 10) _ hacc'

/-- Decimal serialization of a natural number (`serialize an integer`). -/
def natToDec (n : Nat) : Infra.ASCIIString :=
  Infra.ASCIIString.ofList (natToDecAux (n + 1) n []) (by
    rw [List.all_eq_true]
    exact natToDecAux_isASCII (n + 1) n [] (fun _ h => by cases h))

/-- `IPv4 serializer` (`url.bs` `#concept-ipv4-serializer`). -/
def ipv4Serializer (address : UInt32) : Infra.ASCIIString :=
  let n := address.toNat
  let b3 := n % 256
  let b2 := (n / 256) % 256
  let b1 := (n / 65536) % 256
  let b0 := (n / 16777216) % 256
  let dot : Infra.ASCIIString := ⟨".", by decide⟩
  natToDec b0 ++ dot ++ natToDec b1 ++ dot ++ natToDec b2 ++ dot ++ natToDec b3

def ipv6CompressedLoop (pieces : List UInt16) (idx : Nat)
    (longestIndex : Option Nat) (longestSize : Nat)
    (foundIndex : Option Nat) (foundSize : Nat) : Option Nat :=
  if _h : idx ≥ 8 then
    if foundSize > longestSize then foundIndex else longestIndex
  else
    let piece := pieces[idx]?.getD 0
    if piece != 0 then
      let (li', ls') :=
        if foundSize > longestSize then (foundIndex, foundSize) else (longestIndex, longestSize)
      ipv6CompressedLoop pieces (idx + 1) li' ls' none 0
    else
      let fi' := if foundIndex.isNone then some idx else foundIndex
      ipv6CompressedLoop pieces (idx + 1) longestIndex longestSize fi' (foundSize + 1)
termination_by 8 - idx

/-- `find the IPv6 address compressed piece index`. -/
def ipv6CompressedPieceIndex (pieces : List UInt16) : Option Nat :=
  ipv6CompressedLoop pieces 0 none 1 none 0

def ipv6SerializerLoop (pieces : List UInt16) (compress : Option Nat) (idx : Nat)
    (ignore0 : Bool) (output : Infra.ASCIIString) : Infra.ASCIIString :=
  if _h : idx ≥ 8 then
    output
  else if ignore0 && ((pieces[idx]?.getD 0) == 0) then
    ipv6SerializerLoop pieces compress (idx + 1) ignore0 output
  else if compress == some idx then
    ipv6SerializerLoop pieces compress (idx + 1) true
      (output ++ (if idx == 0 then ⟨"::", by decide⟩ else ⟨":", by decide⟩))
  else
    ipv6SerializerLoop pieces compress (idx + 1) false
      ((output ++ natToLowerHex (pieces[idx]?.getD 0).toNat) ++
        (if idx != 7 then ⟨":", by decide⟩ else Infra.ASCIIString.empty))
termination_by 8 - idx

/-- `IPv6 serializer` (`url.bs` `#concept-ipv6-serializer`, RFC 5952). -/
def ipv6Serializer (pieces : List UInt16) : Infra.ASCIIString :=
  ipv6SerializerLoop pieces (ipv6CompressedPieceIndex pieces) 0 false Infra.ASCIIString.empty

/-- `host serializer` (`url.bs` `#concept-host-serializer`). -/
def hostSerializer : Host → Infra.ASCIIString
  | .ipv4 addr => ipv4Serializer addr
  | .ipv6 pieces => ⟨"[", by decide⟩ ++ ipv6Serializer pieces ++ ⟨"]", by decide⟩
  | .domain d => d.val
  | .opaque v => v.val
  | .empty => Infra.ASCIIString.empty

/-- `URL path serializer` (`url.bs` `#url-path-serializer`). -/
def urlPathSerializer (u : URLRecord) : Infra.ASCIIString :=
  match u.path with
  | .opaque op => op
  | .list segs => segs.foldl (fun acc seg => acc ++ ⟨"/", by decide⟩ ++ seg) Infra.ASCIIString.empty

/-- Authority and `/.` prefix serialization helper (`url.bs` `#concept-url-serializer`). -/
def serializeAuthority (out1 : Infra.ASCIIString) (u : URLRecord) : Infra.ASCIIString :=
  match u.host with
  | some h =>
      let withAuth :=
        if u.includesCredentials then
          let pwdPart :=
            if u.password.val != "" then ⟨":", by decide⟩ ++ u.password else Infra.ASCIIString.empty
          out1 ++ ⟨"//", by decide⟩ ++ u.username ++ pwdPart ++ ⟨"@", by decide⟩
        else
          out1 ++ ⟨"//", by decide⟩
      let withHost := withAuth ++ hostSerializer h
      match u.port with
      | some p => withHost ++ ⟨":", by decide⟩ ++ natToDec p.toNat
      | none => withHost
  | none =>
      match u.path with
      | .list (s0 :: _ :: _) => if s0.val == "" then out1 ++ ⟨"/.", by decide⟩ else out1
      | _ => out1

/-- `URL serializer` (`url.bs` `#concept-url-serializer`). -/
def urlSerializer (u : URLRecord) (excludeScheme : Bool := false)
    (excludeFragment : Bool := false) : Infra.ASCIIString :=
  let out1 := if !excludeScheme then u.scheme ++ ⟨":", by decide⟩ else Infra.ASCIIString.empty
  let out3 := serializeAuthority out1 u ++ urlPathSerializer u
  let out4 :=
    match u.query with
    | some q => out3 ++ ⟨"?", by decide⟩ ++ q
    | none => out3
  if !excludeFragment then
    match u.fragment with
    | some f => out4 ++ ⟨"#", by decide⟩ ++ f
    | none => out4
  else
    out4

/-! ## Writing-Grammar Derivation Types (`#host-writing`, `#url-writing`) -/

/-- A single URL unit: either a URL code point or a percent-encoded byte `%HH`. -/
inductive URLUnit where
  | cp (c : Char)
  | pct (h1 h2 : Char)
  deriving DecidableEq, Repr

def URLUnit.renderList : URLUnit → List Char
  | .cp c => [c]
  | .pct h1 h2 => ['%', h1, h2]

def renderURLUnitsList (us : List URLUnit) : List Char :=
  us.flatMap URLUnit.renderList

def renderURLUnits (us : List URLUnit) : String :=
  String.ofList (renderURLUnitsList us)

def URLUnit.valid (excluded : Char → Bool) : URLUnit → Bool
  | .cp c => isURLCodePoint c && !excluded c
  | .pct h1 h2 =>
      Infra.isASCIIHexDigit h1 && Infra.isASCIIHexDigit h2 &&
        !excluded '%' && !excluded h1 && !excluded h2

structure ValidIPv4Part where
  chars : List Char
  valid : isValidIPv4PartList chars = true
  deriving DecidableEq, Repr

structure ValidIPv4Derivation where
  p1 : ValidIPv4Part
  p2 : ValidIPv4Part
  p3 : ValidIPv4Part
  p4 : ValidIPv4Part
  deriving DecidableEq, Repr

def ValidIPv4Derivation.renderList (d : ValidIPv4Derivation) : List Char :=
  List.intercalate ['.'] [d.p1.chars, d.p2.chars, d.p3.chars, d.p4.chars]

def ValidIPv4Derivation.render (d : ValidIPv4Derivation) : String :=
  String.ofList d.renderList

def isValidIPv6PieceList (cs : List Char) : Bool :=
  !cs.isEmpty && cs.length ≤ 4 && cs.all Infra.isASCIIHexDigit &&
    (cs.length == 1 || cs.head? != some '0')

structure ValidIPv6Piece where
  chars : List Char
  valid : isValidIPv6PieceList chars = true
  deriving DecidableEq, Repr

structure ValidIPv6PiecesDerivation where
  pieces : List ValidIPv6Piece
  nonEmpty : pieces ≠ []
  deriving DecidableEq, Repr

def ValidIPv6PiecesDerivation.effLen (d : ValidIPv6PiecesDerivation) : Nat :=
  d.pieces.length

def ValidIPv6PiecesDerivation.renderList (d : ValidIPv6PiecesDerivation) : List Char :=
  List.intercalate [':'] (d.pieces.map (·.chars))

inductive ValidIPv6PiecesAndIPv4Derivation where
  | piecesAndIPv4 (prefixPieces : ValidIPv6PiecesDerivation) (ipv4 : ValidIPv4Derivation)
  | ipv4Only (ipv4 : ValidIPv4Derivation)
  deriving DecidableEq, Repr

def ValidIPv6PiecesAndIPv4Derivation.effLen : ValidIPv6PiecesAndIPv4Derivation → Nat
  | .piecesAndIPv4 pre _ => pre.effLen + 2
  | .ipv4Only _ => 2

def ValidIPv6PiecesAndIPv4Derivation.renderList : ValidIPv6PiecesAndIPv4Derivation → List Char
  | .piecesAndIPv4 pre v4 => pre.renderList ++ ':' :: v4.renderList
  | .ipv4Only v4 => v4.renderList

inductive IPv6CompressedTail where
  | none
  | pieces (ps : ValidIPv6PiecesDerivation)
  | piecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation)
  deriving DecidableEq, Repr

def IPv6CompressedTail.effLen : IPv6CompressedTail → Nat
  | .none => 0
  | .pieces ps => ps.effLen
  | .piecesAndIPv4 pv4 => pv4.effLen

def IPv6CompressedTail.renderList : IPv6CompressedTail → List Char
  | .none => []
  | .pieces ps => ps.renderList
  | .piecesAndIPv4 pv4 => pv4.renderList

inductive ValidIPv6Derivation where
  | fullPieces (pieces : ValidIPv6PiecesDerivation) (len8 : pieces.effLen = 8)
  | fullPiecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation) (len8 : pv4.effLen = 8)
  | compressed (pre : Option ValidIPv6PiecesDerivation) (post : IPv6CompressedTail)
      (lenLe7 : (pre.map (·.effLen) |>.getD 0) + post.effLen ≤ 7)
  deriving DecidableEq, Repr

def ValidIPv6Derivation.renderList : ValidIPv6Derivation → List Char
  | .fullPieces ps _ => ps.renderList
  | .fullPiecesAndIPv4 pv4 _ => pv4.renderList
  | .compressed pre post _ =>
      (pre.map (·.renderList) |>.getD []) ++ [':', ':'] ++ post.renderList

def ValidIPv6Derivation.render (d : ValidIPv6Derivation) : String :=
  String.ofList d.renderList

theorem Domain.nonEmpty_isIdentical (d : Domain) :
    Bikeshed2Lean.isIdentical d.val.val "" = false := by
  simpa [Bikeshed2Lean.isIdentical] using d.nonEmpty

structure ValidDomainDerivation where
  raw : String
  ascii : Domain
  strictValid : domainParserToASCII raw true = some ascii
  noEndsInNumber : endsInNumber ascii.val ascii.nonEmpty_isIdentical = false
  deriving DecidableEq, Repr

inductive ValidHostDerivation where
  | domain (d : ValidDomainDerivation)
  | ipv4 (v4 : ValidIPv4Derivation)
  | ipv6 (v6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr

def renderHost : ValidHostDerivation → String
  | .domain d => d.raw
  | .ipv4 v4 => v4.render
  | .ipv6 v6 => "[" ++ v6.render ++ "]"

inductive ValidOpaqueHostDerivation where
  | units (us : List URLUnit) (nonEmpty : us ≠ [])
      (allValid : ∀ u ∈ us, u.valid isForbiddenHostCP = true)
  | ipv6 (v6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr

def renderOpaqueHost : ValidOpaqueHostDerivation → String
  | .units us _ _ => renderURLUnits us
  | .ipv6 v6 => "[" ++ v6.render ++ "]"

def scanSchemePrefixList : List Char → Option (String × List Char)
  | [] => none
  | c0 :: rest =>
      if Infra.isASCIIAlpha c0 then
        match Bikeshed2Lean.splitFirst (fun c => !isSchemeContChar c) rest with
        | (tail, some (':', afterColon)) =>
            some (String.ofList ((c0 :: tail).map Infra.asciiLowerChar), afterColon)
        | _ => none
      else none

structure ValidURLScheme where
  raw : String
  valid : isURLSchemeString raw = true
  deriving DecidableEq, Repr

def ValidURLScheme.lower (s : ValidURLScheme) : String :=
  Infra.asciiLowercase s.raw

inductive URLSchemeKind where
  | special
  | file
  | nonSpecial
  deriving DecidableEq, Repr

def isSpecialSchemeStr (s : String) : Bool :=
  if h : Infra.isASCIIString s = true then isSpecialScheme ⟨s, h⟩ else false

def isSingleDotSegmentStr (s : String) : Bool :=
  if h : Infra.isASCIIString s = true then isSingleDotSegment ⟨s, h⟩ else false

def isDoubleDotSegmentStr (s : String) : Bool :=
  if h : Infra.isASCIIString s = true then isDoubleDotSegment ⟨s, h⟩ else false

def ValidURLScheme.kind (s : ValidURLScheme) : URLSchemeKind :=
  let low := s.lower
  if low == "file" then .file else if isSpecialSchemeStr low then .special else .nonSpecial

def isValidPortString (s : String) : Bool :=
  s == "" || (s.toList.all Infra.isASCIIDigit && Bikeshed2Lean.parseRadixNat 10 s.toList ≤ 65535)

structure ValidURLPort where
  raw : String
  valid : isValidPortString raw = true
  deriving DecidableEq, Repr

structure ValidURLUnits (excluded : Char → Bool) where
  units : List URLUnit
  valid : ∀ u ∈ units, u.valid excluded = true
  deriving DecidableEq, Repr

def ValidURLUnits.renderList {excluded : Char → Bool} (u : ValidURLUnits excluded) : List Char :=
  renderURLUnitsList u.units

def ValidURLUnits.render {excluded : Char → Bool} (u : ValidURLUnits excluded) : String :=
  renderURLUnits u.units

abbrev ValidURLQuery := ValidURLUnits (fun _ => false)
abbrev ValidURLFragment := ValidURLUnits (fun _ => false)
abbrev ValidURLPathSegment := ValidURLUnits (fun c => c == '/' || c == '?')

structure ValidOpaquePath where
  body : ValidURLUnits (fun c => c == '?')
  headNotSlash : body.units.head? ≠ some (.cp '/')
  deriving DecidableEq, Repr

def ValidOpaquePath.render (p : ValidOpaquePath) : String :=
  p.body.render

structure ValidPathAbsolute where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  deriving DecidableEq, Repr

def ValidPathAbsolute.renderList (p : ValidPathAbsolute) : List Char :=
  '/' :: List.intercalate ['/'] (p.segs.map (·.renderList))

def ValidPathAbsolute.render (p : ValidPathAbsolute) : String :=
  String.ofList p.renderList

structure ValidPathAbsoluteNonAuthority where
  path : ValidPathAbsolute
  notDoubleSlash : match path.segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True
  deriving DecidableEq, Repr

def ValidPathAbsoluteNonAuthority.render (p : ValidPathAbsoluteNonAuthority) : String :=
  p.path.render

structure ValidPathRelative where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  headNotSlash : match segs with | s0 :: _ :: _ => s0.units ≠ [] | _ => True
  deriving DecidableEq, Repr

def ValidPathRelative.renderList (p : ValidPathRelative) : List Char :=
  List.intercalate ['/'] (p.segs.map (·.renderList))

def ValidPathRelative.render (p : ValidPathRelative) : String :=
  String.ofList p.renderList

structure ValidPathRelativeSchemeLess where
  path : ValidPathRelative
  noSchemePrefix : scanSchemePrefixList path.renderList = none
  deriving DecidableEq, Repr

def ValidPathRelativeSchemeLess.render (p : ValidPathRelativeSchemeLess) : String :=
  p.path.render

inductive ValidOpaqueHostAndPort where
  | empty
  | hostPort (host : ValidOpaqueHostDerivation) (port? : Option ValidURLPort)
  deriving DecidableEq, Repr

def ValidOpaqueHostAndPort.render : ValidOpaqueHostAndPort → String
  | .empty => ""
  | .hostPort h p? => renderOpaqueHost h ++ (p?.map (fun p => ":" ++ p.raw) |>.getD "")

structure ValidSchemeRelativeSpecial where
  host : ValidHostDerivation
  port? : Option ValidURLPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr

def ValidSchemeRelativeSpecial.render (d : ValidSchemeRelativeSpecial) : String :=
  "//" ++ renderHost d.host ++ (d.port?.map (fun p => ":" ++ p.raw) |>.getD "") ++
    (d.path?.map (·.render) |>.getD "")

structure ValidSchemeRelative where
  auth : ValidOpaqueHostAndPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr

def ValidSchemeRelative.render (d : ValidSchemeRelative) : String :=
  "//" ++ d.auth.render ++ (d.path?.map (·.render) |>.getD "")

inductive ValidFileRelativeBody where
  | empty
  | hostAndPath (host : ValidHostDerivation) (path? : Option ValidPathAbsolute)
  | pathOnly (path : ValidPathAbsolute)
  deriving DecidableEq, Repr

structure ValidSchemeRelativeFile where
  body : ValidFileRelativeBody
  deriving DecidableEq, Repr

def ValidSchemeRelativeFile.render (d : ValidSchemeRelativeFile) : String :=
  "//" ++
    match d.body with
    | .empty => ""
    | .hostAndPath h p? => renderHost h ++ (p?.map (·.render) |>.getD "")
    | .pathOnly p => p.render

inductive ValidNonSpecialBody where
  | schemeRelative (sr : ValidSchemeRelative)
  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)
  | opaquePath (op : ValidOpaquePath)
  deriving DecidableEq, Repr

def ValidNonSpecialBody.render : ValidNonSpecialBody → String
  | .schemeRelative sr => sr.render
  | .pathAbsoluteNonAuth pa => pa.render
  | .opaquePath op => op.render

inductive ValidAbsoluteURL where
  | special (scheme : ValidURLScheme) (hsp : scheme.kind = .special)
      (body : ValidSchemeRelativeSpecial) (query? : Option ValidURLQuery)
  | file (scheme : ValidURLScheme) (hf : scheme.kind = .file)
      (body : ValidSchemeRelativeFile) (query? : Option ValidURLQuery)
  | nonSpecial (scheme : ValidURLScheme) (hnsp : scheme.kind = .nonSpecial)
      (body : ValidNonSpecialBody) (query? : Option ValidURLQuery)
  deriving DecidableEq, Repr

def ValidAbsoluteURL.render : ValidAbsoluteURL → String
  | .special s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")
  | .file s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")
  | .nonSpecial s _ body q? => s.raw ++ ":" ++ body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "")

inductive ValidRelativeBody (base : Option URLRecord) where
  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)
  | pathRelativeSchemeLess (pr : ValidPathRelativeSchemeLess)
  | schemeRelativeSpecial (b : URLRecord) (hb : base = some b)
      (hsp : isSpecialScheme b.scheme = true ∧ b.scheme ≠ "file")
      (body : ValidSchemeRelativeSpecial)
  | schemeRelativeFile (b : URLRecord) (hb : base = some b) (hf : b.scheme = "file")
      (body : ValidSchemeRelativeFile)
  | schemeRelative (b : URLRecord) (hb : base = some b) (hnsp : isSpecialScheme b.scheme = false)
      (body : ValidSchemeRelative)
  deriving Repr

def ValidRelativeBody.render {base : Option URLRecord} :
    ValidRelativeBody base → String
  | .pathAbsoluteNonAuth pa => pa.render
  | .pathRelativeSchemeLess pr => pr.render
  | .schemeRelativeSpecial _ _ _ body => body.render
  | .schemeRelativeFile _ _ _ body => body.render
  | .schemeRelative _ _ _ body => body.render

inductive ValidRelativeURLWithFragment (requireBase : Bool) (base : Option URLRecord) where
  | opaqueBaseFrag (b : URLRecord) (hb : base = some b) (hop : b.opaquePath = true)
      (frag : ValidURLFragment)
  | nonOpaque
      (hbase : if requireBase then base.isSome = true ∧ ∀ b, base = some b → ¬ b.opaquePath
               else ∀ b, base = some b → ¬ b.opaquePath)
      (body : ValidRelativeBody base) (query? : Option ValidURLQuery) (frag? : Option ValidURLFragment)
  deriving Repr

def ValidRelativeURLWithFragment.render {req : Bool} {base : Option URLRecord} :
    ValidRelativeURLWithFragment req base → String
  | .opaqueBaseFrag _ _ _ frag => "#" ++ frag.render
  | .nonOpaque _ body q? f? =>
      body.render ++ (q?.map (fun q => "?" ++ q.render) |>.getD "") ++
        (f?.map (fun f => "#" ++ f.render) |>.getD "")

inductive ValidURLDerivation (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment true base)
  deriving Repr

def renderURLGrammar {base : Option URLRecord} :
    ValidURLDerivation base → String
  | .absolute abs f? => abs.render ++ (f?.map (fun f => "#" ++ f.render) |>.getD "")
  | .relative rel => rel.render

end

end URL
