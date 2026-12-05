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
3. UTS #46 `domain parser ToASCII` axiomatization (`UTS46`) and WHATWG `Encoding`
   query-encoder adapters (`Encoding.Encoding.toQueryEncoder`, `utf8QueryEncoder`,
   `CheckedQueryEncoder`, `Encoding.Encoding.toCheckedQueryEncoder`,
   `utf8CheckedQueryEncoder`, `encodeQueryForScheme`).
4. Representation invariants (`HostInvariant`, `ValidSchemeHost`, `ValidPathForURL`,
   `URLInvariant`, `BaseURLInvariant`, `HostFnValid`).
5. Computational host and URL serializers (`ipv4Serializer`, `ipv6CompressedPieceIndex`,
   `ipv6Serializer`, `hostSerializer`, `urlPathSerializer`, `serializeAuthority`,
   `urlSerializer`) returning proof-carrying `Infra.ASCIIString`.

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

/-! ## UTS #46 Axiomatization & Query Encoding Adapters -/

/-- Abstract UTS #46 `domain parser ToASCII` oracle extending `UTS46Oracle` with the
    6 empirically verified axioms (`scripts/verify_uts46_axioms.py`). -/
structure UTS46 extends UTS46Oracle where
  strict_valid : ∀ s (r : Domain), toASCII s true = some r →
    ∀ c ∈ r.val.val.toList, isForbiddenDomainCP c = false
  strict_ascii_eq_lower : ∀ s (r : Domain), Infra.isASCIIString s = true → toASCII s true = some r →
    r.val.val = Infra.asciiLowercase s
  strict_implies_relaxed : ∀ s (r : Domain), Infra.isASCIIString s = false → toASCII s true = some r →
    toASCII s false = some r.val
  strict_ipv4 : ∀ s, isValidIPv4String s = true →
    ∃ r : Domain, toASCII s true = some r ∧ r.val.val = s
  strict_no_delimiters : ∀ s (r : Domain), toASCII s true = some r →
    ∀ c ∈ s.toList, isURLHostDelimiter c = false
  leading_bom_ignored : ∀ s b, toASCII ("\uFEFF" ++ s) b = toASCII s b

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

/-! ## Host & URL Representation Invariants (`#host-representation`, `#url-representation`) -/

/-- Host representation invariant (`url.bs` `#host-representation`). -/
def HostInvariant : Host → Prop
  | .domain d => d.val.val ≠ "" ∧ ∀ c ∈ d.val.val.toList, isForbiddenDomainCP c = false
  | .ipv4 _ => True
  | .ipv6 pieces => pieces.length = 8
  | .opaque v => v.val.val ≠ "" ∧ Infra.isASCIIString v.val.val = true ∧
      ∀ c ∈ v.val.val.toList, isForbiddenHostCP c = false
  | .empty => True

/-- Scheme/host compatibility table (`url.bs` `#url-representation`) coupled with `HostInvariant`. -/
def ValidSchemeHost (scheme : Infra.ASCIIString) : Option Host → Prop
  | none => ¬ isSpecialScheme scheme
  | some .empty => scheme.val = "file" ∨ ¬ isSpecialScheme scheme
  | some (.domain d) => isSpecialScheme scheme ∧ HostInvariant (.domain d)
  | some (.ipv4 a) => isSpecialScheme scheme ∧ HostInvariant (.ipv4 a)
  | some (.ipv6 ps) => HostInvariant (.ipv6 ps)
  | some (.opaque v) => ¬ isSpecialScheme scheme ∧ HostInvariant (.opaque v)

/-- Path representation invariant (`url.bs` `#url-representation`). -/
def ValidPathForURL (u : URLRecord) : Prop :=
  match u.path with
  | .opaque op =>
      ¬ u.isSpecial ∧ Infra.isASCIIString op.val = true ∧
        u.host = none ∧ u.username.val = "" ∧ u.password.val = "" ∧ u.port = none
  | .list segs => ∀ s ∈ segs, Infra.isASCIIString s.val = true

/-- Minimal URL representation invariant from `#url-representation`.
    Note that `#url-representation` permits `scheme = "file"` with `path = .list []`. -/
structure URLInvariant (u : URLRecord) : Prop where
  scheme_valid : isURLSchemeString u.scheme.val = true ∧ u.scheme.val = Infra.asciiLowercase u.scheme.val
  username_ascii : Infra.isASCIIString u.username.val = true
  password_ascii : Infra.isASCIIString u.password.val = true
  host_valid : ValidSchemeHost u.scheme u.host
  credentials_guard :
    (u.host = none ∨ u.host = some .empty ∨ u.scheme.val = "file") →
      u.username.val = "" ∧ u.password.val = ""
  port_guard : ∀ p, u.port = some p →
    u.host.isSome ∧ u.host ≠ some .empty ∧ u.scheme.val ≠ "file" ∧
      ¬ u.opaquePath ∧ defaultPort u.scheme ≠ some p
  path_valid : ValidPathForURL u
  query_ascii : ∀ q, u.query = some q → Infra.isASCIIString q.val = true
  fragment_ascii : ∀ f, u.fragment = some f → Infra.isASCIIString f.val = true

/-- Extended base-URL invariant (`BaseURLInvariant`): `URLInvariant` together with non-emptiness
    of `file:` paths, which `file slash state` assumes when indexing `base.path[0]`. -/
def BaseURLInvariant (u : URLRecord) : Prop :=
  URLInvariant u ∧ (u.scheme.val = "file" → ∃ segs, u.path = .list segs ∧ segs ≠ [])

/-- Host-parser invariant contract (`url.bs` `#concept-host-parser`). -/
def HostFnValid (hostFn : UTS46Oracle → String → Bool → ParseOutcome Host) : Prop :=
  ∀ uts inp isOpaque h errs,
    hostFn uts inp isOpaque = ⟨some h, errs⟩ →
      HostInvariant h ∧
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

end

end URL
