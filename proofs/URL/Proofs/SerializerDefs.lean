import URL.Manual
import URL.Generated
import URL.Proofs.StateInvariants
import URL.Proofs.Compat

/-!
# WHATWG Host & URL Serializer Definitions (Returning `Infra.ASCIIString`)

Pure computational definitions for `ipv4Serializer`, `ipv6CompressedPieceIndex`,
`ipv6Serializer`, `hostSerializer`, `urlPathSerializer`, and `urlSerializer`,
all returning `Infra.ASCIIString` directly by construction.
-/

namespace URL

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

private def ipv6CompressedLoop (pieces : List UInt16) (idx : Nat)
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

/-- Dispatch a WPT/WebIDL URL attribute setter to the compiled `url.bs` setter definitions. -/
def applyURLSetter (uts : UTS46Oracle) (setter newValue : String) (u0 : URLRecord)
    (hinv : URLRecord.Invariant u0) :
    Except (List ValidationError) (URLRecord × List ValidationError) :=
  match setter with
  | "href" => setHref uts u0 newValue
  | "protocol" => .ok (setProtocol uts u0 newValue hinv)
  | "username" => .ok (setUsernameAttr u0 newValue, [])
  | "password" => .ok (setPasswordAttr u0 newValue, [])
  | "host" => .ok (setHost uts u0 newValue hinv)
  | "hostname" => .ok (setHostname uts u0 newValue hinv)
  | "port" => .ok (setPort uts u0 newValue hinv)
  | "pathname" => .ok (setPathname uts u0 newValue hinv)
  | "search" => .ok (setSearch uts u0 newValue hinv)
  | "hash" => .ok (setHash uts u0 newValue hinv)
  | _ => .error []

end URL
