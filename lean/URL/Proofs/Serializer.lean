import URL.Spec.URLGrammar
import URL.Proofs.InfraLemmas

/-!
WHATWG host & URL serializers (`URL.Proofs.Serializer`) over `URL.Spec` types:
- `ipv4Serializer`
- `ipv6CompressedPieceIndex`
- `ipv6Serializer`
- `hostSerializer`
- `urlPathSerializer`
- `urlSerializer`
plus standalone ASCII-output lemmas.
-/

namespace URL.Proofs

open URL.Spec

theorem isASCIIString_append {a b : String}
    (ha : isASCIIString a = true) (hb : isASCIIString b = true) :
    isASCIIString (a ++ b) = true := by
  simp only [isASCIIString] at ha hb ⊢
  rw [String.toList_append, List.all_append, ha, hb]
  rfl

/-- Lowercase hex digit for `n < 16`. -/
def lowerHexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x61 + (n - 10))

private theorem lowerHexDigitChar_isASCII (n : Nat) (hn : n < 16) :
    isASCII (lowerHexDigitChar n) = true := by
  unfold lowerHexDigitChar
  split <;> simp only [isASCII, decide_eq_true_eq]
  · have hlt : 0x30 + n < 0xD800 := by omega
    rw [char_ofNat_toNat_lt (Or.inl hlt)]; omega
  · have hlt : 0x61 + (n - 10) < 0xD800 := by omega
    rw [char_ofNat_toNat_lt (Or.inl hlt)]; omega

private def natToLowerHexAux (fuel n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => if acc.isEmpty then ['0'] else acc
  | fuel' + 1 =>
      let d := lowerHexDigitChar (n % 16)
      let q := n / 16
      if q == 0 then d :: acc
      else natToLowerHexAux fuel' q (d :: acc)

private theorem natToLowerHexAux_isASCII (fuel n : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, isASCII c = true) :
    ∀ c ∈ natToLowerHexAux fuel n acc, isASCII c = true := by
  induction fuel generalizing n acc with
  | zero =>
      unfold natToLowerHexAux
      split
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; decide
      · exact hacc
  | succ fuel' ih =>
      unfold natToLowerHexAux
      dsimp only
      have hd : isASCII (lowerHexDigitChar (n % 16)) = true :=
        lowerHexDigitChar_isASCII (n % 16) (Nat.mod_lt _ (by omega))
      have hacc' : ∀ c ∈ lowerHexDigitChar (n % 16) :: acc, isASCII c = true := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hd
        · exact hacc c hmem
      split
      · exact hacc'
      · exact ih (n / 16) _ hacc'

/-- Shortest lowercase hexadecimal representation of a natural number. -/
def natToLowerHex (n : Nat) : String :=
  String.ofList (natToLowerHexAux (n + 1) n [])

theorem natToLowerHex_isASCII (n : Nat) : isASCIIString (natToLowerHex n) = true := by
  simp only [natToLowerHex, isASCIIString, String.toList_ofList, List.all_eq_true]
  exact natToLowerHexAux_isASCII (n + 1) n [] (fun _ h => by cases h)

private def natToDecAux (fuel n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => if acc.isEmpty then ['0'] else acc
  | fuel' + 1 =>
      let d := Char.ofNat (0x30 + n % 10)
      let q := n / 10
      if q == 0 then d :: acc
      else natToDecAux fuel' q (d :: acc)

private theorem natToDecAux_isASCII (fuel n : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, isASCII c = true) :
    ∀ c ∈ natToDecAux fuel n acc, isASCII c = true := by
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
      have hd : isASCII (Char.ofNat (0x30 + n % 10)) = true := by
        simp only [isASCII, decide_eq_true_eq]
        have hlt : 0x30 + n % 10 < 0xD800 := by omega
        rw [char_ofNat_toNat_lt (Or.inl hlt)]; omega
      have hacc' : ∀ c ∈ Char.ofNat (0x30 + n % 10) :: acc, isASCII c = true := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hd
        · exact hacc c hmem
      split
      · exact hacc'
      · exact ih (n / 10) _ hacc'

/-- Decimal serialization of a natural number (`serialize an integer`). -/
def natToDec (n : Nat) : String :=
  String.ofList (natToDecAux (n + 1) n [])

theorem natToDec_isASCII (n : Nat) : isASCIIString (natToDec n) = true := by
  simp only [natToDec, isASCIIString, String.toList_ofList, List.all_eq_true]
  exact natToDecAux_isASCII (n + 1) n [] (fun _ h => by cases h)

/-- `IPv4 serializer` (`#concept-ipv4-serializer`). -/
def ipv4Serializer (address : UInt32) : String :=
  let n := address.toNat
  let b3 := n % 256
  let b2 := (n / 256) % 256
  let b1 := (n / 65536) % 256
  let b0 := (n / 16777216) % 256
  natToDec b0 ++ "." ++ natToDec b1 ++ "." ++ natToDec b2 ++ "." ++ natToDec b3

theorem ipv4Serializer_isASCII (address : UInt32) :
    isASCIIString (ipv4Serializer address) = true := by
  unfold ipv4Serializer
  exact isASCIIString_append
    (isASCIIString_append
      (isASCIIString_append
        (isASCIIString_append
          (isASCIIString_append
            (isASCIIString_append (natToDec_isASCII _) (by decide))
            (natToDec_isASCII _))
          (by decide))
        (natToDec_isASCII _))
      (by decide))
    (natToDec_isASCII _)

private def ipv6CompressedLoop (pieces : List UInt16) (idx : Nat)
    (longestIndex : Option Nat) (longestSize : Nat)
    (foundIndex : Option Nat) (foundSize : Nat) : Option Nat :=
  if h : idx ≥ 8 then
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

/-- `find the IPv6 address compressed piece index` (`#find-the-ipv6-address-compressed-piece-index`). -/
def ipv6CompressedPieceIndex (pieces : List UInt16) : Option Nat :=
  ipv6CompressedLoop pieces 0 none 1 none 0

private def ipv6SerializerLoop (pieces : List UInt16) (compress : Option Nat) (idx : Nat)
    (ignore0 : Bool) (output : String) : String :=
  if _h : idx ≥ 8 then
    output
  else if ignore0 && ((pieces[idx]?.getD 0) == 0) then
    ipv6SerializerLoop pieces compress (idx + 1) ignore0 output
  else if compress == some idx then
    ipv6SerializerLoop pieces compress (idx + 1) true
      (output ++ (if idx == 0 then "::" else ":"))
  else
    ipv6SerializerLoop pieces compress (idx + 1) false
      ((output ++ natToLowerHex (pieces[idx]?.getD 0).toNat) ++ (if idx != 7 then ":" else ""))
termination_by 8 - idx

private theorem ipv6SerializerLoop_isASCII (pieces : List UInt16) (compress : Option Nat) (idx : Nat)
    (ignore0 : Bool) (output : String) (ho : isASCIIString output = true) :
    isASCIIString (ipv6SerializerLoop pieces compress idx ignore0 output) = true := by
  unfold ipv6SerializerLoop
  split
  · exact ho
  · split
    · exact ipv6SerializerLoop_isASCII pieces compress (idx + 1) ignore0 output ho
    · split
      · apply ipv6SerializerLoop_isASCII
        exact isASCIIString_append ho (by cases (idx == 0) <;> decide)
      · apply ipv6SerializerLoop_isASCII
        exact isASCIIString_append
          (isASCIIString_append ho (natToLowerHex_isASCII _))
          (by cases (idx != 7) <;> decide)
termination_by 8 - idx

/-- `IPv6 serializer` (`#concept-ipv6-serializer`, RFC 5952). -/
def ipv6Serializer (pieces : List UInt16) : String :=
  ipv6SerializerLoop pieces (ipv6CompressedPieceIndex pieces) 0 false ""

theorem ipv6Serializer_isASCII (pieces : List UInt16) :
    isASCIIString (ipv6Serializer pieces) = true :=
  ipv6SerializerLoop_isASCII pieces (ipv6CompressedPieceIndex pieces) 0 false "" (by decide)

/-- `host serializer` (`#concept-host-serializer`). -/
def hostSerializer : Host → String
  | .ipv4 addr => ipv4Serializer addr
  | .ipv6 pieces => "[" ++ ipv6Serializer pieces ++ "]"
  | .domain d => d
  | .opaque v => v
  | .empty => ""

/-- `URL path serializer` (`#url-path-serializer`). -/
def urlPathSerializer (u : URLRecord) : String :=
  match u.path with
  | .opaque op => op
  | .list segs => segs.foldl (fun acc seg => acc ++ "/" ++ seg) ""

theorem foldl_slash_isASCII (segs : List String) (acc : String)
    (hacc : isASCIIString acc = true) (hsegs : ∀ s ∈ segs, isASCIIString s = true) :
    isASCIIString (segs.foldl (fun a s => a ++ "/" ++ s) acc) = true := by
  induction segs generalizing acc with
  | nil => exact hacc
  | cons s rest ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact isASCIIString_append (isASCIIString_append hacc (by decide)) (hsegs s List.mem_cons_self)
      · intro s' hs'
        exact hsegs s' (List.mem_cons_of_mem _ hs')

/-- Authority and `/.` prefix serialization helper (`#concept-url-serializer`). -/
def serializeAuthority (out1 : String) (u : URLRecord) : String :=
  match u.host with
  | some h =>
      let withAuth :=
        if u.includesCredentials then
          let pwdPart := if u.password != "" then ":" ++ u.password else ""
          out1 ++ "//" ++ u.username ++ pwdPart ++ "@"
        else
          out1 ++ "//"
      let withHost := withAuth ++ hostSerializer h
      match u.port with
      | some p => withHost ++ ":" ++ natToDec p.toNat
      | none => withHost
  | none =>
      match u.path with
      | .list (s0 :: _ :: _) => if s0 == "" then out1 ++ "/." else out1
      | _ => out1

/-- `URL serializer` (`#concept-url-serializer`). -/
def urlSerializer (u : URLRecord) (excludeScheme : Bool := false)
    (excludeFragment : Bool := false) : String :=
  let out1 := if !excludeScheme then u.scheme ++ ":" else ""
  let out3 := serializeAuthority out1 u ++ urlPathSerializer u
  let out4 :=
    match u.query with
    | some q => out3 ++ "?" ++ q
    | none => out3
  if !excludeFragment then
    match u.fragment with
    | some f => out4 ++ "#" ++ f
    | none => out4
  else
    out4

theorem isURLSchemeString_isASCII (s : String) (h : isURLSchemeString s = true) :
    isASCIIString s = true := by
  cases hcs : s.toList with
  | nil => simp [isURLSchemeString, hcs] at h
  | cons c0 rest =>
      simp only [isURLSchemeString, hcs, Bool.and_eq_true, List.all_eq_true] at h
      simp only [isASCIIString, hcs, List.all_cons, List.all_eq_true, Bool.and_eq_true]
      refine ⟨?_, fun c hc => ?_⟩
      · have hc0 := h.1
        simp only [isASCIIAlpha, isASCIIUpperAlpha, isASCIILowerAlpha, isASCII, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq] at hc0 ⊢
        omega
      · have hch := h.2 c hc
        simp only [isSchemeContChar, isASCIIAlnum, isASCIIAlpha, isASCIIUpperAlpha,
          isASCIILowerAlpha, isASCIIDigit, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq] at hch
        rcases hch with ((((h1 | h1) | h1) | rfl) | rfl) | rfl <;>
          simp only [isASCII, decide_eq_true_eq] <;> first | decide | omega

end URL.Proofs
