import URL.Spec.Types

/-!
# Host & URL Serializers (`URL/Spec/Serializer.lean`)

Pure executable serializers for `Host`, `URLPath`, and `URLRecord` matching `url.bs`
lines 1506-1645 and 3175-3271.
-/

namespace URL

/-! ## Lowercase Hex & IPv4/IPv6 Serializers (`url.bs` lines 1506-1645) -/

/-- Shortest lowercase hexadecimal representation of `n`. -/
def natToLowerHex (n : Nat) : String :=
  if n < 16 then String.singleton (lowerHexDigit n)
  else natToLowerHex (n / 16) ++ String.singleton (lowerHexDigit (n % 16))
termination_by n
decreasing_by
  omega

/-- `IPv4 serializer` (`url.bs` lines 1522-1545). -/
def ipv4Serializer (address : Nat) : String :=
  let rec go (i : Nat) (n : Nat) (acc : String) : String :=
    match i with
    | 0 => acc
    | k + 1 =>
      let part := toString (n % 256)
      let acc' := part ++ acc
      let acc'' := if k > 0 then "." ++ acc' else acc'
      go k (n / 256) acc''
  go 4 address ""

/-- `find the IPv6 address compressed piece index` (`url.bs` lines 1595-1644). -/
def ipv6CompressIndex (pieces : List Nat) : Option Nat :=
  let rec go (idx : Nat) (rem : List Nat)
      (longestIdx : Option Nat) (longestSize : Nat)
      (foundIdx : Option Nat) (foundSize : Nat) : Option Nat :=
    match rem with
    | [] =>
      if foundSize > longestSize then foundIdx else longestIdx
    | p :: rest =>
      if p != 0 then
        let (li, ls) :=
          if foundSize > longestSize then (foundIdx, foundSize)
          else (longestIdx, longestSize)
        go (idx + 1) rest li ls none 0
      else
        let fi := if foundIdx.isNone then some idx else foundIdx
        go (idx + 1) rest longestIdx longestSize fi (foundSize + 1)
  go 0 pieces none 1 none 0

/-- `IPv6 serializer` (without outer `[` `]`, `url.bs` lines 1547-1593). -/
def ipv6Serializer (pieces : List Nat) : String :=
  let compress := ipv6CompressIndex pieces
  let rec go (idx : Nat) (rem : List Nat) (ignore0 : Bool) (acc : String) : String :=
    match rem with
    | [] => acc
    | p :: rest =>
      if ignore0 && p == 0 then
        go (idx + 1) rest true acc
      else
        let ignore0' := if ignore0 then false else ignore0
        if compress == some idx then
          let sep := if idx == 0 then "::" else ":"
          go (idx + 1) rest true (acc ++ sep)
        else
          let acc1 := acc ++ natToLowerHex p
          let acc2 := if idx != 7 then acc1 ++ ":" else acc1
          go (idx + 1) rest ignore0' acc2
  go 0 pieces false ""

/-- `host serializer` (`url.bs` lines 1506-1520). -/
def hostSerializer : Host → String
  | .domain d => d
  | .ipv4 n => ipv4Serializer n
  | .ipv6 ps => "[" ++ ipv6Serializer ps ++ "]"
  | .opaque s => s
  | .empty => ""

/-! ## URL Path & URL Serializers (`url.bs` lines 3175-3271) -/

/-- `URL path serializer` (`url.bs` lines 3253-3271). -/
def urlPathSerializer (path : URLPath) : String :=
  match path with
  | .opaque seg => seg
  | .segments segs => String.join (segs.map ("/" ++ ·))

/-- `URL serializer` (`url.bs` lines 3177-3233). -/
def urlSerializer (url : URLRecord) (excludeScheme : Bool := false)
    (excludeFragment : Bool := false) : String :=
  let out0 := if excludeScheme then "" else url.scheme ++ ":"
  let out1 :=
    match url.host with
    | some h =>
      let auth := "//" ++
        (if url.includesCredentials then
          url.username ++ (if url.password != "" then ":" ++ url.password else "") ++ "@"
        else "") ++
        hostSerializer h ++
        (match url.port with
        | some p => ":" ++ toString p
        | none => "")
      out0 ++ auth
    | none =>
      let needDot :=
        !url.hasOpaquePath && url.pathList.length > 1 && url.pathList[0]? == some ""
      if needDot then out0 ++ "/." else out0
  let out2 := out1 ++ urlPathSerializer url.path
  let out3 :=
    match url.query with
    | some q => out2 ++ "?" ++ q
    | none => out2
  if !excludeFragment then
    match url.fragment with
    | some f => out3 ++ "#" ++ f
    | none => out3
  else
    out3

end URL
