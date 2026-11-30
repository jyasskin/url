import URL.Spec.HostParser

/-!
# Host Writing Grammar (`URL/Spec/HostGrammar.lean`)

Pure normative grammar derivations and compositional evaluation for `#host-writing`
(`url.bs` lines 1024-1099). All unambiguity and helper lemmas live in `URL/Proofs/HostGrammar.lean`.
-/

namespace URL

/-! ## IPv6 pieces (`url.bs` lines 1055-1084) -/

-- #region valid-ipv6-piece-string
/-- `valid IPv6-piece string` (`url.bs` lines 1074-1075):
    1 to 4 ASCII hex digits, with no leading `'0'` when length > 1. -/
def isValidIPv6Piece (s : String) : Bool :=
  match s.toList with
  | [] => false
  | [c] => isAsciiHexDigit c
  | c :: rest =>
    c != '0' && rest.length ≤ 3 && (c :: rest).all isAsciiHexDigit
-- #endregion valid-ipv6-piece-string

-- #region valid-ipv6-pieces-string
/-- `valid IPv6-pieces string` (`url.bs` lines 1071-1072):
    one or more `:`-separated `valid IPv6-piece string`s. -/
inductive ValidIPv6Pieces : String → Type
  | single (p : String) (hp : isValidIPv6Piece p = true) : ValidIPv6Pieces p
  | cons {s : String} (p rest : String) (hs : s = p ++ ":" ++ rest)
      (hp : isValidIPv6Piece p = true) (hrest : ValidIPv6Pieces rest) : ValidIPv6Pieces s

/-- Evaluate `ValidIPv6Pieces` into its sequence of 16-bit piece values. -/
def evalIPv6Pieces {s : String} : ValidIPv6Pieces s → List Nat
  | .single p _ => [parseHexDigits p.toList]
  | .cons p _ _ _ hrest => parseHexDigits p.toList :: evalIPv6Pieces hrest
-- #endregion valid-ipv6-pieces-string

/-- Helper predicate: whether a `Char` list contains two adjacent `':'` characters. -/
def hasDoubleColon : List Char → Bool
  | ':' :: ':' :: _ => true
  | _ :: rest => hasDoubleColon rest
  | [] => false

-- #region valid-ipv6-pieces-and-ipv4-string
/-- `valid IPv6-pieces-and-IPv4 string` (`url.bs` lines 1067-1069):
    optional (`valid IPv6-pieces string` followed by `':'`), followed by `valid IPv4-address string`. -/
inductive ValidIPv6PiecesAndIPv4 : String → Type
  | ipv4Only (s : String) (hv4 : IsValidIPv4String s) : ValidIPv6PiecesAndIPv4 s
  | piecesAndIPv4 {s : String} (lhs rhs : String) (hs : s = lhs ++ ":" ++ rhs)
      (hlhs : ValidIPv6Pieces lhs) (hrhs : IsValidIPv4String rhs) : ValidIPv6PiecesAndIPv4 s

/-- Evaluate `ValidIPv6PiecesAndIPv4` into 16-bit piece values (`effective piece length`). -/
def evalIPv6PiecesAndIPv4 {s : String} : ValidIPv6PiecesAndIPv4 s → List Nat
  | .ipv4Only _ _ =>
    let v := evalIPv4String s
    [v / 65536, v % 65536]
  | .piecesAndIPv4 _ rhs _ hlhs _ =>
    let v := evalIPv4String rhs
    evalIPv6Pieces hlhs ++ [v / 65536, v % 65536]
-- #endregion valid-ipv6-pieces-and-ipv4-string

-- #region valid-ipv6-address-string
/-- Prefix before `"::"` in a compressed IPv6 address. -/
inductive ValidIPv6Head : String → Type
  | empty : ValidIPv6Head ""
  | pieces {s : String} (d : ValidIPv6Pieces s) : ValidIPv6Head s

def evalIPv6Head {s : String} : ValidIPv6Head s → List Nat
  | .empty => []
  | .pieces d => evalIPv6Pieces d

/-- Suffix after `"::"` in a compressed IPv6 address. -/
inductive ValidIPv6Tail : String → Type
  | empty : ValidIPv6Tail ""
  | pieces {s : String} (d : ValidIPv6Pieces s) : ValidIPv6Tail s
  | piecesAndIPv4 {s : String} (d : ValidIPv6PiecesAndIPv4 s) : ValidIPv6Tail s

def evalIPv6Tail {s : String} : ValidIPv6Tail s → List Nat
  | .empty => []
  | .pieces d => evalIPv6Pieces d
  | .piecesAndIPv4 d => evalIPv6PiecesAndIPv4 d

/-- `valid IPv6-address string` (`url.bs` lines 1055-1065). -/
inductive ValidIPv6 : String → Type
  | pieces8 {s : String} (d : ValidIPv6Pieces s)
      (hlen : (evalIPv6Pieces d).length = 8) : ValidIPv6 s
  | piecesAndIPv4_8 {s : String} (d : ValidIPv6PiecesAndIPv4 s)
      (hlen : (evalIPv6PiecesAndIPv4 d).length = 8) : ValidIPv6 s
  | compressed {s : String} (l r : String) (hs : s = l ++ "::" ++ r)
      (hl : ValidIPv6Head l) (hr : ValidIPv6Tail r)
      (hlen : (evalIPv6Head hl).length + (evalIPv6Tail hr).length ≤ 7) : ValidIPv6 s

/-- Evaluate `ValidIPv6` into 8 16-bit integer pieces. -/
def evalIPv6 {s : String} : ValidIPv6 s → List Nat
  | .pieces8 d _ => evalIPv6Pieces d
  | .piecesAndIPv4_8 d _ => evalIPv6PiecesAndIPv4 d
  | .compressed _ _ _ hl hr _ =>
    evalIPv6Head hl ++
    List.replicate (8 - (evalIPv6Head hl).length - (evalIPv6Tail hr).length) 0 ++
    evalIPv6Tail hr
-- #endregion valid-ipv6-address-string

/-! ## Host and opaque-host grammars (`url.bs` lines 1026-1049, 1086-1098) -/

-- #region valid-host-string
/-- `valid host string` / `valid domain` / `valid domain string` (`url.bs` lines 1026-1049). -/
inductive ValidHostDerivation (u : UTS46) : String → Type
  | domain {s : String} (r : String) (hto : u.toASCII s true = some r)
      (hend : endsInNumber r = false) : ValidHostDerivation u s
  | ipv4 {s : String} (hv4 : IsValidIPv4String s) : ValidHostDerivation u s
  | ipv6 {s : String} (inner : String) (hs : s = "[" ++ inner ++ "]")
      (hv6 : ValidIPv6 inner) : ValidHostDerivation u s

/-- Compositional evaluation of `ValidHostDerivation` into `Host`. -/
def evalHostGrammar {u : UTS46} {s : String} : ValidHostDerivation u s → Host
  | .domain r _ _ => .domain r
  | .ipv4 _ => .ipv4 (evalIPv4String s)
  | .ipv6 _ _ hv6 => .ipv6 (evalIPv6 hv6)
-- #endregion valid-host-string

-- #region valid-opaque-host-string
/-- `valid opaque-host string` (`url.bs` lines 1086-1098):
    one or more URL units excluding forbidden host code points.
    (Bracketed IPv6 in opaque-host-and-port is handled via `ValidOpaqueHostOrIPv6`.) -/
inductive ValidOpaqueHostDerivation : String → Type
  | mk {s : String} (units : List URLUnit) (hs : s = URLUnit.toString units)
      (hne : units ≠ []) (hvalid : ValidURLUnits isForbiddenHostCodePoint units = true) :
      ValidOpaqueHostDerivation s

/-- Compositional evaluation of `ValidOpaqueHostDerivation` into `Host`. -/
def evalOpaqueHostGrammar {s : String} : ValidOpaqueHostDerivation s → Host
  | .mk _ _ _ _ => .opaque (utf8PercentEncode s inC0ControlEncodeSet)
-- #endregion valid-opaque-host-string

end URL
