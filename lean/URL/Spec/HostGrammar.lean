import URL.Spec.HostParser

/-!
Normative specification for `#host-writing`:
- `ValidHost` (`valid host string`)
- `isValidDomain`, `ValidDomain` (`valid domain`, `valid domain string`)
- `ValidIPv4` (`valid IPv4-address string`)
- `ValidIPv6` (`valid IPv6-address string` and piece sub-productions)
- `ValidOpaqueHost` (`valid opaque-host string`)
plus canonical rendering (`renderHost`, `renderOpaqueHost`) and evaluation (`evalHostGrammar`).
-/

namespace URL.Spec

/-! ## IPv4 Grammar (`#valid-ipv4-address-string`) -/

-- #region valid-ipv4-address-string
/-- Shortest decimal string representing an octet `0..255`. -/
def isValidIPv4PartList (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all isASCIIDigit && (cs.length == 1 || cs.head? != some '0') &&
    parseDecNatList cs ≤ 255

def isValidIPv4String (s : String) : Bool :=
  let parts := splitOnChar '.' s.toList
  parts.length == 4 && parts.all isValidIPv4PartList

structure ValidIPv4Part where
  chars : List Char
  valid : isValidIPv4PartList chars = true
  deriving DecidableEq, Repr

/-- A `valid IPv4-address string`: four decimal octets `0..255` separated by `'.'`. -/
structure ValidIPv4Derivation where
  p1 : ValidIPv4Part
  p2 : ValidIPv4Part
  p3 : ValidIPv4Part
  p4 : ValidIPv4Part
  deriving DecidableEq, Repr
-- #endregion valid-ipv4-address-string

/-! ## IPv6 Grammar (`#valid-ipv6-address-string`) -/

-- #region valid-ipv6-address-string
/-- Shortest lowercase/uppercase hex string representing `0..0xFFFF`. -/
def isValidIPv6PieceList (cs : List Char) : Bool :=
  !cs.isEmpty && cs.length ≤ 4 && cs.all isASCIIHexDigit && (cs.length == 1 || cs.head? != some '0')

/-- A `valid IPv6-piece string`. -/
structure ValidIPv6Piece where
  chars : List Char
  valid : isValidIPv6PieceList chars = true
  deriving DecidableEq, Repr

/-- A `valid IPv6-pieces string`: one or more `valid IPv6-piece strings` separated by `':'`. -/
structure ValidIPv6PiecesDerivation where
  pieces : List ValidIPv6Piece
  nonEmpty : pieces ≠ []
  deriving DecidableEq, Repr

/-- A `valid IPv6-pieces-and-IPv4 string`: `pieces:ipv4` or `ipv4`. -/
inductive ValidIPv6PiecesAndIPv4Derivation where
  | piecesAndIPv4 (prefixPieces : ValidIPv6PiecesDerivation) (ipv4 : ValidIPv4Derivation)
  | ipv4Only (ipv4 : ValidIPv4Derivation)
  deriving DecidableEq, Repr

def ValidIPv6PiecesDerivation.effLen (d : ValidIPv6PiecesDerivation) : Nat :=
  d.pieces.length

def ValidIPv6PiecesAndIPv4Derivation.effLen : ValidIPv6PiecesAndIPv4Derivation → Nat
  | .piecesAndIPv4 pre _ => pre.effLen + 2
  | .ipv4Only _ => 2

inductive IPv6CompressedTail where
  | none
  | pieces (ps : ValidIPv6PiecesDerivation)
  | piecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation)
  deriving DecidableEq, Repr

def IPv6CompressedTail.effLen : IPv6CompressedTail → Nat
  | .none => 0
  | .pieces ps => ps.effLen
  | .piecesAndIPv4 pv4 => pv4.effLen

/-- A `valid IPv6-address string`: 8 pieces, effective length 8 with IPv4, or `::` compression (`≤ 7`). -/
inductive ValidIPv6Derivation where
  | fullPieces (pieces : ValidIPv6PiecesDerivation) (len8 : pieces.effLen = 8)
  | fullPiecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation) (len8 : pv4.effLen = 8)
  | compressed (pre : Option ValidIPv6PiecesDerivation) (post : IPv6CompressedTail)
      (lenLe7 : (pre.map (·.effLen) |>.getD 0) + post.effLen ≤ 7)
  deriving DecidableEq, Repr
-- #endregion valid-ipv6-address-string

/-! ## Domain, Host, and Opaque-Host Grammars -/

-- #region valid-domain
/-- `valid domain` predicate (`#valid-domain`). -/
def isValidDomain (oracle : DomainOracle) (input : String) : Bool :=
  match (domainParser oracle input true).value with
  | none => false
  | some domain => !endsInNumber domain

/-- A `valid domain string` (`#valid-domain-string`). -/
structure ValidDomainDerivation (oracle : DomainOracle) where
  raw : String
  ascii : String
  strictValid : oracle.toASCII raw true = some ascii
  noEndsInNumber : endsInNumber ascii = false
  deriving DecidableEq, Repr
-- #endregion valid-domain

-- #region valid-host-string
/-- A `valid host string` (`#valid-host-string`): domain, IPv4, or bracketed IPv6. -/
inductive ValidHostDerivation (oracle : DomainOracle) where
  | domain (d : ValidDomainDerivation oracle)
  | ipv4 (v4 : ValidIPv4Derivation)
  | ipv6 (v6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr
-- #endregion valid-host-string

-- #region valid-opaque-host-string
/-- A `valid opaque-host string` (`#valid-opaque-host-string`). -/
inductive ValidOpaqueHostDerivation where
  | units (us : List URLUnit) (nonEmpty : us ≠ [])
      (allValid : ∀ u ∈ us, u.valid isForbiddenHostCP = true)
  | ipv6 (v6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr
-- #endregion valid-opaque-host-string

/-! ## Canonical Rendering and Component Evaluation -/

def ValidIPv4Part.val (p : ValidIPv4Part) : Nat :=
  parseDecNatList p.chars

def ValidIPv4Derivation.renderList (d : ValidIPv4Derivation) : List Char :=
  List.intercalate ['.'] [d.p1.chars, d.p2.chars, d.p3.chars, d.p4.chars]

def ValidIPv4Derivation.render (d : ValidIPv4Derivation) : String :=
  String.ofList d.renderList

def ValidIPv4Derivation.eval (d : ValidIPv4Derivation) : UInt32 :=
  UInt32.ofNat (d.p1.val * 16777216 + d.p2.val * 65536 + d.p3.val * 256 + d.p4.val)

def ValidIPv4Derivation.highPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p1.val * 256 + d.p2.val)

def ValidIPv4Derivation.lowPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p3.val * 256 + d.p4.val)

def ValidIPv6Piece.val (p : ValidIPv6Piece) : UInt16 :=
  UInt16.ofNat (parseHexNatList p.chars)

def ValidIPv6PiecesDerivation.vals (d : ValidIPv6PiecesDerivation) : List UInt16 :=
  d.pieces.map (·.val)

def ValidIPv6PiecesDerivation.renderList (d : ValidIPv6PiecesDerivation) : List Char :=
  List.intercalate [':'] (d.pieces.map (·.chars))

def ValidIPv6PiecesAndIPv4Derivation.vals : ValidIPv6PiecesAndIPv4Derivation → List UInt16
  | .piecesAndIPv4 pre v4 => pre.vals ++ [v4.highPiece, v4.lowPiece]
  | .ipv4Only v4 => [v4.highPiece, v4.lowPiece]

def ValidIPv6PiecesAndIPv4Derivation.renderList : ValidIPv6PiecesAndIPv4Derivation → List Char
  | .piecesAndIPv4 pre v4 => pre.renderList ++ ':' :: v4.renderList
  | .ipv4Only v4 => v4.renderList

def IPv6CompressedTail.vals : IPv6CompressedTail → List UInt16
  | .none => []
  | .pieces ps => ps.vals
  | .piecesAndIPv4 pv4 => pv4.vals

def IPv6CompressedTail.renderList : IPv6CompressedTail → List Char
  | .none => []
  | .pieces ps => ps.renderList
  | .piecesAndIPv4 pv4 => pv4.renderList

def ValidIPv6Derivation.renderList : ValidIPv6Derivation → List Char
  | .fullPieces ps _ => ps.renderList
  | .fullPiecesAndIPv4 pv4 _ => pv4.renderList
  | .compressed pre post _ =>
      (pre.map (·.renderList) |>.getD []) ++ [':', ':'] ++ post.renderList

def ValidIPv6Derivation.render (d : ValidIPv6Derivation) : String :=
  String.ofList d.renderList

def ValidIPv6Derivation.eval : ValidIPv6Derivation → List UInt16
  | .fullPieces ps _ => ps.vals
  | .fullPiecesAndIPv4 pv4 _ => pv4.vals
  | .compressed pre post _ =>
      let preVals := pre.map (·.vals) |>.getD []
      let preLen := pre.map (·.effLen) |>.getD 0
      preVals ++ List.replicate (8 - preLen - post.effLen) 0 ++ post.vals

def renderHost {oracle : DomainOracle} : ValidHostDerivation oracle → String
  | .domain d => d.raw
  | .ipv4 v4 => v4.render
  | .ipv6 v6 => "[" ++ v6.render ++ "]"

def evalHostGrammar {oracle : DomainOracle} : ValidHostDerivation oracle → Host
  | .domain d => .domain d.ascii
  | .ipv4 v4 => .ipv4 v4.eval
  | .ipv6 v6 => .ipv6 v6.eval

def renderOpaqueHost : ValidOpaqueHostDerivation → String
  | .units us _ _ => renderURLUnits us
  | .ipv6 v6 => "[" ++ v6.render ++ "]"

def evalOpaqueHostGrammar : ValidOpaqueHostDerivation → Host
  | .units us _ _ => .opaque (utf8PercentEncodeString (renderURLUnits us) inC0ControlEncodeSet)
  | .ipv6 v6 => .ipv6 v6.eval

end URL.Spec
