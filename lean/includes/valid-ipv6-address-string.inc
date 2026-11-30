<pre class="highlight" data-language="lean">/-- Shortest lowercase/uppercase hex string representing `0..0xFFFF`. -/
def isValidIPv6PieceList (cs : List Char) : Bool :=
  !cs.isEmpty &amp;&amp; cs.length ≤ 4 &amp;&amp; cs.all isASCIIHexDigit &amp;&amp; (cs.length == 1 || cs.head? != some '0')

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
  | .piecesAndIPv4 pre _ =&gt; pre.effLen + 2
  | .ipv4Only _ =&gt; 2

inductive IPv6CompressedTail where
  | none
  | pieces (ps : ValidIPv6PiecesDerivation)
  | piecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation)
  deriving DecidableEq, Repr

def IPv6CompressedTail.effLen : IPv6CompressedTail → Nat
  | .none =&gt; 0
  | .pieces ps =&gt; ps.effLen
  | .piecesAndIPv4 pv4 =&gt; pv4.effLen

/-- A `valid IPv6-address string`: 8 pieces, effective length 8 with IPv4, or `::` compression (`≤ 7`). -/
inductive ValidIPv6Derivation where
  | fullPieces (pieces : ValidIPv6PiecesDerivation) (len8 : pieces.effLen = 8)
  | fullPiecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation) (len8 : pv4.effLen = 8)
  | compressed (pre : Option ValidIPv6PiecesDerivation) (post : IPv6CompressedTail)
      (lenLe7 : (pre.map (·.effLen) |&gt;.getD 0) + post.effLen ≤ 7)
  deriving DecidableEq, Repr
</pre>
