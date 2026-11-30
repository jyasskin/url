<pre class="highlight" data-language="lean">/-- Shortest decimal string representing an octet `0..255`. -/
def isValidIPv4PartList (cs : List Char) : Bool :=
  !cs.isEmpty &amp;&amp; cs.all isASCIIDigit &amp;&amp; (cs.length == 1 || cs.head? != some '0') &amp;&amp;
    parseDecNatList cs ≤ 255

def isValidIPv4String (s : String) : Bool :=
  let parts := splitOnChar '.' s.toList
  parts.length == 4 &amp;&amp; parts.all isValidIPv4PartList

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
</pre>
