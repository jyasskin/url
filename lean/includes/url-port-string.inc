<pre class="highlight" data-language="lean">/-- A `URL-port string` is empty or ASCII digits forming a `UInt16`. -/
def isValidPortString (s : String) : Bool :=
  s == "" || (s.toList.all isASCIIDigit &amp;&amp; parseDecNatList s.toList ≤ 65535)

structure ValidURLPort where
  raw : String
  valid : isValidPortString raw = true
  deriving DecidableEq, Repr
</pre>
