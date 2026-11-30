<pre class="highlight" data-language="lean">/-- A single `URL unit` (`#url-units`): either a `URL code point` or a `percent-encoded byte`. -/
inductive URLUnit where
  | cp (c : Char)
  | pct (h1 h2 : Char)
  deriving DecidableEq, Repr, Inhabited

/-- Whether a `URLUnit` is allowed when excluding characters matching `excluded`. -/
def URLUnit.valid (excluded : Char → Bool) : URLUnit → Bool
  | .cp c =&gt; isURLCodePoint c &amp;&amp; !excluded c
  | .pct h1 h2 =&gt; isASCIIHexDigit h1 &amp;&amp; isASCIIHexDigit h2 &amp;&amp; !excluded '%' &amp;&amp; !excluded h1 &amp;&amp; !excluded h2

def URLUnit.renderList : URLUnit → List Char
  | .cp c =&gt; [c]
  | .pct h1 h2 =&gt; ['%', h1, h2]

def renderURLUnitsList (units : List URLUnit) : List Char :=
  units.flatMap URLUnit.renderList

def renderURLUnits (units : List URLUnit) : String :=
  String.ofList (renderURLUnitsList units)
</pre>
