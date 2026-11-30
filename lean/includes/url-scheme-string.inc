<pre class="highlight" data-language="lean">/-- Valid continuation code point after the initial ASCII alpha in a `URL-scheme string`. -/
def isSchemeContChar (c : Char) : Bool :=
  isASCIIAlnum c || c == '+' || c == '-' || c == '.'

def isURLSchemeString (s : String) : Bool :=
  match s.toList with
  | [] =&gt; false
  | c0 :: rest =&gt; isASCIIAlpha c0 &amp;&amp; rest.all isSchemeContChar

/-- A `URL-scheme string` (`#url-scheme-string`). -/
structure ValidURLScheme where
  raw : String
  valid : isURLSchemeString raw = true
  deriving DecidableEq, Repr
</pre>
