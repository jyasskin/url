<pre class="highlight" data-language="lean">/-- Percent-decode a scalar value string by UTF-8 encoding it first (`#string-percent-decode`). -/
def percentDecodeString (input : String) : List UInt8 :=
  let bytes := utf8EncodeString input
  percentDecodeBytes bytes
</pre>
