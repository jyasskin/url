<pre class="highlight" data-language="lean">/-- UTF-8 percent-encode a single scalar value (`#utf-8-percent-encode`). -/
def utf8PercentEncodeChar (scalarValue : Char) (percentEncodeSet : UInt8 → Bool) : String :=
  String.ofList (utf8PercentEncodeCharList percentEncodeSet scalarValue)

/-- UTF-8 percent-encode a scalar value string (`#string-utf-8-percent-encode`). -/
def utf8PercentEncodeString (input : String) (percentEncodeSet : UInt8 → Bool) : String :=
  percentEncodeAfterEncoding (fun cs =&gt; [.bytes (utf8EncodeList cs)]) input percentEncodeSet
</pre>
