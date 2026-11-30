<pre class="highlight" data-language="lean">/-- Percent-encode a single byte as `'%'` followed by two uppercase ASCII hex digits. -/
def percentEncodeByteList (byte : UInt8) : List Char :=
  ['%', upperHexDigitChar (byte.toNat / 16), upperHexDigitChar (byte.toNat % 16)]

def percentEncodeByte (byte : UInt8) : String :=
  String.ofList (percentEncodeByteList byte)
</pre>
