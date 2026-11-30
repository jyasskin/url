<pre class="highlight" data-language="lean">/-- Percent-decode a byte sequence (`#percent-decode`). -/
def percentDecodeBytes : List UInt8 → List UInt8
  | [] =&gt; []
  | byte :: rest =&gt;
      if byte == 0x25 then
        match rest with
        | b1 :: b2 :: tail =&gt;
            if isASCIIHexByte b1 &amp;&amp; isASCIIHexByte b2 then
              UInt8.ofNat (hexByteVal b1 * 16 + hexByteVal b2) :: percentDecodeBytes tail
            else
              byte :: percentDecodeBytes (b1 :: b2 :: tail)
        | [] =&gt; [byte]
        | [b1] =&gt; [byte, b1]
      else
        byte :: percentDecodeBytes rest
termination_by bs =&gt; bs.length
</pre>
