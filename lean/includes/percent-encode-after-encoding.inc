<pre class="highlight" data-language="lean">/-- One encoder output item: either encoded bytes or an unencodable code point error. -/
inductive EncodeStep where
  | bytes (bs : List UInt8)
  | unencodable (cp : Nat)

/-- Encode one step produced by a document encoder (`#string-percent-encode-after-encoding`). -/
def encodeStepChars (percentEncodeSet : UInt8 → Bool) (spaceAsPlus : Bool) :
    EncodeStep → List Char
  | .unencodable cp =&gt;
      "%26%23".toList ++ (toString cp).toList ++ "%3B".toList
  | .bytes bs =&gt;
      bs.flatMap fun byte =&gt;
        if spaceAsPlus &amp;&amp; byte == 0x20 then ['+']
        else if !percentEncodeSet byte then [Char.ofNat byte.toNat]
        else percentEncodeByteList byte

/-- Percent-encode bytes produced by a document encoding (`#string-percent-encode-after-encoding`). -/
def percentEncodeAfterEncoding
    (encodeChunk : List Char → List EncodeStep)
    (input : String)
    (percentEncodeSet : UInt8 → Bool)
    (spaceAsPlus : Bool := false) : String :=
  let steps := encodeChunk input.toList
  String.ofList (steps.flatMap (encodeStepChars percentEncodeSet spaceAsPlus))
</pre>
