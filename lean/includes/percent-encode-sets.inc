<pre class="highlight" data-language="lean">def inC0ControlEncodeSet (b : UInt8) : Bool :=
  b ≤ 0x1F || b &gt; 0x7E

def inFragmentEncodeSet (b : UInt8) : Bool :=
  inC0ControlEncodeSet b || b == 0x20 || b == 0x22 || b == 0x3C || b == 0x3E || b == 0x60

def inQueryEncodeSet (b : UInt8) : Bool :=
  inC0ControlEncodeSet b || b == 0x20 || b == 0x22 || b == 0x23 || b == 0x3C || b == 0x3E

def inSpecialQueryEncodeSet (b : UInt8) : Bool :=
  inQueryEncodeSet b || b == 0x27

def inPathEncodeSet (b : UInt8) : Bool :=
  inQueryEncodeSet b || b == 0x3F || b == 0x5E || b == 0x60 || b == 0x7B || b == 0x7D

def inUserinfoEncodeSet (b : UInt8) : Bool :=
  inPathEncodeSet b || b == 0x2F || b == 0x3A || b == 0x3B || b == 0x3D ||
    b == 0x40 || (0x5B ≤ b &amp;&amp; b ≤ 0x5D) || b == 0x7C

def inComponentEncodeSet (b : UInt8) : Bool :=
  inUserinfoEncodeSet b || (0x24 ≤ b &amp;&amp; b ≤ 0x26) || b == 0x2B || b == 0x2C

def inFormUrlencodedEncodeSet (b : UInt8) : Bool :=
  inComponentEncodeSet b || b == 0x21 || (0x27 ≤ b &amp;&amp; b ≤ 0x29) || b == 0x7E
</pre>
