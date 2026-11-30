<pre class="highlight" data-language="lean">/-- `IPv4 number parser` (`#ipv4-number-parser`). Returns `(value, isNonDecimal)` or `none`. -/
def parseIPv4Number (input : String) : Option (Nat × Bool) :=
  let cs := input.toList
  if cs.isEmpty then
    none
  else
    let (radix, validationError, digits) :=
      match cs with
      | '0' :: 'x' :: rest =&gt; (16, true, rest)
      | '0' :: 'X' :: rest =&gt; (16, true, rest)
      | '0' :: d :: rest =&gt; (8, true, d :: rest)
      | _ =&gt; (10, false, cs)
    if digits.isEmpty then
      some (0, true)
    else if radix == 8 then
      if digits.all (fun c =&gt; '0' ≤ c &amp;&amp; c ≤ '7') then
        some (digits.foldl (fun acc c =&gt; acc * 8 + decDigitVal c) 0, validationError)
      else
        none
    else if radix == 16 then
      if digits.all isASCIIHexDigit then
        some (parseHexNatList digits, validationError)
      else
        none
    else
      if digits.all isASCIIDigit then
        some (parseDecNatList digits, validationError)
      else
        none
</pre>
