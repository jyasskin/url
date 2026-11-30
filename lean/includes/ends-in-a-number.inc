<pre class="highlight" data-language="lean">/-- `ends in a number checker` (`#ends-in-a-number-checker`). -/
def endsInNumber (input : String) : Bool :=
  if input.isEmpty then
    false
  else
    let parts := splitOnChar '.' input.toList
    let parts := if parts.getLast? == some [] then parts.dropLast else parts
    match parts.getLast? with
    | none =&gt; false
    | some last =&gt;
        (!last.isEmpty &amp;&amp; last.all isASCIIDigit) ||
          (parseIPv4Number (String.ofList last)).isSome
</pre>
