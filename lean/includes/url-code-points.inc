<pre class="highlight" data-language="lean">/-- `URL code point` (`#url-code-points`): ASCII alphanumeric, URL punctuation, or non-noncharacter
    code point in `U+00A0..U+10FFFD` (`Char` in Lean already excludes surrogates). -/
def isURLCodePoint (c : Char) : Bool :=
  if isASCIIAlnum c then true
  else if c == '!' || c == '$' || c == '&amp;' || c == '\'' || c == '(' || c == ')' ||
          c == '*' || c == '+' || c == ',' || c == '-' || c == '.' || c == '/' ||
          c == ':' || c == ';' || c == '=' || c == '?' || c == '@' || c == '_' || c == '~' then true
  else
    let cp := c.toNat
    0x00A0 ≤ cp &amp;&amp; cp ≤ 0x10FFFD &amp;&amp; !isNoncharacter c
</pre>
