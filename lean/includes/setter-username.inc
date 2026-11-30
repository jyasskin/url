<pre class="highlight" data-language="lean">/-- `URL.username` setter (`#username-setter`). -/
def setUsernameAttr (url : URLRecord) (givenValue : String) : URLRecord :=
  if cannotHaveUsernamePasswordPort url then url
  else setUsername url givenValue
</pre>
