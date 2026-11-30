<pre class="highlight" data-language="lean">/-- `URL.password` setter (`#password-setter`). -/
def setPasswordAttr (url : URLRecord) (givenValue : String) : URLRecord :=
  if cannotHaveUsernamePasswordPort url then url
  else setPassword url givenValue
</pre>
