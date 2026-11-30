<pre class="highlight" data-language="lean">/-- `authority state` (`#authority-state`). -/
def authorityState (c : Option Char) : <a for="StepM">StepM</a> Unit := do
  let url ← <a for="StepM">getURL</a>
  let buf ← <a for="StepM">getBuffer</a>
  if c == some '@' then
    <a for="StepM">validationError</a> <a lt="invalid-credentials">.invalidCredentials</a>
    let (pwdSeen', u', p') :=
      foldUserinfoBuffer (← <a for="StepM">getAtSignSeen</a>) (← <a for="StepM">getPasswordTokenSeen</a>) url.username url.password buf
    <a for="StepM">setAtSignSeen</a> true
    <a for="StepM">setPasswordTokenSeen</a> pwdSeen'
    <a for="StepM">modifyURL</a> fun u =&gt; { u with username := u', password := p' }
    <a for="StepM">clearBuffer</a>
    <a for="StepM">stay</a>
  else if c == none || c == some '/' || c == some '?' || c == some '#' ||
      (url.isSpecial &amp;&amp; c == some '\\') then
    if (← <a for="StepM">getAtSignSeen</a>) &amp;&amp; buf.isEmpty then
      <a for="StepM">validationError</a> <a lt="host-missing">.hostMissing</a>
      <a for="StepM">fail</a>
    <a for="StepM">rewindBufferTo</a> <a for="basic URL parser" lt="host state">.host</a>
  else
    if let some ch := c then
      <a for="StepM">appendBuffer</a> ch
    <a for="StepM">stay</a>
</pre>
