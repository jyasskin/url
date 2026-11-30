<pre class="highlight" data-language="lean">/-- `host state` and `hostname state` (`#host-state`, `#hostname-state`). -/
def hostState (oracle : DomainOracle) (c : Option Char)
    (stateOverride : Option <a for="StepM">ParserState</a>) : <a for="StepM">StepM</a> Unit := do
  let url ← <a for="StepM">getURL</a>
  let buf ← <a for="StepM">getBuffer</a>
  if stateOverride.isSome &amp;&amp; url.scheme == "file" then
    <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="file host state">.fileHost</a>
  else if c == some ':' &amp;&amp; !(← <a for="StepM">getInsideBrackets</a>) then
    if buf.isEmpty then
      <a for="StepM">validationError</a> <a lt="host-missing">.hostMissing</a>
      <a for="StepM">fail</a>
    if stateOverride == some <a for="basic URL parser" lt="hostname state">.hostname</a> then
      <a for="StepM">fail</a>
    let host ← <a for="StepM">parseHostOrFail</a> oracle (String.ofList buf) (!url.isSpecial)
    <a for="StepM">setHost</a> (some host)
    <a for="StepM">clearBuffer</a>
    <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="port state">.port</a>
  else if c == none || c == some '/' || c == some '?' || c == some '#' ||
      (url.isSpecial &amp;&amp; c == some '\\') then
    if url.isSpecial &amp;&amp; buf.isEmpty then
      <a for="StepM">validationError</a> <a lt="host-missing">.hostMissing</a>
      <a for="StepM">fail</a>
    if stateOverride.isSome &amp;&amp; buf.isEmpty &amp;&amp; (url.includesCredentials || url.port.isSome) then
      <a for="StepM">fail</a>
    let host ← <a for="StepM">parseHostOrFail</a> oracle (String.ofList buf) (!url.isSpecial)
    <a for="StepM">setHost</a> (some host)
    <a for="StepM">clearBuffer</a>
    if stateOverride.isSome then
      <a for="StepM">finish</a>
    <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path start state">.pathStart</a>
  else
    if let some ch := c then
      if ch == '[' then <a for="StepM">setInsideBrackets</a> true
      else if ch == ']' then <a for="StepM">setInsideBrackets</a> false
      <a for="StepM">appendBuffer</a> ch
    <a for="StepM">stay</a>
</pre>
