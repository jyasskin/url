<pre class="highlight" data-language="lean">/-- `file host state` (`#file-host-state`). -/
def fileHostState (oracle : DomainOracle) (c : Option Char)
    (stateOverride : Option <a for="StepM">ParserState</a>) : <a for="StepM">StepM</a> Unit := do
  let buf ← <a for="StepM">getBuffer</a>
  if c == none || c == some '/' || c == some '\\' || c == some '?' || c == some '#' then
    let bufStr := String.ofList buf
    if stateOverride.isNone &amp;&amp; isWindowsDriveLetter bufStr then
      <a for="StepM">validationError</a> <a lt="file-invalid-Windows-drive-letter-host">.fileInvalidWindowsDriveLetterHost</a>
      <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path state">.path</a>
    else if buf.isEmpty then
      <a for="StepM">setHost</a> (some .empty)
      if stateOverride.isSome then
        <a for="StepM">finish</a>
      <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path start state">.pathStart</a>
    else
      let host ← <a for="StepM">parseHostOrFail</a> oracle bufStr false
      let host := match host with | .domain "localhost" =&gt; .empty | _ =&gt; host
      <a for="StepM">setHost</a> (some host)
      if stateOverride.isSome then
        <a for="StepM">finish</a>
      <a for="StepM">clearBuffer</a>
      <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path start state">.pathStart</a>
  else
    if let some ch := c then
      <a for="StepM">appendBuffer</a> ch
    <a for="StepM">stay</a>
</pre>
