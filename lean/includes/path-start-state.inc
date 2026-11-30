<pre class="highlight" data-language="lean">/-- `path start state` (`#path-start-state`). -/
def pathStartState (c : Option Char) (stateOverride : Option <a for="StepM">ParserState</a>) : <a for="StepM">StepM</a> Unit := do
  let url ← <a for="StepM">getURL</a>
  if url.isSpecial then
    if c == some '\\' then
      <a for="StepM">validationError</a> <a lt="invalid-reverse-solidus">.invalidReverseSolidus</a>
    if c == some '/' || c == some '\\' then
      <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="path state">.path</a>
    else
      <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path state">.path</a>
  else if stateOverride.isNone &amp;&amp; c == some '?' then
    <a for="StepM">setQuery</a> (some "")
    <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="query state">.query</a>
  else if stateOverride.isNone &amp;&amp; c == some '#' then
    <a for="StepM">setFragment</a> (some "")
    <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="fragment state">.fragment</a>
  else if c.isSome then
    if c == some '/' then
      <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="path state">.path</a>
    else
      <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path state">.path</a>
  else
    if stateOverride.isSome &amp;&amp; url.host.isNone then
      <a for="StepM">appendPathSegment</a> ""
    <a for="StepM">finish</a>
</pre>
