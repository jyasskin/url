<pre class="highlight" data-language="lean">/-- `query state` (`#query-state`). -/
def queryState (codec : QueryCodec) (c : Option Char) (remaining : List Char)
    (stateOverride : Option <a for="StepM">ParserState</a>) : <a for="StepM">StepM</a> Unit := do
  let url ← <a for="StepM">getURL</a>
  let buf ← <a for="StepM">getBuffer</a>
  if (stateOverride.isNone &amp;&amp; c == some '#') || c.isNone then
    let encoded := <a for="StepM">encodeQueryForScheme</a> codec url.scheme (String.ofList buf)
    <a for="StepM">appendQuery</a> encoded
    <a for="StepM">clearBuffer</a>
    if c == some '#' then
      <a for="StepM">setFragment</a> (some "")
      <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="fragment state">.fragment</a>
    <a for="StepM">finish</a>
  else
    if let some ch := c then
      <a for="StepM">validateURLUnit</a> ch remaining
      <a for="StepM">appendBuffer</a> ch
    <a for="StepM">stay</a>
</pre>
