<pre class="highlight" data-language="lean">/-- `path state` (`#path-state`). -/
def pathState (c : Option Char) (remaining : List Char)
    (stateOverride : Option <a for="StepM">ParserState</a>) : <a for="StepM">StepM</a> Unit := do
  let url ← <a for="StepM">getURL</a>
  let buf ← <a for="StepM">getBuffer</a>
  if c == none || c == some '/' || (url.isSpecial &amp;&amp; c == some '\\') ||
      (stateOverride.isNone &amp;&amp; (c == some '?' || c == some '#')) then
    let isBackslash := url.isSpecial &amp;&amp; c == some '\\'
    if isBackslash then
      <a for="StepM">validationError</a> <a lt="invalid-reverse-solidus">.invalidReverseSolidus</a>
    let isSlashOrBackslash := c == some '/' || isBackslash
    let seg := String.ofList buf
    if isDoubleDotSegment seg then
      <a for="StepM">shortenURLPath</a>
      if !isSlashOrBackslash then
        <a for="StepM">appendPathSegment</a> ""
    else if isSingleDotSegment seg &amp;&amp; !isSlashOrBackslash then
      <a for="StepM">appendPathSegment</a> ""
    else if !isSingleDotSegment seg then
      let seg :=
        if url.scheme == "file" &amp;&amp; url.path == .list [] &amp;&amp; isWindowsDriveLetter seg then
          normalizeWindowsDriveLetter seg
        else
          seg
      <a for="StepM">appendPathSegment</a> seg
    <a for="StepM">clearBuffer</a>
    if c == some '?' then
      <a for="StepM">setQuery</a> (some "")
      <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="query state">.query</a>
    else if c == some '#' then
      <a for="StepM">setFragment</a> (some "")
      <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="fragment state">.fragment</a>
    else if c.isNone then
      <a for="StepM">finish</a>
    else
      <a for="StepM">stay</a>
  else
    if let some ch := c then
      <a for="StepM">validateURLUnit</a> ch remaining
      <a for="StepM">appendBufferStr</a> (utf8PercentEncodeChar ch inPathEncodeSet)
    <a for="StepM">stay</a>
</pre>
