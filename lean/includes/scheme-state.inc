<pre class="highlight" data-language="lean">/-- `scheme state` (`#scheme-state`). -/
def schemeState (c : Option Char) (remaining : List Char) (base : Option URLRecord)
    (stateOverride : Option <a for="StepM">ParserState</a>) : <a for="StepM">StepM</a> Unit := do
  match c with
  | some ch =&gt;
      if isSchemeContChar ch then
        <a for="StepM">appendBuffer</a> (asciiLowerChar ch)
        <a for="StepM">stay</a>
      else if ch == ':' then
        let schemeStr ← <a for="StepM">getBufferString</a>
        if stateOverride.isSome then
          let url ← <a for="StepM">getURL</a>
          if (url.isSpecial &amp;&amp; !isSpecialScheme schemeStr) ||
             (!url.isSpecial &amp;&amp; isSpecialScheme schemeStr) ||
             ((url.includesCredentials || url.port.isSome) &amp;&amp; schemeStr == "file") ||
             (url.scheme == "file" &amp;&amp; url.host == some .empty) then
            <a for="StepM">finish</a>
          <a for="StepM">setScheme</a> schemeStr
          if defaultPort schemeStr == url.port then
            <a for="StepM">setPort</a> none
          <a for="StepM">finish</a>
        <a for="StepM">setScheme</a> schemeStr
        <a for="StepM">clearBuffer</a>
        let url ← <a for="StepM">getURL</a>
        if url.scheme == "file" then
          if !<a for="StepM">remainingStartsWithDoubleSlash</a> remaining then
            <a for="StepM">validationError</a> <a lt="special-scheme-missing-following-solidus">.specialSchemeMissingFollowingSolidus</a>
          <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="file state">.file</a>
        else if url.isSpecial then
          match base with
          | some b =&gt;
              if b.scheme == url.scheme then
                <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="special relative or authority state">.specialRelativeOrAuthority</a>
              else
                <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="special authority slashes state">.specialAuthoritySlashes</a>
          | none =&gt; <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="special authority slashes state">.specialAuthoritySlashes</a>
        else if <a for="StepM">remainingStartsWith</a> '/' remaining then
          <a for="StepM">skipOneTo</a> <a for="basic URL parser" lt="path or authority state">.pathOrAuthority</a>
        else
          <a for="StepM">setOpaquePath</a> ""
          <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="opaque path state">.opaquePath</a>
      else if stateOverride.isNone then
        <a for="StepM">clearBuffer</a>
        <a for="StepM">startOverIn</a> <a for="basic URL parser" lt="no scheme state">.noScheme</a>
      else
        <a for="StepM">fail</a>
  | none =&gt;
      if stateOverride.isNone then
        <a for="StepM">clearBuffer</a>
        <a for="StepM">startOverIn</a> <a for="basic URL parser" lt="no scheme state">.noScheme</a>
      else
        <a for="StepM">fail</a>
</pre>
