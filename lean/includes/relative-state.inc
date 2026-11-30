<pre class="highlight" data-language="lean">/-- `relative state` (`#relative-state`). -/
def relativeState (c : Option Char) (base : Option URLRecord) : <a for="StepM">StepM</a> Unit := do
  match base with
  | none =&gt; <a for="StepM">fail</a>
  | some b =&gt;
      <a for="StepM">setScheme</a> b.scheme
      let url ← <a for="StepM">getURL</a>
      if c == some '/' then
        <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="relative slash state">.relativeSlash</a>
      else if url.isSpecial &amp;&amp; c == some '\\' then
        <a for="StepM">validationError</a> <a lt="invalid-reverse-solidus">.invalidReverseSolidus</a>
        <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="relative slash state">.relativeSlash</a>
      else
        <a for="StepM">copyAuthorityPathQueryFrom</a> b
        if c == some '?' then
          <a for="StepM">setQuery</a> (some "")
          <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="query state">.query</a>
        else if c == some '#' then
          <a for="StepM">setFragment</a> (some "")
          <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="fragment state">.fragment</a>
        else if c.isSome then
          <a for="StepM">setQuery</a> none
          <a for="StepM">shortenURLPath</a>
          <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path state">.path</a>
        else
          <a for="StepM">finish</a>
</pre>
