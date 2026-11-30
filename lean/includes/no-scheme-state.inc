<pre class="highlight" data-language="lean">/-- `no scheme state` (`#no-scheme-state`). -/
def noSchemeState (c : Option Char) (base : Option URLRecord) : <a for="StepM">StepM</a> Unit := do
  match base with
  | none =&gt;
      <a for="StepM">validationError</a> <a lt="missing-scheme-non-relative-URL">.missingSchemeNonRelativeURL</a>
      <a for="StepM">fail</a>
  | some b =&gt;
      if b.opaquePath then
        if c == some '#' then
          <a for="StepM">setURL</a> { scheme := b.scheme, path := b.path, query := b.query, fragment := some "" }
          <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="fragment state">.fragment</a>
        else
          <a for="StepM">validationError</a> <a lt="missing-scheme-non-relative-URL">.missingSchemeNonRelativeURL</a>
          <a for="StepM">fail</a>
      else if b.scheme != "file" then
        <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="relative state">.relative</a>
      else
        <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="file state">.file</a>
</pre>
