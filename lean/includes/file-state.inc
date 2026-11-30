<pre class="highlight" data-language="lean">/-- `file state` (`#file-state`). -/
def fileState (c : Option Char) (tailFromPtr : List Char) (base : Option URLRecord) : <a for="StepM">StepM</a> Unit := do
  <a for="StepM">setScheme</a> "file"
  <a for="StepM">setHost</a> (some .empty)
  if c == some '/' || c == some '\\' then
    if c == some '\\' then
      <a for="StepM">validationError</a> <a lt="invalid-reverse-solidus">.invalidReverseSolidus</a>
    <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="file slash state">.fileSlash</a>
  else
    match base with
    | some b =&gt;
        if b.scheme == "file" then
          <a for="StepM">modifyURL</a> fun u =&gt; { u with host := b.host, path := b.path, query := b.query }
          if c == some '?' then
            <a for="StepM">setQuery</a> (some "")
            <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="query state">.query</a>
          else if c == some '#' then
            <a for="StepM">setFragment</a> (some "")
            <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="fragment state">.fragment</a>
          else if c.isSome then
            <a for="StepM">setQuery</a> none
            if !startsWithWindowsDriveLetterList tailFromPtr then
              <a for="StepM">shortenURLPath</a>
            else
              <a for="StepM">validationError</a> <a lt="file-invalid-Windows-drive-letter">.fileInvalidWindowsDriveLetter</a>
              <a for="StepM">setPath</a> (.list [])
            <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path state">.path</a>
          else
            <a for="StepM">finish</a>
        else
          <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path state">.path</a>
    | none =&gt; <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path state">.path</a>
</pre>
