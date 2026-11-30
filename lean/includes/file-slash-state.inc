<pre class="highlight" data-language="lean">/-- `file slash state` (`#file-slash-state`). -/
def fileSlashState (c : Option Char) (tailFromPtr : List Char)
    (base : Option URLRecord) : <a for="StepM">StepM</a> Unit := do
  if c == some '/' || c == some '\\' then
    if c == some '\\' then
      <a for="StepM">validationError</a> <a lt="invalid-reverse-solidus">.invalidReverseSolidus</a>
    <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="file host state">.fileHost</a>
  else
    if let some b := base then
      if b.scheme == "file" then
        <a for="StepM">setHost</a> b.host
        if !startsWithWindowsDriveLetterList tailFromPtr then
          if let .list (p0 :: _) := b.path then
            if isNormalizedWindowsDriveLetter p0 then
              <a for="StepM">appendPathSegment</a> p0
    <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path state">.path</a>
</pre>
