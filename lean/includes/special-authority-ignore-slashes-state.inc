<pre class="highlight" data-language="lean">/-- `special authority ignore slashes state` (`#special-authority-ignore-slashes-state`). -/
def specialAuthorityIgnoreSlashesState (c : Option Char) : <a for="StepM">StepM</a> Unit := do
  if c != some '/' &amp;&amp; c != some '\\' then
    <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="authority state">.authority</a>
  else
    <a for="StepM">validationError</a> <a lt="special-scheme-missing-following-solidus">.specialSchemeMissingFollowingSolidus</a>
    <a for="StepM">stay</a>
</pre>
