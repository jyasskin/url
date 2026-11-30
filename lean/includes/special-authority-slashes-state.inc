<pre class="highlight" data-language="lean">/-- `special authority slashes state` (`#special-authority-slashes-state`). -/
def specialAuthoritySlashesState (c : Option Char) (remaining : List Char) : <a for="StepM">StepM</a> Unit := do
  if c == some '/' &amp;&amp; <a for="StepM">remainingStartsWith</a> '/' remaining then
    <a for="StepM">skipOneTo</a> <a for="basic URL parser" lt="special authority ignore slashes state">.specialAuthorityIgnoreSlashes</a>
  else
    <a for="StepM">validationError</a> <a lt="special-scheme-missing-following-solidus">.specialSchemeMissingFollowingSolidus</a>
    <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="special authority ignore slashes state">.specialAuthorityIgnoreSlashes</a>
</pre>
