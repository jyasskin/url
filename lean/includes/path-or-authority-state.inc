<pre class="highlight" data-language="lean">/-- `path or authority state` (`#path-or-authority-state`). -/
def pathOrAuthorityState (c : Option Char) : <a for="StepM">StepM</a> Unit := do
  if c == some '/' then
    <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="authority state">.authority</a>
  else
    <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path state">.path</a>
</pre>
