<pre class="highlight" data-language="lean">/-- `relative slash state` (`#relative-slash-state`). -/
def relativeSlashState (c : Option Char) (base : Option URLRecord) : <a for="StepM">StepM</a> Unit := do
  let url ← <a for="StepM">getURL</a>
  if url.isSpecial &amp;&amp; (c == some '/' || c == some '\\') then
    if c == some '\\' then
      <a for="StepM">validationError</a> <a lt="invalid-reverse-solidus">.invalidReverseSolidus</a>
    <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="special authority ignore slashes state">.specialAuthorityIgnoreSlashes</a>
  else if c == some '/' then
    <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="authority state">.authority</a>
  else
    match base with
    | none =&gt; <a for="StepM">fail</a>
    | some b =&gt;
        <a for="StepM">copyAuthorityFrom</a> b
        <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path state">.path</a>
</pre>
