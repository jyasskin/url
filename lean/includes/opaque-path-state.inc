<pre class="highlight" data-language="lean">/-- `opaque path state` (`#cannot-be-a-base-url-path-state`). -/
def opaquePathState (c : Option Char) (remaining : List Char) : <a for="StepM">StepM</a> Unit := do
  match c with
  | some '?' =&gt;
      <a for="StepM">setQuery</a> (some "")
      <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="query state">.query</a>
  | some '#' =&gt;
      <a for="StepM">setFragment</a> (some "")
      <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="fragment state">.fragment</a>
  | some ' ' =&gt;
      <a for="StepM">validationError</a> <a lt="invalid-URL-unit">.invalidURLUnit</a>
      if <a for="StepM">remainingStartsWith</a> '?' remaining || <a for="StepM">remainingStartsWith</a> '#' remaining then
        <a for="StepM">appendOpaquePath</a> "%20"
      else
        <a for="StepM">appendOpaquePath</a> " "
      <a for="StepM">stay</a>
  | some ch =&gt;
      <a for="StepM">validateURLUnit</a> ch remaining
      <a for="StepM">appendOpaquePath</a> (utf8PercentEncodeChar ch inC0ControlEncodeSet)
      <a for="StepM">stay</a>
  | none =&gt; <a for="StepM">finish</a>
</pre>
