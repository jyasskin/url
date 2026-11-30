<pre class="highlight" data-language="lean">/-- `fragment state` (`#fragment-state`). -/
def fragmentState (c : Option Char) (remaining : List Char) : <a for="StepM">StepM</a> Unit := do
  match c with
  | some ch =&gt;
      <a for="StepM">validateURLUnit</a> ch remaining
      <a for="StepM">appendFragment</a> (utf8PercentEncodeChar ch inFragmentEncodeSet)
      <a for="StepM">stay</a>
  | none =&gt; <a for="StepM">finish</a>
</pre>
