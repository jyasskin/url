<pre class="highlight" data-language="lean">/-- `scheme start state` (`#scheme-start-state`). -/
def schemeStartState (c : Option Char) (stateOverride : Option <a for="StepM">ParserState</a>) : <a for="StepM">StepM</a> Unit := do
  match c with
  | some ch =&gt;
      if isASCIIAlpha ch then
        <a for="StepM">appendBuffer</a> (asciiLowerChar ch)
        <a for="StepM">transitionTo</a> <a for="basic URL parser" lt="scheme state">.scheme</a>
      else if stateOverride.isNone then
        <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="no scheme state">.noScheme</a>
      else
        <a for="StepM">fail</a>
  | none =&gt;
      if stateOverride.isNone then
        <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="no scheme state">.noScheme</a>
      else
        <a for="StepM">fail</a>
</pre>
