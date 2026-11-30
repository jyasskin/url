<pre class="highlight" data-language="lean">/-- Full WHATWG `basic URL parser` (`#concept-basic-url-parser`).
    Returns `(resultingUrl, validationErrors, failed)`, retaining any in-place mutations to `url`. -/
def basicURLParserFull (oracle : DomainOracle) (codec : QueryCodec)
    (input : String) (base : Option URLRecord := none)
    (url : Option URLRecord := none) (stateOverride : Option <a for="StepM">ParserState</a> := none) :
    URLRecord × List ValidationError × Bool :=
  let (cs, preErrors) := <a for="StepM">preprocessInputWith</a> url.isNone input
  let initialState : <a for="StepM">URLMachineState</a> :=
    { url := url.getD {}
      state := stateOverride.getD <a for="basic URL parser" lt="scheme start state">.schemeStart</a>
      errors := preErrors }
  let maxSteps := 22 * (cs.length + 1)
  <a for="StepM">runMachineFuel</a> oracle codec cs base stateOverride maxSteps initialState 0
</pre>
