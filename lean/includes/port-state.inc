<pre class="highlight" data-language="lean">/-- `port state` (`#port-state`). -/
def portState (c : Option Char) (stateOverride : Option <a for="StepM">ParserState</a>) : <a for="StepM">StepM</a> Unit := do
  let url ← <a for="StepM">getURL</a>
  let buf ← <a for="StepM">getBuffer</a>
  match c with
  | some ch =&gt;
      if isASCIIDigit ch then
        <a for="StepM">appendBuffer</a> ch
        <a for="StepM">stay</a>
      else if ch == '/' || ch == '?' || ch == '#' ||
          (url.isSpecial &amp;&amp; ch == '\\') || stateOverride.isSome then
        if !buf.isEmpty then
          let portVal := parseDecNatList buf
          if portVal ≥ 65536 then
            <a for="StepM">validationError</a> <a lt="port-out-of-range">.portOutOfRange</a>
            <a for="StepM">fail</a>
          let p16 := UInt16.ofNat portVal
          <a for="StepM">setPort</a> (if defaultPort url.scheme == some p16 then none else some p16)
          <a for="StepM">clearBuffer</a>
          if stateOverride.isSome then
            <a for="StepM">finish</a>
        if stateOverride.isSome then
          <a for="StepM">fail</a>
        <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path start state">.pathStart</a>
      else
        <a for="StepM">validationError</a> <a lt="port-invalid">.portInvalid</a>
        <a for="StepM">fail</a>
  | none =&gt;
      if !buf.isEmpty then
        let portVal := parseDecNatList buf
        if portVal ≥ 65536 then
          <a for="StepM">validationError</a> <a lt="port-out-of-range">.portOutOfRange</a>
          <a for="StepM">fail</a>
        let p16 := UInt16.ofNat portVal
        <a for="StepM">setPort</a> (if defaultPort url.scheme == some p16 then none else some p16)
        <a for="StepM">clearBuffer</a>
        if stateOverride.isSome then
          <a for="StepM">finish</a>
      if stateOverride.isSome then
        <a for="StepM">fail</a>
      <a for="StepM">reconsumeIn</a> <a for="basic URL parser" lt="path start state">.pathStart</a>
</pre>
