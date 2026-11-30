<pre class="highlight" data-language="lean">/-- `URL.protocol` setter (`#protocol-setter`). -/
def setProtocol (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  let (res, errs, _) := basicURLParserFull oracle codec (givenValue ++ ":") none (some url) (some <a for="basic URL parser" lt="scheme start state">.schemeStart</a>)
  (res, errs)
</pre>
