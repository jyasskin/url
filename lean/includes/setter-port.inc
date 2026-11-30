<pre class="highlight" data-language="lean">/-- `URL.port` setter (`#port-setter`). -/
def setPortAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if cannotHaveUsernamePasswordPort url then (url, [])
  else if givenValue == "" then ({ url with port := none }, [])
  else
    let (res, errs, _) := basicURLParserFull oracle codec givenValue none (some url) (some <a for="basic URL parser" lt="port state">.port</a>)
    (res, errs)
</pre>
