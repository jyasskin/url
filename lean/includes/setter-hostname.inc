<pre class="highlight" data-language="lean">/-- `URL.hostname` setter (`#hostname-setter`). -/
def setHostnameAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if url.opaquePath then (url, [])
  else
    let (res, errs, _) := basicURLParserFull oracle codec givenValue none (some url) (some <a for="basic URL parser" lt="hostname state">.hostname</a>)
    (res, errs)
</pre>
