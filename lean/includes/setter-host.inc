<pre class="highlight" data-language="lean">/-- `URL.host` setter (`#host-setter`). -/
def setHostAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if url.opaquePath then (url, [])
  else
    let (res, errs, _) := basicURLParserFull oracle codec givenValue none (some url) (some <a for="basic URL parser" lt="host state">.host</a>)
    (res, errs)
</pre>
