<pre class="highlight" data-language="lean">/-- `URL.pathname` setter (`#pathname-setter`). -/
def setPathnameAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if url.opaquePath then (url, [])
  else
    let emptied := { url with path := .list [] }
    let (res, errs, _) := basicURLParserFull oracle codec givenValue none (some emptied) (some <a for="basic URL parser" lt="path start state">.pathStart</a>)
    (res, errs)
</pre>
