<pre class="highlight" data-language="lean">/-- `URL.search` setter URL-record update (`#search-setter`). -/
def setSearchAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if givenValue == "" then ({ url with query := none }, [])
  else
    let input := stripLeadingChar '?' givenValue
    let cleared := { url with query := some "" }
    let (res, errs, _) := basicURLParserFull oracle codec input none (some cleared) (some <a for="basic URL parser" lt="query state">.query</a>)
    (res, errs)
</pre>
