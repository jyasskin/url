<pre class="highlight" data-language="lean">/-- `URL.hash` setter (`#hash-setter`). -/
def setHashAttr (oracle : DomainOracle) (codec : QueryCodec)
    (url : URLRecord) (givenValue : String) : URLRecord × List ValidationError :=
  if givenValue == "" then ({ url with fragment := none }, [])
  else
    let input := stripLeadingChar '#' givenValue
    let cleared := { url with fragment := some "" }
    let (res, errs, _) := basicURLParserFull oracle codec input none (some cleared) (some <a for="basic URL parser" lt="fragment state">.fragment</a>)
    (res, errs)
</pre>
