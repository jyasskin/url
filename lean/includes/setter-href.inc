<pre class="highlight" data-language="lean">/-- `URL.href` setter URL-record update (`#href-setter`). -/
def setHref (oracle : DomainOracle) (codec : QueryCodec)
    (givenValue : String) : Except (List ValidationError) (URLRecord × List ValidationError) :=
  let res := basicURLParser oracle codec givenValue none
  match res.value with
  | none =&gt; .error res.errors
  | some parsedURL =&gt; .ok (parsedURL, res.errors)
</pre>
