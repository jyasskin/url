<pre class="highlight" data-language="lean">/-- `domain parser` (`#concept-domain-to-ascii`). -/
def domainParser (oracle : DomainOracle) (domain : String) (beStrict : Bool) :
    ParseOutcome String :=
  let strictResult := oracle.toASCII domain true
  let errs := if strictResult.isNone then [<a lt="domain-to-ASCII">.domainToASCII</a>] else []
  if beStrict then
    ⟨strictResult, errs⟩
  else
    let result? :=
      if isASCIIString domain then some (asciiLowercase domain)
      else oracle.toASCII domain false
    match result? with
    | none =&gt; ⟨none, errs⟩
    | some result =&gt;
        if result == "" || result.toList.any isForbiddenDomainCP then
          ⟨none, errs⟩
        else
          ⟨some result, errs⟩
</pre>
