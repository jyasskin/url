<pre class="highlight" data-language="lean">/-- `valid domain` predicate (`#valid-domain`). -/
def isValidDomain (oracle : DomainOracle) (input : String) : Bool :=
  match (domainParser oracle input true).value with
  | none =&gt; false
  | some domain =&gt; !endsInNumber domain

/-- A `valid domain string` (`#valid-domain-string`). -/
structure ValidDomainDerivation (oracle : DomainOracle) where
  raw : String
  ascii : String
  strictValid : oracle.toASCII raw true = some ascii
  noEndsInNumber : endsInNumber ascii = false
  deriving DecidableEq, Repr
</pre>
