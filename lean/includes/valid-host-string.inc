<pre class="highlight" data-language="lean">/-- A `valid host string` (`#valid-host-string`): domain, IPv4, or bracketed IPv6. -/
inductive ValidHostDerivation (oracle : DomainOracle) where
  | domain (d : ValidDomainDerivation oracle)
  | ipv4 (v4 : ValidIPv4Derivation)
  | ipv6 (v6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr
</pre>
