<pre class="highlight" data-language="lean">/-- A `scheme-relative-special-URL string`: `"//" host (:port)? path?`. -/
structure ValidSchemeRelativeSpecial (oracle : DomainOracle) where
  host : ValidHostDerivation oracle
  port? : Option ValidURLPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr
</pre>
