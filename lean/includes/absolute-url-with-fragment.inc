<pre class="highlight" data-language="lean">/-- An `absolute-URL-with-fragment string`: `absolute-URL` optionally followed by `#fragment`. -/
structure ValidAbsoluteURLWithFragment (oracle : DomainOracle) where
  abs : ValidAbsoluteURL oracle
  fragment? : Option ValidURLFragment
  deriving DecidableEq, Repr
</pre>
