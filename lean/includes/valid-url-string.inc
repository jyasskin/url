<pre class="highlight" data-language="lean">/-- Patched `valid URL string` (`#valid-url-string`): either `absolute-URL-with-fragment`,
    or (when `base` is non-null) `relative-URL-with-fragment`. -/
inductive ValidURLDerivation (oracle : DomainOracle) (base : Option URLRecord) where
  | absolute (abs : ValidAbsoluteURL oracle) (frag? : Option ValidURLFragment)
  | relative (rel : ValidRelativeURLWithFragment true oracle base)
  deriving DecidableEq, Repr
</pre>
