<pre class="highlight" data-language="lean">/-- A `valid opaque-host string` (`#valid-opaque-host-string`). -/
inductive ValidOpaqueHostDerivation where
  | units (us : List URLUnit) (nonEmpty : us ≠ [])
      (allValid : ∀ u ∈ us, u.valid isForbiddenHostCP = true)
  | ipv6 (v6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr
</pre>
