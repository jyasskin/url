<pre class="highlight" data-language="lean">/-- An `opaque-path-URL string`: zero or more `URL units` excluding `'?'`, not starting with `'/'`. -/
structure ValidOpaquePath where
  body : ValidURLUnits (fun c =&gt; c == '?')
  headNotSlash : body.units.head? ≠ some (.cp '/')
  deriving DecidableEq, Repr
</pre>
