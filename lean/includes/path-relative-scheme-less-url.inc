<pre class="highlight" data-language="lean">/-- A `path-relative-scheme-less-URL string`: `path-relative-URL` not starting with `scheme:`. -/
structure ValidPathRelativeSchemeLess where
  path : ValidPathRelative
  noSchemePrefix : scanSchemePrefixList path.renderList = none
  deriving DecidableEq, Repr
</pre>
