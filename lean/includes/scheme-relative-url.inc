<pre class="highlight" data-language="lean">/-- A `scheme-relative-URL string`: `"//" opaque-host-and-port path?`. -/
structure ValidSchemeRelative where
  auth : ValidOpaqueHostAndPort
  path? : Option ValidPathAbsolute
  deriving DecidableEq, Repr
</pre>
