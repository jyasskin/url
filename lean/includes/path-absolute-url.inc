<pre class="highlight" data-language="lean">/-- A `path-absolute-URL string`: `'/'` followed by ≥1 `URL-path-segment strings` separated by `'/'`. -/
structure ValidPathAbsolute where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  deriving DecidableEq, Repr
</pre>
