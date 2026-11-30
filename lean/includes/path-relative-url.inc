<pre class="highlight" data-language="lean">/-- A `path-relative-URL string`: ≥1 `URL-path-segment strings` separated by `'/'`, not starting with `'/'`. -/
structure ValidPathRelative where
  segs : List ValidURLPathSegment
  nonEmpty : segs ≠ []
  headNotSlash :
    match segs with
    | s0 :: _ :: _ =&gt; s0.units ≠ []
    | _ =&gt; True
  deriving DecidableEq, Repr
</pre>
