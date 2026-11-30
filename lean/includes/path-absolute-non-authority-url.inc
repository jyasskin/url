<pre class="highlight" data-language="lean">/-- A `path-absolute-non-authority-URL string`: `path-absolute-URL` not starting with `"//"`. -/
structure ValidPathAbsoluteNonAuthority where
  path : ValidPathAbsolute
  notDoubleSlash :
    match path.segs with
    | s0 :: _ :: _ =&gt; s0.units ≠ []
    | _ =&gt; True
  deriving DecidableEq, Repr
</pre>
