<pre class="highlight" data-language="lean">/-- Three-way classification of `URL-path-segment string`. -/
inductive URLPathSegmentClass where
  | regular
  | singleDot
  | doubleDot
  deriving DecidableEq, Repr

/-- A `URL-path-segment string`: zero or more `URL units` excluding `'/'` and `'?'`. -/
abbrev ValidURLPathSegment := ValidURLUnits (fun c =&gt; c == '/' || c == '?')

def classifyPathSegment (s : ValidURLPathSegment) : URLPathSegmentClass :=
  if isSingleDotSegment s.render then .singleDot
  else if isDoubleDotSegment s.render then .doubleDot
  else .regular
</pre>
