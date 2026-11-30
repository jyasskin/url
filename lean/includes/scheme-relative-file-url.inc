<pre class="highlight" data-language="lean">inductive ValidFileRelativeBody (oracle : DomainOracle) where
  | empty
  | hostAndPath (host : ValidHostDerivation oracle) (path? : Option ValidPathAbsolute)
  | pathOnly (path : ValidPathAbsolute)
  deriving DecidableEq, Repr

/-- A `scheme-relative-file-URL string`: `"//"` optionally followed by host/path or path. -/
structure ValidSchemeRelativeFile (oracle : DomainOracle) where
  body : ValidFileRelativeBody oracle
  deriving DecidableEq, Repr
</pre>
