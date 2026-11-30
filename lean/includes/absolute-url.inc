<pre class="highlight" data-language="lean">inductive ValidNonSpecialBody where
  | schemeRelative (sr : ValidSchemeRelative)
  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)
  | opaquePath (op : ValidOpaquePath)
  deriving DecidableEq, Repr

/-- An `absolute-URL string` (`#absolute-url-string`). -/
inductive ValidAbsoluteURL (oracle : DomainOracle) where
  | special (scheme : ValidURLScheme) (hsp : scheme.kind = .special)
      (body : ValidSchemeRelativeSpecial oracle) (query? : Option ValidURLQuery)
  | file (scheme : ValidURLScheme) (hf : scheme.kind = .file)
      (body : ValidSchemeRelativeFile oracle) (query? : Option ValidURLQuery)
  | nonSpecial (scheme : ValidURLScheme) (hnsp : scheme.kind = .nonSpecial)
      (body : ValidNonSpecialBody) (query? : Option ValidURLQuery)
  deriving DecidableEq, Repr
</pre>
