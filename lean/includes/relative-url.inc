<pre class="highlight" data-language="lean">inductive ValidRelativeBody (oracle : DomainOracle) (base : Option URLRecord) where
  | pathAbsoluteNonAuth (pa : ValidPathAbsoluteNonAuthority)
  | pathRelativeSchemeLess (pr : ValidPathRelativeSchemeLess)
  | schemeRelativeSpecial (b : URLRecord) (hb : base = some b)
      (hsp : isSpecialScheme b.scheme = true ∧ b.scheme ≠ "file")
      (body : ValidSchemeRelativeSpecial oracle)
  | schemeRelativeFile (b : URLRecord) (hb : base = some b) (hf : b.scheme = "file")
      (body : ValidSchemeRelativeFile oracle)
  | schemeRelative (b : URLRecord) (hb : base = some b) (hnsp : isSpecialScheme b.scheme = false)
      (body : ValidSchemeRelative)
  deriving DecidableEq, Repr

/-- A `relative-URL string`: relative body optionally followed by `?query`. -/
structure ValidRelativeURL (oracle : DomainOracle) (base : Option URLRecord) where
  body : ValidRelativeBody oracle base
  query? : Option ValidURLQuery
  deriving DecidableEq, Repr
</pre>
