<pre class="highlight" data-language="lean">/-- A `relative-URL-with-fragment string` requiring a non-null `base URL`. -/
inductive ValidRelativeURLWithFragment (requireBase : Bool) (oracle : DomainOracle)
    (base : Option URLRecord) where
  | opaqueBaseFrag (b : URLRecord) (hb : base = some b) (hop : b.opaquePath = true)
      (frag : ValidURLFragment)
  | nonOpaque
      (hbase : if requireBase then base.isSome = true ∧ ∀ b, base = some b → ¬ b.opaquePath
               else ∀ b, base = some b → ¬ b.opaquePath)
      (body : ValidRelativeBody oracle base) (query? : Option ValidURLQuery)
      (frag? : Option ValidURLFragment)
  deriving DecidableEq, Repr
</pre>
