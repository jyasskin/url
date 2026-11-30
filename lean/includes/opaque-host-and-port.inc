<pre class="highlight" data-language="lean">/-- An `opaque-host-and-port string`: empty, or `valid opaque-host` optionally followed by `:port`. -/
inductive ValidOpaqueHostAndPort where
  | empty
  | hostPort (host : ValidOpaqueHostDerivation) (port? : Option ValidURLPort)
  deriving DecidableEq, Repr
</pre>
