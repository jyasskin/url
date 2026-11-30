<pre class="highlight" data-language="lean">/-- `opaque-host parser` (`#concept-opaque-host-parser`). -/
def opaqueHostParser (input : String) : ParseOutcome Host :=
  if input.toList.any isForbiddenHostCP then
    ⟨none, [<a lt="host-invalid-code-point">.hostInvalidCodePoint</a>]⟩
  else
    let errs := opaqueHostUnitsErrors input.toList
    let encoded := utf8PercentEncodeString input inC0ControlEncodeSet
    if encoded == "" then
      ⟨some .empty, errs⟩
    else
      ⟨some (.opaque encoded), errs⟩
</pre>
