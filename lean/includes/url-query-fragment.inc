<pre class="highlight" data-language="lean">/-- A `URL-query string`: zero or more `URL units`. -/
abbrev ValidURLQuery := ValidURLUnits (fun _ =&gt; false)

/-- A `URL-fragment string`: zero or more `URL units`. -/
abbrev ValidURLFragment := ValidURLUnits (fun _ =&gt; false)
</pre>
