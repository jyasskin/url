<pre class="highlight" data-language="lean">/-- `host parser` (`#concept-host-parser`).
    Checks `input` (rather than BOM-stripped `domain`) for non-ASCII before IPv4 parsing. -/
def hostParser (oracle : DomainOracle) (input : String) (isOpaque : Bool := false) :
    ParseOutcome Host :=
  match input.toList with
  | '[' :: rest =&gt;
      if rest.getLast? != some ']' then
        ⟨none, [<a lt="IPv6-unclosed">.ipv6Unclosed</a>]⟩
      else
        let inner := String.ofList rest.dropLast
        let res := ipv6Parser inner
        ⟨res.value.map .ipv6, res.errors⟩
  | _ =&gt;
      if isOpaque then
        opaqueHostParser input
      else
        let errs := if hasPercentEncodedByte input then [<a lt="domain-percent-encoded">.domainPercentEncoded</a>] else []
        let domain := utf8DecodeWithoutBOM (percentDecodeString input)
        let domRes := domainParser oracle domain false
        let errs := errs ++ domRes.errors
        match domRes.value with
        | none =&gt; ⟨none, errs⟩
        | some asciiDomain =&gt;
            if endsInNumber asciiDomain then
              let errs := if !isASCIIString input then errs ++ [<a lt="IPv4-non-ASCII-input">.ipv4NonASCIIInput</a>] else errs
              let v4Res := ipv4Parser asciiDomain
              ⟨v4Res.value.map .ipv4, errs ++ v4Res.errors⟩
            else
              ⟨some (.domain asciiDomain), errs⟩
</pre>
