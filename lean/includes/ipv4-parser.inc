<pre class="highlight" data-language="lean">def parseIPv4Parts :
    List (List Char) → List Nat → List ValidationError → Option (List Nat) × List ValidationError
  | [], numbers, errs =&gt; (some numbers, errs)
  | part :: rest, numbers, errs =&gt;
      match parseIPv4Number (String.ofList part) with
      | none =&gt; (none, errs ++ [<a lt="IPv4-non-numeric-part">.ipv4NonNumericPart</a>])
      | some (n, isNonDecimal) =&gt;
          let errs := if isNonDecimal then errs ++ [<a lt="IPv4-non-decimal-part">.ipv4NonDecimalPart</a>] else errs
          parseIPv4Parts rest (numbers ++ [n]) errs

/-- `IPv4 parser` (`#concept-ipv4-parser`). -/
def ipv4Parser (input : String) : ParseOutcome UInt32 :=
  let parts := splitOnChar '.' input.toList
  let (parts, errs) :=
    if parts.getLast? == some [] then
      let trimmed := if parts.length &gt; 1 then parts.dropLast else parts
      (trimmed, [<a lt="IPv4-empty-part">.ipv4EmptyPart</a>])
    else
      (parts, [])
  let errs := if parts.length &lt; 4 then errs ++ [<a lt="IPv4-too-few-parts">.ipv4TooFewParts</a>] else errs
  if parts.length &gt; 4 then
    ⟨none, errs ++ [<a lt="IPv4-too-many-parts">.ipv4TooManyParts</a>]⟩
  else
    let (numbers?, errs) := parseIPv4Parts parts [] errs
    match numbers? with
    | none =&gt; ⟨none, errs⟩
    | some numbers =&gt;
        let errs := if numbers.any (· &gt; 255) then errs ++ [<a lt="IPv4-out-of-range-part">.ipv4OutOfRangePart</a>] else errs
        if numbers.dropLast.any (· &gt; 255) then
          ⟨none, errs⟩
        else
          match numbers.getLast? with
          | none =&gt; ⟨none, errs⟩
          | some lastNumber =&gt;
              if lastNumber ≥ pow256 (5 - numbers.length) then
                ⟨none, errs⟩
              else
                let total := (numbers.dropLast.zipIdx).foldl
                  (fun acc (n, counter) =&gt; acc + n * pow256 (3 - counter)) lastNumber
                ⟨some (UInt32.ofNat total), errs⟩
</pre>
