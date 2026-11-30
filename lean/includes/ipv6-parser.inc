<pre class="highlight" data-language="lean">/-- Scan up to 4 ASCII hex digits from `rem`. Returns `(value, length, remaining)`. -/
def scanHexPiece : Nat → List Char → Nat → Nat → Nat × Nat × List Char
  | 0, rem, value, len =&gt; (value, len, rem)
  | n + 1, c :: rest, value, len =&gt;
      if isASCIIHexDigit c then
        scanHexPiece n rest (value * 16 + hexDigitVal c) (len + 1)
      else
        (value, len, c :: rest)
  | _ + 1, [], value, len =&gt; (value, len, [])

/-- Scan one decimal IPv4-in-IPv6 octet (`0..255`, no leading zero). -/
def scanIPv4Octet : List Char → Option Nat → Option (Nat × List Char) × Option ValidationError
  | [], none =&gt; (none, some <a lt="IPv4-in-IPv6-invalid-code-point">.ipv4InIPv6InvalidCodePoint</a>)
  | [], some v =&gt; (some (v, []), none)
  | ch :: rest, acc =&gt;
      if isASCIIDigit ch then
        let digit := decDigitVal ch
        match acc with
        | none =&gt; scanIPv4Octet rest (some digit)
        | some v =&gt;
            if v == 0 then
              (none, some <a lt="IPv4-in-IPv6-invalid-code-point">.ipv4InIPv6InvalidCodePoint</a>)
            else
              let nextVal := v * 10 + digit
              if nextVal &gt; 255 then
                (none, some <a lt="IPv4-in-IPv6-out-of-range-part">.ipv4InIPv6OutOfRangePart</a>)
              else
                scanIPv4Octet rest (some nextVal)
      else
        match acc with
        | none =&gt; (none, some <a lt="IPv4-in-IPv6-invalid-code-point">.ipv4InIPv6InvalidCodePoint</a>)
        | some v =&gt; (some (v, ch :: rest), none)

/-- Parse the 4 decimal octets of an embedded IPv4-in-IPv6 address. -/
def parseIPv4InIPv6 (rem : List Char) (address : List UInt16)
    (pieceIndex numbersSeen : Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat) × List ValidationError :=
  match rem with
  | [] =&gt;
      if numbersSeen != 4 then
        (none, errs ++ [<a lt="IPv4-in-IPv6-too-few-parts">.ipv4InIPv6TooFewParts</a>])
      else
        (some (address, pieceIndex), errs)
  | c :: rest =&gt;
      if _ : numbersSeen ≥ 4 then
        (none, errs ++ [<a lt="IPv4-in-IPv6-invalid-code-point">.ipv4InIPv6InvalidCodePoint</a>])
      else if numbersSeen == 0 || c == '.' then
        let octRem := if numbersSeen &gt; 0 then rest else rem
        match scanIPv4Octet octRem none with
        | (none, err?) =&gt; (none, errs ++ err?.toList)
        | (some (ipv4Piece, nextRem), _) =&gt;
            let curVal := (address[pieceIndex]?.getD 0).toNat
            let address' := address.set pieceIndex (UInt16.ofNat (curVal * 0x100 + ipv4Piece))
            let numbersSeen' := numbersSeen + 1
            let pieceIndex' := if numbersSeen' == 2 || numbersSeen' == 4 then pieceIndex + 1 else pieceIndex
            parseIPv4InIPv6 nextRem address' pieceIndex' numbersSeen' errs
      else
        (none, errs ++ [<a lt="IPv4-in-IPv6-invalid-code-point">.ipv4InIPv6InvalidCodePoint</a>])
termination_by 4 - numbersSeen

/-- Parse `:`-separated IPv6 pieces and optional `::` compression. -/
def ipv6Loop (rem : List Char) (address : List UInt16) (pieceIndex : Nat)
    (compress : Option Nat) (errs : List ValidationError) :
    Option (List UInt16 × Nat × Option Nat) × List ValidationError :=
  match rem with
  | [] =&gt; (some (address, pieceIndex, compress), errs)
  | c :: rest =&gt;
      if _ : pieceIndex ≥ 8 then
        (none, errs ++ [<a lt="IPv6-too-many-pieces">.ipv6TooManyPieces</a>])
      else if c == ':' then
        if compress.isSome then
          (none, errs ++ [<a lt="IPv6-multiple-compression">.ipv6MultipleCompression</a>])
        else
          let pieceIndex' := pieceIndex + 1
          ipv6Loop rest address pieceIndex' (some pieceIndex') errs
      else
        let (value, length, afterHex) := scanHexPiece 4 rem 0 0
        match afterHex with
        | '.' :: _ =&gt;
            if length == 0 then
              (none, errs ++ [<a lt="IPv4-in-IPv6-invalid-code-point">.ipv4InIPv6InvalidCodePoint</a>])
            else if pieceIndex &gt; 6 then
              (none, errs ++ [<a lt="IPv4-in-IPv6-too-many-pieces">.ipv4InIPv6TooManyPieces</a>])
            else
              let (v4res, errs') := parseIPv4InIPv6 rem address pieceIndex 0 errs
              match v4res with
              | none =&gt; (none, errs')
              | some (addr', pIdx') =&gt; (some (addr', pIdx', compress), errs')
        | ':' :: afterColon =&gt;
            if afterColon.isEmpty then
              (none, errs ++ [<a lt="IPv6-invalid-code-point">.ipv6InvalidCodePoint</a>])
            else
              let errs' := if length &gt; 1 &amp;&amp; value &lt; pow16 (length - 1) then errs ++ [<a lt="IPv6-piece-leading-zero">.ipv6PieceLeadingZero</a>] else errs
              let address' := address.set pieceIndex (UInt16.ofNat value)
              ipv6Loop afterColon address' (pieceIndex + 1) compress errs'
        | [] =&gt;
            let errs' := if length &gt; 1 &amp;&amp; value &lt; pow16 (length - 1) then errs ++ [<a lt="IPv6-piece-leading-zero">.ipv6PieceLeadingZero</a>] else errs
            let address' := address.set pieceIndex (UInt16.ofNat value)
            ipv6Loop [] address' (pieceIndex + 1) compress errs'
        | _ :: _ =&gt;
            (none, errs ++ [<a lt="IPv6-invalid-code-point">.ipv6InvalidCodePoint</a>])
termination_by 9 - pieceIndex

/-- Shift compressed trailing pieces to the end of the 8-piece IPv6 address. -/
def ipv6CompressSwapLoop (address : List UInt16) (compress pieceIndex : Nat) : Nat → List UInt16
  | 0 =&gt; address
  | swaps + 1 =&gt;
      if pieceIndex == 0 then
        address
      else
        let j := compress + swaps
        let ai := address[pieceIndex]?.getD 0
        let aj := address[j]?.getD 0
        let addr1 := address.set pieceIndex aj
        let addr2 := addr1.set j ai
        ipv6CompressSwapLoop addr2 compress (pieceIndex - 1) swaps

/-- `IPv6 parser` (`#concept-ipv6-parser`). -/
def ipv6Parser (input : String) : ParseOutcome (List UInt16) :=
  let finish (rem : List Char) (pieceIndex : Nat) (compress : Option Nat) :
      ParseOutcome (List UInt16) :=
    let (loopRes, errs) := ipv6Loop rem (List.replicate 8 0) pieceIndex compress []
    match loopRes with
    | none =&gt; ⟨none, errs⟩
    | some (addr1, pieceIndex1, compress1) =&gt;
        match compress1 with
        | some cIdx =&gt;
            let swaps := pieceIndex1 - cIdx
            let addr2 := ipv6CompressSwapLoop addr1 cIdx 7 swaps
            ⟨some addr2, errs⟩
        | none =&gt;
            if pieceIndex1 != 8 then
              ⟨none, errs ++ [<a lt="IPv6-too-few-pieces">.ipv6TooFewPieces</a>]⟩
            else
              ⟨some addr1, errs⟩
  match input.toList with
  | ':' :: ':' :: rest =&gt; finish rest 1 (some 1)
  | ':' :: _ =&gt; ⟨none, [<a lt="IPv6-invalid-compression">.ipv6InvalidCompression</a>]⟩
  | cs =&gt; finish cs 0 none
</pre>
