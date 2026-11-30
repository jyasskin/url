import URL.Spec

/-!
# Natural WHATWG Bikeshed Prose Generator (`gen_prose`)

Single-source-of-truth generator for Strategy 2a (`lean-to-prose-natural`):
reads directly from the declarative ASTs in `URL.Spec.*` (`percentEncodeByteSpec`,
`percentDecodeSpec`, `encodeSetSpec`, `domainParserSpec`, `hostWritingRules`,
`hostGrammarSpec`, `hostParserSpec`, `opaqueHostParserSpec`, `specialSchemeTable`,
`urlWritingRules`, `urlGrammarSpec`, `urlCodePointSpec`, `stateDef`, `urlSettersSpec`)
and renders natural WHATWG Infra Bikeshed prose spliced between explicit
`<!-- BEGIN GENERATED: <id> -->` / `<!-- END GENERATED: <id> -->` markers in `url.bs`.
-/

namespace GenProse

open URL

/-! ## Formatting Helpers -/

private def joinAnd : List String → String
  | [] => ""
  | [x] => x
  | [x, y] => s!"{x} and {y}"
  | xs =>
      let init := xs.dropLast
      let last := xs.getLast!
      String.intercalate ", " init ++ ", and " ++ last

private def joinOr : List String → String
  | [] => ""
  | [x] => x
  | [x, y] => s!"{x} or {y}"
  | xs =>
      let init := xs.dropLast
      let last := xs.getLast!
      String.intercalate ", " init ++ ", or " ++ last

private def articleFor (phrase : String) : String :=
  match phrase.toList.head? with
  | some c =>
      if c == 'a' || c == 'e' || c == 'i' || c == 'o' || c == 'u' ||
         c == 'A' || c == 'E' || c == 'I' || c == 'O' || c == 'U' then "an"
      else "a"
  | none => "a"

private def capFirst (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toUpper :: cs)

private def natWord : Nat → String
  | 0 => "zero"
  | 1 => "one"
  | 2 => "two"
  | 3 => "three"
  | 4 => "four"
  | n => toString n

private def hexUpperPad4 (n : Nat) : String :=
  let digits := [n / 4096 % 16, n / 256 % 16, n / 16 % 16, n % 16]
  String.ofList (digits.map upperHexDigitChar)

private def formatCodePoint (c : Char) : String :=
  let n := c.toNat
  let hex :=
    if n ≤ 0xFFFF then hexUpperPad4 n
    else
      let d5 := n / 0x100000 % 16
      let d4 := n / 0x10000 % 16
      let d3 := n / 0x1000 % 16
      let d2 := n / 0x100 % 16
      let d1 := n / 0x10 % 16
      let d0 := n % 16
      let ds := if d5 > 0 then [d5, d4, d3, d2, d1, d0] else [d4, d3, d2, d1, d0]
      String.ofList (ds.map upperHexDigitChar)
  match c with
  | ' ' => "U+0020 SPACE"
  | '(' => "U+0028 LEFT PARENTHESIS"
  | ')' => "U+0029 RIGHT PARENTHESIS"
  | '<' => "U+003C (&lt;)"
  | '&' => "U+0026 (&amp;)"
  | _ => s!"U+{hex} ({c})"

private def formatHexUpper (n : Nat) : String :=
  let rec go (k : Nat) (acc : List Char) : List Char :=
    if h : k == 0 then acc
    else go (k / 16) (upperHexDigitChar (k % 16) :: acc)
  termination_by k
  decreasing_by
    have hk : k ≠ 0 := by intro h0; subst h0; simp at h
    omega
  if n == 0 then "0" else String.ofList (go n [])

private def formatDfn (attrs text : String) : String :=
  if attrs.isEmpty then s!"<dfn>{text}</dfn>"
  else s!"<dfn {attrs}>{text}</dfn>"

private def indentLines (pad : String) (s : String) : String :=
  String.intercalate "\n" ((s.splitOn "\n").map (fun l => if l.isEmpty then "" else pad ++ l))

/-! ## 1. `#percent-encoded-bytes` -/

private def renderPercentEncodeByte : String :=
  let sp := percentEncodeByteSpec
  let caseWord := if sp.uppercaseHex then "ASCII upper hex digits" else "ASCII lower hex digits"
  s!"<p>To <dfn for=byte id=percent-encode>percent-encode</dfn> a <a for=/>byte</a> <var>byte</var>,\n" ++
  s!"return a <a for=/>string</a> consisting of {sp.prefixText}, followed by {natWord sp.hexDigits} <a>{caseWord}</a>\n" ++
  s!"representing <var>byte</var>."

private def renderPercentDecode : String :=
  let sp := percentDecodeSpec
  let rangesStr := joinAnd (sp.hexRanges.map (fun (_, _, lo, hi) => s!"{lo} to {hi}"))
  let nWord := natWord sp.lookaheadBytes
  String.intercalate "\n"
    [ "<ol>"
    , " <li><p>Let <var>output</var> be an empty <a>byte sequence</a>."
    , ""
    , " <li>"
    , "  <p>For each byte <var>byte</var> in <var>input</var>:"
    , ""
    , "  <ol>"
    , s!"   <li><p>If <var>byte</var> is not {sp.triggerText}, then append <var>byte</var> to <var>output</var>."
    , ""
    , s!"   <li><p>Otherwise, if <var>byte</var> is {sp.triggerText} and the next {nWord} bytes after"
    , s!"   <var>byte</var> in <var>input</var> are not in the ranges {rangesStr}, all inclusive, append <var>byte</var> to"
    , "   <var>output</var>."
    , ""
    , "   <li>"
    , "    <p>Otherwise:"
    , ""
    , "    <ol>"
    , s!"     <li><p>Let <var>bytePoint</var> be the {nWord} bytes after <var>byte</var> in <var>input</var>,"
    , "     <a lt=\"isomorphic decode\">decoded</a>, and then interpreted as a hexadecimal number."
    , "     <!-- We should have a better definition for this. -->"
    , ""
    , "     <li><p>Append a byte whose value is <var>bytePoint</var> to"
    , "     <var>output</var>."
    , ""
    , s!"     <li><p>Skip the next {nWord} bytes in <var>input</var>."
    , "    </ol>"
    , "  </ol>"
    , ""
    , " <li><p>Return <var>output</var>."
    , "</ol>"
    ]

private def renderEncodeSetItem : EncodeSetItem → String
  | .c0ControlsAndGt _ boundText => s!"<a>C0 controls</a> and all <a>code points</a> greater than {boundText}"
  | .singleByte _ text => text
  | .byteRange _ _ loText hiText => s!"{loText} to {hiText}, inclusive"

private def renderEncodeSet (id : EncodeSetId) : String :=
  let sp := encodeSetSpec id
  let dfn := formatDfn sp.dfnAttr sp.dfnText
  let itemStrs := sp.items.map renderEncodeSetItem
  let body :=
    match sp.parent with
    | none => joinAnd itemStrs
    | some p =>
        let pName := (encodeSetSpec p).dfnText
        s!"the <a>{pName}</a> and " ++ joinAnd itemStrs
  s!"<p>The {dfn} is a <a>percent-encode set</a> consisting of {body}."

/-! ## 2. `#idna` (`domain parser`) -/

private def renderDomainStep : DomainStep → List String
  | .letStrictToASCII err =>
      [ " <li><p>Let <var>strictResult</var> be the result of running <a>domain parser ToASCII</a> with\n <var>domain</var> and true."
      , s!" <li><p>If <var>strictResult</var> is a failure value, <a>{err.toSpecName}</a>\n <a>validation error</a>. <span class=note>This step does not return.</span>"
      ]
  | .ifStrictReturn flag =>
      let bStr := if flag then "true" else "false"
      [ String.intercalate "\n"
          [ " <li>"
          , s!"  <p>If <var>beStrict</var> is {bStr}:"
          , ""
          , "  <ol>"
          , "   <li><p>If <var>strictResult</var> is a failure value, then return failure."
          , ""
          , "   <li><p>Return <var>strictResult</var>."
          , "  </ol>"
          ]
      ]
  | .initNullResult =>
      [ " <li><p>Let <var>result</var> be null." ]
  | .ifASCIILowercaseElseToASCII relaxedFlag =>
      let bStr := if relaxedFlag then "true" else "false"
      [ String.intercalate "\n"
          [ " <li>"
          , "  <p>If <var>domain</var> is an <a>ASCII string</a>, then set <var>result</var> to"
          , "  <var>domain</var>, <a lt=\"ASCII lowercase\">lowercased</a>."
          , ""
          , "  <p class=note>When <var>beStrict</var> is false and <var>domain</var> is an <a>ASCII string</a>,"
          , "  the algorithm returns <var>domain</var> <a lt=\"ASCII lowercase\">lowercased</a> regardless of"
          , "  <a abstract-op lt=ToASCII>Unicode ToASCII</a>'s outcome, due to web compatibility."
          , "  <i>IgnoreInvalidPunycode</i> is not sufficient on its own, as Punycode can decode successfully"
          , "  yet still fail validity criteria. E.g., <code>xn--8i7caa</code> decodes to <code>ｗｗｗ</code>,"
          , "  whose code points have status \"mapped\". [[UTS46]]"
          ]
      , String.intercalate "\n"
          [ " <li>"
          , "  <p>Otherwise:"
          , ""
          , "  <ol>"
          , s!"   <li><p>Set <var>result</var> to the result of running <a>domain parser ToASCII</a> with"
          , s!"   <var>domain</var> and {bStr}."
          , ""
          , "   <li><p>If <var>result</var> is a failure value, then return failure."
          , "  </ol>"
          ]
      ]
  | .failIfEmptyResult =>
      [ " <li><p>If <var>result</var> is the empty string, then return failure." ]
  | .failIfForbiddenDomainCP =>
      [ String.intercalate "\n"
          [ " <li>"
          , "  <p>If <var>result</var> contains a <a>forbidden domain code point</a>, then return failure."
          , ""
          , "  <p class=note>Due to web compatibility and compatibility with non-DNS-based systems the"
          , "  <a>forbidden domain code points</a> are a subset of those disallowed when <i>UseSTD3ASCIIRules</i>"
          , "  is true. See also <a href=\"https://github.com/whatwg/url/issues/397\">issue #397</a>."
          ]
      ]
  | .returnResult =>
      [ " <li><p>Return <var>result</var>." ]

private def renderDomainParser : String :=
  let items := domainParserSpec.steps.flatMap renderDomainStep
  "<ol>\n" ++ String.intercalate "\n\n" items ++ "\n</ol>"

/-! ## 3. `#host-writing` -/

private def hostNTText : HostNT → String
  | .validHostString => "valid host string"
  | .validDomain => "valid domain"
  | .validDomainString => "valid domain string"
  | .validIPv4AddressString => "valid IPv4-address string"
  | .validIPv6AddressString => "valid IPv6-address string"
  | .validIPv6PiecesAndIPv4String => "valid IPv6-pieces-and-IPv4 string"
  | .validIPv6PiecesString => "valid IPv6-pieces string"
  | .validIPv6PieceString => "valid IPv6-piece string"
  | .validOpaqueHostString => "valid opaque-host string"

private def hostNTLink (nt : HostNT) : String :=
  let t := hostNTText nt
  s!"{articleFor t} <a>{t}</a>"

private partial def renderHostGExpr : HostGExpr → String
  | .nt target => hostNTLink target
  | .charLit _ desc => desc
  | .lit s => s!"\"<code>{s}</code>\""
  | .seq items => String.intercalate ", followed by " (items.map renderHostGExpr)
  | .alt alts =>
      match alts with
      | [] => ""
      | [a] => renderHostGExpr a
      | [a, b] => s!"either {renderHostGExpr a}; or {renderHostGExpr b} alone"
      | _ =>
          match alts.reverse with
          | last :: revInit =>
              let init := revInit.reverse.map renderHostGExpr
              String.intercalate ", " init ++ ", or: " ++ renderHostGExpr last
          | [] => ""
  | .opt inner => s!"optionally {renderHostGExpr inner}"
  | .ipv4Octets count maxVal sep =>
      s!"{natWord count} shortest possible strings of <a>ASCII digits</a>, representing a decimal number in the range 0 to {maxVal}, inclusive, separated from each other by {formatCodePoint sep}"
  | .ipv6PiecesWithLen len =>
      s!"a <a>valid IPv6-pieces string</a> with <a>effective piece length</a> {len}"
  | .ipv6PiecesAndIPv4WithLen len =>
      s!"a <a>valid IPv6-pieces-and-IPv4 string</a> with <a>effective piece length</a> {len}"
  | .ipv6PieceHex _ maxVal =>
      s!"a shortest possible string of <a>ASCII hex digits</a>, representing a hexadecimal number in the range 0 to 0x{formatHexUpper maxVal}, inclusive"
  | .ipv6Compressed pre marker postAlts maxSum =>
      let mDesc := if marker == "::" then "U+003A U+003A (::)" else s!"\"<code>{marker}</code>\""
      let postStr := joinOr (postAlts.map hostNTLink)
      s!"{mDesc}, optionally preceded by {hostNTLink pre}, and optionally followed by either {postStr}, such that the sum of the <a>effective piece lengths</a> of the preceding and following strings is at most {maxSum}"
  | .sepBy1 item sep =>
      s!"one or more <a>{hostNTText item}s</a>, separated from each other by {formatCodePoint sep}"
  | .urlUnitsExcludingForbiddenHost minCount =>
      let q := if minCount == 1 then "one or more" else s!"at least {minCount}"
      s!"{q} <a>URL units</a> excluding <a>forbidden host code points</a>"
  | .validDomainSteps beStrict forbidEndsInNum =>
      let strictStr := if beStrict then "true" else "false"
      let step3 :=
        if forbidEndsInNum then
          "\n\n <li><p>If running the <a>ends in a number checker</a> on <var>domain</var> returns true, then return false."
        else ""
      String.intercalate "\n"
        [ "<ol>"
        , s!" <li><p>Let <var>domain</var> be the result of running <a>domain parser</a> with <var>input</var> and {strictStr}."
        , ""
        , " <li><p>If <var>domain</var> is failure, then return false." ++ step3
        , ""
        , " <li><p>Return true."
        , "</ol>"
        ]

private def renderHostRule (r : HostRuleDef) : String :=
  let dfn := formatDfn r.dfnAttrs r.dfnText
  if r.verb == "steps" then
    s!"<p>A <a for=/>string</a> <var>input</var> is {articleFor r.dfnText} {dfn} if these steps return true:\n\n" ++
    renderHostGExpr r.rhs ++
    "\n\n<p class=XXX>Ideally we define this in terms of a sequence of code points that make up a\n<a>valid domain</a> rather than through a whack-a-mole:\n<a href=https://github.com/whatwg/url/issues/245>issue 245</a>."
  else if r.briefList then
    let items :=
      match r.rhs with
      | .alt alts => alts.map (fun e => s!" <li><p>{renderHostGExpr e}.")
      | e => [s!" <li><p>{renderHostGExpr e}."]
    s!"<p>{capFirst (articleFor r.dfnText)} {dfn} {r.verb}\n\n<ul class=brief>\n" ++
    String.intercalate "\n" items ++ "\n</ul>"
  else
    let base := s!"<p>{capFirst (articleFor r.dfnText)} {dfn} {r.verb} {renderHostGExpr r.rhs}."
    if r.nt == .validIPv6PieceString then
      base ++ "\n\n" ++
      s!"<p>The <dfn>effective piece length</dfn> of a <a>valid IPv6-pieces string</a> is the number of\n" ++
      s!"<a>valid IPv6-piece strings</a> it contains. The <a>effective piece length</a> of a\n" ++
      s!"<a>valid IPv6-pieces-and-IPv4 string</a> is the number of <a>valid IPv6-piece strings</a> it\n" ++
      s!"contains, plus {hostGrammarSpec.ipv6IPv4EffectiveLen}.\n\n" ++
      "<p class=note>This is derived from\n<cite>A Recommendation for IPv6 Address Text Representation</cite>. For consistency with IPv4\nleading zeros are not allowed. [[RFC5952]]"
    else base

private def renderHostWriting : String :=
  String.intercalate "\n\n" (hostWritingRules.map renderHostRule)

/-! ## 4. `#host-parsing` (`host parser` & `opaque-host parser`) -/

private def renderHostParserStep : HostParserStep → String
  | .ifStartsWithBracketParseIPv6 openChar closeChar unclosedErr =>
      let oStr := formatCodePoint openChar
      let cStr := formatCodePoint closeChar
      String.intercalate "\n"
        [ " <li>"
        , s!"  <p>If <var>input</var> starts with {oStr}, then:"
        , ""
        , "  <ol>"
        , s!"   <li><p>If <var>input</var> does not end with {cStr}, <a>{unclosedErr.toSpecName}</a>"
        , "   <a>validation error</a>, return failure."
        , ""
        , s!"   <li><p>Return the result of <a lt=\"IPv6 parser\">IPv6 parsing</a> <var>input</var> with its"
        , s!"   leading {oStr} and trailing {cStr} removed."
        , "  </ol>"
        ]
  | .ifOpaqueRunOpaqueHostParser =>
      " <li><p>If <var>isOpaque</var> is true, then return the result of\n <a lt=\"opaque-host parser\">opaque-host parsing</a> <var>input</var>."
  | .assertNotEmpty =>
      " <li><p>Assert: <var>input</var> is not the empty string."
  | .ifContainsPercentByteError err =>
      s!" <li><p>If <var>input</var> contains a <a>percent-encoded byte</a>,\n <a>{err.toSpecName}</a> <a>validation error</a>."
  | .letDomainUTF8DecodePercentDecode =>
      String.intercalate "\n"
        [ " <li>"
        , "  <p>Let <var>domain</var> be the result of running <a>UTF-8 decode without BOM</a> on the"
        , "  <a for=string>percent-decoding</a> of <var>input</var>."
        , ""
        , "  <p class=note>Alternatively <a>UTF-8 decode without BOM or fail</a> can be used, coupled with an"
        , "  early return for failure, as the <a>domain parser</a> fails on U+FFFD ()."
        ]
  | .letAsciiDomainDomainParser beStrict =>
      let bStr := if beStrict then "true" else "false"
      s!" <li><p>Let <var>asciiDomain</var> be the result of running <a>domain parser</a> with\n <var>domain</var> and {bStr}."
  | .ifAsciiDomainFailureReturnFailure =>
      " <li><p>If <var>asciiDomain</var> is failure, then return failure."
  | .ifEndsInNumberParseIPv4 checkBomInInput nonASCIIErr =>
      let checkedVar := if checkBomInInput then "input" else "domain"
      String.intercalate "\n"
        [ " <li>"
        , "  <p>If <var>asciiDomain</var> <a lt=\"ends in a number checker\">ends in a number</a>:"
        , ""
        , "  <ol>"
        , s!"   <li><p>If <var>{checkedVar}</var> is not an <a>ASCII string</a>, <a>{nonASCIIErr.toSpecName}</a>"
        , "   <a>validation error</a>."
        , ""
        , "   <li><p>Return the result of <a lt=\"IPv4 parser\">IPv4 parsing</a> <var>asciiDomain</var>."
        , "  </ol>"
        ]
  | .returnDomain =>
      " <li><p>Return <var>asciiDomain</var>."

private def renderHostParser : String :=
  let steps := (hostParserSpec true).steps.map renderHostParserStep
  "<ol>\n" ++ String.intercalate "\n\n" steps ++ "\n</ol>"

private def renderOpaqueHostStep : OpaqueHostStep → String
  | .failIfForbiddenHostCP err =>
      s!" <li><p>If <var>input</var> contains a <a>forbidden host code point</a>,\n <a>{err.toSpecName}</a> <a>validation error</a>, return failure."
  | .checkNonURLCodePoint err =>
      s!" <li><p>If <var>input</var> contains a <a>code point</a> that is not a <a>URL code point</a> and not\n U+0025 (%), <a>{err.toSpecName}</a> <a>validation error</a>."
  | .checkBadPercent err =>
      s!" <li><p>If <var>input</var> contains a U+0025 (%) and the two <a>code points</a> following it are\n not <a>ASCII hex digits</a>, <a>{err.toSpecName}</a> <a>validation error</a>."
  | .returnEncoded encSet =>
      let name := (encodeSetSpec encSet).dfnText
      s!" <li><p>Return the result of running <a for=string>UTF-8 percent-encode</a> on <var>input</var>\n using the <a>{name}</a>."

private def renderOpaqueHostParser : String :=
  let steps := opaqueHostParserSpec.steps.map renderOpaqueHostStep
  "<ol>\n" ++ String.intercalate "\n\n" steps ++ "\n</ol>"

/-! ## 5. `#url-miscellaneous` (`single-dot`/`double-dot` & `specialSchemeTable`) -/

private def renderDotSegments : String :=
  let singleFolded := joinOr (singleDotSegmentFolded.map (fun s => s!"\"<code>{s}</code>\""))
  let doubleFolded := joinOr (doubleDotSegmentFolded.map (fun s => s!"\"<code>{s}</code>\""))
  String.intercalate "\n"
    [ "<p>A"
    , "<dfn export id=single-dot-path-segment oldids=syntax-url-path-segment-dot>single-dot URL path segment</dfn>"
    , s!"is a <a for=/>URL path segment</a> that is \"<code>{singleDotSegmentExact}</code>\" or an <a>ASCII case-insensitive</a>"
    , s!"match for {singleFolded}."
    , "<!-- \".\" is not a code point here -->"
    , ""
    , "<p>A"
    , "<dfn export id=double-dot-path-segment oldids=syntax-url-path-segment-dotdot>double-dot URL path segment</dfn>"
    , s!"is a <a for=/>URL path segment</a> that is \"<code>{doubleDotSegmentExact}</code>\" or an <a>ASCII case-insensitive</a>"
    , s!"match for {doubleFolded}."
    , "<!-- Referenced by EPUB. -->"
    ]

private def renderSpecialSchemesTable : String :=
  let rows := specialSchemeTable.map (fun (sch, port?) =>
    let pStr := match port? with | some p => toString p.toNat | none => "null"
    s!" <tr><td>\"<code>{sch}</code>\"<td>{pStr}")
  String.intercalate "\n"
    ([ "<table>"
     , " <tr><th><a>Special scheme</a>"
     , "     <th><a>Default port</a>"
     ] ++ rows ++ ["</table>"])

/-! ## 6. `#url-writing` -/

private def urlNTText : URLNT → String
  | .validURLString => "valid URL string"
  | .absoluteURLWithFragmentString => "absolute-URL-with-fragment string"
  | .absoluteURLString => "absolute-URL string"
  | .urlSchemeString => "URL-scheme string"
  | .relativeURLWithFragmentString => "relative-URL-with-fragment string"
  | .relativeURLString => "relative-URL string"
  | .schemeRelativeSpecialURLString => "scheme-relative-special-URL string"
  | .urlPortString => "URL-port string"
  | .schemeRelativeURLString => "scheme-relative-URL string"
  | .opaqueHostAndPortString => "opaque-host-and-port string"
  | .schemeRelativeFileURLString => "scheme-relative-file-URL string"
  | .pathAbsoluteURLString => "path-absolute-URL string"
  | .pathAbsoluteNonAuthorityURLString => "path-absolute-non-authority-URL string"
  | .pathRelativeURLString => "path-relative-URL string"
  | .pathRelativeSchemeLessURLString => "path-relative-scheme-less-URL string"
  | .opaquePathURLString => "opaque-path-URL string"
  | .urlPathSegmentString => "URL-path-segment string"
  | .urlQueryString => "URL-query string"
  | .urlFragmentString => "URL-fragment string"
  | .urlUnits => "URL units"

private def urlNTLink (nt : URLNT) : String :=
  let t := urlNTText nt
  s!"{articleFor t} <a>{t}</a>"

private partial def renderURLGExpr : URLGExpr → String
  | .nt target => urlNTLink target
  | .hostNT target => hostNTLink target
  | .charLit _ desc => desc
  | .lit s =>
      if s == "special-not-file-scheme" then
        "a <a>URL-scheme string</a> that is an <a>ASCII case-insensitive</a> match for a <a>special scheme</a> and not an <a>ASCII case-insensitive</a> match for \"<code>file</code>\""
      else if s == "non-special-scheme" then
        "a <a>URL-scheme string</a> that is <em>not</em> an <a>ASCII case-insensitive</a> match for a <a>special scheme</a>"
      else if s == "file-scheme" then
        "a <a>URL-scheme string</a> that is an <a>ASCII case-insensitive</a> match for \"<code>file</code>\""
      else if s.isEmpty then
        "the empty string"
      else
        s!"\"<code>{s}</code>\""
  | .seq items =>
      let rec go : List URLGExpr → String
        | [] => ""
        | [x] => renderURLGExpr x
        | .charLit _ d :: .alt alts :: rest =>
            let altStr := "one of: " ++ joinOr (alts.map renderURLGExpr)
            let head := s!"{d} and {altStr}"
            if rest.isEmpty then head else head ++ ", followed by " ++ go rest
        | .charLit _ d :: .nt target :: rest =>
            let head := s!"{d} and {urlNTLink target}"
            if rest.isEmpty then head else head ++ ", followed by " ++ go rest
        | x :: .optPrefixPair _ sepDesc tail :: rest =>
            let head := s!"{renderURLGExpr x}, optionally followed by {sepDesc} and {urlNTLink tail}"
            if rest.isEmpty then head else head ++ ", " ++ go rest
        | x :: .opt inner :: rest =>
            let head := s!"{renderURLGExpr x}, optionally followed by {renderURLGExpr inner}"
            if rest.isEmpty then head else head ++ ", " ++ go rest
        | x :: rest =>
            s!"{renderURLGExpr x}, followed by {go rest}"
      go items
  | .alt alts =>
      match alts with
      | [a, b] =>
          if a matches .lit "" then
            s!"either {renderURLGExpr a} or: {renderURLGExpr b}"
          else
            s!"either {renderURLGExpr a}, or {renderURLGExpr b}"
      | _ => "one of: " ++ joinOr (alts.map renderURLGExpr)
  | .opt inner => s!"optionally {renderURLGExpr inner}"
  | .optPrefixPair _ sepDesc tail =>
      s!"optionally followed by {sepDesc} and {urlNTLink tail}"
  | .whenNonNullBase inner =>
      s!"when a non-null <a>base URL</a> is given, {renderURLGExpr inner}"
  | .ifBaseOpaquePath thenExpr elseExpr =>
      s!"{renderURLGExpr thenExpr}, if <a>base URL</a> has an <a for=url>opaque path</a>; otherwise, {renderURLGExpr elseExpr}"
  | .switchOnBaseScheme specialCase fileCase otherCase =>
      String.intercalate "\n"
        [ "or, switching on <a>base URL</a>'s <a for=url>scheme</a>:"
        , ""
        , "  <dl class=switch>"
        , "   <dt>A <a>special scheme</a> that is not \"<code>file</code>\""
        , s!"   <dd><p>{renderURLGExpr specialCase}"
        , "   <dt>\"<code>file</code>\""
        , s!"   <dd><p>{renderURLGExpr fileCase}"
        , "   <dt>Otherwise"
        , s!"   <dd><p>{renderURLGExpr otherCase}"
        , "  </dl>"
        ]
  | .urlSchemeDef =>
      "one <a>ASCII alpha</a>, followed by zero or more of <a>ASCII alphanumeric</a>, U+002B (+), U+002D (-), and U+002E (.).\n" ++
      "<a lt=\"URL-scheme string\">Schemes</a> should be registered in the\n<cite>IANA URI [sic] Schemes</cite> registry.\n[[!IANA-URI-SCHEMES]]\n[[RFC7595]]"
  | .urlPortDef allowEmpty maxPort =>
      let numLine :=
        if maxPort == 65535 then
          "one or more <a>ASCII digits</a> representing a decimal number that is a <a for=/>16-bit unsigned integer</a>."
        else
          s!"one or more <a>ASCII digits</a> representing a decimal number in the range 0 to {maxPort}, inclusive."
      let items :=
        (if allowEmpty then [" <li><p>the empty string"] else []) ++
        [s!" <li><p>{numLine}"]
      "<ul class=brief>\n" ++ String.intercalate "\n" items ++ "\n</ul>"
  | .sepByCount minCount item _ sepDesc =>
      let q := if minCount == 1 then "one or more" else s!"at least {minCount}"
      s!"{q} <a>{urlNTText item}s</a>, separated from each other by {sepDesc}"
  | .urlUnitsExcluding minCount excluded =>
      let q := if minCount == 0 then "zero or more" else if minCount == 1 then "one or more" else s!"at least {minCount}"
      if excluded.isEmpty then s!"{q} <a>URL units</a>"
      else s!"{q} <a>URL units</a> excluding {joinAnd (excluded.map formatCodePoint)}"
  | .notStartingWithDoubleSlash base =>
      s!"{urlNTLink base} that does not start with two U+002F (/) code points"
  | .notStartingWithSlash inner =>
      s!"{renderURLGExpr inner}, and not start with U+002F (/)"
  | .notStartingWithSchemeColon base =>
      s!"{urlNTLink base} that does not start with: a <a>URL-scheme string</a>, followed by U+003A (:)"
  | .headNotSlash inner =>
      s!"{renderURLGExpr inner}, the first of which (if any) is not U+002F (/)"
  | .urlPathSegCases =>
      let exclStr := joinAnd (urlGrammarSpec.pathSegExcluded.map formatCodePoint)
      String.intercalate "\n"
        [ "<ul class=brief>"
        , s!" <li><p>zero or more <a>URL units</a> excluding {exclStr}, that together are not a <a>single-dot URL path segment</a> or a <a>double-dot URL path segment</a>."
        , " <li><p>a <a>single-dot URL path segment</a>"
        , " <li><p>a <a>double-dot URL path segment</a>."
        , "</ul>"
        ]
  | .urlUnitsDef =>
      "<a>URL code points</a> and <a>percent-encoded bytes</a>"

private def renderURLRule (r : URLRuleDef) : String :=
  let dfn := formatDfn r.dfnAttrs r.dfnText
  let lead :=
    if r.nt == .urlUnits then s!"<p>The {dfn} {r.verb}"
    else s!"<p>{capFirst (articleFor r.dfnText)} {dfn} {r.verb}"
  let trailing :=
    match r.sharedTrailingOpt with
    | none => ""
    | some (_, sepDesc, tail) =>
        s!"\n\n<p>any optionally followed by {sepDesc} and {urlNTLink tail}."
  if r.nt == .urlSchemeString then
    s!"{lead} {renderURLGExpr r.rhs}"
  else if r.nt == .urlPortString || r.nt == .urlPathSegmentString then
    s!"{lead}\n\n{renderURLGExpr r.rhs}"
  else if r.nt == .schemeRelativeFileURLString then
    match r.rhs with
    | .seq [.lit pref, .opt (.alt alts)] =>
        let items := alts.map (fun e => s!" <li><p>{renderURLGExpr e}")
        s!"{lead} \"<code>{pref}</code>\", optionally followed by one of the following:\n\n<ul class=brief>\n" ++
        String.intercalate "\n" items ++ "\n</ul>"
    | _ => s!"{lead} {renderURLGExpr r.rhs}."
  else if r.briefList then
    let items :=
      match r.rhs with
      | .alt alts => alts.map (fun e => s!" <li><p>{renderURLGExpr e}")
      | e => [s!" <li><p>{renderURLGExpr e}"]
    s!"{lead}\n\n<ul class=brief>\n" ++ String.intercalate "\n" items ++ "\n</ul>" ++ trailing
  else if r.bulletList then
    let items :=
      match r.rhs with
      | .alt alts =>
          alts.map (fun e =>
            match e with
            | .switchOnBaseScheme .. => s!" <li>\n  <p>{renderURLGExpr e}"
            | _ => s!" <li><p>{renderURLGExpr e},")
      | e => [s!" <li><p>{renderURLGExpr e}"]
    s!"{lead}\n\n<ul>\n" ++ String.intercalate "\n" items ++ "\n</ul>" ++ trailing ++
    "\n\n<p class=note>A non-null <a>base URL</a> is necessary when <a lt=\"URL parser\">parsing</a> a\n<a>relative-URL-with-fragment string</a>."
  else
    s!"{lead} {renderURLGExpr r.rhs}.{trailing}"

private def renderURLWritingRules : String :=
  let rules := urlWritingRules.filter (fun r => r.nt != .urlUnits)
  String.intercalate "\n\n" (rules.map renderURLRule)

private def renderURLCodePoints : String :=
  let sp := urlCodePointSpec
  let alnumPart := if sp.includeASCIIAlnum then ["<a>ASCII alphanumeric</a>,"] else []
  let punctLines := sp.punctChars.map Prod.snd
  let minHex := hexUpperPad4 sp.nonASCIIMin
  let maxHex := formatHexUpper sp.nonASCIIMax
  let exclList :=
    (if sp.excludeSurrogates then ["<a>surrogates</a>"] else []) ++
    (if sp.excludeNoncharacters then ["<a>noncharacters</a>"] else [])
  let exclStr := if exclList.isEmpty then "" else s!", excluding {joinAnd exclList}"
  let tail := s!"and <a>code points</a> in the range U+{minHex} to U+{maxHex}, inclusive{exclStr}."
  "<p>The <dfn export lt=\"URL code point\" id=url-code-points>URL code points</dfn> are\n" ++
  String.intercalate "\n" (alnumPart ++ punctLines ++ [tail])

private def renderURLUnitsRule : String :=
  match urlWritingRules.find? (fun r => r.nt == .urlUnits) with
  | some r => renderURLRule r
  | none => ""

/-! ## 7. `#url-parsing` (`basic URL parser` state machine from `stateDef`) -/

private def stateDfnId : ParserState → String
  | .schemeStart => "scheme-start-state"
  | .scheme => "scheme-state"
  | .noScheme => "no-scheme-state"
  | .specialRelativeOrAuthority => "special-relative-or-authority-state"
  | .pathOrAuthority => "path-or-authority-state"
  | .relative => "relative-state"
  | .relativeSlash => "relative-slash-state"
  | .specialAuthoritySlashes => "special-authority-slashes-state"
  | .specialAuthorityIgnoreSlashes => "special-authority-ignore-slashes-state"
  | .authority => "authority-state"
  | .host => "host-state"
  | .hostname => "hostname-state"
  | .port => "port-state"
  | .file => "file-state"
  | .fileSlash => "file-slash-state"
  | .fileHost => "file-host-state"
  | .pathStart => "path-start-state"
  | .path => "path-state"
  | .opaquePath => "cannot-be-a-base-url-path-state"
  | .query => "query-state"
  | .fragment => "fragment-state"

private def parserStateBlocks : List (List ParserState) :=
  [ [.schemeStart]
  , [.scheme]
  , [.noScheme]
  , [.specialRelativeOrAuthority]
  , [.pathOrAuthority]
  , [.relative]
  , [.relativeSlash]
  , [.specialAuthoritySlashes]
  , [.specialAuthorityIgnoreSlashes]
  , [.authority]
  , [.host, .hostname]
  , [.port]
  , [.file]
  , [.fileSlash]
  , [.fileHost]
  , [.pathStart]
  , [.path]
  , [.opaquePath]
  , [.query]
  , [.fragment]
  ]

private partial def renderParserCond : ParserCond → String
  | .cIsEOF => "<a>c</a> is the <a>EOF code point</a>"
  | .cIsNotEOF => "<a>c</a> is not the <a>EOF code point</a>"
  | .cIs ch => s!"<a>c</a> is {formatCodePoint ch}"
  | .cIsNot ch => s!"<a>c</a> is not {formatCodePoint ch}"
  | .cIsASCIIAlpha => "<a>c</a> is an <a>ASCII alpha</a>"
  | .cIsASCIIAlnumOrPlusMinusDot => "<a>c</a> is an <a>ASCII alphanumeric</a>, U+002B (+), U+002D (-), or U+002E (.)"
  | .cIsASCIIDigit => "<a>c</a> is an <a>ASCII digit</a>"
  | .remStartsWith p => s!"<a>remaining</a> starts with \"<code>{p}</code>\""
  | .remNotStartsWith p => s!"<a>remaining</a> does not start with \"<code>{p}</code>\""
  | .tailNotStartsWithDriveLetter => "<var>input</var> from <var>pointer</var> does not <a>start with a Windows drive letter</a>"
  | .stateOverrideGiven => "<var>state override</var> is given"
  | .stateOverrideNotGiven => "<var>state override</var> is not given"
  | .stateOverrideIs st => s!"<var>state override</var> is <a>{st.toSpecName}</a>"
  | .baseIsNull => "<var>base</var> is null"
  | .baseNonNull => "<var>base</var> is non-null"
  | .baseHasOpaquePath => "<var>base</var> has an <a for=url>opaque path</a>"
  | .baseSchemeIs s => s!"<var>base</var>'s <a for=url>scheme</a> is \"<code>{s}</code>\""
  | .baseSchemeIsNot s => s!"<var>base</var>'s <a for=url>scheme</a> is not \"<code>{s}</code>\""
  | .baseSchemeEqUrlScheme => "<var>base</var>'s <a for=url>scheme</a> is <var>url</var>'s <a for=url>scheme</a>"
  | .basePathNonEmptyAndFirstNormalizedDrive => "<var>base</var>'s <a for=url>path</a>[0] is a <a>normalized Windows drive letter</a>"
  | .urlIsSpecial => "<var>url</var> <a>is special</a>"
  | .urlIsNotSpecial => "<var>url</var> <a>is not special</a>"
  | .urlSchemeIs s => s!"<var>url</var>'s <a for=url>scheme</a> is \"<code>{s}</code>\""
  | .urlHostIsNull => "<var>url</var>'s <a for=url>host</a> is null"
  | .urlHostIsEmpty => "<var>url</var>'s <a for=url>host</a> is the <a>empty host</a>"
  | .urlIncludesCredentials => "<var>url</var> <a>includes credentials</a>"
  | .urlPortNonNull => "<var>url</var>'s <a for=url>port</a> is non-null"
  | .bufferIsEmpty => "<var>buffer</var> is the empty string"
  | .bufferIsNotEmpty => "<var>buffer</var> is not the empty string"
  | .bufferIs s => s!"<var>buffer</var> is \"<code>{s}</code>\""
  | .bufferIsSpecialScheme => "<var>buffer</var> is a <a>special scheme</a>"
  | .bufferIsNotSpecialScheme => "<var>buffer</var> is not a <a>special scheme</a>"
  | .bufferIsWindowsDriveLetter => "<var>buffer</var> is a <a>Windows drive letter</a>"
  | .flagAtSignSeen => "<var>atSignSeen</var> is true"
  | .flagInsideBracketsFalse => "<var>insideBrackets</var> is false"
  | .encodingNotUTF8 => "<var>encoding</var> is not <a>UTF-8</a>"
  | .and a b => s!"{renderParserCond a} and {renderParserCond b}"
  | .or a b => s!"{renderParserCond a} or {renderParserCond b}"
  | .briefOr alts => joinOr (alts.map renderParserCond)

private partial def renderParserStmt (pad : String) : ParserStmt → String
  | .valError err => s!"{pad}<li><p><a>{err.toSpecName}</a> <a>validation error</a>."
  | .setState st => s!"{pad}<li><p>Set <var>state</var> to <a>{st.toSpecName}</a>."
  | .incPointer1 => s!"{pad}<li><p>Increase <var>pointer</var> by 1."
  | .decPointer1 => s!"{pad}<li><p>Decrease <var>pointer</var> by 1."
  | .rewindPointerBufPlus1 => s!"{pad}<li><p>Decrease <var>pointer</var> by the length of <var>buffer</var> plus 1."
  | .startOver => s!"{pad}<li><p>Set <var>pointer</var> to the start of <var>input</var> (start over)."
  | .ret => s!"{pad}<li><p>Return."
  | .retFail => s!"{pad}<li><p>Return failure."
  | .assert msg => s!"{pad}<li><p>Assert: {msg}."
  | .clearBuffer => s!"{pad}<li><p>Set <var>buffer</var> to the empty string."
  | .appendCLowerToBuffer => s!"{pad}<li><p>Append <a>c</a>, <a lt=\"ASCII lowercase\">lowercased</a>, to <var>buffer</var>."
  | .appendCToBuffer => s!"{pad}<li><p>Append <a>c</a> to <var>buffer</var>."
  | .prependBufferStr s => s!"{pad}<li><p>Prepend \"<code>{s}</code>\" to <var>buffer</var>."
  | .setFlagAtSignSeen b => s!"{pad}<li><p>Set <var>atSignSeen</var> to {if b then "true" else "false"}."
  | .updateInsideBracketsFromC => s!"{pad}<li><p>If <a>c</a> is U+005B ([), then set <var>insideBrackets</var> to true; otherwise if <a>c</a> is U+005D (]), then set <var>insideBrackets</var> to false."
  | .setUrlSchemeFromBuffer => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>scheme</a> to <var>buffer</var>."
  | .setUrlSchemeLit s => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>scheme</a> to \"<code>{s}</code>\"."
  | .setUrlSchemeFromBase => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>scheme</a> to <var>base</var>'s <a for=url>scheme</a>."
  | .setUrlHostEmpty => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>host</a> to the <a>empty host</a>."
  | .setUrlHostFromBase => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>host</a> to <var>base</var>'s <a for=url>host</a>."
  | .setUrlPathEmpty => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>path</a> to the empty list."
  | .setUrlPathFromBase => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>path</a> to a <a for=list>clone</a> of <var>base</var>'s <a for=url>path</a>."
  | .setUrlPathOpaqueEmpty => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>path</a> to the empty string."
  | .appendEmptyToUrlPath => s!"{pad}<li><p>Append the empty string to <var>url</var>'s <a for=url>path</a>."
  | .appendBasePath0ToUrlPath => s!"{pad}<li><p>Append <var>base</var>'s <a for=url>path</a>[0] to <var>url</var>'s <a for=url>path</a>."
  | .shortenUrlPath => s!"{pad}<li><p><a lt=\"shorten a url's path\">Shorten</a> <var>url</var>'s <a for=url>path</a>."
  | .setUrlQueryNull => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>query</a> to null."
  | .setUrlQueryEmpty => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>query</a> to the empty string."
  | .setUrlQueryFromBase => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>query</a> to <var>base</var>'s <a for=url>query</a>."
  | .setUrlFragmentEmpty => s!"{pad}<li><p>Set <var>url</var>'s <a for=url>fragment</a> to the empty string."
  | .cloneBaseIntoUrl includePathAndQuery =>
      if includePathAndQuery then
        s!"{pad}<li><p>Set <var>url</var>'s <a for=url>username</a> to <var>base</var>'s <a for=url>username</a>, <var>url</var>'s <a for=url>password</a> to <var>base</var>'s <a for=url>password</a>, <var>url</var>'s <a for=url>host</a> to <var>base</var>'s <a for=url>host</a>, <var>url</var>'s <a for=url>port</a> to <var>base</var>'s <a for=url>port</a>, <var>url</var>'s <a for=url>path</a> to a <a for=list>clone</a> of <var>base</var>'s <a for=url>path</a>, and <var>url</var>'s <a for=url>query</a> to <var>base</var>'s <a for=url>query</a>."
      else
        s!"{pad}<li><p>Set <var>url</var>'s <a for=url>username</a> to <var>base</var>'s <a for=url>username</a>, <var>url</var>'s <a for=url>password</a> to <var>base</var>'s <a for=url>password</a>, <var>url</var>'s <a for=url>host</a> to <var>base</var>'s <a for=url>host</a>, and <var>url</var>'s <a for=url>port</a> to <var>base</var>'s <a for=url>port</a>."
  | .elideDefaultPortIfMatches =>
      s!"{pad}<li><p>If <var>url</var>'s <a for=url>port</a> is <var>url</var>'s <a for=url>scheme</a>'s <a>default port</a>, then set <var>url</var>'s <a for=url>port</a> to null."
  | .foldAtSignUserinfo =>
      s!"{pad}<li><p>For each <var>codePoint</var> in <var>buffer</var>: if <var>codePoint</var> is U+003A (:) and <var>passwordTokenSeen</var> is false, set <var>passwordTokenSeen</var> to true; otherwise append <var>codePoint</var>, <a for=string>UTF-8 percent-encoded</a> with the <a>userinfo percent-encode set</a>, to <var>url</var>'s <a for=url>password</a> if <var>passwordTokenSeen</var> is true, or to <var>url</var>'s <a for=url>username</a> otherwise. Set <var>buffer</var> to the empty string."
  | .parseHost isOpaque setStateOnOk localhostEmpty =>
      let opCond := renderParserCond isOpaque
      let locNote := if localhostEmpty then " If <var>host</var> is \"<code>localhost</code>\", then set <var>host</var> to the <a>empty host</a>." else ""
      let nextSt := match setStateOnOk with
        | some st => s!" Set <var>state</var> to <a>{st.toSpecName}</a>."
        | none => ""
      s!"{pad}<li><p>Let <var>host</var> be the result of <a lt=\"host parser\">host parsing</a> <var>buffer</var> with <var>isOpaque</var> set to whether {opCond}. If <var>host</var> is failure, then return failure.{locNote} Set <var>url</var>'s <a for=url>host</a> to <var>host</var> and <var>buffer</var> to the empty string.{nextSt}"
  | .parsePortAndFinalize returnIfOverride =>
      let ovNote := if returnIfOverride then " If <var>state override</var> is given, then return." else ""
      s!"{pad}<li><p>If <var>buffer</var> is not the empty string, parse <var>buffer</var> in base 10: if the result is strictly greater than 2<sup>16</sup> &minus; 1, <a>port-out-of-range</a> <a>validation error</a> and return failure; otherwise set <var>url</var>'s <a for=url>port</a> to null if it equals <var>url</var>'s <a for=url>scheme</a>'s <a>default port</a>, or to the parsed integer otherwise, and set <var>buffer</var> to the empty string.{ovNote}"
  | .applyPathDelimAndAdvance =>
      s!"{pad}<li><p>Finalize the path segment in <var>buffer</var> (emitting <a>invalid-reverse-solidus</a> <a>validation error</a> if <var>url</var> <a>is special</a> and <a>c</a> is U+005C (\\), handling <a>double-dot URL path segment</a> and <a>single-dot URL path segment</a>, normalizing an initial <a>Windows drive letter</a> for \"<code>file</code>\", and appending to <var>url</var>'s <a for=url>path</a>), set <var>buffer</var> to the empty string, and transition to <a>query state</a> on U+003F (?) or <a>fragment state</a> on U+0023 (#)."
  | .encodeAndAppendPathUnit =>
      s!"{pad}<li><p>If <a>c</a> is not a <a>URL code point</a> and not U+0025 (%), or if <a>c</a> is U+0025 (%) and <a>remaining</a> does not start with two <a>ASCII hex digits</a>, <a>invalid-URL-unit</a> <a>validation error</a>. <a for=string>UTF-8 percent-encode</a> <a>c</a> using the <a>path percent-encode set</a> and append the result to <var>buffer</var>."
  | .encodeAndAppendOpaquePathSpace =>
      s!"{pad}<li><p>If <a>remaining</a> starts with U+003F (?) or U+0023 (#), append \"<code>%20</code>\" to <var>url</var>'s <a for=url>path</a>; otherwise append U+0020 SPACE to <var>url</var>'s <a for=url>path</a>."
  | .encodeAndAppendOpaquePathChar =>
      s!"{pad}<li><p>If <a>c</a> is not the <a>EOF code point</a>, not a <a>URL code point</a>, and not U+0025 (%), or if <a>c</a> is U+0025 (%) and <a>remaining</a> does not start with two <a>ASCII hex digits</a>, <a>invalid-URL-unit</a> <a>validation error</a>. If <a>c</a> is not the <a>EOF code point</a>, <a for=string>UTF-8 percent-encode</a> <a>c</a> using the <a>C0 control percent-encode set</a> and append the result to <var>url</var>'s <a for=url>path</a>."
  | .forceEncodingUTF8 =>
      s!"{pad}<li><p>Set <var>encoding</var> to <a>UTF-8</a>."
  | .encodeAndAppendQueryFromBuffer =>
      s!"{pad}<li><p>Let <var>queryPercentEncodeSet</var> be the <a>special-query percent-encode set</a> if <var>url</var> <a>is special</a>; otherwise the <a>query percent-encode set</a>. <a for=string>Percent-encode after encoding</a>, with <var>encoding</var>, <var>buffer</var>, and <var>queryPercentEncodeSet</var>, and append the result to <var>url</var>'s <a for=url>query</a>. Set <var>buffer</var> to the empty string."
  | .appendCToBufferValidated =>
      s!"{pad}<li><p>If <a>c</a> is not a <a>URL code point</a> and not U+0025 (%), or if <a>c</a> is U+0025 (%) and <a>remaining</a> does not start with two <a>ASCII hex digits</a>, <a>invalid-URL-unit</a> <a>validation error</a>. Append <a>c</a> to <var>buffer</var>."
  | .encodeAndAppendFragmentChar =>
      s!"{pad}<li><p>If <a>c</a> is not the <a>EOF code point</a>, not a <a>URL code point</a>, and not U+0025 (%), or if <a>c</a> is U+0025 (%) and <a>remaining</a> does not start with two <a>ASCII hex digits</a>, <a>invalid-URL-unit</a> <a>validation error</a>. <a for=string>UTF-8 percent-encode</a> <a>c</a> using the <a>fragment percent-encode set</a> and append the result to <var>url</var>'s <a for=url>fragment</a>."
  | .inlineDecPtrAndThen stmts =>
      let inner := String.intercalate "\n" (stmts.map (renderParserStmt (pad ++ "   ")))
      s!"{pad}<li>\n{pad} <p>Decrease <var>pointer</var> by 1, and then:\n\n{pad} <ol>\n{inner}\n{pad} </ol>"
  | .condChain arms fallback =>
      let renderArm (idx : Nat) (cond : ParserCond) (body : List ParserStmt) : String :=
        let prefixWord := if idx == 0 then "If" else "Otherwise, if"
        let inner := String.intercalate "\n" (body.map (renderParserStmt (pad ++ "   ")))
        s!"{pad}<li>\n{pad} <p>{prefixWord} {renderParserCond cond}, then:\n\n{pad} <ol>\n{inner}\n{pad} </ol>"
      let armStrs := (arms.zipIdx).map (fun ((c, b), i) => renderArm i c b)
      let fbStrs :=
        if fallback.isEmpty then []
        else
          let inner := String.intercalate "\n" (fallback.map (renderParserStmt (pad ++ "   ")))
          [s!"{pad}<li>\n{pad} <p>Otherwise:\n\n{pad} <ol>\n{inner}\n{pad} </ol>"]
      String.intercalate "\n\n" (armStrs ++ fbStrs)

private def renderStateBlock (sts : List ParserState) : String :=
  match sts with
  | [] => ""
  | st0 :: _ =>
      let dtLines := sts.map (fun st =>
        s!"   <dt><dfn export for=\"basic URL parser\" id={stateDfnId st}>{st.toSpecName}</dfn>")
      let defn := stateDef st0
      let stepLines := defn.steps.map (renderParserStmt "     ")
      String.intercalate "\n" dtLines ++ "\n" ++
      "   <dd>\n    <ol>\n" ++ String.intercalate "\n\n" stepLines ++ "\n    </ol>"

private def renderBasicURLParserStates : String :=
  "  <dl class=switch>\n" ++
  String.intercalate "\n\n" (parserStateBlocks.map renderStateBlock) ++
  "\n  </dl>"

/-! ## 8. `#url-class` (`URL` attribute setters from `urlSettersSpec`) -/

private def renderSetterGuard : SetterGuard → String
  | .cannotHaveUsernamePasswordPort => "<a>this</a>'s <a for=URL>URL</a> <a>cannot have a username/password/port</a>"
  | .hasOpaquePath => "<a>this</a>'s <a for=URL>URL</a> has an <a for=url>opaque path</a>"
  | .givenValueIsEmpty => "the given value is the empty string"

private def renderSetterStep : SetterStep → List String
  | .guardReturn g =>
      [s!" <li><p>If {renderSetterGuard g}, then return."]
  | .parseFullAndReplaceOrThrow =>
      [ " <li><p>Let <var>parsedURL</var> be the result of running the <a>basic URL parser</a> on the given value."
      , " <li><p>If <var>parsedURL</var> is failure, then <a>throw</a> a {{TypeError}}."
      , " <li><p>Set <a>this</a>'s <a for=URL>URL</a> to <var>parsedURL</var>."
      ]
  | .basicURLParseGivenPlusColon st =>
      [s!" <li><p><a lt=\"basic URL parser\">Basic URL parse</a> the given value, followed by U+003A (:), with <a>this</a>'s <a for=URL>URL</a> as <a for=\"basic URL parser\"><i>url</i></a> and <a>{st.toSpecName}</a> as <a for=\"basic URL parser\"><i>state override</i></a>."]
  | .basicURLParseGiven st =>
      [s!" <li><p><a lt=\"basic URL parser\">Basic URL parse</a> the given value with <a>this</a>'s <a for=URL>URL</a> as <a for=\"basic URL parser\"><i>url</i></a> and <a>{st.toSpecName}</a> as <a for=\"basic URL parser\"><i>state override</i></a>."]
  | .basicURLParseInput st =>
      [s!" <li><p><a lt=\"basic URL parser\">Basic URL parse</a> <var>input</var> with <a>this</a>'s <a for=URL>URL</a> as <a for=\"basic URL parser\"><i>url</i></a> and <a>{st.toSpecName}</a> as <a for=\"basic URL parser\"><i>state override</i></a>."]
  | .setUsername =>
      [" <li><p><a for=url>Set the username</a> given <a>this</a>'s <a for=URL>URL</a> and the given value."]
  | .setPassword =>
      [" <li><p><a for=url>Set the password</a> given <a>this</a>'s <a for=URL>URL</a> and the given value."]
  | .clearPortIfEmptyElseParse =>
      [ " <li><p>If the given value is the empty string, then set <a>this</a>'s <a for=URL>URL</a>'s <a for=url>port</a> to null."
      , " <li><p>Otherwise, <a lt=\"basic URL parser\">basic URL parse</a> the given value with <a>this</a>'s <a for=URL>URL</a> as <a for=\"basic URL parser\"><i>url</i></a> and <a>port state</a> as <a for=\"basic URL parser\"><i>state override</i></a>."
      ]
  | .emptyPath =>
      [" <li><p>Set <a>this</a>'s <a for=URL>URL</a>'s <a for=url>path</a> to the empty list."]
  | .clearQueryIfEmptyElseSetEmptyAndParse =>
      [ " <li><p>Let <var>url</var> be <a>this</a>'s <a for=URL>URL</a>."
      , String.intercalate "\n"
          [ " <li>"
          , "  <p>If the given value is the empty string:"
          , ""
          , "  <ol>"
          , "   <li><p>Set <var>url</var>'s <a for=url>query</a> to null."
          , ""
          , "   <li><p>Empty <a>this</a>'s <a for=URL>query object</a>'s <a for=URLSearchParams>list</a>."
          , ""
          , "   <li><p>Return."
          , "  </ol>"
          ]
      , " <li><p>Let <var>input</var> be the given value with a single leading U+003F (?) removed, if any."
      , " <li><p>Set <var>url</var>'s <a for=url>query</a> to the empty string."
      , " <li><p><a lt=\"basic URL parser\">Basic URL parse</a> <var>input</var> with <var>url</var> as <a for=\"basic URL parser\"><i>url</i></a> and <a>query state</a> as <a for=\"basic URL parser\"><i>state override</i></a>."
      , " <li><p>Set <a>this</a>'s <a for=URL>query object</a>'s <a for=URLSearchParams>list</a> to the result of <a lt=\"urlencoded string parser\">parsing</a> <var>input</var>."
      ]
  | .clearFragmentIfEmptyElseSetEmptyAndParse =>
      [ String.intercalate "\n"
          [ " <li>"
          , "  <p>If the given value is the empty string:"
          , ""
          , "  <ol>"
          , "   <li><p>Set <a>this</a>'s <a for=URL>URL</a>'s <a for=url>fragment</a> to null."
          , ""
          , "   <li><p>Return."
          , "  </ol>"
          ]
      , " <li><p>Let <var>input</var> be the given value with a single leading U+0023 (#) removed, if any."
      , " <li><p>Set <a>this</a>'s <a for=URL>URL</a>'s <a for=url>fragment</a> to the empty string."
      , " <li><p><a lt=\"basic URL parser\">Basic URL parse</a> <var>input</var> with <a>this</a>'s <a for=URL>URL</a> as <a for=\"basic URL parser\"><i>url</i></a> and <a>fragment state</a> as <a for=\"basic URL parser\"><i>state override</i></a>."
      ]
  | .emptyQueryObjectList =>
      [" <li><p>Empty <a>this</a>'s <a for=URL>query object</a>'s <a for=URLSearchParams>list</a>."]
  | .syncQueryObjectListFromParsed =>
      [ " <li><p>Let <var>query</var> be <a>this</a>'s <a for=URL>URL</a>'s <a for=url>query</a>."
      , " <li><p>If <var>query</var> is non-null, then set <a>this</a>'s <a for=URL>query object</a>'s <a for=URLSearchParams>list</a> to the result of <a lt=\"urlencoded string parser\">parsing</a> <var>query</var>."
      ]

private def renderSetter (s : URLSetterDef) : String :=
  if s.singleSentence then
    match s.steps with
    | [.basicURLParseGivenPlusColon st] =>
        s!"<p>The <code><a attribute for=URL>{s.attrName}</a></code> setter steps are to\n" ++
        s!"<a lt=\"basic URL parser\">basic URL parse</a> the given value, followed by U+003A (:), with\n" ++
        s!"<a>this</a>'s <a for=URL>URL</a> as <a for=\"basic URL parser\"><i>url</i></a> and\n" ++
        s!"<a>{st.toSpecName}</a> as <a for=\"basic URL parser\"><i>state override</i></a>."
    | _ =>
        let items := s.steps.flatMap renderSetterStep
        s!"<p>The <code><a attribute for=URL>{s.attrName}</a></code> setter steps are:\n\n<ol>\n" ++
        String.intercalate "\n\n" items ++ "\n</ol>"
  else
    let items := s.steps.flatMap renderSetterStep
    s!"<p>The <code><a attribute for=URL>{s.attrName}</a></code> setter steps are:\n\n<ol>\n" ++
    String.intercalate "\n\n" items ++ "\n</ol>"

/-! ## Master Registry of Generated Blocks -/

private def encodeSetBlockId : EncodeSetId → String
  | .c0Control => "encode-set-c0-control"
  | .fragment => "encode-set-fragment"
  | .query => "encode-set-query"
  | .specialQuery => "encode-set-special-query"
  | .path => "encode-set-path"
  | .userinfo => "encode-set-userinfo"
  | .component => "encode-set-component"
  | .formUrlencoded => "encode-set-form-urlencoded"

def generatedBlocks : List (String × String) :=
  [ ("percent-encode-byte", renderPercentEncodeByte)
  , ("percent-decode", renderPercentDecode)
  ] ++
  encodeSetOrder.map (fun id => (encodeSetBlockId id, renderEncodeSet id)) ++
  [ ("domain-parser", renderDomainParser)
  , ("host-writing", renderHostWriting)
  , ("host-parser", renderHostParser)
  , ("opaque-host-parser", renderOpaqueHostParser)
  , ("dot-segments", renderDotSegments)
  , ("special-schemes", renderSpecialSchemesTable)
  , ("url-writing-rules", renderURLWritingRules)
  , ("url-code-points", renderURLCodePoints)
  , ("url-units", renderURLUnitsRule)
  , ("basic-url-parser-states", renderBasicURLParserStates)
  ] ++
  urlSettersSpec.map (fun s => (s!"setter-{s.attrName}", renderSetter s))

/-! ## Marker Splicing & Strict Verification -/

private def beginMarker (id : String) : String := s!"<!-- BEGIN GENERATED: {id} -->"
private def endMarker (id : String) : String := s!"<!-- END GENERATED: {id} -->"

private def trimPrefix? (s pref : String) : Option String :=
  if s.startsWith pref then some ((s.drop pref.length).toString) else none

private def parseMarkerLine (line : String) : Option (Bool × String) :=
  let t := line.trimAscii.toString
  match trimPrefix? t "<!-- BEGIN GENERATED: " with
  | some rest =>
      if rest.endsWith " -->" then some (true, (rest.dropEnd 4).toString)
      else none
  | none =>
      match trimPrefix? t "<!-- END GENERATED: " with
      | some rest =>
          if rest.endsWith " -->" then some (false, (rest.dropEnd 4).toString)
          else none
      | none => none

private def lookupBlock (id : String) : Option String :=
  (generatedBlocks.find? (fun p => p.1 == id)).map Prod.snd

private structure SpliceResult where
  updated : String
  seenIds : List String
  mismatches : List String
  errors : List String

private def processFile (content : String) : SpliceResult :=
  let lines := content.splitOn "\n"
  let rec go (rest : List String) (inBlock : Option (String × List String))
      (outRev : List String) (seenRev mismatchesRev errorsRev : List String) : SpliceResult :=
    match rest with
    | [] =>
        let errorsRev :=
          match inBlock with
          | some (id, _) => s!"Unclosed BEGIN marker for '{id}'" :: errorsRev
          | none => errorsRev
        let seen := seenRev.reverse
        let expectedIds := generatedBlocks.map Prod.fst
        let missing := expectedIds.filter (fun id => !seen.contains id)
        let errorsRev := missing.foldl (fun acc id => s!"Missing generated block '{id}'" :: acc) errorsRev
        { updated := String.intercalate "\n" outRev.reverse
          seenIds := seen
          mismatches := mismatchesRev.reverse
          errors := errorsRev.reverse }
    | line :: tl =>
        match parseMarkerLine line with
        | some (true, id) =>
            match inBlock with
            | some (curId, _) =>
                go tl inBlock (line :: outRev) seenRev mismatchesRev
                  (s!"Nested BEGIN marker '{id}' inside '{curId}'" :: errorsRev)
            | none =>
                let errorsRev :=
                  if (lookupBlock id).isNone then
                    s!"Unknown generated block '{id}'" :: errorsRev
                  else if seenRev.contains id then
                    s!"Duplicate generated block '{id}'" :: errorsRev
                  else errorsRev
                go tl (some (id, [])) (line :: outRev) (id :: seenRev) mismatchesRev errorsRev
        | some (false, id) =>
            match inBlock with
            | none =>
                go tl none (line :: outRev) seenRev mismatchesRev
                  (s!"Unmatched END marker for '{id}'" :: errorsRev)
            | some (curId, capturedRev) =>
                if curId != id then
                  go tl none (line :: outRev) seenRev mismatchesRev
                    (s!"Mismatched END marker: expected '{curId}', got '{id}'" :: errorsRev)
                else
                  let existing := String.intercalate "\n" capturedRev.reverse
                  match lookupBlock id with
                  | some expected =>
                      let mismatchesRev :=
                        if existing != expected then id :: mismatchesRev else mismatchesRev
                      let newLinesRev := (expected.splitOn "\n").reverse
                      go tl none (line :: (newLinesRev ++ outRev)) seenRev mismatchesRev errorsRev
                  | none =>
                      go tl none (line :: (capturedRev ++ outRev)) seenRev mismatchesRev errorsRev
        | none =>
            match inBlock with
            | some (curId, capturedRev) =>
                go tl (some (curId, line :: capturedRev)) outRev seenRev mismatchesRev errorsRev
            | none =>
                go tl none (line :: outRev) seenRev mismatchesRev errorsRev
  go lines none [] [] [] []

end GenProse

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--list"] =>
      for (id, _) in GenProse.generatedBlocks do
        IO.println id
      return 0
  | ["--check", path] =>
      let content ← IO.FS.readFile path
      let res := GenProse.processFile content
      if !res.errors.isEmpty then
        for err in res.errors do
          IO.eprintln s!"[gen_prose] ERROR: {err}"
        return 1
      if !res.mismatches.isEmpty then
        for id in res.mismatches do
          IO.eprintln s!"[gen_prose] OUT OF SYNC: generated block '{id}' differs from URL.Spec"
        return 1
      IO.println s!"[gen_prose] OK: all {res.seenIds.length} generated blocks in {path} match URL.Spec byte-for-byte."
      return 0
  | ["--write", path] =>
      let content ← IO.FS.readFile path
      let res := GenProse.processFile content
      if !res.errors.isEmpty then
        for err in res.errors do
          IO.eprintln s!"[gen_prose] ERROR: {err}"
        return 1
      IO.FS.writeFile path res.updated
      IO.println s!"[gen_prose] WROTE {res.seenIds.length} generated blocks into {path}."
      return 0
  | _ =>
      IO.eprintln "Usage: gen_prose (--check <url.bs> | --write <url.bs> | --list)"
      return 2
