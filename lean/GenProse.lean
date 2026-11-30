import URL.Spec

/-!
# Uniform Bikeshed Prose Generator (`Strategy 2b: Lean -> Uniform Prose`)

Reads directly from the single-source-of-truth Lean ASTs in `URL.Spec` and renders
uniform, structured WHATWG Bikeshed prose into marked regions inside `url.bs`:

  `<!-- BEGIN GENERATED: <blockId> -->`
  ...
  `<!-- END GENERATED: <blockId> -->`

Non-generated content in `url.bs` (`<p class=note>`, `<p class=warning>`, `<p class=XXX>`,
`#example-*` tables, and `#api` getters) remains outside generated blocks and is preserved
byte-for-byte. In `--check` mode, exits non-zero if `url.bs` differs by even 1 character
from the AST-rendered output (or has missing/duplicate/corrupted markers).
-/

namespace GenProse

open URL

/-! ## HTML & Uniform Formatting Helpers -/

private def htmlEscape (s : String) : String :=
  s.toList.foldl (fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | c   => acc.push c) ""

private def codeSpan (s : String) : String :=
  s!"<code>{htmlEscape s}</code>"

private def hex4 (n : Nat) : String :=
  let d3 := upperHexDigitChar ((n / 4096) % 16)
  let d2 := upperHexDigitChar ((n / 256) % 16)
  let d1 := upperHexDigitChar ((n / 16) % 16)
  let d0 := upperHexDigitChar (n % 16)
  String.ofList [d3, d2, d1, d0]

private def codePointLit (cp : UInt8) (disp : String) : String :=
  let uHex := s!"U+{hex4 cp.toNat}"
  if disp.length > 1 then s!"{uHex} {disp}"
  else s!"{uHex} ({htmlEscape disp})"

private def charCodePoint (ch : Char) (label : String) : String :=
  let uHex := s!"U+{hex4 ch.toNat}"
  if label.length > 1 then s!"{uHex} {label}"
  else s!"{uHex} ({htmlEscape label})"

private def joinCommaAnd : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | xs =>
      let init := xs.dropLast
      let last := xs.getLast!
      String.intercalate ", " init ++ s!", and {last}"

private def joinCommaOr : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} or {b}"
  | xs =>
      let init := xs.dropLast
      let last := xs.getLast!
      String.intercalate ", " init ++ s!", or {last}"

private def indentStr (depth : Nat) : String :=
  String.ofList (List.replicate (depth * 2) ' ')

private def capitalizeFirst (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toUpper :: cs)

private def renderOl (depth : Nat) (lines : List String) : String :=
  let ind := indentStr depth
  let inner := lines.map (fun l => indentStr (depth + 1) ++ l)
  String.intercalate "\n" ([s!"{ind}<ol>"] ++ inner ++ [s!"{ind}</ol>"])

private def wrapLi (depth : Nat) (text : String) (sub : Option String := none) : String :=
  match sub with
  | none => s!"{indentStr depth}<li><p>{text}</p>"
  | some s => s!"{indentStr depth}<li><p>{text}</p>\n{s}"

private def renderAttr (k v : String) : String :=
  s!" {k}=\"{v}\""

private def renderOptAttr (k : String) : Option String → String
  | none => ""
  | some v => renderAttr k v

/-! ## Section 1: `#percent-encoded-bytes` (`URL.Spec.PercentEncoding`) -/

private def renderPctByteDef : String :=
  let s := percentEncodedByteSpec
  let pref := charCodePoint s.prefixChar (String.singleton s.prefixChar)
  s!"<p>A <dfn>percent-encoded byte</dfn> is a string consisting of {pref} followed by {s.hexDigitCount} <a for=/>ASCII hex digits</a>.</p>"

private def renderPctEncodeByte : String :=
  let s := percentEncodeByteSpec
  let casing := if s.uppercase then "uppercase" else "lowercase"
  let pref := charCodePoint s.prefixChar (String.singleton s.prefixChar)
  String.intercalate "\n"
    [ s!"<p>To <dfn for=byte id=percent-encode>percent-encode</dfn> a <a for=/>byte</a> <var>byte</var>,"
    , s!"return a <a for=/>string</a> consisting of {pref}, followed by a double-digit"
    , s!"{casing} hexadecimal representation of <var>byte</var> (using {s.hexDigitCount} hex digits).</p>" ]

private def renderPctDecodeBytesSig : String :=
  String.intercalate "\n"
    [ "<p>To <dfn export for=\"byte sequence\" id=percent-decode>percent-decode</dfn> a"
    , "<a for=/>byte sequence</a> <var>input</var>, run these steps:</p>" ]

private def renderPctDecodeBranch (b : PctDecodeBranchCond × PctDecodeStep) : String :=
  let condText :=
    match b.1 with
    | .neByte cp g => s!"If <var>byte</var> is not {codePointLit cp g}"
    | .eqByteAndNextTwoNotHex cp g =>
        s!"Otherwise, if <var>byte</var> is {codePointLit cp g} and the next two bytes following <var>byte</var> in <var>input</var> are not <a for=/>ASCII hex digits</a>"
    | .otherwise => "Otherwise"
  let actText :=
    match b.2 with
    | .appendInputByte => "append <var>byte</var> to <var>output</var>."
    | .decodeNextTwoHexAndSkip skip =>
        let step1 := "Let <var>bytePoint</var> be the two bytes after <var>byte</var> in <var>input</var>, decoded, and then interpreted as a hexadecimal number."
        let step2 := "Append a byte whose value is <var>bytePoint</var> to <var>output</var>."
        let step3 := s!"Skip the next {skip} bytes in <var>input</var>."
        "\n" ++ renderOl 3
          [ wrapLi 4 step1
          , wrapLi 4 step2
          , wrapLi 4 step3 ]
  match b.2 with
  | .appendInputByte => wrapLi 2 s!"{condText}, {actText}"
  | .decodeNextTwoHexAndSkip _ => wrapLi 2 s!"{condText}:" (some actText)

private def renderPctDecodeBytesSteps : String :=
  let branchLis := percentDecodeBytesSpec.branches.map renderPctDecodeBranch
  renderOl 0
    [ wrapLi 1 "Let <var>output</var> be an empty <a for=/>byte sequence</a>."
    , wrapLi 1 "For each <var>byte</var> of <var>input</var>:" (some (renderOl 1 branchLis))
    , wrapLi 1 "Return <var>output</var>." ]

private def renderPctDecodeString : String :=
  let enc := percentDecodeStringSpec.encodingName
  String.intercalate "\n"
    [ "<p>To <dfn export for=string>percent-decode</dfn> a <a for=/>scalar value string</a>"
    , "<var>input</var>, run these steps:</p>"
    , renderOl 0
        [ wrapLi 1 s!"Let <var>bytes</var> be the <a for=/>{enc} encode</a> of <var>input</var>."
        , wrapLi 1 "Return the <a for=\"byte sequence\">percent-decode</a> of <var>bytes</var>." ] ]

private def renderEncodeSetAtom : EncodeSetAtom → String
  | .c0Controls => "<a for=/>C0 controls</a>"
  | .gtCodePoint bound glyph => s!"all code points greater than {codePointLit bound glyph}"
  | .char cp disp => codePointLit cp disp
  | .range lo hi loD hiD => s!"{codePointLit lo loD} to {codePointLit hi hiD}, inclusive"

private def renderEncodeSet (id : EncodeSetId) : String :=
  let spec := encodeSetSpec id
  let attrs :=
    (if spec.isExport then " export" else "") ++
    renderOptAttr "oldids" spec.oldids
  let dfnBody :=
    if spec.codeName then
      let pfx := "application/x-www-form-urlencoded"
      let tail := " percent-encode set"
      s!"<code>{pfx}</code>{tail}"
    else
      spec.name
  let atomStr := joinCommaAnd (spec.atoms.map renderEncodeSetAtom)
  let baseStr :=
    match spec.base with
    | none => atomStr
    | some bid =>
        let bspec := encodeSetSpec bid
        let bLink :=
          if bspec.codeName then s!"<a><code>application/x-www-form-urlencoded</code> percent-encode set</a>"
          else s!"<a>{bspec.name}</a>"
        s!"{bLink} and {atomStr}"
  s!"<p>The <dfn{attrs}>{dfnBody}</dfn> is a <a>percent-encode set</a> consisting of the {baseStr}.</p>"

private def renderEncodeSetsPart1 : String :=
  let intro := "<p>A <dfn>percent-encode set</dfn> is a <a for=/>set</a> of <a for=/>code points</a>.</p>"
  String.intercalate "\n\n" (intro :: [.c0, .fragment, .query].map renderEncodeSet)

private def renderEncodeSetsPart2 : String :=
  String.intercalate "\n\n" ([.specialQuery, .path, .userinfo, .component].map renderEncodeSet)

private def renderEncodeSetsPart3 : String :=
  renderEncodeSet .formUrlencoded

private def renderPctEncodeAfterEncoding : String :=
  let s := percentEncodeAfterEncodingSpec
  let allowedNames := s.allowedNonUTF8Sets.map (fun id =>
    let sp := encodeSetSpec id
    if sp.codeName then "the <a><code>application/x-www-form-urlencoded</code> percent-encode set</a>"
    else s!"the <a>{sp.name}</a>")
  let spaceSet :=
    let sp := encodeSetSpec s.spaceAsPlusSet
    if sp.codeName then "<a><code>application/x-www-form-urlencoded</code> percent-encode set</a>"
    else s!"<a>{sp.name}</a>"
  let sig := String.intercalate "\n"
    [ "<p>To <dfn for=string>percent-encode after encoding</dfn>, given an <a for=/>encoding</a>"
    , "<var>encoding</var>, <a for=/>scalar value string</a> <var>input</var>, a"
    , "<var>percentEncodeSet</var>, and an optional boolean <var>spaceAsPlus</var> (default false),"
    , "run these steps:</p>" ]
  let nonAscii := codePointLit s.nonASCIIBound "~"
  let spByte := codePointLit s.spaceByte "SPACE"
  let spRep := charCodePoint s.spaceReplacement (String.singleton s.spaceReplacement)
  let steps := renderOl 0
    [ wrapLi 1 "Let <var>encoder</var> be the result of <a>getting an encoder</a> from <var>encoding</var>."
    , wrapLi 1 "Let <var>inputQueue</var> be <var>input</var> converted to an <a for=/>I/O queue</a>."
    , wrapLi 1 "Let <var>output</var> be the empty string."
    , wrapLi 1 "Let <var>potentialError</var> be 0."
    , wrapLi 1 "While <var>potentialError</var> is non-null:" (some (renderOl 1
        [ wrapLi 2 "Let <var>encodeOutput</var> be an empty <a for=/>I/O queue</a>."
        , wrapLi 2 "Set <var>potentialError</var> to the result of running <a>encode or fail</a> with <var>inputQueue</var>, <var>encoder</var>, and <var>encodeOutput</var>."
        , wrapLi 2 "For each <var>byte</var> of <var>encodeOutput</var> converted to a <a for=/>byte sequence</a>:" (some (renderOl 2
            [ wrapLi 3 s!"If <var>spaceAsPlus</var> is true and <var>byte</var> is {spByte} (associated with {spaceSet}), then append {spRep} to <var>output</var> and <a for=iteration>continue</a>."
            , wrapLi 3 s!"Let <var>isomorph</var> be a <a for=/>code point</a> whose <a for=\"code point\">value</a> is <var>byte</var>'s <a for=byte>value</a> (up to {nonAscii} for ASCII)."
            , wrapLi 3 "If <var>isomorph</var> is not in <var>percentEncodeSet</var>, then append <var>isomorph</var> to <var>output</var>."
            , wrapLi 3 "Otherwise, <a for=byte>percent-encode</a> <var>byte</var> and append the result to <var>output</var>." ]))
        , wrapLi 2 s!"If <var>potentialError</var> is non-null, then append {codeSpan s.errorPrefix}, followed by <var>potentialError</var> serialized as decimal <a for=/>ASCII digits</a>, followed by {codeSpan s.errorSuffix}, to <var>output</var> (only expected for non-<a for=/>UTF-8</a> encodings using {joinCommaOr allowedNames})." ]))
    , wrapLi 1 "Return <var>output</var>." ]
  sig ++ "\n" ++ steps

private def renderUtf8PercentEncodeCP : String :=
  let enc := utf8PercentEncodeSpec.encodingName
  String.intercalate "\n"
    [ "<p>To <dfn for=\"code point\" id=utf-8-percent-encode>UTF-8 percent-encode</dfn> a"
    , "<a for=/>scalar value</a> <var>scalarValue</var> using a <var>percentEncodeSet</var>, return the"
    , s!"result of running <a for=string>percent-encode after encoding</a> with <a for=/>{enc}</a>,"
    , "<var>scalarValue</var> as a string, and <var>percentEncodeSet</var>.</p>" ]

private def renderUtf8PercentEncodeStr : String :=
  let enc := utf8PercentEncodeSpec.encodingName
  String.intercalate "\n"
    [ "<p>To <dfn export for=string>UTF-8 percent-encode</dfn> a <a for=/>scalar value string</a>"
    , "<var>input</var> using a <var>percentEncodeSet</var>, return the result of running"
    , s!"<a for=string>percent-encode after encoding</a> with <a for=/>{enc}</a>, <var>input</var>, and"
    , "<var>percentEncodeSet</var>.</p>" ]

/-! ## Section 2: `#host-writing` (`URL.Spec.HostWriting`) -/

private def renderHostRuleName (nt : HostNonterminal) : String :=
  s!"<a>{nt.toSpecName}</a>"

private partial def renderHostGrammarExpr : HostGrammarExpr → String
  | .ref nt => s!"a {renderHostRuleName nt}"
  | .seq items => String.intercalate ", followed by " (items.map renderHostGrammarExpr)
  | .alt opts => s!"one of: {joinCommaOr (opts.map renderHostGrammarExpr)}"
  | .charLit ch => charCodePoint ch (String.singleton ch)
  | .strLit lit => s!"\"{codeSpan lit}\""
  | .sepByExact item count sep =>
      s!"{count} shortest possible strings of <a for=/>ASCII digits</a> (representing 0..255) separated by {charCodePoint sep (String.singleton sep)} (defining {renderHostRuleName item})"
  | .sepByAtLeast item minCount sep =>
      s!"{minCount} or more {renderHostRuleName item}s separated by {charCodePoint sep (String.singleton sep)}"
  | .shortestNum .decimal lo hi =>
      s!"a shortest possible string of <a for=/>ASCII digits</a> representing a number in the range {lo} to {hi}, inclusive"
  | .shortestNum .hex lo hi =>
      s!"a shortest possible string of <a for=/>ASCII hex digits</a> representing a number in the range {lo} to 0x{hex4 hi} ({hi}), inclusive"
  | .effectiveLenEq item len =>
      s!"a {renderHostRuleName item} whose <a>effective piece length</a> is {len}"
  | .compressedIPv6 preNt tails maxSum =>
      let tailNames := joinCommaOr (tails.map (fun t => s!"a {renderHostRuleName t}"))
      s!"an optional {renderHostRuleName preNt}, followed by {codeSpan "::"}, followed by an optional {tailNames}, such that the sum of their <a>effective piece lengths</a> is at most {maxSum}"
  | .urlUnitsAtLeastExclForbiddenHost minN =>
      s!"{minN} or more <a>URL units</a> excluding <a>forbidden host code points</a>"
  | .domainAlgoPred strict =>
      let strictTxt := if strict then "true" else "false"
      s!"such that running <a>domain parser</a> on it with <var>beStrict</var> set to {strictTxt} returns a value other than failure"

private def renderHostRule (nt : HostNonterminal) : String :=
  let r := hostGrammarRule nt
  let attrs :=
    (if r.isExport then " export" else "") ++
    renderOptAttr "oldids" r.oldids
  let dfnTag := s!"<dfn{attrs}>{r.nt.toSpecName}</dfn>"
  match r.rhs with
  | .domainAlgoPred strict =>
      let strictTxt := if strict then "true" else "false"
      String.intercalate "\n"
        [ s!"<p>A <a for=/>string</a> <var>input</var> is a {dfnTag} if these steps return true:</p>"
        , renderOl 0
            [ wrapLi 1 s!"Let <var>result</var> be the result of running <a>domain parser</a> with <var>input</var> and {strictTxt}."
            , wrapLi 1 "If <var>result</var> is failure, then return false."
            , wrapLi 1 "Return true." ] ]
  | other =>
      s!"<p>A {dfnTag} must be {renderHostGrammarExpr other}.</p>"

private def renderEffectivePieceLength : String :=
  let s := effectivePieceLengthSpec
  s!"<p>The <dfn>effective piece length</dfn> of a <a>valid IPv6-pieces string</a> is {s.piecesMultiplier} per piece, and a <a>valid IPv4-address string</a> counts as {s.ipv4PieceContribution} pieces.</p>"

private def renderHostRules (nts : List HostNonterminal) (inclEffLen : Bool := false) : String :=
  let parts := nts.map renderHostRule
  let allParts := if inclEffLen then parts ++ [renderEffectivePieceLength] else parts
  String.intercalate "\n\n" allParts

/-! ## Section 3: `#idna` & `#host-parsing` (`URL.Spec.HostParsing`) -/

private def renderHostVar (v : HostVar) : String :=
  s!"<var>{v.toSpecName}</var>"

private def renderHostExpr : HostExpr → String
  | .var v => renderHostVar v
  | .boolLit b => if b then "true" else "false"
  | .natLit n => toString n
  | .nullLit => "null"
  | .emptyList => "the empty list"
  | .zeroIPv6Address => "an <a>IPv6 address</a> with all 8 <a for=\"IPv6 address\">pieces</a> initialized to 0"
  | .pointerForInput => "a <a>pointer</a> for <var>input</var>"
  | .domainParserToASCII dom strictE =>
      s!"the result of running <a>domain parser ToASCII</a> with {renderHostVar dom} and {renderHostExpr strictE}"
  | .asciiLower v => s!"{renderHostVar v}, <a lt=\"ASCII lowercase\">lowercased</a>"
  | .utf8DecodeWithoutBOMPercentDecode v =>
      s!"the <a for=/>UTF-8 decode without BOM</a> of the <a for=string>percent-decoding</a> of {renderHostVar v}"
  | .runDomainParser dom strict =>
      let bTxt := if strict then "true" else "false"
      s!"the result of running <a>domain parser</a> with {renderHostVar dom} and {bTxt}"
  | .runOpaqueHostParser v => s!"the result of running <a>opaque-host parser</a> with {renderHostVar v}"
  | .runIPv6StripBrackets v =>
      s!"the result of running <a>IPv6 parser</a> with {renderHostVar v} (with its leading and trailing brackets removed)"
  | .runIPv4Parser v => s!"the result of running <a>IPv4 parser</a> with {renderHostVar v}"
  | .runIPv4NumberParser v => s!"the result of running <a>IPv4 number parser</a> with {renderHostVar v}"
  | .strictlySplitDot v => s!"the result of <a>strictly splitting</a> {renderHostVar v} on U+002E (.)"
  | .lastItem v => s!"the last item of {renderHostVar v}"
  | .tupleElem v idx => s!"{renderHostVar v}[{idx}]"
  | .parseRadix v rVar =>
      s!"the mathematical integer value parsed from {renderHostVar v} interpreted as a base-{renderHostVar rVar} number"
  | .tuplePair a b => s!"({renderHostExpr a}, {renderHostExpr b})"
  | .utf8PercentEncodeC0 v =>
      s!"the result of running <a for=string>UTF-8 percent-encode</a> on {renderHostVar v} using the <a>C0 control percent-encode set</a>"
  | .cDecimalVal => "<a>c</a> interpreted as a decimal number"
  | .hexAdd valVar => s!"{renderHostVar valVar} × 0x10 + (<a>c</a> interpreted as a hexadecimal number)"
  | .decAdd valVar numVar => s!"{renderHostVar valVar} × 10 + {renderHostVar numVar}"
  | .ipv4AddTerm nVar cntVar => s!"{renderHostVar nVar} × 256<sup>(3 − {renderHostVar cntVar})</sup>"
  | .subVars a b => s!"{renderHostVar a} − {renderHostVar b}"

private partial def renderHostCond : HostCond → String
  | .varIsTrue v => s!"{renderHostVar v} is true"
  | .varIsFailure v => s!"{renderHostVar v} is failure"
  | .varNotFailure e => s!"{renderHostExpr e} is not failure"
  | .varIsNull v => s!"{renderHostVar v} is null"
  | .varIsNonNull v => s!"{renderHostVar v} is non-null"
  | .varIsEmptyStr v => s!"{renderHostVar v} is the empty string"
  | .varIsASCIIString v => s!"{renderHostVar v} is an <a for=/>ASCII string</a>"
  | .varNotASCIIString v => s!"{renderHostVar v} is not an <a for=/>ASCII string</a>"
  | .varContainsForbiddenDomainCP v => s!"{renderHostVar v} contains a <a>forbidden domain code point</a>"
  | .varContainsForbiddenHostCP v => s!"{renderHostVar v} contains a <a>forbidden host code point</a>"
  | .varStartsWithBracket v => s!"{renderHostVar v} starts with U+005B ([)"
  | .varNotEndsWithBracket v => s!"{renderHostVar v} does not end with U+005D (])"
  | .varContainsPctByte v => s!"{renderHostVar v} contains a <a>percent-encoded byte</a>"
  | .varContainsNonURLNonPct v => s!"{renderHostVar v} contains a code point that is not a <a>URL code point</a> and not U+0025 (%)"
  | .varContainsBadPct v => s!"{renderHostVar v} contains a U+0025 (%) not followed by two <a for=/>ASCII hex digits</a>"
  | .varEndsInNumber v => s!"the result of running <a>ends in a number checker</a> with {renderHostVar v} is true"
  | .lastItemIsEmpty v => s!"the last item of {renderHostVar v} is the empty string"
  | .listLenGt v k => s!"{renderHostVar v}’s size is greater than {k}"
  | .listLenLt v k => s!"{renderHostVar v}’s size is less than {k}"
  | .anyItemGt v k => s!"any item in {renderHostVar v} is greater than {k}"
  | .anyButLastItemGt v k => s!"any but the last item of {renderHostVar v} is greater than {k}"
  | .lastItemGePow256 v => s!"the last item of {renderHostVar v} is greater than or equal to 256<sup>(5 − <var>numbers</var>’s size)</sup>"
  | .lastNonEmptyAllDigits v => s!"{renderHostVar v} is non-empty and consists solely of <a for=/>ASCII digits</a>"
  | .tupleFlagTrue v idx => s!"{renderHostVar v}[{idx}] is true"
  | .lenAtLeast2Prefix0x v => s!"{renderHostVar v} has length at least 2 and starts with {codeSpan "0x"} or {codeSpan "0X"}"
  | .lenAtLeast2Prefix0 v => s!"{renderHostVar v} has length at least 2 and starts with {codeSpan "0"}"
  | .varContainsNonRadixDigit v rVar => s!"{renderHostVar v} contains a code point that is not a valid base-{renderHostVar rVar} digit"
  | .cIsEOF => "<a>c</a> is the <a>EOF code point</a>"
  | .cIsNotEOF => "<a>c</a> is not the <a>EOF code point</a>"
  | .cIsChar ch lbl => s!"<a>c</a> is {charCodePoint ch lbl}"
  | .cNotASCIIDigit => "<a>c</a> is not an <a for=/>ASCII digit</a>"
  | .cIsASCIIDigit => "<a>c</a> is an <a for=/>ASCII digit</a>"
  | .cIsASCIIHexDigit => "<a>c</a> is an <a for=/>ASCII hex digit</a>"
  | .remainingNotStartsWithColon => "<a>remaining</a> does not start with U+003A (:)"
  | .varEqNat v k => s!"{renderHostVar v} is {k}"
  | .varNeNat v k => s!"{renderHostVar v} is not {k}"
  | .varLtNat v k => s!"{renderHostVar v} is less than {k}"
  | .varGtNat v k => s!"{renderHostVar v} is greater than {k}"
  | .lengthGt1LeadingZero => s!"<var>length</var> is greater than 1 and <a>pointer</a> minus <var>length</var> points to U+0030 (0)"
  | .andCond a b => s!"{renderHostCond a} and {renderHostCond b}"
  | .orCond a b => s!"{renderHostCond a} or {renderHostCond b}"

private def isSimpleHostAction : HostStmt → Bool
  | .ifThen _ _ | .ifElseChain _ | .forEach _ _ _ | .whileLoop _ _ _ => false
  | _ => true

private partial def renderSimpleHostInline : HostStmt → String
  | .emitError err => s!"<a>{err.toSpecName}</a> <a>validation error</a>"
  | .returnFailure => "return failure"
  | .returnExpr e => s!"return {renderHostExpr e}"
  | .returnBool b => s!"return {if b then "true" else "false"}"
  | .setVar v rhs => s!"set {renderHostVar v} to {renderHostExpr rhs}"
  | .removeLastItem v => s!"<a for=list>remove</a> the last item from {renderHostVar v}"
  | .incrVar v d => s!"increase {renderHostVar v} by {d}"
  | .continueLoop => "continue"
  | .breakLoop => "break"
  | _ => ""

private partial def renderHostStmts (depth : Nat) (stmts : List HostStmt) : String :=
  renderOl (depth - 1) (stmts.map (renderHostStmt depth))
where
  renderHostStmt (depth : Nat) : HostStmt → String
    | .assertStmt cond => wrapLi depth s!"Assert: {renderHostCond cond}."
    | .letVar v rhs => wrapLi depth s!"Let {renderHostVar v} be {renderHostExpr rhs}."
    | .setVar v rhs => wrapLi depth s!"Set {renderHostVar v} to {renderHostExpr rhs}."
    | .ifThen cond body =>
        if body.all isSimpleHostAction && body.length ≤ 2 then
          let acts := String.intercalate ", " (body.map renderSimpleHostInline)
          wrapLi depth s!"If {renderHostCond cond}, then {acts}."
        else
          wrapLi depth s!"If {renderHostCond cond}, then:" (some (renderHostStmts (depth + 1) body))
    | .ifElseChain branches =>
        let indexed := (List.range branches.length).zip branches
        let branchLis := indexed.map (fun (idx, (cond?, body)) =>
          let hdr :=
            match idx, cond? with
            | 0, some c => s!"If {renderHostCond c}"
            | _, some c => s!"Otherwise, if {renderHostCond c}"
            | _, none => "Otherwise"
          if body.all isSimpleHostAction && body.length ≤ 2 then
            let acts := String.intercalate ", " (body.map renderSimpleHostInline)
            wrapLi (depth + 1) s!"{hdr}, then {acts}."
          else
            wrapLi (depth + 1) s!"{hdr}:" (some (renderHostStmts (depth + 2) body)))
        match branches with
        | [(some c, b)] => renderHostStmt depth (.ifThen c b)
        | _ =>
            wrapLi depth "Run the first matching branch:" (some (renderOl depth branchLis))
    | .emitError err => wrapLi depth s!"<a>{err.toSpecName}</a> <a>validation error</a>."
    | .returnFailure => wrapLi depth "Return failure."
    | .returnExpr e => wrapLi depth s!"Return {renderHostExpr e}."
    | .returnBool b => wrapLi depth s!"Return {if b then "true" else "false"}."
    | .appendList v val => wrapLi depth s!"<a for=list>Append</a> {renderHostExpr val} to {renderHostVar v}."
    | .removeLastItem v => wrapLi depth s!"<a for=list>Remove</a> the last item from {renderHostVar v}."
    | .removeFirstChars v k => wrapLi depth s!"Remove the first {k} code points from {renderHostVar v}."
    | .incrVar v d => wrapLi depth s!"Increase {renderHostVar v} by {d}."
    | .decrVarByVar v dv => wrapLi depth s!"Decrease {renderHostVar v} by {renderHostVar dv}."
    | .decrBothBy1 v1 v2 => wrapLi depth s!"Decrease {renderHostVar v1} and {renderHostVar v2} by 1."
    | .setAddressPiece iv vv =>
        wrapLi depth s!"Set <var>address</var>[{renderHostVar iv}] to {renderHostVar vv}."
    | .swapAddressWithCompressed =>
        wrapLi depth "Swap <var>address</var>[<var>pieceIndex</var>] with <var>address</var>[<var>compress</var> + <var>swaps</var> − 1]."
    | .incrIPv4By term =>
        wrapLi depth s!"Increase <var>ipv4</var> by {renderHostExpr term}."
    | .forEach itemVar listVar body =>
        wrapLi depth s!"For each {renderHostVar itemVar} of {renderHostVar listVar}:"
          (some (renderHostStmts (depth + 1) body))
    | .whileLoop _ cond body =>
        wrapLi depth s!"While {renderHostCond cond}:"
          (some (renderHostStmts (depth + 1) body))
    | .continueLoop => wrapLi depth "Continue."
    | .breakLoop => wrapLi depth "Break."

private def renderHostAlgo (spec : HostAlgoSpec) : String :=
  let attrs :=
    (if spec.isExport then " export" else "") ++
    renderOptAttr "id" spec.dfnId ++
    renderOptAttr "lt" spec.ltAttr
  let sig := s!"<p>The <dfn{attrs}>{spec.name}</dfn> {spec.signatureText}</p>"
  sig ++ "\n" ++ renderHostStmts 1 spec.steps

/-! ## Section 4: `#url-writing` (`URL.Spec.UrlWriting`) -/

private def renderUrlRuleName (nt : UrlNonterminal) : String :=
  s!"<a>{nt.toSpecName}</a>"

private def renderUrlGrammarCond : UrlGrammarCond → String
  | .baseNonNull => "<var>base</var> is non-null"
  | .baseHasOpaquePath => "<var>base</var> has an <a for=url>opaque path</a>"
  | .notStartsWithStr pfx => s!"does not start with {codeSpan pfx}"
  | .notStartsWithSchemeColon => "does not start with a <a>URL-scheme string</a> followed by U+003A (:)"
  | .headNotChar ch => s!"does not start with {charCodePoint ch (String.singleton ch)}"

private def renderUrlSwitchCase : UrlSwitchTarget → UrlSwitchCase → String
  | .baseHasOpaquePath, .opaquePathTrue => "true"
  | .baseHasOpaquePath, .otherwise => "false"
  | .baseHasOpaquePath, _ => "anything else"
  | _, .specialNotFile => "a <a>special scheme</a> that is not \"<code>file</code>\""
  | _, .fileScheme => "\"<code>file</code>\""
  | _, .otherwise => "anything else"
  | _, .opaquePathTrue => "true"

private def endsWithBlockTag (s : String) : Bool :=
  s.endsWith "</ul>" || s.endsWith "</dl>"

private def firstVisibleChar (s : String) : Option Char :=
  let rec go : List Char → Bool → Option Char
    | [], _ => none
    | '<' :: rest, _ => go rest true
    | '>' :: rest, _ => go rest false
    | _ :: rest, true => go rest true
    | c :: rest, false => if c == ' ' then go rest false else some c
  go s.toList false

private def withIndefArticle (phrase : String) : String :=
  let isAnVowel (c : Char) :=
    let lc := c.toLower
    lc == 'a' || lc == 'e' || lc == 'i' || lc == 'o'
  match firstVisibleChar phrase with
  | some c => if isAnVowel c then s!"an {phrase}" else s!"a {phrase}"
  | none => s!"a {phrase}"

private partial def renderUrlGrammarExpr (paramKind : UrlParamKind) : UrlGrammarExpr → String
  | .ref nt => withIndefArticle (renderUrlRuleName nt)
  | .refWithBase nt =>
      let bRef :=
        if paramKind == .nonNullNonOpaqueBase then "<var>base</var>"
        else "the given <var>base</var>"
      s!"{withIndefArticle (renderUrlRuleName nt)} with {bRef}"
  | .hostRef => "a <a>valid host string</a>"
  | .opaqueHostRef => "a <a>valid opaque-host string</a>"
  | .charLit ch => charCodePoint ch (String.singleton ch)
  | .strLit "" => "the empty string"
  | .strLit lit => s!"\"{codeSpan lit}\""
  | .seq items =>
      let parts := items.map (renderUrlGrammarExpr paramKind)
      parts.foldl (fun acc part =>
        if acc.isEmpty then part
        else if endsWithBlockTag acc then
          if part.startsWith "\n<" then acc ++ part
          else acc ++ "\n<p>followed by " ++ part
        else if part.startsWith "\n<" then acc ++ ", and " ++ part
        else acc ++ ", followed by " ++ part) ""
  | .opt e =>
      let inner := renderUrlGrammarExpr paramKind e
      if inner.contains '\n' then s!"an optional:\n<p>({inner})</p>"
      else s!"an optional ({inner})"
  | .alt opts =>
      if opts.length ≤ 2 && !opts.any (fun o => match o with | .switchOn _ _ | .alt _ => true | _ => false) then
        joinCommaOr (opts.map (renderUrlGrammarExpr paramKind))
      else
        let items := opts.map (fun o =>
          let s := renderUrlGrammarExpr paramKind o
          if endsWithBlockTag s then s!"<li><p>{s}" else s!"<li><p>{s}</p>")
        "\n<ul>\n" ++ String.intercalate "\n" items ++ "\n</ul>"
  | .guard cond e =>
      s!"if {renderUrlGrammarCond cond}, {renderUrlGrammarExpr paramKind e}"
  | .refine baseExpr cond =>
      s!"{renderUrlGrammarExpr paramKind baseExpr} that {renderUrlGrammarCond cond}"
  | .switchOn target cases =>
      let targetLabel :=
        match target with
        | .schemeValue => "the scheme"
        | .baseHasOpaquePath => "<var>base</var> has an <a for=url>opaque path</a>"
        | .baseScheme => "<var>base</var>’s <a for=url>scheme</a>"
      let caseDts := cases.map (fun (c, body) =>
        s!"  <dt>{renderUrlSwitchCase target c}\n  <dd>{renderUrlGrammarExpr paramKind body}")
      s!"determined by {targetLabel}:\n<dl class=switch>\n" ++ String.intercalate "\n" caseDts ++ "\n</dl>"
  | .sepByAtLeast item minCount sep =>
      s!"{minCount} or more {renderUrlRuleName item}s separated by {charCodePoint sep (String.singleton sep)}"
  | .unitsStarExcl [] => "zero or more <a>URL units</a>"
  | .unitsStarExcl excl =>
      let exclStr := joinCommaOr (excl.map (fun ch => charCodePoint ch (String.singleton ch)))
      s!"zero or more <a>URL units</a>, excluding {exclStr}"
  | .schemeRule =>
      "one <a for=/>ASCII alpha</a>, followed by zero or more <a for=/>ASCII alphanumeric</a>, U+002B (+), U+002D (-), and U+002E (.) code points"
  | .portMax maxPort =>
      s!"one or more <a for=/>ASCII digits</a> representing a decimal number less than or equal to {maxPort}"
  | .codePointDef =>
      "code points that are <a for=/>ASCII alphanumeric</a>, U+0021 (!), U+0024 ($), U+0026 (&amp;), U+0027 ('), U+0028 LEFT PARENTHESIS, U+0029 RIGHT PARENTHESIS, U+002A (*), U+002B (+), U+002C (,), U+002D (-), U+002E (.), U+002F (/), U+003A (:), U+003B (;), U+003D (=), U+003F (?), U+0040 (@), U+005F (_), U+007E (~), or non-ASCII scalar values excluding surrogate and noncharacter code points (<code>0xA0..0x10FFFD</code> noncharacters excluded)"
  | .urlUnitsDef => "<a>URL code points</a> and <a>percent-encoded bytes</a>"

private def renderUrlParamText : UrlParamKind → String
  | .none => ""
  | .optBaseDefaultNull => " given an optional <var>base</var> (default null)"
  | .nonNullBase => " given a non-null <var>base</var>"
  | .nonNullNonOpaqueBase => " given a <var>base</var> that does not have an <a for=url>opaque path</a>"

private def renderUrlRule (requireBase : Bool) (nt : UrlNonterminal) : String :=
  let r := urlGrammarRule requireBase nt
  let attrs :=
    (if r.isExport then " export" else "") ++
    renderOptAttr "id" r.dfnId ++
    renderOptAttr "oldids" r.oldids ++
    renderOptAttr "lt" r.ltAttr
  let dfnTag := s!"<dfn{attrs}>{r.nt.toSpecName}</dfn>"
  let paramTxt := renderUrlParamText r.paramKind
  let lhs :=
    match nt with
    | .urlCodePoints | .urlUnits => s!"The {dfnTag} are"
    | _ => s!"{capitalizeFirst (withIndefArticle dfnTag)}{paramTxt} must be"
  let body := renderUrlGrammarExpr r.paramKind r.rhs
  if endsWithBlockTag body then s!"<p>{lhs} {body}"
  else s!"<p>{lhs} {body}.</p>"

private def renderUrlRules (requireBase : Bool) (nts : List UrlNonterminal) : String :=
  String.intercalate "\n\n" (nts.map (renderUrlRule requireBase))

/-! ## Section 5: `#url-parsing` (`URL.Spec.UrlParser`) -/

private def renderUrlFlag : UrlFlag → String
  | .atSignSeen => "<var>atSignSeen</var>"
  | .insideBrackets => "<var>insideBrackets</var>"
  | .passwordTokenSeen => "<var>passwordTokenSeen</var>"

private def renderUrlFieldAssign : UrlFieldAssign → String
  | .schemeBuffer => "set <var>url</var>’s <a for=url>scheme</a> to <var>buffer</var>"
  | .schemeBase => "set <var>url</var>’s <a for=url>scheme</a> to <var>base</var>’s <a for=url>scheme</a>"
  | .schemeFile => "set <var>url</var>’s <a for=url>scheme</a> to \"<code>file</code>\""
  | .hostEmpty => "set <var>url</var>’s <a for=url>host</a> to the empty string"
  | .hostBase => "set <var>url</var>’s <a for=url>host</a> to <var>base</var>’s <a for=url>host</a>"
  | .hostVar => "set <var>url</var>’s <a for=url>host</a> to <var>host</var>"
  | .portDefaultOrNull => "if <var>port</var> is a <a>default port</a> for <var>url</var>’s <a for=url>scheme</a>, set <var>url</var>’s <a for=url>port</a> to null; otherwise set <var>url</var>’s <a for=url>port</a> to <var>port</var>"
  | .portBase => "set <var>url</var>’s <a for=url>port</a> to <var>base</var>’s <a for=url>port</a>"
  | .pathEmptyList => "set <var>url</var>’s <a for=url>path</a> to the empty list"
  | .pathEmptyString => "set <var>url</var>’s <a for=url>path</a> to the empty string"
  | .pathCloneBase => "set <var>url</var>’s <a for=url>path</a> to a clone of <var>base</var>’s <a for=url>path</a>"
  | .queryNull => "set <var>url</var>’s <a for=url>query</a> to null"
  | .queryEmptyString => "set <var>url</var>’s <a for=url>query</a> to the empty string"
  | .queryBase => "set <var>url</var>’s <a for=url>query</a> to <var>base</var>’s <a for=url>query</a>"
  | .fragmentEmptyString => "set <var>url</var>’s <a for=url>fragment</a> to the empty string"
  | .copyBaseCredsHostPortPathQuery =>
      "set <var>url</var>’s <a for=url>username</a>, <a for=url>password</a>, <a for=url>host</a>, <a for=url>port</a>, <a for=url>path</a> (cloned), and <a for=url>query</a> to <var>base</var>’s corresponding components"
  | .copyBaseCredsHostPort =>
      "set <var>url</var>’s <a for=url>username</a>, <a for=url>password</a>, <a for=url>host</a>, and <a for=url>port</a> to <var>base</var>’s corresponding components"

private partial def renderUrlCond : UrlCond → String
  | .cIsEOF => "<a>c</a> is the <a>EOF code point</a>"
  | .cIsNotEOF => "<a>c</a> is not the <a>EOF code point</a>"
  | .cIsChar ch lbl => s!"<a>c</a> is {charCodePoint ch lbl}"
  | .cNotChar ch lbl => s!"<a>c</a> is not {charCodePoint ch lbl}"
  | .cIsChars chs =>
      s!"<a>c</a> is {joinCommaOr (chs.map (fun (ch, lbl) => charCodePoint ch lbl))}"
  | .cIsEOFOrChars chs =>
      s!"<a>c</a> is the <a>EOF code point</a> or {joinCommaOr (chs.map (fun (ch, lbl) => charCodePoint ch lbl))}"
  | .cNeitherChars c1 c2 =>
      s!"<a>c</a> is neither {charCodePoint c1.1 c1.2} nor {charCodePoint c2.1 c2.2}"
  | .cIsASCIIAlpha => "<a>c</a> is an <a for=/>ASCII alpha</a>"
  | .cIsASCIIDigit => "<a>c</a> is an <a for=/>ASCII digit</a>"
  | .cIsSchemeContChar => "<a>c</a> is an <a for=/>ASCII alphanumeric</a>, U+002B (+), U+002D (-), or U+002E (.)"
  | .cNotURLCodePointAndNotPct => "<a>c</a> is not a <a>URL code point</a> and not U+0025 (%)"
  | .cIsPctAndRemainingNotTwoHex => "<a>c</a> is U+0025 (%) and <a>remaining</a> does not start with two <a for=/>ASCII hex digits</a>"
  | .remainingStartsWith lit => s!"<a>remaining</a> starts with {codeSpan lit}"
  | .remainingNotStartsWith lit => s!"<a>remaining</a> does not start with {codeSpan lit}"
  | .remainingStartsWithAny chs =>
      s!"<a>remaining</a> starts with {joinCommaOr (chs.map (fun (ch, lbl) => charCodePoint ch lbl))}"
  | .remainingFromPtrNotStartsWithWindowsDrive =>
      "the substring from <a>pointer</a> onward does not <a lt=\"start with a Windows drive letter\">start with a Windows drive letter</a>"
  | .stateOverrideGiven => "<var>state override</var> is given"
  | .stateOverrideNotGiven => "<var>state override</var> is not given"
  | .stateOverrideIs st => s!"<var>state override</var> is <a for=\"basic URL parser\">{st.toSpecName}</a>"
  | .urlIsSpecial => "<var>url</var> <a>is special</a>"
  | .urlIsNotSpecial => "<var>url</var> <a lt=\"is not special\">is not special</a>"
  | .urlSchemeIs s => s!"<var>url</var>’s <a for=url>scheme</a> is {codeSpan s}"
  | .urlHostIsNull => "<var>url</var>’s <a for=url>host</a> is null"
  | .urlHostIsEmpty => "<var>url</var>’s <a for=url>host</a> is the empty string"
  | .urlPathIsEmpty => "<var>url</var>’s <a for=url>path</a> is empty"
  | .urlIncludesCreds => "<var>url</var> <a>includes credentials</a>"
  | .urlPortIsNonNull => "<var>url</var>’s <a for=url>port</a> is non-null"
  | .bufferIsSpecialScheme => "<var>buffer</var> is a <a>special scheme</a>"
  | .bufferNotSpecialScheme => "<var>buffer</var> is not a <a>special scheme</a>"
  | .bufferIs s => s!"<var>buffer</var> is {codeSpan s}"
  | .bufferIsEmpty => "<var>buffer</var> is the empty string"
  | .bufferNotEmpty => "<var>buffer</var> is not the empty string"
  | .bufferIsWindowsDrive => "<var>buffer</var> is a <a>Windows drive letter</a>"
  | .bufferIsSingleDot => "<var>buffer</var> is a <a>single-dot URL path segment</a>"
  | .bufferNotSingleDot => "<var>buffer</var> is not a <a>single-dot URL path segment</a>"
  | .bufferIsDoubleDot => "<var>buffer</var> is a <a>double-dot URL path segment</a>"
  | .baseIsNonNull => "<var>base</var> is non-null"
  | .baseIsNull => "<var>base</var> is null"
  | .baseOpaquePath => "<var>base</var> has an <a for=url>opaque path</a>"
  | .baseSchemeIs s => s!"<var>base</var>’s <a for=url>scheme</a> is {codeSpan s}"
  | .baseSchemeNotIs s => s!"<var>base</var>’s <a for=url>scheme</a> is not {codeSpan s}"
  | .baseSchemeIsUrlScheme => "<var>base</var>’s <a for=url>scheme</a> is <var>url</var>’s <a for=url>scheme</a>"
  | .basePathNotEmpty => "<var>base</var>’s <a for=url>path</a> is non-empty"
  | .basePath0NormalizedWindowsDrive => "<var>base</var>’s <a for=url>path</a>[0] is a <a>normalized Windows drive letter</a>"
  | .atSignSeen => "<var>atSignSeen</var> is true"
  | .insideBracketsFalse => "<var>insideBrackets</var> is false"
  | .encodingNotUTF8 => "<var>encoding</var> is not <a for=/>UTF-8</a>"
  | .hostIsFailure => "<var>host</var> is failure"
  | .hostIsStr s => s!"<var>host</var> is {codeSpan s}"
  | .portOutOfRange => "<var>port</var> is greater than 65535"
  | .portIsDefaultForUrlScheme => "<var>port</var> is a <a>default port</a> for <var>url</var>’s <a for=url>scheme</a>"
  | .andCond a b => s!"{renderUrlCond a} and {renderUrlCond b}"
  | .orCond a b => s!"{renderUrlCond a} or {renderUrlCond b}"

private def isInlineUrlLeaf : UrlStmt → Bool
  | .ifThen _ _ | .ifElseChain _ => false
  | .forEachCodePointInBufferUserinfo | .runHostParserFromBuffer | .parsePortFromBuffer | .encodeQueryBufferAndAppend => false
  | _ => true

private def renderUrlLeafAction : UrlStmt → String
  | .assertStmt cond => s!"assert that {renderUrlCond cond}"
  | .setState st => s!"set <var>state</var> to <a for=\"basic URL parser\">{st.toSpecName}</a>"
  | .setBufferEmpty => "set <var>buffer</var> to the empty string"
  | .appendCharToBuffer lower =>
      if lower then "append <a>c</a>, <a lt=\"ASCII lowercase\">lowercased</a>, to <var>buffer</var>"
      else "append <a>c</a> to <var>buffer</var>"
  | .appendLiteralToBuffer s => s!"append {codeSpan s} to <var>buffer</var>"
  | .prependToBuffer s => s!"prepend {codeSpan s} to <var>buffer</var>"
  | .setFlag f b => s!"set {renderUrlFlag f} to {if b then "true" else "false"}"
  | .incrPtr n => s!"increase <a>pointer</a> by {n}"
  | .decrPtr n => s!"decrease <a>pointer</a> by {n}"
  | .decrPtrByBufferLenPlus1 => "decrease <a>pointer</a> by <var>buffer</var>’s length + 1"
  | .startOverFromFirstCP => "set <a>pointer</a> to point before the first code point"
  | .emitError err => s!"<a>{err.toSpecName}</a> <a>validation error</a>"
  | .assignUrl a => renderUrlFieldAssign a
  | .shortenUrlPath => "<a>shorten</a> <var>url</var>’s path"
  | .appendEmptyToUrlPath => "<a for=list>append</a> the empty string to <var>url</var>’s <a for=url>path</a>"
  | .appendBasePath0ToUrlPath => "<a for=list>append</a> <var>base</var>’s <a for=url>path</a>[0] to <var>url</var>’s <a for=url>path</a>"
  | .normalizeBufferDriveLetterIfFileEmptyPath =>
      "if <var>url</var>’s <a for=url>scheme</a> is \"<code>file</code>\", <var>url</var>’s <a for=url>path</a> is empty, and <var>buffer</var> is a <a>Windows drive letter</a>, replace the second code point in <var>buffer</var> with U+003A (:)"
  | .appendBufferToUrlPath => "<a for=list>append</a> <var>buffer</var> to <var>url</var>’s <a for=url>path</a>"
  | .encodeCharToPathBuffer =>
      "append the <a for=\"code point\">UTF-8 percent-encode</a> of <a>c</a> using the <a>path percent-encode set</a> to <var>buffer</var>"
  | .appendLitToUrlPath s => s!"append {codeSpan s} to <var>url</var>’s <a for=url>path</a>"
  | .appendCharToUrlPath => "append <a>c</a> to <var>url</var>’s <a for=url>path</a>"
  | .encodeCharToOpaquePathC0 =>
      "append the <a for=\"code point\">UTF-8 percent-encode</a> of <a>c</a> using the <a>C0 control percent-encode set</a> to <var>url</var>’s <a for=url>path</a>"
  | .encodeCharToFragment =>
      "append the <a for=\"code point\">UTF-8 percent-encode</a> of <a>c</a> using the <a>fragment percent-encode set</a> to <var>url</var>’s <a for=url>fragment</a>"
  | .returnUnit => "return"
  | .returnFailure => "return failure"
  | _ => ""

private partial def renderUrlStmts (depth : Nat) (stmts : List UrlStmt) : String :=
  renderOl (depth - 1) (stmts.map (renderUrlStmt depth))
where
  renderUrlStmt (depth : Nat) : UrlStmt → String
    | .ifThen cond body =>
        if body.all isInlineUrlLeaf && body.length ≤ 2 then
          let acts := String.intercalate ", " (body.map renderUrlLeafAction)
          wrapLi depth s!"If {renderUrlCond cond}, then {acts}."
        else
          wrapLi depth s!"If {renderUrlCond cond}, then:" (some (renderUrlStmts (depth + 1) body))
    | .ifElseChain branches =>
        let indexed := (List.range branches.length).zip branches
        let lis := indexed.map (fun (idx, (cond?, body)) =>
          let hdr :=
            match idx, cond? with
            | 0, some c => s!"If {renderUrlCond c}"
            | _, some c => s!"Otherwise, if {renderUrlCond c}"
            | _, none => "Otherwise"
          if body.all isInlineUrlLeaf && body.length ≤ 2 then
            let acts := String.intercalate ", " (body.map renderUrlLeafAction)
            wrapLi (depth + 1) s!"{hdr}, then {acts}."
          else
            wrapLi (depth + 1) s!"{hdr}:" (some (renderUrlStmts (depth + 2) body)))
        wrapLi depth "Run the first matching branch:" (some (renderOl depth lis))
    | .forEachCodePointInBufferUserinfo =>
        let inner := renderOl (depth)
          [ wrapLi (depth + 1) "Let <var>encodedCodePoints</var> be the result of running <a for=\"code point\">UTF-8 percent-encode</a> on that code point using the <a>userinfo percent-encode set</a>."
          , wrapLi (depth + 1) "If <var>passwordTokenSeen</var> is true, then append <var>encodedCodePoints</var> to <var>url</var>’s <a for=url>password</a>."
          , wrapLi (depth + 1) "Otherwise, append <var>encodedCodePoints</var> to <var>url</var>’s <a for=url>username</a>." ]
        wrapLi depth "For each code point in <var>buffer</var>:" (some inner)
    | .runHostParserFromBuffer =>
        wrapLi depth "Let <var>host</var> be the result of <a>host parsing</a> <var>buffer</var> with <var>url</var> <a lt=\"is not special\">is not special</a>."
    | .parsePortFromBuffer =>
        wrapLi depth "Let <var>port</var> be the mathematical integer value that is represented by <var>buffer</var> in radix-10 using <a for=/>ASCII digits</a> for digits with values 0 through 9."
    | .encodeQueryBufferAndAppend =>
        let inner := renderOl depth
          [ wrapLi (depth + 1) "Let <var>queryPercentEncodeSet</var> be the <a>special-query percent-encode set</a> if <var>url</var> <a>is special</a>; otherwise the <a>query percent-encode set</a>."
          , wrapLi (depth + 1) "Append the result of running <a for=string>percent-encode after encoding</a> with <var>encoding</var>, <var>buffer</var>, and <var>queryPercentEncodeSet</var> to <var>url</var>’s <a for=url>query</a>." ]
        wrapLi depth "Encode <var>buffer</var> into <var>url</var>’s <a for=url>query</a>:" (some inner)
    | leaf => wrapLi depth s!"{capitalizeFirst (renderUrlLeafAction leaf)}."

private def renderTopUrlParser : List TopUrlParserStep → (String × String)
  | steps =>
      let sig := String.intercalate "\n"
        [ "<p>The <dfn export id=concept-url-parser lt=\"URL parser\">URL parser</dfn> takes a"
        , "<a for=/>scalar value string</a> <var>input</var>, with an optional <a for=/>URL</a> <var>base</var>"
        , "(default null), and then runs these steps. They return failure or a <a for=/>URL</a>.</p>" ]
      let lis := steps.map (fun st =>
        match st with
        | .letUrlBasicParse =>
            wrapLi 1 "Let <var>url</var> be the result of running the <a>basic URL parser</a> on <var>input</var> with <var>base</var>."
        | .ifFailureReturnFailure =>
            wrapLi 1 "If <var>url</var> is failure, return failure."
        | .ifSchemeNotBlobReturnUrl =>
            wrapLi 1 "If <var>url</var>’s <a for=url>scheme</a> is not \"<code>blob</code>\", return <var>url</var>."
        | .setBlobUrlEntry =>
            wrapLi 1 "Set <var>url</var>’s <a for=url>blob URL entry</a> to the result of resolving the <var>url</var>."
        | .returnUrl =>
            wrapLi 1 "Return <var>url</var>.")
      (sig, renderOl 0 lis)

private def renderBasicUrlParserIntro : String :=
  String.intercalate "\n"
    [ "<p>The <dfn export id=concept-basic-url-parser lt=\"basic URL parser\">basic URL parser</dfn> takes a"
    , "<a for=/>scalar value string</a> <var>input</var>, with an optional <a for=/>URL</a> <var>base</var>"
    , "(default null), an optional <a for=/>encoding</a> <var>encoding</var> (default"
    , "<a for=/>UTF-8</a>), an optional <a for=/>URL</a> <dfn export for=\"basic URL parser\"><var>url</var></dfn>,"
    , "and an optional state override <dfn export for=\"basic URL parser\"><var>state override</var></dfn>,"
    , "and then runs these steps. They return failure or a <a for=/>URL</a>.</p>" ]

private def renderPreambleStep : UrlPreambleStep → Option String
  | .ifUrlNotGivenInitAndTrimC0Space =>
      some (wrapLi 1 "If <var>url</var> is not given:" (some (renderOl 1
        [ wrapLi 2 "Set <var>url</var> to a new <a for=/>URL</a>."
        , wrapLi 2 "If <var>input</var> contains any leading or trailing <a for=/>C0 control or space</a>, <a>invalid-URL-unit</a> <a>validation error</a>."
        , wrapLi 2 "Remove any leading and trailing <a for=/>C0 control or space</a> from <var>input</var>." ])))
  | .checkAndStripTabNewline =>
      some (wrapLi 1 "If <var>input</var> contains any <a for=/>ASCII tab or newline</a>, <a>invalid-URL-unit</a> <a>validation error</a>. Remove all <a for=/>ASCII tab or newline</a> from <var>input</var>.")
  | .initStateFromOverrideOrSchemeStart =>
      some (wrapLi 1 "Let <var>state</var> be <var>state override</var> if given, or <a for=\"basic URL parser\">scheme start state</a> otherwise.")
  | .resolveOutputEncoding =>
      some (wrapLi 1 "Set <var>encoding</var> to the result of <a>getting an output encoding</a> from <var>encoding</var>.")
  | .initBufferEmpty =>
      some (wrapLi 1 "Let <var>buffer</var> be the empty string.")
  | .initFlagsFalse =>
      some (wrapLi 1 "Let <var>atSignSeen</var>, <var>insideBrackets</var>, and <var>passwordTokenSeen</var> be false.")
  | .initPointer =>
      some (wrapLi 1 "Let <var>pointer</var> be a <a>pointer</a> for <var>input</var>.")
  | .runStateMachine =>
      some "  <li><p>Keep running the following state machine by switching on <var>state</var>. If after a run <var>pointer</var> points to the <a>EOF code point</a>, go to the next step. Otherwise, increase <var>pointer</var> by 1 and continue with the state machine.</p>"
  | .returnUrl => none

private def renderBasicUrlParserPreamble : String :=
  let lines := basicURLParserPreambleSpec.filterMap renderPreambleStep
  String.intercalate "\n" lines

private def renderBasicUrlParserReturn : String :=
  if basicURLParserPreambleSpec.contains .returnUrl then
    "  <li><p>Return <var>url</var>.</p>"
  else
    ""

private def renderUrlStateBlock (st : UrlStateSpec) : (String × String) :=
  let prim := st.states.head!
  let id := s!"url-state-{prim.toDfnId}"
  let dts := st.states.map (fun ps =>
    s!"   <dt><dfn export for=\"basic URL parser\" id={ps.toDfnId}>{ps.toSpecName}</dfn>")
  let body := renderUrlStmts 3 st.steps
  let content := String.intercalate "\n" (dts ++ ["   <dd>", body])
  (id, content)

private def renderSetUserCred (spec : SetUserCredSpec) : String :=
  let sp := encodeSetSpec spec.encodeSet
  let esName := s!"<a>{sp.name}</a>"
  String.intercalate "\n"
    [ s!"<p>To <dfn export id={spec.dfnId} for=url>{spec.fnName}</dfn> given a <var>url</var> and <var>{spec.paramName}</var>:"
    , s!"set <var>url</var>’s <a for=url>{spec.fieldName}</a> to the result of running"
    , s!"<a for=string>UTF-8 percent-encode</a> on <var>{spec.paramName}</var> using the {esName}.</p>" ]

/-! ## Section 6: `#api` URL Attribute Setters (`URL.Spec.Setters`) -/

private def renderSetterCond : SetterCond → String
  | .parsedURLIsFailure => "<var>parsedURL</var> is failure"
  | .queryIsNonNull => "<var>query</var> is non-null"
  | .cannotHaveUsernamePasswordPort => "<a>this</a>’s <a for=URL>URL</a> <a>cannot have a username/password/port</a>"
  | .hasOpaquePath => "<a>this</a>’s <a for=URL>URL</a> has an <a for=url>opaque path</a>"
  | .givenValueIsEmpty => "the given value is the empty string"

private def isInlineSetterLeaf : SetterStmt → Bool
  | .ifThen _ _ | .ifElse _ _ _ => false
  | _ => true

private def renderSetterLeafAction : SetterStmt → String
  | .letUrlThisUrl => "let <var>url</var> be <a>this</a>’s <a for=URL>URL</a>"
  | .letParsedURLBasicParseGivenValue => "let <var>parsedURL</var> be the result of running the <a>basic URL parser</a> on the given value"
  | .throwTypeError => "<a>throw</a> a {{TypeError}}"
  | .setThisUrlToParsedURL => "set <a>this</a>’s <a for=URL>URL</a> to <var>parsedURL</var>"
  | .emptyQueryObjectList => "<a for=list>empty</a> <a>this</a>’s <a for=URL>query object</a>’s <a for=URLSearchParams>list</a>"
  | .letQueryThisUrlQuery => "let <var>query</var> be <a>this</a>’s <a for=URL>URL</a>’s <a for=url>query</a>"
  | .setQueryObjectListToParsedQuery => "set <a>this</a>’s <a for=URL>query object</a>’s <a for=URLSearchParams>list</a> to the result of <a lt=\"urlencoded string parser\">parsing</a> <var>query</var>"
  | .basicURLParse kind st =>
      let inpText :=
        match kind with
        | "givenValueColon" => "the concatenation of the given value and U+003A (:)"
        | "inputVar" => "<var>input</var>"
        | _ => "the given value"
      s!"<a lt=\"basic URL parser\">basic URL parse</a> {inpText} with <a>this</a>’s <a for=URL>URL</a> as <a for=\"basic URL parser\"><i>url</i></a> and <a for=\"basic URL parser\">{st.toSpecName}</a> as <a for=\"basic URL parser\"><i>state override</i></a>"
  | .setUsernameGivenValue => "<a for=url>set the username</a> given <a>this</a>’s <a for=URL>URL</a> and the given value"
  | .setPasswordGivenValue => "<a for=url>set the password</a> given <a>this</a>’s <a for=URL>URL</a> and the given value"
  | .setPortNull => "set <a>this</a>’s <a for=URL>URL</a>’s <a for=url>port</a> to null"
  | .emptyPath => "<a for=list>empty</a> <a>this</a>’s <a for=URL>URL</a>’s <a for=url>path</a>"
  | .setQueryNullAndEmptyQueryObjAndReturn => "set <var>url</var>’s <a for=url>query</a> to null, <a for=list>empty</a> <a>this</a>’s <a for=URL>query object</a>’s <a for=URLSearchParams>list</a>, and return"
  | .letInputStripLeading ch lbl => s!"let <var>input</var> be the given value with a single leading {charCodePoint ch lbl} removed, if any"
  | .setQueryEmptyString => "set <var>url</var>’s <a for=url>query</a> to the empty string"
  | .setQueryObjListToParsedUrlQuery => "set <a>this</a>’s <a for=URL>query object</a>’s <a for=URLSearchParams>list</a> to the result of <a lt=\"urlencoded string parser\">parsing</a> <var>url</var>’s <a for=url>query</a>"
  | .setFragmentNullAndReturn => "set <a>this</a>’s <a for=URL>URL</a>’s <a for=url>fragment</a> to null and return"
  | .setFragmentEmptyString => "set <a>this</a>’s <a for=URL>URL</a>’s <a for=url>fragment</a> to the empty string"
  | .ifThen _ _ | .ifElse _ _ _ => ""

private partial def renderSetterStmts (depth : Nat) (stmts : List SetterStmt) : String :=
  renderOl (depth - 1) (stmts.map (renderSetterStmt depth))
where
  renderSetterStmt (depth : Nat) : SetterStmt → String
    | .ifThen cond body =>
        if body.isEmpty then
          wrapLi depth s!"If {renderSetterCond cond}, then return."
        else if body.all isInlineSetterLeaf && body.length ≤ 2 then
          let acts := String.intercalate ", " (body.map renderSetterLeafAction)
          wrapLi depth s!"If {renderSetterCond cond}, then {acts}."
        else
          wrapLi depth s!"If {renderSetterCond cond}, then:" (some (renderSetterStmts (depth + 1) body))
    | .ifElse cond thenB elseB =>
        let tStr :=
          if thenB.all isInlineSetterLeaf then String.intercalate ", " (thenB.map renderSetterLeafAction) ++ "."
          else "run these steps:\n" ++ renderSetterStmts (depth + 1) thenB
        let eStr :=
          if elseB.all isInlineSetterLeaf then String.intercalate ", " (elseB.map renderSetterLeafAction) ++ "."
          else "run these steps:\n" ++ renderSetterStmts (depth + 1) elseB
        String.intercalate "\n"
          [ wrapLi depth s!"If {renderSetterCond cond}, then {tStr}"
          , wrapLi depth s!"Otherwise, {eStr}" ]
    | leaf => wrapLi depth s!"{capitalizeFirst (renderSetterLeafAction leaf)}."

private def renderSetterBlock (s : SetterSpec) : (String × String) :=
  let id := s!"setter-{s.attr}"
  let hdr := s!"<p>The <code><a attribute for=URL>{s.attr}</a></code> setter steps are:</p>"
  let body := renderSetterStmts 1 s.steps
  (id, hdr ++ "\n" ++ body)

/-! ## Complete Registry of All Generated Blocks (`URL.Spec.*` -> `url.bs`) -/

private def allGeneratedBlocks : List (String × String) :=
  let (topSig, topSteps) := renderTopUrlParser urlParserTopSpec
  [ ("pct-byte-def", renderPctByteDef)
  , ("pct-encode-byte", renderPctEncodeByte)
  , ("pct-decode-bytes-sig", renderPctDecodeBytesSig)
  , ("pct-decode-bytes-steps", renderPctDecodeBytesSteps)
  , ("pct-decode-string", renderPctDecodeString)
  , ("pct-encode-sets-1", renderEncodeSetsPart1)
  , ("pct-encode-sets-2", renderEncodeSetsPart2)
  , ("pct-encode-sets-3", renderEncodeSetsPart3)
  , ("pct-encode-after-encoding", renderPctEncodeAfterEncoding)
  , ("utf8-percent-encode-cp", renderUtf8PercentEncodeCP)
  , ("utf8-percent-encode-str", renderUtf8PercentEncodeStr)
  , ("domain-parser", renderHostAlgo domainParserSpec)
  , ("host-writing-part1", renderHostRules [.validHost, .validDomain])
  , ("host-writing-part2", renderHostRules [.validDomainString, .validIPv4, .validIPv6, .validIPv6PiecesAndIPv4, .validIPv6Pieces, .validIPv6Piece] true)
  , ("host-writing-part3", renderHostRules [.validOpaqueHost])
  , ("host-parser", renderHostAlgo (hostParserSpec true))
  , ("ends-in-a-number-checker", renderHostAlgo endsInNumberSpec)
  , ("ipv4-parser", renderHostAlgo ipv4ParserSpec)
  , ("ipv4-number-parser", renderHostAlgo ipv4NumberParserSpec)
  , ("ipv6-parser", renderHostAlgo ipv6ParserSpec)
  , ("opaque-host-parser", renderHostAlgo opaqueHostParserSpec)
  , ("url-writing-part1", renderUrlRules true [.validURL, .absWithFrag, .absURL, .scheme, .relWithFrag, .relURL])
  , ("url-writing-part2", renderUrlRules true [.schemeRelSpecial, .port, .schemeRel, .opaqueHostAndPort, .schemeRelFile, .pathAbs, .pathAbsNonAuth, .pathRel, .pathRelSchemeless, .opaquePath, .pathSeg, .query, .fragment, .urlCodePoints])
  , ("url-writing-part3", renderUrlRules true [.urlUnits])
  , ("url-parser-top-sig", topSig)
  , ("url-parser-top-steps", topSteps)
  , ("basic-url-parser-intro", renderBasicUrlParserIntro)
  , ("basic-url-parser-preamble", renderBasicUrlParserPreamble)
  ] ++
  urlParserStatesSpec.map renderUrlStateBlock ++
  [ ("basic-url-parser-return", renderBasicUrlParserReturn)
  , ("set-the-username", renderSetUserCred setTheUsernameSpec)
  , ("set-the-password", renderSetUserCred setThePasswordSpec)
  ] ++
  urlSettersSpec.map renderSetterBlock

/-! ## Marker Splicing & `--check` Verification -/

private def beginMarkerPrefix : String := "<!-- BEGIN GENERATED: "
private def endMarkerPrefix : String := "<!-- END GENERATED: "
private def markerSuffix : String := " -->"

private def parseMarkerLine (pfx line : String) : Option String :=
  let trimmed := String.ofList (line.toList.dropWhile (fun c => c == ' ' || c == '\t'))
  if trimmed.startsWith pfx && trimmed.endsWith markerSuffix then
    let inner := ((trimmed.drop pfx.length).dropEnd markerSuffix.length).toString
    if inner.isEmpty || inner.any (· == '\n') then none else some inner
  else none

private structure SpliceState where
  outLines : Array String := #[]
  activeBlock : Option String := none
  seenBlocks : List String := []

private def spliceBlocks (blocks : List (String × String)) (src : String) : Except String String := do
  let trailingNL := src.endsWith "\n"
  let lines := src.splitOn "\n"
  let lines := if trailingNL && !lines.isEmpty then lines.dropLast else lines
  let mut st : SpliceState := {}
  for line in lines do
    let trimmed := line
    match st.activeBlock with
    | none =>
        if let some bid := parseMarkerLine beginMarkerPrefix trimmed then
          if st.seenBlocks.contains bid then
            throw s!"Duplicate generated block marker: {bid}"
          match blocks.find? (fun p => p.1 == bid) with
          | none => throw s!"Unknown generated block marker in file: {bid}"
          | some _ =>
              st := { st with outLines := st.outLines.push line, activeBlock := some bid }
        else if let some bid := parseMarkerLine endMarkerPrefix trimmed then
          throw s!"Unexpected END GENERATED marker outside block: {bid}"
        else
          st := { st with outLines := st.outLines.push line }
    | some active =>
        if let some _ := parseMarkerLine beginMarkerPrefix trimmed then
          throw s!"Nested BEGIN GENERATED marker inside block '{active}'"
        else if let some endId := parseMarkerLine endMarkerPrefix trimmed then
          if endId != active then
            throw s!"Mismatched END GENERATED '{endId}' while inside '{active}'"
          match blocks.find? (fun p => p.1 == active) with
          | none => throw s!"Internal error: missing block {active}"
          | some (_, content) =>
              let pushed :=
                if content.isEmpty then st.outLines
                else st.outLines ++ (content.splitOn "\n").toArray
              st := { outLines := pushed.push line
                    , activeBlock := none
                    , seenBlocks := active :: st.seenBlocks }
        else
          -- Existing generated region content is replaced mechanically from URL.Spec
          pure ()
  if let some active := st.activeBlock then
    throw s!"Unclosed BEGIN GENERATED marker: {active}"
  let missing := blocks.filter (fun (bid, _) => !st.seenBlocks.contains bid) |>.map (·.1)
  if !missing.isEmpty then
    throw s!"Missing generated block markers in file: {String.intercalate ", " missing}"
  let joined := String.intercalate "\n" st.outLines.toList
  return if trailingNL then joined ++ "\n" else joined

private def firstDiffLine (a b : String) : Nat × String × String :=
  let la := a.splitOn "\n"
  let lb := b.splitOn "\n"
  let rec go (n : Nat) : List String → List String → Nat × String × String
    | [], [] => (n, "<EOF>", "<EOF>")
    | x :: _, [] => (n, x, "<EOF>")
    | [], y :: _ => (n, "<EOF>", y)
    | x :: xs, y :: ys =>
        if x != y then (n, x, y) else go (n + 1) xs ys
  go 1 la lb

end GenProse

def main (args : List String) : IO UInt32 := do
  let checkMode := args.contains "--check"
  let paths := args.filter (fun a => a != "--check")
  let path : String :=
    match paths with
    | [] => "../url.bs"
    | [p] => p
    | _ => ""
  if path.isEmpty then
    IO.eprintln "Usage: gen_prose [--check] [path/to/url.bs]"
    return 2
  let src ← IO.FS.readFile ⟨path⟩
  match GenProse.spliceBlocks GenProse.allGeneratedBlocks src with
  | .error msg =>
      IO.eprintln s!"gen_prose error: {msg}"
      return 1
  | .ok expected =>
      if checkMode then
        if expected == src then
          IO.println s!"gen_prose --check: PASS ({GenProse.allGeneratedBlocks.length} generated blocks in {path} match URL.Spec)"
          return 0
        else
          let (ln, gotLine, expLine) := GenProse.firstDiffLine src expected
          IO.eprintln s!"gen_prose --check: FAIL — {path} diverges from URL.Spec at line {ln}"
          IO.eprintln s!"  file:     {gotLine}"
          IO.eprintln s!"  expected: {expLine}"
          return 1
      else
        IO.FS.writeFile ⟨path⟩ expected
        IO.println s!"gen_prose: updated {GenProse.allGeneratedBlocks.length} generated blocks in {path}"
        return 0
