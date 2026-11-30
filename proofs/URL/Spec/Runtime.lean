import URL.Types

/-!
Runtime Infrastructure, Encoding, and State-Machine Support Types for `URL.Spec.Generated`.

Contains ONLY generic WHATWG Infra / Encoding / list primitives, UTF-8 encode/decode,
pure oracle interface signatures (`UTS46Oracle`, `QueryEncoder`), and the `URLMachineState`
and `ParserState` structures used by the generated spec in `URL/Spec/Generated.lean`.
All URL-specific definitions, sets, grammars, host parsers, URL parser states, and setters
are compiled from `url.bs` into `URL/Spec/Generated.lean`.
-/

namespace URL

/-! ## Generic WHATWG Infra Code Point & String Primitives -/

/-- Infra: C0 control (`U+0000` to `U+001F`). -/
def isC0Control (c : Char) : Bool :=
  c.toNat ≤ 0x1F

/-- Infra: C0 control or U+0020 SPACE (`U+0000` to `U+0020`). -/
def isC0OrSpace (c : Char) : Bool :=
  c.toNat ≤ 0x20

/-- Infra: ASCII tab or newline (`U+0009`, `U+000A`, `U+000D`). -/
def isASCIITabOrNewline (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\r'

/-- Infra: ASCII digit (`0`-`9`). -/
def isASCIIDigit (c : Char) : Bool :=
  0x30 ≤ c.toNat && c.toNat ≤ 0x39

/-- Infra: ASCII upper alpha (`A`-`Z`). -/
def isASCIIUpperAlpha (c : Char) : Bool :=
  0x41 ≤ c.toNat && c.toNat ≤ 0x5A

/-- Infra: ASCII lower alpha (`a`-`z`). -/
def isASCIILowerAlpha (c : Char) : Bool :=
  0x61 ≤ c.toNat && c.toNat ≤ 0x7A

/-- Infra: ASCII alpha (`A`-`Z` or `a`-`z`). -/
def isASCIIAlpha (c : Char) : Bool :=
  isASCIIUpperAlpha c || isASCIILowerAlpha c

/-- Infra: ASCII alphanumeric. -/
def isASCIIAlnum (c : Char) : Bool :=
  isASCIIAlpha c || isASCIIDigit c

/-- Infra: ASCII hex digit (`0`-`9`, `A`-`F`, `a`-`f`). -/
def isASCIIHexDigit (c : Char) : Bool :=
  isASCIIDigit c || (0x41 ≤ c.toNat && c.toNat ≤ 0x46) || (0x61 ≤ c.toNat && c.toNat ≤ 0x66)

/-- Infra: ASCII code point (`<= 0x7F`). -/
def isASCII (c : Char) : Bool :=
  c.toNat ≤ 0x7F

/-- Infra: ASCII string. -/
def isASCIIString (s : String) : Bool :=
  s.toList.all isASCII

/-- Infra: ASCII lowercase a single char. -/
def asciiLowerChar (c : Char) : Char :=
  if isASCIIUpperAlpha c then Char.ofNat (c.toNat + 32) else c

/-- Infra: ASCII lowercase a string. -/
def asciiLowercase (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

/-- Decimal value of a single ASCII digit (0 for non-digits). -/
def decDigitVal (c : Char) : Nat :=
  if isASCIIDigit c then c.toNat - 0x30 else 0

/-- Hexadecimal value of a single ASCII hex digit (0 for non-hex). -/
def hexDigitVal (c : Char) : Nat :=
  if isASCIIDigit c then c.toNat - 0x30
  else if 0x41 ≤ c.toNat && c.toNat ≤ 0x46 then c.toNat - 0x41 + 10
  else if 0x61 ≤ c.toNat && c.toNat ≤ 0x66 then c.toNat - 0x61 + 10
  else 0

/-- Infra: noncharacter (`U+FDD0..U+FDEF`, or `0xFFFE`/`0xFFFF` in any plane). -/
def isNoncharacter (c : Char) : Bool :=
  let cp := c.toNat
  (0xFDD0 ≤ cp && cp ≤ 0xFDEF) || (cp % 0x10000 == 0xFFFE) || (cp % 0x10000 == 0xFFFF)

/-- Delimiters/special code points rejected by strict UTS #46 (`UseSTD3ASCIIRules = true`). -/
def isURLHostDelimiter (c : Char) : Bool :=
  isC0Control c || c == ' ' || c == '#' || c == '/' || c == ':' || c == '?' ||
  c == '@' || c == '[' || c == '\\' || c == ']' || c == '%' || c.toNat == 0x7F

/-- Uppercase ASCII hex digit for nibble `0..15`. -/
def upperHexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x41 + (n - 10))

/-- Split `cs` at the first character satisfying `p`. -/
def splitFirstChar (p : Char → Bool) : List Char → List Char × Option (Char × List Char)
  | [] => ([], none)
  | c :: cs =>
      if p c then ([], some (c, cs))
      else
        let (pre, tail) := splitFirstChar p cs
        (c :: pre, tail)

/-- Split `cs` at the last character satisfying `p`. -/
def splitLastChar (p : Char → Bool) : List Char → Option (List Char × Char × List Char)
  | [] => none
  | c :: cs =>
      match splitLastChar p cs with
      | some (pre, sep, post) => some (c :: pre, sep, post)
      | none => if p c then some ([], c, cs) else none

/-- Strictly split `cs` on `sep` (`Infra` strictly splitting), always returning a non-empty list. -/
def splitOnChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c == sep then [] :: splitOnChar sep cs
      else
        match splitOnChar sep cs with
        | seg :: segs => (c :: seg) :: segs
        | [] => [[c]]

/-- Drop leading characters satisfying `p`. -/
def dropWhileChar (p : Char → Bool) : List Char → List Char
  | [] => []
  | c :: cs => if p c then dropWhileChar p cs else c :: cs

/-- Drop trailing characters satisfying `p`. -/
def dropWhileEndChar (p : Char → Bool) (cs : List Char) : List Char :=
  (dropWhileChar p cs.reverse).reverse

/-- Remove leading and trailing C0 controls and spaces. -/
def trimC0SpaceList (cs : List Char) : List Char :=
  dropWhileEndChar isC0OrSpace (dropWhileChar isC0OrSpace cs)

/-- Remove all ASCII tab or newline characters. -/
def stripTabNLList (cs : List Char) : List Char :=
  cs.filter (fun c => !isASCIITabOrNewline c)

/-- Parse a list of ASCII digits as a decimal `Nat`. -/
def parseDecNatList (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + decDigitVal c) 0

/-- Parse a list of ASCII hex digits as a hexadecimal `Nat`. -/
def parseHexNatList (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 16 + hexDigitVal c) 0

/-- Parse a list of octal digits as a base-8 `Nat`. -/
def parseOctalNatList (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 8 + decDigitVal c) 0

/-- Format a natural number in shortest lowercase decimal. -/
def natToDecList (n : Nat) : List Char :=
  toString n |>.toList

/-- Replace the second character with `':'` (`url.bs` `path state`). -/
def normalizeWindowsDriveLetter (s : String) : String :=
  match s.toList with
  | [c1, _] => String.ofList [c1, ':']
  | _ => s

/-- Strip at most one leading `ch`. -/
def stripLeadingChar (ch : Char) (s : String) : String :=
  match s.toList with
  | c :: rest => if c == ch then String.ofList rest else s
  | [] => s

/-! ## UTF-8 Encoding & Decoding (RFC 3629 / WHATWG Encoding Standard) -/

/-- Exact RFC 3629 UTF-8 encoding of a Lean `Char` (guaranteed scalar value). -/
def utf8EncodeCharList (c : Char) : List UInt8 :=
  let cp := c.toNat
  if cp ≤ 0x7F then
    [UInt8.ofNat cp]
  else if cp ≤ 0x7FF then
    [UInt8.ofNat (0xC0 + cp / 64), UInt8.ofNat (0x80 + cp % 64)]
  else if cp ≤ 0xFFFF then
    [UInt8.ofNat (0xE0 + cp / 4096), UInt8.ofNat (0x80 + (cp / 64) % 64), UInt8.ofNat (0x80 + cp % 64)]
  else
    [ UInt8.ofNat (0xF0 + cp / 262144),
      UInt8.ofNat (0x80 + (cp / 4096) % 64),
      UInt8.ofNat (0x80 + (cp / 64) % 64),
      UInt8.ofNat (0x80 + cp % 64) ]

def utf8EncodeList (cs : List Char) : List UInt8 :=
  cs.flatMap utf8EncodeCharList

def utf8EncodeString (s : String) : List UInt8 :=
  utf8EncodeList s.toList

def isASCIIHexByte (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x46) || (0x61 ≤ b && b ≤ 0x66)

def hexByteVal (b : UInt8) : Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then b.toNat - 0x30
  else if 0x41 ≤ b && b ≤ 0x46 then b.toNat - 0x41 + 10
  else if 0x61 ≤ b && b ≤ 0x66 then b.toNat - 0x61 + 10
  else 0

structure UTF8DecState where
  codePoint : Nat := 0
  bytesSeen : Nat := 0
  bytesNeeded : Nat := 0
  lowerBoundary : UInt8 := 0x80
  upperBoundary : UInt8 := 0xBF
  deriving Repr

/-- Exact WHATWG Encoding Standard UTF-8 decoder loop (`encoding.spec.whatwg.org/#utf-8-decoder`). -/
def utf8DecodeAux (st : UTF8DecState) : List UInt8 → List Char
  | [] =>
      if st.bytesNeeded != 0 then ['\uFFFD'] else []
  | byte :: rest =>
      let startFresh : Unit → List Char := fun () =>
        if byte ≤ 0x7F then
          Char.ofNat byte.toNat :: utf8DecodeAux {} rest
        else if 0xC2 ≤ byte && byte ≤ 0xDF then
          utf8DecodeAux { codePoint := (byte &&& 0x1F).toNat, bytesNeeded := 1 } rest
        else if 0xE0 ≤ byte && byte ≤ 0xEF then
          let lb : UInt8 := if byte == 0xE0 then 0xA0 else 0x80
          let ub : UInt8 := if byte == 0xED then 0x9F else 0xBF
          utf8DecodeAux
            { codePoint := (byte &&& 0x0F).toNat, bytesNeeded := 2, lowerBoundary := lb, upperBoundary := ub }
            rest
        else if 0xF0 ≤ byte && byte ≤ 0xF4 then
          let lb : UInt8 := if byte == 0xF0 then 0x90 else 0x80
          let ub : UInt8 := if byte == 0xF4 then 0x8F else 0xBF
          utf8DecodeAux
            { codePoint := (byte &&& 0x07).toNat, bytesNeeded := 3, lowerBoundary := lb, upperBoundary := ub }
            rest
        else
          '\uFFFD' :: utf8DecodeAux {} rest
      if st.bytesNeeded == 0 then
        startFresh ()
      else if byte < st.lowerBoundary || byte > st.upperBoundary then
        '\uFFFD' :: startFresh ()
      else
        let cp := (st.codePoint * 64) + (byte &&& 0x3F).toNat
        let seen := st.bytesSeen + 1
        if seen == st.bytesNeeded then
          Char.ofNat cp :: utf8DecodeAux {} rest
        else
          utf8DecodeAux
            { codePoint := cp, bytesSeen := seen, bytesNeeded := st.bytesNeeded,
              lowerBoundary := 0x80, upperBoundary := 0xBF }
            rest

def utf8DecodeList (bs : List UInt8) : List Char :=
  utf8DecodeAux {} bs

def utf8Decode (bs : List UInt8) : String :=
  String.ofList (utf8DecodeList bs)

def utf8DecodeWithoutBOMList (bs : List UInt8) : List Char :=
  match bs with
  | 0xEF :: 0xBB :: 0xBF :: rest => utf8DecodeList rest
  | _ => utf8DecodeList bs

def utf8DecodeWithoutBOM (bs : List UInt8) : String :=
  String.ofList (utf8DecodeWithoutBOMList bs)

/-! ## Pure Oracle Interfaces & URL Unit AST -/

/-- Pure computational interface for UTS #46 `domain parser ToASCII`. -/
structure UTS46Oracle where
  toASCII : String → Bool → Option String

/-- Pure computational interface for document query encoding (`percent-encode after encoding`). -/
structure QueryEncoder where
  encodeQuery : Bool → String → String

/-- A single URL unit: either a URL code point or a percent-encoded byte (`%HH`). -/
inductive URLUnit where
  | cp (c : Char)
  | pct (h1 h2 : Char)
  deriving DecidableEq, Repr, Inhabited

def URLUnit.renderList : URLUnit → List Char
  | .cp c => [c]
  | .pct h1 h2 => ['%', h1, h2]

def renderURLUnitsList (us : List URLUnit) : List Char :=
  us.flatMap URLUnit.renderList

def renderURLUnits (us : List URLUnit) : String :=
  String.ofList (renderURLUnitsList us)

/-! ## State-Machine Runtime Types -/

/-- All 21 state labels of `basic URL parser` (`host` and `hostname` share a transition body). -/
inductive ParserState where
  | schemeStart
  | scheme
  | noScheme
  | specialRelativeOrAuthority
  | pathOrAuthority
  | relative
  | relativeSlash
  | specialAuthoritySlashes
  | specialAuthorityIgnoreSlashes
  | authority
  | host
  | hostname
  | port
  | file
  | fileSlash
  | fileHost
  | pathStart
  | path
  | opaquePath
  | query
  | fragment
  deriving DecidableEq, Repr, Inhabited

/-- Strictly decreasing acyclic state rank used to prove termination. -/
def ParserState.rank : ParserState → Nat
  | .schemeStart => 21
  | .scheme => 20
  | .noScheme => 19
  | .specialRelativeOrAuthority => 18
  | .relative => 17
  | .file => 17
  | .relativeSlash => 16
  | .fileSlash => 16
  | .specialAuthoritySlashes => 16
  | .specialAuthorityIgnoreSlashes => 15
  | .pathOrAuthority => 15
  | .authority => 14
  | .host => 13
  | .hostname => 13
  | .fileHost => 12
  | .port => 11
  | .pathStart => 10
  | .path => 9
  | .opaquePath => 9
  | .query => 8
  | .fragment => 7

/-- Mutable state carried by the `basic URL parser` state machine. -/
structure URLMachineState where
  url : URLRecord
  state : ParserState
  buffer : List Char
  atSignSeen : Bool
  insideBrackets : Bool
  passwordTokenSeen : Bool
  ptr : Nat
  errors : List ValidationError
  deriving Repr

/-- Control result of executing one state transition in `basicURLParserLoop`. -/
inductive StepOutcome where
  | next (ms : URLMachineState)
  | done (url : URLRecord) (errors : List ValidationError)
  | fail (errors : List ValidationError)

/-- Control result of executing one state transition in `basicURLParserFullLoop`
    (retains `url` on failure for setter / API usage). -/
inductive FullStepOutcome where
  | next (ms : URLMachineState)
  | done (url : URLRecord) (errors : List ValidationError)
  | fail (url : URLRecord) (errors : List ValidationError)

def StepOutcome.toFull (u : URLRecord) : StepOutcome → FullStepOutcome
  | .next ms => .next ms
  | .done url errs => .done url errs
  | .fail errs => .fail u errs

def FullStepOutcome.toStepOutcome : FullStepOutcome → StepOutcome
  | .next ms => .next ms
  | .done url errs => .done url errs
  | .fail _ errs => .fail errs

end URL
