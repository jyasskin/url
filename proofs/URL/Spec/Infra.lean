/-!
# URL Infrastructure, Code Point Predicates, UTF-8, and URL Units (`URL/Spec/Infra.lean`)

Pure normative definitions for Infra and WHATWG URL code point predicates, scheme/port tables,
dot-segment and Windows drive letter predicates, UTF-8 encoding and `UTF-8 decode without BOM`,
and `URLUnit` tokenization. All supporting lemmas live in `URL/Proofs/Infra.lean`.
-/

namespace URL

/-! ## Code Point Predicates (Infra & `url.bs`) -/

/-- Infra: C0 control (`U+0000` to `U+001F`, inclusive). -/
def isC0Control (c : Char) : Bool :=
  c.toNat ≤ 0x1F

/-- Infra: C0 control or space (`U+0000` to `U+0020`, inclusive). -/
def isC0OrSpace (c : Char) : Bool :=
  c.toNat ≤ 0x20

/-- Infra: ASCII tab or newline (`U+0009` TAB, `U+000A` LF, `U+000D` CR). -/
def isAsciiTabOrNewline (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\r'

/-- Infra: ASCII digit (`U+0030`..`U+0039`). -/
def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Infra: ASCII upper alpha (`U+0041`..`U+005A`). -/
def isAsciiUpperAlpha (c : Char) : Bool :=
  'A' ≤ c && c ≤ 'Z'

/-- Infra: ASCII lower alpha (`U+0061`..`U+007A`). -/
def isAsciiLowerAlpha (c : Char) : Bool :=
  'a' ≤ c && c ≤ 'z'

/-- Infra: ASCII alpha. -/
def isAsciiAlpha (c : Char) : Bool :=
  isAsciiUpperAlpha c || isAsciiLowerAlpha c

/-- Infra: ASCII alphanumeric. -/
def isAsciiAlnum (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

/-- Infra: ASCII hex digit (`0-9`, `A-F`, `a-f`). -/
def isAsciiHexDigit (c : Char) : Bool :=
  isAsciiDigit c || ('A' ≤ c && c ≤ 'F') || ('a' ≤ c && c ≤ 'f')

/-- Numeric value of an ASCII hex digit (returns 0 otherwise). -/
def hexDigitVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else 0

/-- Uppercase ASCII hex digit for `n % 16`. -/
def upperHexDigit (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('A'.toNat + (d - 10))

/-- Lowercase ASCII hex digit for `n % 16`. -/
def lowerHexDigit (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('a'.toNat + (d - 10))

/-- Infra: ASCII code point (`U+0000`..`U+007F`). -/
def isAsciiChar (c : Char) : Bool :=
  c.toNat ≤ 0x7F

/-- Infra: ASCII string (every code point is an ASCII code point). -/
def isAsciiString (s : String) : Bool :=
  s.toList.all isAsciiChar

/-- Infra: ASCII lowercase a single code point. -/
def asciiLowerChar (c : Char) : Char :=
  if isAsciiUpperAlpha c then Char.ofNat (c.toNat + 32) else c

/-- Infra: ASCII lowercase a string. -/
def asciiLowercase (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

/-- Unicode noncharacter: `U+FDD0`..`U+FDEF`, or ends in `FFFE`/`FFFF`. -/
def isNoncharacter (c : Char) : Bool :=
  let n := c.toNat
  (0xFDD0 ≤ n && n ≤ 0xFDEF) || (n % 0x10000 == 0xFFFE) || (n % 0x10000 == 0xFFFF)

-- #region url-code-points
/-- `URL code point` (`url.bs` `#url-code-points`; Lean `Char` excludes surrogates). -/
def isURLCodePoint (c : Char) : Bool :=
  isAsciiAlnum c ||
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' ||
  c == '*' || c == '+' || c == ',' || c == '-' || c == '.' || c == '/' ||
  c == ':' || c == ';' || c == '=' || c == '?' || c == '@' || c == '_' || c == '~' ||
  (0x00A0 ≤ c.toNat && c.toNat ≤ 0x10FFFD && !isNoncharacter c)
-- #endregion url-code-points

/-- `forbidden host code point` (`url.bs` lines 808-810). -/
def isForbiddenHostCodePoint (c : Char) : Bool :=
  c == '\u0000' || c == '\t' || c == '\n' || c == '\r' || c == ' ' ||
  c == '#' || c == '/' || c == ':' || c == '<' || c == '>' || c == '?' ||
  c == '@' || c == '[' || c == '\\' || c == ']' || c == '^' || c == '|'

/-- `forbidden domain code point` (`url.bs` lines 812-813). -/
def isForbiddenDomainCodePoint (c : Char) : Bool :=
  isForbiddenHostCodePoint c || isC0Control c || c == '%' || c.toNat == 0x7F

/-- Host delimiters excluded by UTS #46 `strict_no_delimiters`. -/
def isURLHostDelimiter (c : Char) : Bool :=
  isC0Control c || c == ' ' || c == '#' || c == '/' || c == ':' ||
  c == '?' || c == '@' || c == '[' || c == '\\' || c == ']' ||
  c == '%' || c.toNat == 0x7F

/-! ## Schemes, Ports, Dot Segments, and Windows Drive Letters -/

/-- `special scheme` (`url.bs` lines 1985-1999). -/
def isSpecialScheme (s : String) : Bool :=
  s == "ftp" || s == "file" || s == "http" || s == "https" || s == "ws" || s == "wss"

/-- `default port` (`url.bs` lines 1986-1999). -/
def defaultPort (s : String) : Option Nat :=
  match s with
  | "ftp" => some 21
  | "http" => some 80
  | "ws" => some 80
  | "https" => some 443
  | "wss" => some 443
  | _ => none

-- #region url-scheme-string
/-- `URL-scheme string` character predicate after initial ASCII alpha. -/
def isSchemeContChar (c : Char) : Bool :=
  isAsciiAlnum c || c == '+' || c == '-' || c == '.'

/-- `URL-scheme string` (`url.bs` lines 2105-2106). -/
def isURLSchemeString (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isAsciiAlpha c && cs.all isSchemeContChar
-- #endregion url-scheme-string

/-- Lowercase valid URL scheme (invariant of `URLRecord.scheme`). -/
def isValidLowerScheme (s : String) : Bool :=
  isURLSchemeString s && s == asciiLowercase s

/-- `single-dot URL path segment` (`url.bs` lines 1971-1973). -/
def isSingleDotSegment (s : String) : Bool :=
  s == "." || asciiLowercase s == "%2e"

/-- `double-dot URL path segment` (`url.bs` lines 1977-1979). -/
def isDoubleDotSegment (s : String) : Bool :=
  let low := asciiLowercase s
  low == ".." || low == ".%2e" || low == "%2e." || low == "%2e%2e"

/-- `Windows drive letter` (`url.bs` lines 2024-2025). -/
def isWindowsDriveLetter (s : String) : Bool :=
  match s.toList with
  | [a, b] => isAsciiAlpha a && (b == ':' || b == '|')
  | _ => false

/-- `normalized Windows drive letter` (`url.bs` lines 2027-2028). -/
def isNormalizedWindowsDriveLetter (s : String) : Bool :=
  match s.toList with
  | [a, ':'] => isAsciiAlpha a
  | _ => false

/-- Normalize a Windows drive letter by replacing the second character with `':'`. -/
def normalizeWindowsDriveLetter (s : String) : String :=
  match s.toList with
  | a :: _ => String.ofList [a, ':']
  | [] => s

/-- `starts with a Windows drive letter` (`url.bs` lines 2033-2042). -/
def startsWithWindowsDriveLetterChars : List Char → Bool
  | [a, b] => isAsciiAlpha a && (b == ':' || b == '|')
  | a :: b :: c :: _ =>
    isAsciiAlpha a && (b == ':' || b == '|') &&
    (c == '/' || c == '\\' || c == '?' || c == '#')
  | _ => false

def startsWithWindowsDriveLetter (s : String) : Bool :=
  startsWithWindowsDriveLetterChars s.toList

/-! ## List Splitting & URL Preprocessing (`url.bs` lines 2312-2326) -/

/-- Split a list of characters on `sep`, preserving empty segments (Infra "strictly split"). -/
def splitOnChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == sep then [] :: splitOnChar sep cs
    else match splitOnChar sep cs with
      | [] => [[c]]
      | h :: t => (c :: h) :: t

def strSplitOnChar (sep : Char) (s : String) : List String :=
  (splitOnChar sep s.toList).map String.ofList

/-- Remove leading C0 controls or space. -/
def stripLeadingC0OrSpace : List Char → List Char
  | [] => []
  | c :: cs => if isC0OrSpace c then stripLeadingC0OrSpace cs else c :: cs

/-- Remove trailing C0 controls or space. -/
def stripTrailingC0OrSpace (cs : List Char) : List Char :=
  (stripLeadingC0OrSpace cs.reverse).reverse

/-- Check whether input has leading or trailing C0 control or space. -/
def hasLeadingOrTrailingC0OrSpace (cs : List Char) : Bool :=
  match cs with
  | [] => false
  | c :: _ => isC0OrSpace c ||
    match cs.reverse with
    | [] => false
    | d :: _ => isC0OrSpace d

/-- Remove leading and trailing C0 controls or space. -/
def stripC0OrSpace (cs : List Char) : List Char :=
  stripTrailingC0OrSpace (stripLeadingC0OrSpace cs)

/-- Remove all ASCII tab or newline. -/
def removeAsciiTabOrNewline (cs : List Char) : List Char :=
  cs.filter (fun c => !isAsciiTabOrNewline c)

/-! ## UTF-8 Encoding & `UTF-8 decode without BOM` -/

/-- UTF-8 encode a list of scalar values (`Char`s). -/
def utf8EncodeChars (cs : List Char) : List UInt8 :=
  cs.flatMap String.utf8EncodeChar

/-- UTF-8 encode a `String`. -/
def utf8EncodeString (s : String) : List UInt8 :=
  utf8EncodeChars s.toList

/-- WHATWG Encoding Standard UTF-8 decoder (with maximal-subpart U+FFFD replacement). -/
def utf8DecodeLossy : List UInt8 → List Char
  | [] => []
  | b0 :: rest =>
    if b0 ≤ 0x7F then
      Char.ofNat b0.toNat :: utf8DecodeLossy rest
    else if 0xC2 ≤ b0 && b0 ≤ 0xDF then
      match rest with
      | b1 :: r1 =>
        if 0x80 ≤ b1 && b1 ≤ 0xBF then
          let cp := ((b0.toNat &&& 0x1F) <<< 6) ||| (b1.toNat &&& 0x3F)
          Char.ofNat cp :: utf8DecodeLossy r1
        else
          '\uFFFD' :: utf8DecodeLossy (b1 :: r1)
      | [] => ['\uFFFD']
    else if 0xE0 ≤ b0 && b0 ≤ 0xEF then
      match rest with
      | b1 :: r1 =>
        let lo1 : UInt8 := if b0 == 0xE0 then 0xA0 else 0x80
        let hi1 : UInt8 := if b0 == 0xED then 0x9F else 0xBF
        if lo1 ≤ b1 && b1 ≤ hi1 then
          match r1 with
          | b2 :: r2 =>
            if 0x80 ≤ b2 && b2 ≤ 0xBF then
              let cp := ((b0.toNat &&& 0x0F) <<< 12) |||
                        ((b1.toNat &&& 0x3F) <<< 6) ||| (b2.toNat &&& 0x3F)
              Char.ofNat cp :: utf8DecodeLossy r2
            else
              '\uFFFD' :: utf8DecodeLossy (b2 :: r2)
          | [] => ['\uFFFD']
        else
          '\uFFFD' :: utf8DecodeLossy (b1 :: r1)
      | [] => ['\uFFFD']
    else if 0xF0 ≤ b0 && b0 ≤ 0xF4 then
      match rest with
      | b1 :: r1 =>
        let lo1 : UInt8 := if b0 == 0xF0 then 0x90 else 0x80
        let hi1 : UInt8 := if b0 == 0xF4 then 0x8F else 0xBF
        if lo1 ≤ b1 && b1 ≤ hi1 then
          match r1 with
          | b2 :: r2 =>
            if 0x80 ≤ b2 && b2 ≤ 0xBF then
              match r2 with
              | b3 :: r3 =>
                if 0x80 ≤ b3 && b3 ≤ 0xBF then
                  let cp := ((b0.toNat &&& 0x07) <<< 18) |||
                            ((b1.toNat &&& 0x3F) <<< 12) |||
                            ((b2.toNat &&& 0x3F) <<< 6) ||| (b3.toNat &&& 0x3F)
                  Char.ofNat cp :: utf8DecodeLossy r3
                else
                  '\uFFFD' :: utf8DecodeLossy (b3 :: r3)
              | [] => ['\uFFFD']
            else
              '\uFFFD' :: utf8DecodeLossy (b2 :: r2)
          | [] => ['\uFFFD']
        else
          '\uFFFD' :: utf8DecodeLossy (b1 :: r1)
      | [] => ['\uFFFD']
    else
      '\uFFFD' :: utf8DecodeLossy rest
termination_by bs => bs.length

/-- WHATWG `UTF-8 decode without BOM`: strips one leading `0xEF 0xBB 0xBF` if present,
    then runs `utf8DecodeLossy`. -/
def utf8DecodeWithoutBOM (bs : List UInt8) : String :=
  let bs' := match bs with
    | 0xEF :: 0xBB :: 0xBF :: rest => rest
    | _ => bs
  String.ofList (utf8DecodeLossy bs')

/-! ## `URL units` (`url.bs` line 2248) -/

-- #region url-units
/-- A `URL unit` (`url.bs` line 2248): a `URL code point` or a `percent-encoded byte` `%HH`. -/
inductive URLUnit : Type
  | char (c : Char)
  | pct (h1 h2 : Char)
  deriving DecidableEq, Repr

namespace URLUnit

def toChars : URLUnit → List Char
  | .char c => [c]
  | .pct h1 h2 => ['%', h1, h2]

def flatten (us : List URLUnit) : List Char :=
  us.flatMap toChars

def toString (us : List URLUnit) : String :=
  String.ofList (flatten us)

/-- Validity predicate for a `URLUnit` given an exclusion predicate `excl`. -/
def Valid (excl : Char → Bool) : URLUnit → Bool
  | .char c => isURLCodePoint c && c != '%' && !excl c
  | .pct h1 h2 => !excl '%' && isAsciiHexDigit h1 && isAsciiHexDigit h2

/-- Well-formedness (minimum needed for unique tokenization). -/
def WellFormed : URLUnit → Bool
  | .char c => c != '%'
  | .pct _ _ => true

end URLUnit

def ValidURLUnits (excl : Char → Bool) (us : List URLUnit) : Bool :=
  us.all (URLUnit.Valid excl)
-- #endregion url-units

/-- Tokenize a character list into `URLUnit`s under exclusion predicate `excl`. -/
def tokenizeURLUnits? (excl : Char → Bool) : List Char → Option (List URLUnit)
  | [] => some []
  | c :: cs =>
    if excl c then none
    else if c == '%' then
      match cs with
      | h1 :: h2 :: rest =>
        if isAsciiHexDigit h1 && isAsciiHexDigit h2 then
          (tokenizeURLUnits? excl rest).map (URLUnit.pct h1 h2 :: ·)
        else none
      | _ => none
    else if isURLCodePoint c then
      (tokenizeURLUnits? excl cs).map (URLUnit.char c :: ·)
    else none
termination_by cs => cs.length

/-- Boolean recognizer for `URL units` excluding `excl`. -/
def isURLUnits (excl : Char → Bool) : List Char → Bool
  | [] => true
  | c :: cs =>
    if excl c then false
    else if c == '%' then
      match cs with
      | h1 :: h2 :: rest =>
        isAsciiHexDigit h1 && isAsciiHexDigit h2 && isURLUnits excl rest
      | _ => false
    else if isURLCodePoint c then
      isURLUnits excl cs
    else false
termination_by cs => cs.length

end URL
