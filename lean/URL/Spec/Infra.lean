import URL.Spec.Types

/-!
WHATWG Infra & URL predicates, miscellaneous URL helpers, and list-slice operations
(`url/url.bs` lines 74–814, 1953–2070, 2195–2247).

Shared data tables (`urlCodePointPunctSpec`, `urlCodePointRangeLo/Hi`,
`specialSchemeDefaultPortSpec`) serve as the single source of truth for both
executable predicates and `#url-writing` / `#url-miscellaneous` specification rendering.
-/

namespace URL

/-! ## Code point & string predicates -/

/-- Infra: C0 control (`U+0000` to `U+001F`). -/
def isC0Control (c : Char) : Bool :=
  c.toNat ≤ 0x1F

/-- Infra: C0 control or U+0020 SPACE (`U+0000` to `U+0020`). -/
def isC0OrSpace (c : Char) : Bool :=
  c.toNat ≤ 0x20

/-- Infra: ASCII tab or newline (`U+0009`, `U+000A`, `U+000D`). -/
def isASCIITabOrNewline (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\r'

/-- Infra: ASCII digit (`0`–`9`). -/
def isASCIIDigit (c : Char) : Bool :=
  0x30 ≤ c.toNat && c.toNat ≤ 0x39

/-- Infra: ASCII upper alpha (`A`–`Z`). -/
def isASCIIUpperAlpha (c : Char) : Bool :=
  0x41 ≤ c.toNat && c.toNat ≤ 0x5A

/-- Infra: ASCII lower alpha (`a`–`z`). -/
def isASCIILowerAlpha (c : Char) : Bool :=
  0x61 ≤ c.toNat && c.toNat ≤ 0x7A

/-- Infra: ASCII alpha (`A`–`Z` or `a`–`z`). -/
def isASCIIAlpha (c : Char) : Bool :=
  isASCIIUpperAlpha c || isASCIILowerAlpha c

/-- Infra: ASCII alphanumeric. -/
def isASCIIAlnum (c : Char) : Bool :=
  isASCIIAlpha c || isASCIIDigit c

/-- Infra: ASCII hex digit (`0`–`9`, `A`–`F`, `a`–`f`). -/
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

/-- Single-source punctuation table for `URL code points` (`url/url.bs` lines 2230–2252).
    Pairs `(char, optional explicit name)`. -/
def urlCodePointPunctSpec : List (Char × Option String) :=
  [ ('!', none)
  , ('$', none)
  , ('&', none)
  , ('\'', none)
  , ('(', some "LEFT PARENTHESIS")
  , (')', some "RIGHT PARENTHESIS")
  , ('*', none)
  , ('+', none)
  , (',', none)
  , ('-', none)
  , ('.', none)
  , ('/', none)
  , (':', none)
  , (';', none)
  , ('=', none)
  , ('?', none)
  , ('@', none)
  , ('_', none)
  , ('~', none)
  ]

def urlCodePointRangeLo : Nat := 0x00A0
def urlCodePointRangeHi : Nat := 0x10FFFD

/-- URL code point (`url/url.bs` lines 2230–2252). `Char` in Lean already excludes surrogates. -/
def isURLCodePoint (c : Char) : Bool :=
  if isASCIIAlnum c then true
  else if urlCodePointPunctSpec.any (fun p => p.1 == c) then true
  else
    let cp := c.toNat
    urlCodePointRangeLo ≤ cp && cp ≤ urlCodePointRangeHi && !isNoncharacter c

/-- Forbidden host code point (`url/url.bs` lines 808–810). -/
def isForbiddenHostCP (c : Char) : Bool :=
  c == '\x00' || c == '\t' || c == '\n' || c == '\r' || c == ' ' ||
  c == '#' || c == '/' || c == ':' || c == '<' || c == '>' || c == '?' ||
  c == '@' || c == '[' || c == '\\' || c == ']' || c == '^' || c == '|'

/-- Forbidden domain code point (`url/url.bs` lines 812–813). -/
def isForbiddenDomainCP (c : Char) : Bool :=
  isForbiddenHostCP c || isC0Control c || c == '%' || c.toNat == 0x7F

/-- Delimiters/special code points rejected by strict UTS #46 (`UseSTD3ASCIIRules = true`).
Note `<`, `>`, `=`, `^`, `|` are intentionally NOT excluded because combining characters
such as `<` + `U+0338` compose to valid NFC code points (`U+226E`). -/
def isURLHostDelimiter (c : Char) : Bool :=
  isC0Control c || c == ' ' || c == '#' || c == '/' || c == ':' || c == '?' ||
  c == '@' || c == '[' || c == '\\' || c == ']' || c == '%' || c.toNat == 0x7F

/-! ## Special schemes & URL record helpers (`url/url.bs` lines 1966–2070) -/

/-- Default port for a special scheme (`url/url.bs` lines 1981–1999). -/
def defaultPort (scheme : String) : Option UInt16 :=
  match scheme with
  | "ftp" => some 21
  | "file" => none
  | "http" => some 80
  | "https" => some 443
  | "ws" => some 80
  | "wss" => some 443
  | _ => none

/-- Special scheme predicate (`url/url.bs` lines 1981–1999). -/
def isSpecialScheme (scheme : String) : Bool :=
  scheme == "ftp" || scheme == "file" || scheme == "http" ||
  scheme == "https" || scheme == "ws" || scheme == "wss"

def URLRecord.isSpecial (u : URLRecord) : Bool :=
  isSpecialScheme u.scheme

def URLRecord.opaquePath (u : URLRecord) : Bool :=
  match u.path with
  | .opaque _ => true
  | .list _ => false

def URLRecord.includesCredentials (u : URLRecord) : Bool :=
  u.username != "" || u.password != ""

/-- `cannot have a username/password/port` predicate (`url/url.bs` lines 2013–2015). -/
def cannotHaveUsernamePasswordPort (u : URLRecord) : Bool :=
  u.host == none || u.host == some .empty || u.scheme == "file"

/-- Single-dot URL path segment (`url/url.bs` lines 1970–1974). -/
def isSingleDotSegment (s : String) : Bool :=
  s == "." || asciiLowercase s == "%2e"

/-- Double-dot URL path segment (`url/url.bs` lines 1976–1980). -/
def isDoubleDotSegment (s : String) : Bool :=
  let low := asciiLowercase s
  s == ".." || low == ".%2e" || low == "%2e." || low == "%2e%2e"

/-- Windows drive letter (`url/url.bs` lines 2024–2025). -/
def isWindowsDriveLetter (s : String) : Bool :=
  match s.toList with
  | [c1, c2] => isASCIIAlpha c1 && (c2 == ':' || c2 == '|')
  | _ => false

/-- Normalized Windows drive letter (`url/url.bs` lines 2027–2028). -/
def isNormalizedWindowsDriveLetter (s : String) : Bool :=
  match s.toList with
  | [c1, c2] => isASCIIAlpha c1 && c2 == ':'
  | _ => false

/-- Replace second char of a Windows drive letter with `:` (`url/url.bs` lines 3038–3042). -/
def normalizeWindowsDriveLetter (s : String) : String :=
  match s.toList with
  | [c1, _] => String.ofList [c1, ':']
  | _ => s

/-- Starts with a Windows drive letter (`url/url.bs` lines 2033–2042). -/
def startsWithWindowsDriveLetterList : List Char → Bool
  | [c1, c2] => isASCIIAlpha c1 && (c2 == ':' || c2 == '|')
  | c1 :: c2 :: c3 :: _ =>
      isASCIIAlpha c1 && (c2 == ':' || c2 == '|') &&
      (c3 == '/' || c3 == '\\' || c3 == '?' || c3 == '#')
  | _ => false

def startsWithWindowsDriveLetter (s : String) : Bool :=
  startsWithWindowsDriveLetterList s.toList

/-- Shorten a URL's path (`url/url.bs` lines 2062–2075). -/
def URLRecord.shortenPath (u : URLRecord) : URLRecord :=
  match u.path with
  | .opaque _ => u
  | .list segs =>
      if u.scheme == "file" && segs.length == 1 &&
         (segs.head?.map isNormalizedWindowsDriveLetter |>.getD false) then
        u
      else
        { u with path := .list segs.dropLast }

/-! ## Slice operations on `List Char` -/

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

/-- Remove leading and trailing C0 controls and spaces (`url/url.bs` lines 2349–2352). -/
def trimC0SpaceList (cs : List Char) : List Char :=
  dropWhileEndChar isC0OrSpace (dropWhileChar isC0OrSpace cs)

/-- Remove all ASCII tab or newline characters (`url/url.bs` lines 2355–2358). -/
def stripTabNLList (cs : List Char) : List Char :=
  cs.filter (fun c => !isASCIITabOrNewline c)

/-- Parse a list of ASCII digits as a decimal `Nat`. -/
def parseDecNatList (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + decDigitVal c) 0

/-- Parse a list of ASCII hex digits as a hexadecimal `Nat`. -/
def parseHexNatList (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 16 + hexDigitVal c) 0

/-- Format a natural number in shortest lowercase decimal (`url/url.bs` line 74). -/
def natToDecList (n : Nat) : List Char :=
  toString n |>.toList

/-! ## Grammar Helpers & URL Units (`url/url.bs` lines 1051–1053, 2131–2283) -/

/-- Check if a segment is a valid IPv4 decimal octet string (`0`..`255`, shortest possible). -/
def isValidIPv4PartList (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all isASCIIDigit && (cs.length == 1 || cs.head? != some '0') && parseDecNatList cs ≤ 255

/-- Valid IPv4-address string (`url/url.bs` lines 1055–1057). -/
def isValidIPv4String (s : String) : Bool :=
  let parts := splitOnChar '.' s.toList
  parts.length == 4 && parts.all isValidIPv4PartList

/-- Valid URL-port string (`url/url.bs` lines 2176–2182). -/
def isValidPortString (s : String) : Bool :=
  s == "" || (!s.isEmpty && s.toList.all isASCIIDigit && parseDecNatList s.toList ≤ 65535)

/-- Valid URL-scheme string (`url/url.bs` lines 2131–2132). -/
def isURLSchemeString (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest =>
      isASCIIAlpha c && rest.all (fun x => isASCIIAlnum x || x == '+' || x == '-' || x == '.')

/-- A single URL unit: either a URL code point or a percent-encoded byte (`url/url.bs` line 2278). -/
inductive URLUnit where
  | cp (c : Char)
  | pct (h1 h2 : Char)
  deriving DecidableEq, Repr, Inhabited

/-- Validity of a `URLUnit` with respect to an exclusion predicate. -/
def URLUnit.valid (excluded : Char → Bool) : URLUnit → Bool
  | .cp c => isURLCodePoint c && !excluded c
  | .pct h1 h2 => isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2

/-- Render a `URLUnit` back to characters. -/
def URLUnit.renderList : URLUnit → List Char
  | .cp c => [c]
  | .pct h1 h2 => ['%', h1, h2]

def renderURLUnitsList (us : List URLUnit) : List Char :=
  us.flatMap URLUnit.renderList

def renderURLUnits (us : List URLUnit) : String :=
  String.ofList (renderURLUnitsList us)

/-- Parse a character list into URL units (`url/url.bs` lines 2278–2283). -/
def parseURLUnitsList (excluded : Char → Bool) : List Char → Option (List URLUnit)
  | [] => some []
  | c :: rest =>
      if c == '%' then
        match rest with
        | h1 :: h2 :: tail =>
            if isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2 then
              (parseURLUnitsList excluded tail).map (.pct h1 h2 :: ·)
            else none
        | _ => none
      else
        if isURLCodePoint c && !excluded c then
          (parseURLUnitsList excluded rest).map (.cp c :: ·)
        else none

def isURLUnits (excluded : Char → Bool) (s : String) : Bool :=
  (parseURLUnitsList excluded s.toList).isSome

end URL
