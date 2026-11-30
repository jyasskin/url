/-!
Core WHATWG URL data model, validation errors, and code-point / infra helpers (`URL.Spec.Types`).
-/

namespace URL.Spec

/-- Validation errors defined in `#writing`. -/
inductive ValidationError where
  | domainToASCII
  | domainPercentEncoded
  | hostInvalidCodePoint
  | ipv4EmptyPart
  | ipv4TooFewParts
  | ipv4TooManyParts
  | ipv4NonNumericPart
  | ipv4NonDecimalPart
  | ipv4OutOfRangePart
  | ipv4NonASCIIInput
  | ipv6Unclosed
  | ipv6InvalidCompression
  | ipv6TooManyPieces
  | ipv6MultipleCompression
  | ipv6InvalidCodePoint
  | ipv6TooFewPieces
  | ipv6PieceLeadingZero
  | ipv4InIPv6TooManyPieces
  | ipv4InIPv6InvalidCodePoint
  | ipv4InIPv6OutOfRangePart
  | ipv4InIPv6TooFewParts
  | invalidURLUnit
  | specialSchemeMissingFollowingSolidus
  | missingSchemeNonRelativeURL
  | invalidReverseSolidus
  | invalidCredentials
  | hostMissing
  | portOutOfRange
  | portInvalid
  | fileInvalidWindowsDriveLetter
  | fileInvalidWindowsDriveLetterHost
  deriving DecidableEq, Repr, Inhabited

/-- Spec kebab-case identifier for each validation error. -/
def ValidationError.toSpecName : ValidationError → String
  | .domainToASCII => "domain-to-ASCII"
  | .domainPercentEncoded => "domain-percent-encoded"
  | .hostInvalidCodePoint => "host-invalid-code-point"
  | .ipv4EmptyPart => "IPv4-empty-part"
  | .ipv4TooFewParts => "IPv4-too-few-parts"
  | .ipv4TooManyParts => "IPv4-too-many-parts"
  | .ipv4NonNumericPart => "IPv4-non-numeric-part"
  | .ipv4NonDecimalPart => "IPv4-non-decimal-part"
  | .ipv4OutOfRangePart => "IPv4-out-of-range-part"
  | .ipv4NonASCIIInput => "IPv4-non-ASCII-input"
  | .ipv6Unclosed => "IPv6-unclosed"
  | .ipv6InvalidCompression => "IPv6-invalid-compression"
  | .ipv6TooManyPieces => "IPv6-too-many-pieces"
  | .ipv6MultipleCompression => "IPv6-multiple-compression"
  | .ipv6InvalidCodePoint => "IPv6-invalid-code-point"
  | .ipv6TooFewPieces => "IPv6-too-few-pieces"
  | .ipv6PieceLeadingZero => "IPv6-piece-leading-zero"
  | .ipv4InIPv6TooManyPieces => "IPv4-in-IPv6-too-many-pieces"
  | .ipv4InIPv6InvalidCodePoint => "IPv4-in-IPv6-invalid-code-point"
  | .ipv4InIPv6OutOfRangePart => "IPv4-in-IPv6-out-of-range-part"
  | .ipv4InIPv6TooFewParts => "IPv4-in-IPv6-too-few-parts"
  | .invalidURLUnit => "invalid-URL-unit"
  | .specialSchemeMissingFollowingSolidus => "special-scheme-missing-following-solidus"
  | .missingSchemeNonRelativeURL => "missing-scheme-non-relative-URL"
  | .invalidReverseSolidus => "invalid-reverse-solidus"
  | .invalidCredentials => "invalid-credentials"
  | .hostMissing => "host-missing"
  | .portOutOfRange => "port-out-of-range"
  | .portInvalid => "port-invalid"
  | .fileInvalidWindowsDriveLetter => "file-invalid-Windows-drive-letter"
  | .fileInvalidWindowsDriveLetterHost => "file-invalid-Windows-drive-letter-host"

/-- Host representation (`#host-representation`). -/
inductive Host where
  | domain (value : String)
  | ipv4 (value : UInt32)
  | ipv6 (pieces : List UInt16)
  | opaque (value : String)
  | empty
  deriving DecidableEq, Repr, Inhabited

/-- URL path representation (`#concept-url-path`). -/
inductive URLPath where
  | opaque (segment : String)
  | list (segments : List String)
  deriving DecidableEq, Repr, Inhabited

/-- URL record (`#concept-url`). -/
structure URLRecord where
  scheme : String := ""
  username : String := ""
  password : String := ""
  host : Option Host := none
  port : Option UInt16 := none
  path : URLPath := .list []
  query : Option String := none
  fragment : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- Outcome of running a parser algorithm: optional value and ordered validation errors. -/
structure ParseOutcome (α : Type) where
  value : Option α
  errors : List ValidationError
  deriving DecidableEq, Repr, Inhabited

/-- Abstract Unicode ToASCII oracle parameterized by `beStrict` (`#domain-parser-toascii`). -/
structure DomainOracle where
  toASCII : String → Bool → Option String

/-- Abstract document-encoding query encoder (`#string-percent-encode-after-encoding`). -/
structure QueryCodec where
  encodeQuery : Bool → String → String

/-! ## Infra & URL Code Point Predicates -/

def isC0Control (c : Char) : Bool :=
  c.toNat ≤ 0x1F

def isC0OrSpace (c : Char) : Bool :=
  c.toNat ≤ 0x20

def isASCIITabOrNewline (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\r'

def isASCIIDigit (c : Char) : Bool :=
  0x30 ≤ c.toNat && c.toNat ≤ 0x39

def isASCIIUpperAlpha (c : Char) : Bool :=
  0x41 ≤ c.toNat && c.toNat ≤ 0x5A

def isASCIILowerAlpha (c : Char) : Bool :=
  0x61 ≤ c.toNat && c.toNat ≤ 0x7A

def isASCIIAlpha (c : Char) : Bool :=
  isASCIIUpperAlpha c || isASCIILowerAlpha c

def isASCIIAlnum (c : Char) : Bool :=
  isASCIIAlpha c || isASCIIDigit c

def isASCIIHexDigit (c : Char) : Bool :=
  isASCIIDigit c || (0x41 ≤ c.toNat && c.toNat ≤ 0x46) || (0x61 ≤ c.toNat && c.toNat ≤ 0x66)

def isASCII (c : Char) : Bool :=
  c.toNat ≤ 0x7F

def isASCIIString (s : String) : Bool :=
  s.toList.all isASCII

def asciiLowerChar (c : Char) : Char :=
  if isASCIIUpperAlpha c then Char.ofNat (c.toNat + 32) else c

def asciiLowercase (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

def decDigitVal (c : Char) : Nat :=
  if isASCIIDigit c then c.toNat - 0x30 else 0

def hexDigitVal (c : Char) : Nat :=
  if isASCIIDigit c then c.toNat - 0x30
  else if 0x41 ≤ c.toNat && c.toNat ≤ 0x46 then c.toNat - 0x41 + 10
  else if 0x61 ≤ c.toNat && c.toNat ≤ 0x66 then c.toNat - 0x61 + 10
  else 0

def isNoncharacter (c : Char) : Bool :=
  let cp := c.toNat
  (0xFDD0 ≤ cp && cp ≤ 0xFDEF) || (cp % 0x10000 == 0xFFFE) || (cp % 0x10000 == 0xFFFF)

-- #region url-code-points
/-- `URL code point` (`#url-code-points`): ASCII alphanumeric, URL punctuation, or non-noncharacter
    code point in `U+00A0..U+10FFFD` (`Char` in Lean already excludes surrogates). -/
def isURLCodePoint (c : Char) : Bool :=
  if isASCIIAlnum c then true
  else if c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' ||
          c == '*' || c == '+' || c == ',' || c == '-' || c == '.' || c == '/' ||
          c == ':' || c == ';' || c == '=' || c == '?' || c == '@' || c == '_' || c == '~' then true
  else
    let cp := c.toNat
    0x00A0 ≤ cp && cp ≤ 0x10FFFD && !isNoncharacter c
-- #endregion url-code-points

def isForbiddenHostCP (c : Char) : Bool :=
  c == '\x00' || c == '\t' || c == '\n' || c == '\r' || c == ' ' ||
  c == '#' || c == '/' || c == ':' || c == '<' || c == '>' || c == '?' ||
  c == '@' || c == '[' || c == '\\' || c == ']' || c == '^' || c == '|'

def isForbiddenDomainCP (c : Char) : Bool :=
  isForbiddenHostCP c || isC0Control c || c == '%' || c.toNat == 0x7F

def isURLHostDelimiter (c : Char) : Bool :=
  isC0Control c || c == ' ' || c == '#' || c == '/' || c == ':' || c == '?' ||
  c == '@' || c == '[' || c == '\\' || c == ']' || c == '%' || c.toNat == 0x7F

/-! ## Special Schemes & URL Record Helpers -/

def defaultPort (scheme : String) : Option UInt16 :=
  match scheme with
  | "ftp" => some 21
  | "file" => none
  | "http" => some 80
  | "https" => some 443
  | "ws" => some 80
  | "wss" => some 443
  | _ => none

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

def cannotHaveUsernamePasswordPort (u : URLRecord) : Bool :=
  u.host == none || u.host == some .empty || u.scheme == "file"

def isSingleDotSegment (s : String) : Bool :=
  s == "." || asciiLowercase s == "%2e"

def isDoubleDotSegment (s : String) : Bool :=
  let low := asciiLowercase s
  s == ".." || low == ".%2e" || low == "%2e." || low == "%2e%2e"

def isWindowsDriveLetter (s : String) : Bool :=
  match s.toList with
  | [c1, c2] => isASCIIAlpha c1 && (c2 == ':' || c2 == '|')
  | _ => false

def isNormalizedWindowsDriveLetter (s : String) : Bool :=
  match s.toList with
  | [c1, c2] => isASCIIAlpha c1 && c2 == ':'
  | _ => false

def normalizeWindowsDriveLetter (s : String) : String :=
  match s.toList with
  | [c1, _] => String.ofList [c1, ':']
  | _ => s

def startsWithWindowsDriveLetterList : List Char → Bool
  | [c1, c2] => isASCIIAlpha c1 && (c2 == ':' || c2 == '|')
  | c1 :: c2 :: c3 :: _ =>
      isASCIIAlpha c1 && (c2 == ':' || c2 == '|') &&
      (c3 == '/' || c3 == '\\' || c3 == '?' || c3 == '#')
  | _ => false

def startsWithWindowsDriveLetter (s : String) : Bool :=
  startsWithWindowsDriveLetterList s.toList

def URLRecord.shortenPath (u : URLRecord) : URLRecord :=
  match u.path with
  | .opaque _ => u
  | .list segs =>
      if u.scheme == "file" && segs.length == 1 &&
         (segs.head?.map isNormalizedWindowsDriveLetter |>.getD false) then
        u
      else
        { u with path := .list segs.dropLast }

/-! ## Slice & Numeric Helpers -/

def splitFirstChar (p : Char → Bool) : List Char → List Char × Option (Char × List Char)
  | [] => ([], none)
  | c :: cs =>
      if p c then ([], some (c, cs))
      else
        let (pre, tail) := splitFirstChar p cs
        (c :: pre, tail)

def splitLastChar (p : Char → Bool) : List Char → Option (List Char × Char × List Char)
  | [] => none
  | c :: cs =>
      match splitLastChar p cs with
      | some (pre, sep, post) => some (c :: pre, sep, post)
      | none => if p c then some ([], c, cs) else none

def splitOnChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c == sep then [] :: splitOnChar sep cs
      else
        match splitOnChar sep cs with
        | seg :: segs => (c :: seg) :: segs
        | [] => [[c]]

def dropWhileChar (p : Char → Bool) : List Char → List Char
  | [] => []
  | c :: cs => if p c then dropWhileChar p cs else c :: cs

def dropWhileEndChar (p : Char → Bool) (cs : List Char) : List Char :=
  (dropWhileChar p cs.reverse).reverse

def trimC0SpaceList (cs : List Char) : List Char :=
  dropWhileEndChar isC0OrSpace (dropWhileChar isC0OrSpace cs)

def stripTabNLList (cs : List Char) : List Char :=
  cs.filter (fun c => !isASCIITabOrNewline c)

def parseDecNatList (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + decDigitVal c) 0

def parseHexNatList (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 16 + hexDigitVal c) 0

def natToDecList (n : Nat) : List Char :=
  (toString n).toList

/-! ## URL Units Tokenization (`#url-units`) -/

-- #region url-units
/-- A single `URL unit` (`#url-units`): either a `URL code point` or a `percent-encoded byte`. -/
inductive URLUnit where
  | cp (c : Char)
  | pct (h1 h2 : Char)
  deriving DecidableEq, Repr, Inhabited

/-- Whether a `URLUnit` is allowed when excluding characters matching `excluded`. -/
def URLUnit.valid (excluded : Char → Bool) : URLUnit → Bool
  | .cp c => isURLCodePoint c && !excluded c
  | .pct h1 h2 => isASCIIHexDigit h1 && isASCIIHexDigit h2 && !excluded '%' && !excluded h1 && !excluded h2

def URLUnit.renderList : URLUnit → List Char
  | .cp c => [c]
  | .pct h1 h2 => ['%', h1, h2]

def renderURLUnitsList (units : List URLUnit) : List Char :=
  units.flatMap URLUnit.renderList

def renderURLUnits (units : List URLUnit) : String :=
  String.ofList (renderURLUnitsList units)
-- #endregion url-units

end URL.Spec
