import URL.Spec.UTS46

/-!
# Core URL Types (`Host`, `URLPath`, `URLRecord`, `ValidationError`) (`URL/Spec/Types.lean`)

Defines the in-memory data representation of hosts, URLs, path shortening, and validation
errors matching `url.bs` lines 107-365, 761-804, and 1811-2075.
-/

namespace URL

/-- All 31 validation errors defined in `url.bs` lines 107-364. -/
inductive ValidationError : Type
  | domainToASCII
  | domainPercentEncoded
  | hostInvalidCodePoint
  | ipv4EmptyPart
  | ipv4TooFewParts
  | ipv4TooManyParts
  | ipv4NonNumericPart
  | ipv4NonDecimalPart
  | ipv4OutOfRangePart
  | ipv4NonAsciiInput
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
  deriving DecidableEq, Repr

namespace ValidationError

/-- Exact specification kebab-case error name from `url.bs` lines 107-364. -/
def toString : ValidationError → String
  | .domainToASCII => "domain-to-ASCII"
  | .domainPercentEncoded => "domain-percent-encoded"
  | .hostInvalidCodePoint => "host-invalid-code-point"
  | .ipv4EmptyPart => "IPv4-empty-part"
  | .ipv4TooFewParts => "IPv4-too-few-parts"
  | .ipv4TooManyParts => "IPv4-too-many-parts"
  | .ipv4NonNumericPart => "IPv4-non-numeric-part"
  | .ipv4NonDecimalPart => "IPv4-non-decimal-part"
  | .ipv4OutOfRangePart => "IPv4-out-of-range-part"
  | .ipv4NonAsciiInput => "IPv4-non-ASCII-input"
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

instance : ToString ValidationError := ⟨ValidationError.toString⟩

end ValidationError

/-- `url.bs` lines 763-804: host representation. -/
inductive Host : Type
  | domain (val : String)
  | ipv4 (addr : Nat)
  | ipv6 (pieces : List Nat)
  | opaque (val : String)
  | empty
  deriving DecidableEq, Repr

/-- `url.bs` lines 1953-1958: URL path representation (opaque string or segment list). -/
inductive URLPath : Type
  | opaque (val : String)
  | segments (segs : List String)
  deriving DecidableEq, Repr

namespace URLPath

def isOpaque : URLPath → Bool
  | .opaque _ => true
  | .segments _ => false

def segmentsList : URLPath → List String
  | .opaque _ => []
  | .segments segs => segs

end URLPath

/-- `url.bs` lines 1813-1895: URL record representation. -/
structure URLRecord where
  scheme : String := ""
  username : String := ""
  password : String := ""
  host : Option Host := none
  port : Option Nat := none
  path : URLPath := .segments []
  query : Option String := none
  fragment : Option String := none
  deriving DecidableEq, Repr

namespace URLRecord

/-- `url.bs` lines 2001-2003: whether `url` has a special scheme. -/
def isSpecial (u : URLRecord) : Bool :=
  isSpecialScheme u.scheme

/-- `url.bs` lines 2005-2007: whether `url` includes credentials. -/
def includesCredentials (u : URLRecord) : Bool :=
  u.username != "" || u.password != ""

/-- `url.bs` lines 2010-2011: whether `url` has an opaque path. -/
def hasOpaquePath (u : URLRecord) : Bool :=
  u.path.isOpaque

/-- Convenience accessor for non-opaque path segment list. -/
def pathList (u : URLRecord) : List String :=
  u.path.segmentsList

-- #region shorten-urls-path
/-- Pure path shortening helper (`url.bs` lines 2062-2074). -/
def shortenPathList (scheme : String) (segs : List String) : List String :=
  match segs with
  | [p] =>
    if scheme == "file" && isNormalizedWindowsDriveLetter p then [p]
    else []
  | [] => []
  | _ => segs.dropLast

/-- `shorten a url's path` (`url.bs` lines 2062-2074). -/
def shortenPath (u : URLRecord) : URLRecord :=
  match u.path with
  | .opaque _ => u
  | .segments segs => { u with path := .segments (shortenPathList u.scheme segs) }
-- #endregion shorten-urls-path

end URLRecord

/-- Result of a parser returning either `(value, validationErrors)` or failure with errors. -/
abbrev ParseResult (α : Type) := Except (List ValidationError) (α × List ValidationError)

end URL
