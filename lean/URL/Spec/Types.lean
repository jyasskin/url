/-!
Core WHATWG URL data model, parser state identifiers, and validation errors
(`url/url.bs` lines 92–365, 761–804, 1811–1960, 2347–3152).
-/

namespace URL

/-- Validation error types defined in `url/url.bs` lines 92–365. -/
inductive ValidationError where
  -- IDNA (lines 107–121)
  | domainToASCII
  -- Host parsing (lines 124–269)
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
  -- URL parsing (lines 272–364)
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

/-- Spec kebab-case identifier for each `ValidationError` (`url/url.bs` lines 107–364). -/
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

/-- Host representation (`url/url.bs` lines 763–803). -/
inductive Host where
  | domain (value : String)
  | ipv4 (value : UInt32)
  | ipv6 (pieces : List UInt16)
  | opaque (value : String)
  | empty
  deriving DecidableEq, Repr, Inhabited

/-- URL path representation (`url/url.bs` lines 1880–1884, 1953–1958). -/
inductive URLPath where
  | opaque (segment : String)
  | list (segments : List String)
  deriving DecidableEq, Repr, Inhabited

/-- URL record (`url/url.bs` lines 1813–1896). Blob URL entry is omitted (`basic URL parser`). -/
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

/-- Outcome of running a parser algorithm: optional result and ordered validation errors. -/
structure ParseOutcome (α : Type) where
  value : Option α
  errors : List ValidationError
  deriving DecidableEq, Repr, Inhabited

/-- All 21 states of `basic URL parser` (`url/url.bs:2347-3152`). -/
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

/-- Spec prose name for each `ParserState` (also used directly in Bikeshed links/definitions). -/
def ParserState.toSpecName : ParserState → String
  | .schemeStart => "scheme start state"
  | .scheme => "scheme state"
  | .noScheme => "no scheme state"
  | .specialRelativeOrAuthority => "special relative or authority state"
  | .pathOrAuthority => "path or authority state"
  | .relative => "relative state"
  | .relativeSlash => "relative slash state"
  | .specialAuthoritySlashes => "special authority slashes state"
  | .specialAuthorityIgnoreSlashes => "special authority ignore slashes state"
  | .authority => "authority state"
  | .host => "host state"
  | .hostname => "hostname state"
  | .port => "port state"
  | .file => "file state"
  | .fileSlash => "file slash state"
  | .fileHost => "file host state"
  | .pathStart => "path start state"
  | .path => "path state"
  | .opaquePath => "opaque path state"
  | .query => "query state"
  | .fragment => "fragment state"

/-- Bikeshed `<dfn id=...>` anchor for each `ParserState`. -/
def ParserState.toDfnId : ParserState → String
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

/-- Strictly decreasing acyclic state rank used to prove termination of `basicURLParserLoop`
    and `basicURLParserFullLoop` (note `host`/`hostname` rank `13 > fileHost` rank `12`). -/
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

end URL
