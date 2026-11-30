import URL.Spec.Infra

/-!
# Percent-Encoding and Percent-Decoding (`URL/Spec/PercentEncoding.lean`)

Pure normative definitions for `url.bs` `#percent-encoded-bytes` (lines 396-601).
All supporting lemmas live in `URL/Proofs/PercentEncoding.lean`.
-/

namespace URL

/-! ## Percent-encode sets (`url.bs` lines 470-515) -/

-- #region percent-encode-sets
/-- `C0 control percent-encode set` (`url.bs` lines 472-474). -/
def inC0ControlEncodeSet (b : UInt8) : Bool :=
  b ≤ 0x1F || b > 0x7E

/-- `fragment percent-encode set` (`url.bs` lines 476-478). -/
def inFragmentEncodeSet (b : UInt8) : Bool :=
  inC0ControlEncodeSet b || b == 0x20 || b == 0x22 || b == 0x3C || b == 0x3E || b == 0x60

/-- `query percent-encode set` (`url.bs` lines 480-482). -/
def inQueryEncodeSet (b : UInt8) : Bool :=
  inC0ControlEncodeSet b || b == 0x20 || b == 0x22 || b == 0x23 || b == 0x3C || b == 0x3E

/-- `special-query percent-encode set` (`url.bs` lines 487-488). -/
def inSpecialQueryEncodeSet (b : UInt8) : Bool :=
  inQueryEncodeSet b || b == 0x27

/-- `path percent-encode set` (`url.bs` lines 490-492). -/
def inPathEncodeSet (b : UInt8) : Bool :=
  inQueryEncodeSet b || b == 0x3F || b == 0x5E || b == 0x60 || b == 0x7B || b == 0x7D

/-- `userinfo percent-encode set` (`url.bs` lines 494-496). -/
def inUserinfoEncodeSet (b : UInt8) : Bool :=
  inPathEncodeSet b || b == 0x2F || b == 0x3A || b == 0x3B || b == 0x3D ||
  b == 0x40 || (0x5B ≤ b && b ≤ 0x5D) || b == 0x7C

/-- `component percent-encode set` (`url.bs` lines 498-500). -/
def inComponentEncodeSet (b : UInt8) : Bool :=
  inUserinfoEncodeSet b || (0x24 ≤ b && b ≤ 0x26) || b == 0x2B || b == 0x2C

/-- `application/x-www-form-urlencoded` percent-encode set (`url.bs` lines 509-511). -/
def inFormUrlencodedEncodeSet (b : UInt8) : Bool :=
  inComponentEncodeSet b || b == 0x21 || (0x27 ≤ b && b ≤ 0x29) || b == 0x7E
-- #endregion percent-encode-sets

/-! ## Percent-encoding (`url.bs` lines 408-412, 589-601) -/

-- #region percent-encode-byte
/-- `percent-encode` a byte as `%` followed by two uppercase ASCII hex digits (`url.bs` lines 409-411). -/
def percentEncodeByteChars (b : UInt8) : List Char :=
  ['%', upperHexDigit (b.toNat / 16), upperHexDigit (b.toNat % 16)]

def percentEncodeByte (b : UInt8) : String :=
  String.ofList (percentEncodeByteChars b)
-- #endregion percent-encode-byte

-- #region utf8-percent-encode
/-- Percent-encode a list of bytes under byte predicate `pred`. -/
def percentEncodeBytes (pred : UInt8 → Bool) (bs : List UInt8) : List Char :=
  bs.flatMap fun b =>
    if pred b then percentEncodeByteChars b else [Char.ofNat b.toNat]

/-- `UTF-8 percent-encode` a single scalar value (`url.bs` lines 590-593). -/
def utf8PercentEncodeChar (c : Char) (pred : UInt8 → Bool) : String :=
  String.ofList (percentEncodeBytes pred (String.utf8EncodeChar c))

/-- `UTF-8 percent-encode` a scalar value string (`url.bs` lines 597-600). -/
def utf8PercentEncode (s : String) (pred : UInt8 → Bool) : String :=
  String.ofList (percentEncodeBytes pred (utf8EncodeString s))
-- #endregion utf8-percent-encode

/-! ## Percent-decoding (`url.bs` lines 414-466) -/

-- #region percent-decode-bytes
/-- `percent-decode` a byte sequence (`url.bs` lines 415-451). -/
def percentDecodeBytes : List UInt8 → List UInt8
  | [] => []
  | [b] => [b]
  | [b, b1] => [b, b1]
  | b :: b1 :: b2 :: r2 =>
    if b == 0x25 && isAsciiHexDigit (Char.ofNat b1.toNat) && isAsciiHexDigit (Char.ofNat b2.toNat) then
      UInt8.ofNat (hexDigitVal (Char.ofNat b1.toNat) * 16 + hexDigitVal (Char.ofNat b2.toNat)) :: percentDecodeBytes r2
    else
      b :: percentDecodeBytes (b1 :: b2 :: r2)
termination_by bs => bs.length
-- #endregion percent-decode-bytes

-- #region percent-decode-string
/-- `percent-decode` a scalar value string (`url.bs` lines 455-462). -/
def percentDecodeString (s : String) : List UInt8 :=
  percentDecodeBytes (utf8EncodeString s)
-- #endregion percent-decode-string

/-- Check whether a list of chars contains a `percent-encoded byte` (`%HH`). -/
def hasPercentEncodedByteChars : List Char → Bool
  | [] => false
  | c :: rest =>
    if c == '%' then
      match rest with
      | h1 :: h2 :: _ =>
        if isAsciiHexDigit h1 && isAsciiHexDigit h2 then true
        else hasPercentEncodedByteChars rest
      | _ => hasPercentEncodedByteChars rest
    else hasPercentEncodedByteChars rest

def hasPercentEncodedByte (s : String) : Bool :=
  hasPercentEncodedByteChars s.toList

end URL
