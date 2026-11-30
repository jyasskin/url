import URL.Spec.Types

/-!
Normative specification for `#percent-encoded-bytes`:
- Percent-encoding (`#percent-encode`)
- Percent-decoding (`#percent-decode`, `#string-percent-decode`)
- Percent-encode sets (`#percent-encode-set`)
- `percent-encode after encoding` and `UTF-8 percent-encode`
- `UTF-8 decode without BOM` (for `host parser`)
-/

namespace URL.Spec

def upperHexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x41 + (n - 10))

-- #region percent-encode
/-- Percent-encode a single byte as `'%'` followed by two uppercase ASCII hex digits. -/
def percentEncodeByteList (byte : UInt8) : List Char :=
  ['%', upperHexDigitChar (byte.toNat / 16), upperHexDigitChar (byte.toNat % 16)]

def percentEncodeByte (byte : UInt8) : String :=
  String.ofList (percentEncodeByteList byte)
-- #endregion percent-encode

/-! ## UTF-8 Encoding of Scalar Values -/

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

/-! ## Percent-Decoding (`#percent-decode`, `#string-percent-decode`) -/

def isASCIIHexByte (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x46) || (0x61 ≤ b && b ≤ 0x66)

def hexByteVal (b : UInt8) : Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then b.toNat - 0x30
  else if 0x41 ≤ b && b ≤ 0x46 then b.toNat - 0x41 + 10
  else if 0x61 ≤ b && b ≤ 0x66 then b.toNat - 0x61 + 10
  else 0

-- #region percent-decode
/-- Percent-decode a byte sequence (`#percent-decode`). -/
def percentDecodeBytes : List UInt8 → List UInt8
  | [] => []
  | byte :: rest =>
      if byte == 0x25 then
        match rest with
        | b1 :: b2 :: tail =>
            if isASCIIHexByte b1 && isASCIIHexByte b2 then
              UInt8.ofNat (hexByteVal b1 * 16 + hexByteVal b2) :: percentDecodeBytes tail
            else
              byte :: percentDecodeBytes (b1 :: b2 :: tail)
        | [] => [byte]
        | [b1] => [byte, b1]
      else
        byte :: percentDecodeBytes rest
termination_by bs => bs.length
-- #endregion percent-decode

-- #region string-percent-decode
/-- Percent-decode a scalar value string by UTF-8 encoding it first (`#string-percent-decode`). -/
def percentDecodeString (input : String) : List UInt8 :=
  let bytes := utf8EncodeString input
  percentDecodeBytes bytes
-- #endregion string-percent-decode

/-! ## Percent-Encode Sets (`#percent-encode-set`) -/

-- #region percent-encode-sets
def inC0ControlEncodeSet (b : UInt8) : Bool :=
  b ≤ 0x1F || b > 0x7E

def inFragmentEncodeSet (b : UInt8) : Bool :=
  inC0ControlEncodeSet b || b == 0x20 || b == 0x22 || b == 0x3C || b == 0x3E || b == 0x60

def inQueryEncodeSet (b : UInt8) : Bool :=
  inC0ControlEncodeSet b || b == 0x20 || b == 0x22 || b == 0x23 || b == 0x3C || b == 0x3E

def inSpecialQueryEncodeSet (b : UInt8) : Bool :=
  inQueryEncodeSet b || b == 0x27

def inPathEncodeSet (b : UInt8) : Bool :=
  inQueryEncodeSet b || b == 0x3F || b == 0x5E || b == 0x60 || b == 0x7B || b == 0x7D

def inUserinfoEncodeSet (b : UInt8) : Bool :=
  inPathEncodeSet b || b == 0x2F || b == 0x3A || b == 0x3B || b == 0x3D ||
    b == 0x40 || (0x5B ≤ b && b ≤ 0x5D) || b == 0x7C

def inComponentEncodeSet (b : UInt8) : Bool :=
  inUserinfoEncodeSet b || (0x24 ≤ b && b ≤ 0x26) || b == 0x2B || b == 0x2C

def inFormUrlencodedEncodeSet (b : UInt8) : Bool :=
  inComponentEncodeSet b || b == 0x21 || (0x27 ≤ b && b ≤ 0x29) || b == 0x7E
-- #endregion percent-encode-sets

/-! ## Percent-Encode After Encoding & UTF-8 Percent-Encode -/

def utf8PercentEncodeByte (set : UInt8 → Bool) (b : UInt8) : List Char :=
  if set b then percentEncodeByteList b else [Char.ofNat b.toNat]

def utf8PercentEncodeBytes (set : UInt8 → Bool) (bs : List UInt8) : List Char :=
  bs.flatMap (utf8PercentEncodeByte set)

def utf8PercentEncodeCharList (set : UInt8 → Bool) (c : Char) : List Char :=
  utf8PercentEncodeBytes set (utf8EncodeCharList c)

def utf8PercentEncodeList (set : UInt8 → Bool) (cs : List Char) : List Char :=
  utf8PercentEncodeBytes set (utf8EncodeList cs)

-- #region percent-encode-after-encoding
/-- One encoder output item: either encoded bytes or an unencodable code point error. -/
inductive EncodeStep where
  | bytes (bs : List UInt8)
  | unencodable (cp : Nat)

/-- Encode one step produced by a document encoder (`#string-percent-encode-after-encoding`). -/
def encodeStepChars (percentEncodeSet : UInt8 → Bool) (spaceAsPlus : Bool) :
    EncodeStep → List Char
  | .unencodable cp =>
      "%26%23".toList ++ (toString cp).toList ++ "%3B".toList
  | .bytes bs =>
      bs.flatMap fun byte =>
        if spaceAsPlus && byte == 0x20 then ['+']
        else if !percentEncodeSet byte then [Char.ofNat byte.toNat]
        else percentEncodeByteList byte

/-- Percent-encode bytes produced by a document encoding (`#string-percent-encode-after-encoding`). -/
def percentEncodeAfterEncoding
    (encodeChunk : List Char → List EncodeStep)
    (input : String)
    (percentEncodeSet : UInt8 → Bool)
    (spaceAsPlus : Bool := false) : String :=
  let steps := encodeChunk input.toList
  String.ofList (steps.flatMap (encodeStepChars percentEncodeSet spaceAsPlus))
-- #endregion percent-encode-after-encoding

-- #region utf8-percent-encode
/-- UTF-8 percent-encode a single scalar value (`#utf-8-percent-encode`). -/
def utf8PercentEncodeChar (scalarValue : Char) (percentEncodeSet : UInt8 → Bool) : String :=
  String.ofList (utf8PercentEncodeCharList percentEncodeSet scalarValue)

/-- UTF-8 percent-encode a scalar value string (`#string-utf-8-percent-encode`). -/
def utf8PercentEncodeString (input : String) (percentEncodeSet : UInt8 → Bool) : String :=
  percentEncodeAfterEncoding (fun cs => [.bytes (utf8EncodeList cs)]) input percentEncodeSet
-- #endregion utf8-percent-encode

/-! ## Percent-Encoded Byte Inspection & WHATWG UTF-8 Decode Without BOM -/

def hasPercentEncodedByteList : List Char → Bool
  | [] => false
  | c :: rest =>
      if c == '%' then
        match rest with
        | h1 :: h2 :: _ =>
            if isASCIIHexDigit h1 && isASCIIHexDigit h2 then true
            else hasPercentEncodedByteList rest
        | _ => hasPercentEncodedByteList rest
      else hasPercentEncodedByteList rest

def hasPercentEncodedByte (s : String) : Bool :=
  hasPercentEncodedByteList s.toList

structure UTF8DecState where
  codePoint : Nat := 0
  bytesSeen : Nat := 0
  bytesNeeded : Nat := 0
  lowerBoundary : UInt8 := 0x80
  upperBoundary : UInt8 := 0xBF
  deriving Repr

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

end URL.Spec
