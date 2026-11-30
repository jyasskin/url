import URL.Spec.Infra

/-!
Single Source of Truth for `#percent-encoded-bytes` (`url/url.bs` lines 396–601):
percent-encode sets, byte percent-encoding, `percent-decode`, UTF-8 encoding/decoding,
and `percent-encode after encoding` / `UTF-8 percent-encode`.

All Lean definitions and Bikeshed prose derive from the same spec descriptors.
-/

namespace URL

/-! ## Single-Source-of-Truth Percent-Encode Sets (`url/url.bs` lines 470–515) -/

inductive EncodeSetId where
  | c0Control
  | fragment
  | query
  | specialQuery
  | path
  | userinfo
  | component
  | formUrlencoded
  deriving DecidableEq, Repr, Inhabited

/-- Specification item inside a percent-encode set definition. -/
inductive EncodeSetItem where
  | c0ControlsAndGt (bound : UInt8) (boundText : String)
  | singleByte (b : UInt8) (text : String)
  | byteRange (lo hi : UInt8) (loText hiText : String)
  deriving DecidableEq, Repr

/-- Declarative definition of one named WHATWG percent-encode set. -/
structure EncodeSetSpec where
  id : EncodeSetId
  dfnAttr : String
  dfnText : String
  parent : Option EncodeSetId
  items : List EncodeSetItem
  deriving Repr

/-- All 8 WHATWG percent-encode sets (`url/url.bs` lines 472–511). -/
def encodeSetSpec : EncodeSetId → EncodeSetSpec
  | .c0Control =>
    { id := .c0Control
      dfnAttr := "oldids=simple-encode-set"
      dfnText := "C0 control percent-encode set"
      parent := none
      items := [.c0ControlsAndGt 0x7E "U+007E (~)"] }
  | .fragment =>
    { id := .fragment
      dfnAttr := ""
      dfnText := "fragment percent-encode set"
      parent := some .c0Control
      items :=
        [ .singleByte 0x20 "U+0020 SPACE"
        , .singleByte 0x22 "U+0022 (\")"
        , .singleByte 0x3C "U+003C (&lt;)"
        , .singleByte 0x3E "U+003E (>)"
        , .singleByte 0x60 "U+0060 (`)" ] }
  | .query =>
    { id := .query
      dfnAttr := ""
      dfnText := "query percent-encode set"
      parent := some .c0Control
      items :=
        [ .singleByte 0x20 "U+0020 SPACE"
        , .singleByte 0x22 "U+0022 (\")"
        , .singleByte 0x23 "U+0023 (#)"
        , .singleByte 0x3C "U+003C (&lt;)"
        , .singleByte 0x3E "U+003E (>)" ] }
  | .specialQuery =>
    { id := .specialQuery
      dfnAttr := ""
      dfnText := "special-query percent-encode set"
      parent := some .query
      items := [.singleByte 0x27 "U+0027 (')"] }
  | .path =>
    { id := .path
      dfnAttr := "oldids=default-encode-set"
      dfnText := "path percent-encode set"
      parent := some .query
      items :=
        [ .singleByte 0x3F "U+003F (?)"
        , .singleByte 0x5E "U+005E (^)"
        , .singleByte 0x60 "U+0060 (`)"
        , .singleByte 0x7B "U+007B ({)"
        , .singleByte 0x7D "U+007D (})" ] }
  | .userinfo =>
    { id := .userinfo
      dfnAttr := "oldids=userinfo-encode-set"
      dfnText := "userinfo percent-encode set"
      parent := some .path
      items :=
        [ .singleByte 0x2F "U+002F (/)"
        , .singleByte 0x3A "U+003A (:)"
        , .singleByte 0x3B "U+003B (;)"
        , .singleByte 0x3D "U+003D (=)"
        , .singleByte 0x40 "U+0040 (@)"
        , .byteRange 0x5B 0x5D "U+005B ([)" "U+005D (])"
        , .singleByte 0x7C "U+007C (|)" ] }
  | .component =>
    { id := .component
      dfnAttr := "export"
      dfnText := "component percent-encode set"
      parent := some .userinfo
      items :=
        [ .byteRange 0x24 0x26 "U+0024 ($)" "U+0026 (&amp;)"
        , .singleByte 0x2B "U+002B (+)"
        , .singleByte 0x2C "U+002C (,)" ] }
  | .formUrlencoded =>
    { id := .formUrlencoded
      dfnAttr := ""
      dfnText := "<code>application/x-www-form-urlencoded</code> percent-encode set"
      parent := some .component
      items :=
        [ .singleByte 0x21 "U+0021 (!)"
        , .byteRange 0x27 0x29 "U+0027 (')" "U+0029 RIGHT PARENTHESIS"
        , .singleByte 0x7E "U+007E (~)" ] }

def EncodeSetId.rank : EncodeSetId → Nat
  | .c0Control => 0
  | .fragment => 1
  | .query => 2
  | .specialQuery => 3
  | .path => 4
  | .userinfo => 5
  | .component => 6
  | .formUrlencoded => 7

def encodeSetOrder : List EncodeSetId :=
  [.c0Control, .fragment, .query, .specialQuery, .path, .userinfo, .component, .formUrlencoded]

def evalEncodeSetItem (b : UInt8) : EncodeSetItem → Bool
  | .c0ControlsAndGt bound _ => b ≤ 0x1F || b > bound
  | .singleByte x _ => b == x
  | .byteRange lo hi _ _ => lo ≤ b && b ≤ hi

/-- Evaluate a percent-encode set directly from `encodeSetSpec`. -/
def evalEncodeSet (id : EncodeSetId) (b : UInt8) : Bool :=
  let spec := encodeSetSpec id
  let parentHit :=
    match spec.parent with
    | none => false
    | some p => if _h : p.rank < id.rank then evalEncodeSet p b else false
  parentHit || spec.items.any (evalEncodeSetItem b)
termination_by id.rank

def inC0EncodeSet (b : UInt8) : Bool := evalEncodeSet .c0Control b
def inFragmentEncodeSet (b : UInt8) : Bool := evalEncodeSet .fragment b
def inQueryEncodeSet (b : UInt8) : Bool := evalEncodeSet .query b
def inSpecialQueryEncodeSet (b : UInt8) : Bool := evalEncodeSet .specialQuery b
def inPathEncodeSet (b : UInt8) : Bool := evalEncodeSet .path b
def inUserinfoEncodeSet (b : UInt8) : Bool := evalEncodeSet .userinfo b
def inComponentEncodeSet (b : UInt8) : Bool := evalEncodeSet .component b
def inFormUrlencodedEncodeSet (b : UInt8) : Bool := evalEncodeSet .formUrlencoded b

/-! ## Single-Source Byte Percent-Encode & Percent-Decode Specs (`url/url.bs` lines 398–466) -/

/-- Spec descriptor for `percent-encode` (`url/url.bs` lines 409–411). -/
structure PercentEncodeByteSpec where
  prefixChar : Char := '%'
  prefixText : String := "U+0025 (%)"
  uppercaseHex : Bool := true
  hexDigits : Nat := 2
  deriving Repr

def percentEncodeByteSpec : PercentEncodeByteSpec := {}

/-- Uppercase ASCII hex digit for nibble `0..15`. -/
def upperHexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x41 + (n - 10))

/-- Lowercase ASCII hex digit for nibble `0..15`. -/
def lowerHexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x61 + (n - 10))

/-- `url/url.bs` lines 409–412: percent-encode a single byte as `%XX` from `percentEncodeByteSpec`. -/
def percentEncodeByteList (b : UInt8) : List Char :=
  let hexFn := if percentEncodeByteSpec.uppercaseHex then upperHexDigitChar else lowerHexDigitChar
  [percentEncodeByteSpec.prefixChar, hexFn (b.toNat / 16), hexFn (b.toNat % 16)]

def percentEncodeByte (b : UInt8) : String :=
  String.ofList (percentEncodeByteList b)

/-- Spec descriptor for `percent-decode` (`url/url.bs` lines 415–451). -/
structure PercentDecodeSpec where
  triggerByte : UInt8 := 0x25
  triggerText : String := "0x25 (%)"
  hexRanges : List (UInt8 × UInt8 × String × String) :=
    [ (0x30, 0x39, "0x30 (0)", "0x39 (9)")
    , (0x41, 0x46, "0x41 (A)", "0x46 (F)")
    , (0x61, 0x66, "0x61 (a)", "0x66 (f)") ]
  lookaheadBytes : Nat := 2
  deriving Repr

def percentDecodeSpec : PercentDecodeSpec := {}

/-- Check whether `b` falls in any hex range of `percentDecodeSpec`. -/
def isASCIIHexByte (b : UInt8) : Bool :=
  percentDecodeSpec.hexRanges.any (fun r => r.1 ≤ b && b ≤ r.2.1)

def hexByteVal (b : UInt8) : Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then b.toNat - 0x30
  else if 0x41 ≤ b && b ≤ 0x46 then b.toNat - 0x41 + 10
  else if 0x61 ≤ b && b ≤ 0x66 then b.toNat - 0x61 + 10
  else 0

/-- `url/url.bs` lines 415–452: percent-decode a byte sequence driven by `percentDecodeSpec`. -/
def percentDecodeBytes : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
      if b == percentDecodeSpec.triggerByte then
        match rest with
        | b1 :: b2 :: tail =>
            if isASCIIHexByte b1 && isASCIIHexByte b2 then
              UInt8.ofNat (hexByteVal b1 * 16 + hexByteVal b2) :: percentDecodeBytes tail
            else b :: percentDecodeBytes (b1 :: b2 :: tail)
        | [] => [b]
        | [b1] => [b, b1]
      else b :: percentDecodeBytes rest
termination_by bs => bs.length

/-! ## UTF-8 encoding of scalar values -/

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

def percentDecodeString (s : String) : List UInt8 :=
  percentDecodeBytes (utf8EncodeString s)

def hasPercentEncodedByteList : List Char → Bool
  | [] => false
  | c :: rest =>
      if c == '%' then
        match rest with
        | h1 :: h2 :: _ => if isASCIIHexDigit h1 && isASCIIHexDigit h2 then true else hasPercentEncodedByteList rest
        | _ => hasPercentEncodedByteList rest
      else hasPercentEncodedByteList rest

def hasPercentEncodedByte (s : String) : Bool :=
  hasPercentEncodedByteList s.toList

/-! ## `percent-encode after encoding` & `UTF-8 percent-encode` (`url/url.bs` lines 518–601) -/

/-- Spec descriptor for `percent-encode after encoding` (`url/url.bs` lines 518–578). -/
structure PercentEncodeAfterEncodingSpec where
  allowedLegacySets : List EncodeSetId := [.specialQuery, .formUrlencoded]
  spaceAsPlusSet : EncodeSetId := .formUrlencoded
  spaceByte : UInt8 := 0x20
  spaceReplacement : Char := '+'
  errorPrefix : String := "%26%23"
  errorSuffix : String := "%3B"
  deriving Repr

def percentEncodeAfterEncodingSpec : PercentEncodeAfterEncodingSpec := {}

/-- `url/url.bs` lines 518–601: UTF-8 percent-encode using `set` (with optional `spaceAsPlus`). -/
def utf8PercentEncodeByte (set : UInt8 → Bool) (b : UInt8) : List Char :=
  if set b then percentEncodeByteList b else [Char.ofNat b.toNat]

def utf8PercentEncodeBytes (set : UInt8 → Bool) (bs : List UInt8) : List Char :=
  bs.flatMap (utf8PercentEncodeByte set)

def utf8PercentEncodeCharList (set : UInt8 → Bool) (c : Char) : List Char :=
  utf8PercentEncodeBytes set (utf8EncodeCharList c)

def utf8PercentEncodeList (set : UInt8 → Bool) (cs : List Char) : List Char :=
  utf8PercentEncodeBytes set (utf8EncodeList cs)

def utf8PercentEncodeString (s : String) (set : UInt8 → Bool) : String :=
  String.ofList (utf8PercentEncodeList set s.toList)

/-! ## WHATWG Encoding Standard `UTF-8 decode without BOM` -/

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

end URL
