import URL.Spec.Infra

/-!
# Single-Source-of-Truth Specification for `#percent-encoded-bytes`

Inspectable Lean DSLs / ASTs for:
1. All 8 percent-encode sets (`EncodeSetId` + `encodeSetSpec` + `evalEncodeSet`)
2. `percent-encoded byte` grammar unit
3. `percent-encode` (byte), `percent-decode` (byte sequence & scalar value string)
4. `percent-encode after encoding`, `UTF-8 percent-encode` (scalar value & string)
5. WHATWG `UTF-8 decode without BOM`

Every executable predicate and algorithm in `URL.Proofs` and `url_cli` evaluates directly
from these ASTs, and `GenProse.lean` renders uniform Bikeshed prose directly from them.
-/

namespace URL

/-! ## Inspectable Percent-Encode Sets AST (`url/url.bs` lines 470–515) -/

/-- All 8 percent-encode sets defined in `#percent-encoded-bytes`. -/
inductive EncodeSetId where
  | c0
  | fragment
  | query
  | specialQuery
  | path
  | userinfo
  | component
  | formUrlencoded
  deriving DecidableEq, Repr, Inhabited

def allEncodeSets : List EncodeSetId :=
  [.c0, .fragment, .query, .specialQuery, .path, .userinfo, .component, .formUrlencoded]

/-- Single inclusion atom inside a `percent-encode set`. -/
inductive EncodeSetAtom where
  | c0Controls
  | gtCodePoint (bound : UInt8) (glyph : String)
  | char (cp : UInt8) (displayName : String)
  | range (lo hi : UInt8) (loDisplay hiDisplay : String)
  deriving DecidableEq, Repr

/-- Declarative definition of one `percent-encode set`. -/
structure EncodeSetSpec where
  id : EncodeSetId
  name : String
  oldids : Option String := none
  isExport : Bool := false
  codeName : Bool := false
  base : Option EncodeSetId := none
  atoms : List EncodeSetAtom
  deriving DecidableEq, Repr

/-- Single-source AST definitions of all 8 percent-encode sets (`url/url.bs` lines 472–511). -/
def encodeSetSpec : EncodeSetId → EncodeSetSpec
  | .c0 =>
      { id := .c0
      , name := "C0 control percent-encode set"
      , oldids := some "simple-encode-set"
      , atoms := [.c0Controls, .gtCodePoint 0x7E "~"] }
  | .fragment =>
      { id := .fragment
      , name := "fragment percent-encode set"
      , base := some .c0
      , atoms :=
          [ .char 0x20 "SPACE"
          , .char 0x22 "\""
          , .char 0x3C "<"
          , .char 0x3E ">"
          , .char 0x60 "`" ] }
  | .query =>
      { id := .query
      , name := "query percent-encode set"
      , base := some .c0
      , atoms :=
          [ .char 0x20 "SPACE"
          , .char 0x22 "\""
          , .char 0x23 "#"
          , .char 0x3C "<"
          , .char 0x3E ">" ] }
  | .specialQuery =>
      { id := .specialQuery
      , name := "special-query percent-encode set"
      , base := some .query
      , atoms := [.char 0x27 "'"] }
  | .path =>
      { id := .path
      , name := "path percent-encode set"
      , oldids := some "default-encode-set"
      , base := some .query
      , atoms :=
          [ .char 0x3F "?"
          , .char 0x5E "^"
          , .char 0x60 "`"
          , .char 0x7B "{"
          , .char 0x7D "}" ] }
  | .userinfo =>
      { id := .userinfo
      , name := "userinfo percent-encode set"
      , oldids := some "userinfo-encode-set"
      , base := some .path
      , atoms :=
          [ .char 0x2F "/"
          , .char 0x3A ":"
          , .char 0x3B ";"
          , .char 0x3D "="
          , .char 0x40 "@"
          , .range 0x5B 0x5D "[" "]"
          , .char 0x7C "|" ] }
  | .component =>
      { id := .component
      , name := "component percent-encode set"
      , isExport := true
      , base := some .userinfo
      , atoms :=
          [ .range 0x24 0x26 "$" "&"
          , .char 0x2B "+"
          , .char 0x2C "," ] }
  | .formUrlencoded =>
      { id := .formUrlencoded
      , name := "application/x-www-form-urlencoded percent-encode set"
      , codeName := true
      , base := some .component
      , atoms :=
          [ .char 0x21 "!"
          , .range 0x27 0x29 "'" "RIGHT PARENTHESIS"
          , .char 0x7E "~" ] }

def EncodeSetAtom.eval (b : UInt8) : EncodeSetAtom → Bool
  | .c0Controls => b ≤ 0x1F
  | .gtCodePoint bound _ => b > bound
  | .char cp _ => b == cp
  | .range lo hi _ _ => lo ≤ b && b ≤ hi

def EncodeSetId.rank : EncodeSetId → Nat
  | .c0 => 0
  | .fragment => 1
  | .query => 2
  | .specialQuery => 3
  | .path => 4
  | .userinfo => 5
  | .component => 6
  | .formUrlencoded => 7

/-- Evaluate whether byte `b` belongs to the `EncodeSetSpec` for `id`. -/
def evalEncodeSet (id : EncodeSetId) (b : UInt8) : Bool :=
  let spec := encodeSetSpec id
  let baseHit :=
    match spec.base with
    | none => false
    | some bid =>
        if bid.rank < id.rank then evalEncodeSet bid b else false
  baseHit || spec.atoms.any (EncodeSetAtom.eval b)
termination_by id.rank

def inC0EncodeSet : UInt8 → Bool := evalEncodeSet .c0
def inFragmentEncodeSet : UInt8 → Bool := evalEncodeSet .fragment
def inQueryEncodeSet : UInt8 → Bool := evalEncodeSet .query
def inSpecialQueryEncodeSet : UInt8 → Bool := evalEncodeSet .specialQuery
def inPathEncodeSet : UInt8 → Bool := evalEncodeSet .path
def inUserinfoEncodeSet : UInt8 → Bool := evalEncodeSet .userinfo
def inComponentEncodeSet : UInt8 → Bool := evalEncodeSet .component
def inFormUrlencodedEncodeSet : UInt8 → Bool := evalEncodeSet .formUrlencoded

/-! ## Inspectable Percent-Encoding / Decoding Algorithm ASTs -/

/-- Specification for `percent-encoded byte` (`url/url.bs` lines 398–399). -/
structure PercentEncodedByteSpec where
  prefixChar : Char := '%'
  hexDigitCount : Nat := 2
  deriving DecidableEq, Repr

def percentEncodedByteSpec : PercentEncodedByteSpec := {}

/-- Specification for `percent-encode` a byte (`url/url.bs` lines 409–412). -/
structure PercentEncodeByteSpec where
  prefixChar : Char := '%'
  uppercase : Bool := true
  hexDigitCount : Nat := 2
  deriving DecidableEq, Repr

def percentEncodeByteSpec : PercentEncodeByteSpec := {}

/-- Uppercase ASCII hex digit for nibble `0..15`. -/
def upperHexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x41 + (n - 10))

/-- Lowercase ASCII hex digit for nibble `0..15`. -/
def lowerHexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x61 + (n - 10))

/-- Execute `percentEncodeByteSpec` on a byte `b`. -/
def percentEncodeByteList (b : UInt8) : List Char :=
  let digitFn := if percentEncodeByteSpec.uppercase then upperHexDigitChar else lowerHexDigitChar
  [percentEncodeByteSpec.prefixChar, digitFn (b.toNat / 16), digitFn (b.toNat % 16)]

def percentEncodeByte (b : UInt8) : String :=
  String.ofList (percentEncodeByteList b)

/-- Action inside the byte-sequence `percent-decode` loop (`url/url.bs` lines 425–448). -/
inductive PctDecodeBranchCond where
  | neByte (b : UInt8) (glyph : String)
  | eqByteAndNextTwoNotHex (b : UInt8) (glyph : String)
  | otherwise
  deriving DecidableEq, Repr

inductive PctDecodeStep where
  | appendInputByte
  | decodeNextTwoHexAndSkip (skipCount : Nat)
  deriving DecidableEq, Repr

/-- Specification for `percent-decode` a byte sequence (`url/url.bs` lines 415–452). -/
structure PercentDecodeBytesSpec where
  branches : List (PctDecodeBranchCond × PctDecodeStep)
  deriving DecidableEq, Repr

def percentDecodeBytesSpec : PercentDecodeBytesSpec :=
  { branches :=
      [ (.neByte 0x25 "%", .appendInputByte)
      , (.eqByteAndNextTwoNotHex 0x25 "%", .appendInputByte)
      , (.otherwise, .decodeNextTwoHexAndSkip 2) ] }

def isASCIIHexByte (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x41 ≤ b && b ≤ 0x46) || (0x61 ≤ b && b ≤ 0x66)

def hexByteVal (b : UInt8) : Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then b.toNat - 0x30
  else if 0x41 ≤ b && b ≤ 0x46 then b.toNat - 0x41 + 10
  else if 0x61 ≤ b && b ≤ 0x66 then b.toNat - 0x61 + 10
  else 0

def evalPctDecodeBranches (b : UInt8) (rest : List UInt8) :
    List (PctDecodeBranchCond × PctDecodeStep) → List UInt8 × Nat
  | [] => ([], 0)
  | (cond, step) :: more =>
      let matched :=
        match cond with
        | .neByte target _ => b != target
        | .eqByteAndNextTwoNotHex target _ =>
            b == target &&
              match rest with
              | b1 :: b2 :: _ => !(isASCIIHexByte b1 && isASCIIHexByte b2)
              | _ => true
        | .otherwise => true
      if matched then
        match step with
        | .appendInputByte => ([b], 0)
        | .decodeNextTwoHexAndSkip skip =>
            match rest with
            | b1 :: b2 :: _ =>
                let decoded := UInt8.ofNat (hexByteVal b1 * 16 + hexByteVal b2)
                ([decoded], skip)
            | _ => ([b], 0)
      else
        evalPctDecodeBranches b rest more

/-- Execute `percentDecodeBytesSpec` on `bs`. -/
def execPercentDecodeBytes (spec : PercentDecodeBytesSpec) : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
      let (outBytes, skip) := evalPctDecodeBranches b rest spec.branches
      outBytes ++ execPercentDecodeBytes spec (rest.drop skip)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

def percentDecodeBytes (bs : List UInt8) : List UInt8 :=
  execPercentDecodeBytes percentDecodeBytesSpec bs

/-- Specification for `percent-decode` a scalar value string (`url/url.bs` lines 455–462). -/
structure PercentDecodeStringSpec where
  encodingName : String := "UTF-8"
  deriving DecidableEq, Repr

def percentDecodeStringSpec : PercentDecodeStringSpec := {}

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

/-! ## Inspectable `percent-encode after encoding` & `UTF-8 percent-encode` AST (`url/url.bs` lines 518–601) -/

/-- Declarative specification of `percent-encode after encoding` (`url/url.bs` lines 518–578). -/
structure PercentEncodeAfterEncodingSpec where
  allowedNonUTF8Sets : List EncodeSetId
  spaceAsPlusSet : EncodeSetId
  spaceByte : UInt8 := 0x20
  spaceReplacement : Char := '+'
  nonASCIIBound : UInt8 := 0x7E
  errorPrefix : String := "%26%23"
  errorSuffix : String := "%3B"
  deriving DecidableEq, Repr

def percentEncodeAfterEncodingSpec : PercentEncodeAfterEncodingSpec :=
  { allowedNonUTF8Sets := [.specialQuery, .formUrlencoded]
  , spaceAsPlusSet := .formUrlencoded }

/-- Declarative specification of `UTF-8 percent-encode` (scalar value and string, lines 590–601). -/
structure UTF8PercentEncodeSpec where
  encodingName : String := "UTF-8"
  deriving DecidableEq, Repr

def utf8PercentEncodeSpec : UTF8PercentEncodeSpec := {}

/-- Execute byte-level `percent-encode after encoding` using `set` (with `spaceAsPlus = false`). -/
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
