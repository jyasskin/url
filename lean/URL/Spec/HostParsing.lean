import URL.Spec.HostWriting

/-!
# Single-Source-of-Truth Specification for `#idna` (`domain parser`) & `#host-parsing`

Defines an inspectable imperative AST (`HostStmt`, `HostExpr`, `HostCond`, `HostAlgoSpec`)
representing all 7 host-parsing algorithms:
1. `domain parser` (`url/url.bs` lines 930–983)
2. `host parser` (`url/url.bs` lines 1107–1154, parameterized by `checkBomInInput : Bool` for Gap 1)
3. `ends in a number checker` (`url/url.bs` lines 1160–1189)
4. `IPv4 parser` (`url/url.bs` lines 1193–1264)
5. `IPv4 number parser` (`url/url.bs` lines 1268–1317)
6. `IPv6 parser` (`url/url.bs` lines 1323–1485)
7. `opaque-host parser` (`url/url.bs` lines 1491–1507)

Both the executable host parsers (`hostParser_patched`, `hostParser_unmodified`, etc.) and
the Bikeshed prose generator (`GenProse.lean`) read directly from these ASTs.
-/

namespace URL

/-! ## Host Algorithm DSL / AST -/

inductive HostVar where
  | input
  | domain
  | beStrict
  | isOpaque
  | strictResult
  | result
  | asciiDomain
  | parts
  | last
  | validationError
  | R
  | output
  | numbers
  | part
  | ipv4
  | counter
  | n
  | address
  | pieceIndex
  | compress
  | pointer
  | value
  | length
  | numbersSeen
  | ipv4Piece
  | number
  | swaps
  | ipv4Result
  | hostResult
  deriving DecidableEq, Repr

def HostVar.toSpecName : HostVar → String
  | .input => "input"
  | .domain => "domain"
  | .beStrict => "beStrict"
  | .isOpaque => "isOpaque"
  | .strictResult => "strictResult"
  | .result => "result"
  | .asciiDomain => "asciiDomain"
  | .parts => "parts"
  | .last => "last"
  | .validationError => "validationError"
  | .R => "R"
  | .output => "output"
  | .numbers => "numbers"
  | .part => "part"
  | .ipv4 => "ipv4"
  | .counter => "counter"
  | .n => "n"
  | .address => "address"
  | .pieceIndex => "pieceIndex"
  | .compress => "compress"
  | .pointer => "pointer"
  | .value => "value"
  | .length => "length"
  | .numbersSeen => "numbersSeen"
  | .ipv4Piece => "ipv4Piece"
  | .number => "number"
  | .swaps => "swaps"
  | .ipv4Result => "result"
  | .hostResult => "host"

inductive HostSubCall where
  | opaqueHost
  | ipv6
  | ipv4
  deriving DecidableEq, Repr

inductive HostExpr where
  | var (v : HostVar)
  | boolLit (b : Bool)
  | natLit (n : Nat)
  | nullLit
  | emptyList
  | zeroIPv6Address
  | pointerForInput
  | domainParserToASCII (dom : HostVar) (strictExpr : HostExpr)
  | asciiLower (v : HostVar)
  | utf8DecodeWithoutBOMPercentDecode (v : HostVar)
  | runDomainParser (dom : HostVar) (strict : Bool)
  | runOpaqueHostParser (v : HostVar)
  | runIPv6StripBrackets (v : HostVar)
  | runIPv4Parser (v : HostVar)
  | runIPv4NumberParser (v : HostVar)
  | strictlySplitDot (v : HostVar)
  | lastItem (v : HostVar)
  | tupleElem (v : HostVar) (idx : Nat)
  | parseRadix (v : HostVar) (radixVar : HostVar)
  | tuplePair (a b : HostExpr)
  | utf8PercentEncodeC0 (v : HostVar)
  | cDecimalVal
  | hexAdd (valVar : HostVar)
  | decAdd (valVar : HostVar) (numVar : HostVar)
  | ipv4AddTerm (nVar counterVar : HostVar)
  | subVars (a b : HostVar)
  deriving DecidableEq, Repr

inductive HostCond where
  | varIsTrue (v : HostVar)
  | varIsFailure (v : HostVar)
  | varNotFailure (e : HostExpr)
  | varIsNull (v : HostVar)
  | varIsNonNull (v : HostVar)
  | varIsEmptyStr (v : HostVar)
  | varIsASCIIString (v : HostVar)
  | varNotASCIIString (v : HostVar)
  | varContainsForbiddenDomainCP (v : HostVar)
  | varContainsForbiddenHostCP (v : HostVar)
  | varStartsWithBracket (v : HostVar)
  | varNotEndsWithBracket (v : HostVar)
  | varContainsPctByte (v : HostVar)
  | varContainsNonURLNonPct (v : HostVar)
  | varContainsBadPct (v : HostVar)
  | varEndsInNumber (v : HostVar)
  | lastItemIsEmpty (v : HostVar)
  | listLenGt (v : HostVar) (k : Nat)
  | listLenLt (v : HostVar) (k : Nat)
  | anyItemGt (v : HostVar) (k : Nat)
  | anyButLastItemGt (v : HostVar) (k : Nat)
  | lastItemGePow256 (v : HostVar)
  | lastNonEmptyAllDigits (v : HostVar)
  | tupleFlagTrue (v : HostVar) (idx : Nat)
  | lenAtLeast2Prefix0x (v : HostVar)
  | lenAtLeast2Prefix0 (v : HostVar)
  | varContainsNonRadixDigit (v : HostVar) (radixVar : HostVar)
  | cIsEOF
  | cIsNotEOF
  | cIsChar (ch : Char) (label : String)
  | cNotASCIIDigit
  | cIsASCIIDigit
  | cIsASCIIHexDigit
  | remainingNotStartsWithColon
  | varEqNat (v : HostVar) (k : Nat)
  | varNeNat (v : HostVar) (k : Nat)
  | varLtNat (v : HostVar) (k : Nat)
  | varGtNat (v : HostVar) (k : Nat)
  | lengthGt1LeadingZero
  | andCond (a b : HostCond)
  | orCond (a b : HostCond)
  deriving DecidableEq, Repr

inductive HostLoopKind where
  | scanHex4
  | ipv4InIPv6Outer
  | ipv4InIPv6Digits
  | ipv6Main
  | ipv6CompressSwap
  deriving DecidableEq, Repr

inductive HostStmt where
  | assertStmt (cond : HostCond)
  | letVar (v : HostVar) (rhs : HostExpr)
  | setVar (v : HostVar) (rhs : HostExpr)
  | ifThen (cond : HostCond) (body : List HostStmt)
  | ifElseChain (branches : List (Option HostCond × List HostStmt))
  | emitError (err : ValidationError)
  | returnFailure
  | returnExpr (e : HostExpr)
  | returnBool (b : Bool)
  | appendList (listVar : HostVar) (val : HostExpr)
  | removeLastItem (listVar : HostVar)
  | removeFirstChars (v : HostVar) (count : Nat)
  | incrVar (v : HostVar) (delta : Nat)
  | decrVarByVar (v deltaVar : HostVar)
  | decrBothBy1 (v1 v2 : HostVar)
  | setAddressPiece (idxVar valVar : HostVar)
  | swapAddressWithCompressed
  | incrIPv4By (term : HostExpr)
  | forEach (itemVar listVar : HostVar) (body : List HostStmt)
  | whileLoop (kind : HostLoopKind) (cond : HostCond) (body : List HostStmt)
  | continueLoop
  | breakLoop
  deriving Repr

structure HostAlgoSpec where
  id : String
  name : String
  dfnId : Option String := none
  isExport : Bool := false
  ltAttr : Option String := none
  signatureText : String
  steps : List HostStmt
  deriving Repr

/-! ## Inspectable AST Definitions of All 7 Host Algorithms -/

/-- `domain parser` (`url/url.bs` lines 930–983). -/
def domainParserSpec : HostAlgoSpec :=
  { id := "domain-parser"
  , name := "domain parser"
  , dfnId := some "concept-domain-to-ascii"
  , signatureText :=
      "algorithm, given a <a for=/>scalar value string</a> <var>domain</var> and a boolean <var>beStrict</var>, runs these steps. They return failure or a <a for=/>domain</a>."
  , steps :=
      [ .letVar .strictResult (.domainParserToASCII .domain (.boolLit true))
      , .ifThen (.varIsFailure .strictResult) [.emitError .domainToASCII]
      , .ifThen (.varIsTrue .beStrict)
          [ .ifThen (.varIsFailure .strictResult) [.returnFailure]
          , .returnExpr (.var .strictResult) ]
      , .letVar .result .nullLit
      , .ifElseChain
          [ (some (.varIsASCIIString .domain), [.setVar .result (.asciiLower .domain)])
          , (none,
              [ .setVar .result (.domainParserToASCII .domain (.boolLit false))
              , .ifThen (.varIsFailure .result) [.returnFailure] ]) ]
      , .ifThen (.varIsEmptyStr .result) [.returnFailure]
      , .ifThen (.varContainsForbiddenDomainCP .result) [.returnFailure]
      , .returnExpr (.var .result) ] }

/-- `host parser` (`url/url.bs` lines 1107–1154), parameterized by `checkBomInInput` (Gap 1 fix). -/
def hostParserSpec (checkBomInInput : Bool) : HostAlgoSpec :=
  let ipv4CheckVar : HostVar := if checkBomInInput then .input else .domain
  { id := "host-parser"
  , name := "host parser"
  , dfnId := some "concept-host-parser"
  , isExport := true
  , ltAttr := some "host parser|host parsing"
  , signatureText :=
      "takes a <a>scalar value string</a> <var>input</var> with an optional boolean <var>isOpaque</var> (default false), and then runs these steps. They return failure or a <a for=/>host</a>."
  , steps :=
      [ .ifThen (.varStartsWithBracket .input)
          [ .ifThen (.varNotEndsWithBracket .input) [.emitError .ipv6Unclosed, .returnFailure]
          , .returnExpr (.runIPv6StripBrackets .input) ]
      , .ifThen (.varIsTrue .isOpaque) [.returnExpr (.runOpaqueHostParser .input)]
      , .assertStmt (.varIsNonNull .input)
      , .ifThen (.varContainsPctByte .input) [.emitError .domainPercentEncoded]
      , .letVar .domain (.utf8DecodeWithoutBOMPercentDecode .input)
      , .letVar .asciiDomain (.runDomainParser .domain false)
      , .ifThen (.varIsFailure .asciiDomain) [.returnFailure]
      , .ifThen (.varEndsInNumber .asciiDomain)
          [ .ifThen (.varNotASCIIString ipv4CheckVar) [.emitError .ipv4NonASCIIInput]
          , .returnExpr (.runIPv4Parser .asciiDomain) ]
      , .returnExpr (.var .asciiDomain) ] }

/-- `ends in a number checker` (`url/url.bs` lines 1160–1189). -/
def endsInNumberSpec : HostAlgoSpec :=
  { id := "ends-in-a-number-checker"
  , name := "ends in a number checker"
  , signatureText := "takes an <a>ASCII string</a> <var>input</var> and then runs these steps. They return a boolean."
  , steps :=
      [ .assertStmt (.varIsNonNull .input)
      , .letVar .parts (.strictlySplitDot .input)
      , .ifThen (.lastItemIsEmpty .parts) [.removeLastItem .parts]
      , .letVar .last (.lastItem .parts)
      , .ifThen (.lastNonEmptyAllDigits .last) [.returnBool true]
      , .ifThen (.varNotFailure (.runIPv4NumberParser .last)) [.returnBool true]
      , .returnBool false ] }

/-- `IPv4 parser` (`url/url.bs` lines 1193–1264). -/
def ipv4ParserSpec : HostAlgoSpec :=
  { id := "ipv4-parser"
  , name := "IPv4 parser"
  , dfnId := some "concept-ipv4-parser"
  , signatureText := "takes an <a>ASCII string</a> <var>input</var> and then runs these steps. They return failure or an <a>IPv4 address</a>."
  , steps :=
      [ .letVar .parts (.strictlySplitDot .input)
      , .ifThen (.lastItemIsEmpty .parts)
          [ .emitError .ipv4EmptyPart
          , .ifThen (.listLenGt .parts 1) [.removeLastItem .parts] ]
      , .ifThen (.listLenLt .parts 4) [.emitError .ipv4TooFewParts]
      , .ifThen (.listLenGt .parts 4) [.emitError .ipv4TooManyParts, .returnFailure]
      , .letVar .numbers .emptyList
      , .forEach .part .parts
          [ .letVar .ipv4Result (.runIPv4NumberParser .part)
          , .ifThen (.varIsFailure .ipv4Result) [.emitError .ipv4NonNumericPart, .returnFailure]
          , .ifThen (.tupleFlagTrue .ipv4Result 1) [.emitError .ipv4NonDecimalPart]
          , .appendList .numbers (.tupleElem .ipv4Result 0) ]
      , .ifThen (.anyItemGt .numbers 255) [.emitError .ipv4OutOfRangePart]
      , .ifThen (.anyButLastItemGt .numbers 255) [.returnFailure]
      , .ifThen (.lastItemGePow256 .numbers) [.returnFailure]
      , .letVar .ipv4 (.lastItem .numbers)
      , .removeLastItem .numbers
      , .letVar .counter (.natLit 0)
      , .forEach .n .numbers
          [ .incrIPv4By (.ipv4AddTerm .n .counter)
          , .incrVar .counter 1 ]
      , .returnExpr (.var .ipv4) ] }

/-- `IPv4 number parser` (`url/url.bs` lines 1268–1317). -/
def ipv4NumberParserSpec : HostAlgoSpec :=
  { id := "ipv4-number-parser"
  , name := "IPv4 number parser"
  , signatureText := "takes an <a>ASCII string</a> <var>input</var> and then runs these steps. They return failure or a <a for=/>tuple</a> of a number and a boolean."
  , steps :=
      [ .ifThen (.varIsEmptyStr .input) [.returnFailure]
      , .letVar .validationError (.boolLit false)
      , .letVar .R (.natLit 10)
      , .ifElseChain
          [ (some (.lenAtLeast2Prefix0x .input),
              [ .setVar .validationError (.boolLit true)
              , .removeFirstChars .input 2
              , .setVar .R (.natLit 16) ])
          , (some (.lenAtLeast2Prefix0 .input),
              [ .setVar .validationError (.boolLit true)
              , .removeFirstChars .input 1
              , .setVar .R (.natLit 8) ]) ]
      , .ifThen (.varIsEmptyStr .input) [.returnExpr (.tuplePair (.natLit 0) (.boolLit true))]
      , .ifThen (.varContainsNonRadixDigit .input .R) [.returnFailure]
      , .letVar .output (.parseRadix .input .R)
      , .returnExpr (.tuplePair (.var .output) (.var .validationError)) ] }

/-- `IPv6 parser` (`url/url.bs` lines 1323–1485). -/
def ipv6ParserSpec : HostAlgoSpec :=
  { id := "ipv6-parser"
  , name := "IPv6 parser"
  , dfnId := some "concept-ipv6-parser"
  , signatureText := "takes a <a>scalar value string</a> <var>input</var> and then runs these steps. They return failure or an <a>IPv6 address</a>."
  , steps :=
      [ .letVar .address .zeroIPv6Address
      , .letVar .pieceIndex (.natLit 0)
      , .letVar .compress .nullLit
      , .letVar .pointer .pointerForInput
      , .ifThen (.cIsChar ':' ":")
          [ .ifThen .remainingNotStartsWithColon [.emitError .ipv6InvalidCompression, .returnFailure]
          , .incrVar .pointer 2
          , .incrVar .pieceIndex 1
          , .setVar .compress (.var .pieceIndex) ]
      , .whileLoop .ipv6Main .cIsNotEOF
          [ .ifThen (.varEqNat .pieceIndex 8) [.emitError .ipv6TooManyPieces, .returnFailure]
          , .ifThen (.cIsChar ':' ":")
              [ .ifThen (.varIsNonNull .compress) [.emitError .ipv6MultipleCompression, .returnFailure]
              , .incrVar .pointer 1
              , .incrVar .pieceIndex 1
              , .setVar .compress (.var .pieceIndex)
              , .continueLoop ]
          , .letVar .value (.natLit 0)
          , .letVar .length (.natLit 0)
          , .whileLoop .scanHex4 (.andCond (.varLtNat .length 4) .cIsASCIIHexDigit)
              [ .setVar .value (.hexAdd .value)
              , .incrVar .pointer 1
              , .incrVar .length 1 ]
          , .ifElseChain
              [ (some (.cIsChar '.' "."),
                  [ .ifThen (.varEqNat .length 0) [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure]
                  , .decrVarByVar .pointer .length
                  , .ifThen (.varGtNat .pieceIndex 6) [.emitError .ipv4InIPv6TooManyPieces, .returnFailure]
                  , .letVar .numbersSeen (.natLit 0)
                  , .whileLoop .ipv4InIPv6Outer .cIsNotEOF
                      [ .letVar .ipv4Piece .nullLit
                      , .ifThen (.varGtNat .numbersSeen 0)
                          [ .ifElseChain
                              [ (some (.andCond (.cIsChar '.' ".") (.varLtNat .numbersSeen 4)), [.incrVar .pointer 1])
                              , (none, [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure]) ] ]
                      , .ifThen .cNotASCIIDigit [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure]
                      , .whileLoop .ipv4InIPv6Digits .cIsASCIIDigit
                          [ .letVar .number .cDecimalVal
                          , .ifElseChain
                              [ (some (.varIsNull .ipv4Piece), [.setVar .ipv4Piece (.var .number)])
                              , (some (.varEqNat .ipv4Piece 0), [.emitError .ipv4InIPv6InvalidCodePoint, .returnFailure])
                              , (none, [.setVar .ipv4Piece (.decAdd .ipv4Piece .number)]) ]
                          , .ifThen (.varGtNat .ipv4Piece 255) [.emitError .ipv4InIPv6OutOfRangePart, .returnFailure]
                          , .incrVar .pointer 1 ]
                      , .setAddressPiece .pieceIndex .ipv4Piece
                      , .incrVar .numbersSeen 1
                      , .ifThen (.orCond (.varEqNat .numbersSeen 2) (.varEqNat .numbersSeen 4))
                          [.incrVar .pieceIndex 1] ]
                  , .ifThen (.varNeNat .numbersSeen 4) [.emitError .ipv4InIPv6TooFewParts, .returnFailure]
                  , .breakLoop ])
              , (some (.cIsChar ':' ":"),
                  [ .incrVar .pointer 1
                  , .ifThen .cIsEOF [.emitError .ipv6InvalidCodePoint, .returnFailure] ])
              , (some .cIsNotEOF,
                  [ .emitError .ipv6InvalidCodePoint, .returnFailure ]) ]
          , .ifThen .lengthGt1LeadingZero [.emitError .ipv6PieceLeadingZero]
          , .setAddressPiece .pieceIndex .value
          , .incrVar .pieceIndex 1 ]
      , .ifElseChain
          [ (some (.varIsNonNull .compress),
              [ .letVar .swaps (.subVars .pieceIndex .compress)
              , .setVar .pieceIndex (.natLit 7)
              , .whileLoop .ipv6CompressSwap (.andCond (.varNeNat .pieceIndex 0) (.varGtNat .swaps 0))
                  [ .swapAddressWithCompressed
                  , .decrBothBy1 .pieceIndex .swaps ] ])
          , (some (.andCond (.varIsNull .compress) (.varNeNat .pieceIndex 8)),
              [ .emitError .ipv6TooFewPieces, .returnFailure ]) ]
      , .returnExpr (.var .address) ] }

/-- `opaque-host parser` (`url/url.bs` lines 1491–1507), with Gap 3 return-contract fix. -/
def opaqueHostParserSpec : HostAlgoSpec :=
  { id := "opaque-host-parser"
  , name := "opaque-host parser"
  , dfnId := some "concept-opaque-host-parser"
  , isExport := true
  , signatureText :=
      "takes a <a>scalar value string</a> <var>input</var>, and then runs these steps. They return failure, an <a>opaque host</a>, or an <a>empty host</a>."
  , steps :=
      [ .ifThen (.varContainsForbiddenHostCP .input) [.emitError .hostInvalidCodePoint, .returnFailure]
      , .ifThen (.varContainsNonURLNonPct .input) [.emitError .invalidURLUnit]
      , .ifThen (.varContainsBadPct .input) [.emitError .invalidURLUnit]
      , .returnExpr (.utf8PercentEncodeC0 .input) ] }

/-! ## Total AST Interpreter Executing All 7 Host Algorithms -/

def pow256 : Nat → Nat
  | 0 => 1
  | n + 1 => 256 * pow256 n

def pow16 : Nat → Nat
  | 0 => 1
  | n + 1 => 16 * pow16 n

inductive HostRetVal where
  | none
  | bool (b : Bool)
  | nat (n : Nat)
  | str (s : String)
  | optStr (s : Option String)
  | numBool (p : Option (Nat × Bool))
  | ipv4 (a : UInt32)
  | ipv6 (ps : List UInt16)
  | host (h : Host)
  deriving DecidableEq, Repr

structure HostEnv where
  uts : Option UTS46 := none
  input : String := ""
  cs : List Char := []
  domain : String := ""
  beStrict : Bool := false
  isOpaque : Bool := false
  strictResult : Option String := none
  result : Option String := none
  asciiDomain : Option String := none
  parts : List (List Char) := []
  last : List Char := []
  validationError : Bool := false
  radix : Nat := 10
  output : Nat := 0
  numbers : List Nat := []
  part : List Char := []
  ipv4 : Nat := 0
  counter : Nat := 0
  n : Nat := 0
  address : List UInt16 := []
  pieceIndex : Nat := 0
  compress : Option Nat := none
  pointer : Nat := 0
  value : Nat := 0
  length : Nat := 0
  numbersSeen : Nat := 0
  ipv4Piece : Option Nat := none
  number : Nat := 0
  swaps : Nat := 0
  ipv4Result : Option (Nat × Bool) := none
  hostResult : Option Host := none
  errors : List ValidationError := []

inductive HostSig where
  | normal
  | cont
  | brk
  | ret (v : HostRetVal)
  | fail

def isHostRadixDigit (r : Nat) (c : Char) : Bool :=
  if r == 16 then isASCIIHexDigit c
  else if r == 8 then '0' ≤ c && c ≤ '7'
  else isASCIIDigit c

def parseHostRadix (r : Nat) (cs : List Char) : Nat :=
  if r == 16 then parseHexNatList cs
  else if r == 8 then cs.foldl (fun acc c => acc * 8 + decDigitVal c) 0
  else parseDecNatList cs

def hasNonURLNonPctList : List Char → Bool
  | [] => false
  | c :: rest => (!isURLCodePoint c && c != '%') || hasNonURLNonPctList rest

def hasBadPctList : List Char → Bool
  | [] => false
  | c :: rest =>
      let bad :=
        if c == '%' then
          match rest with
          | h1 :: h2 :: _ => !(isASCIIHexDigit h1 && isASCIIHexDigit h2)
          | _ => true
        else false
      bad || hasBadPctList rest

def getHostStr (env : HostEnv) : HostVar → String
  | .input => env.input
  | .domain => env.domain
  | .asciiDomain => env.asciiDomain.getD ""
  | .result => env.result.getD ""
  | .strictResult => env.strictResult.getD ""
  | _ => ""

def getHostNat (env : HostEnv) : HostVar → Nat
  | .R => env.radix
  | .output => env.output
  | .ipv4 => env.ipv4
  | .counter => env.counter
  | .n => env.n
  | .pieceIndex => env.pieceIndex
  | .compress => env.compress.getD 0
  | .pointer => env.pointer
  | .value => env.value
  | .length => env.length
  | .numbersSeen => env.numbersSeen
  | .ipv4Piece => env.ipv4Piece.getD 0
  | .number => env.number
  | .swaps => env.swaps
  | _ => 0

def evalHostCond (runNumFn : List Char → Option (Nat × Bool))
    (runEndsFn : String → Bool) (env : HostEnv) : HostCond → Bool
  | .varIsTrue .beStrict => env.beStrict
  | .varIsTrue .isOpaque => env.isOpaque
  | .varIsTrue _ => false
  | .varIsFailure .strictResult => env.strictResult.isNone
  | .varIsFailure .result => env.result.isNone
  | .varIsFailure .asciiDomain => env.asciiDomain.isNone
  | .varIsFailure .ipv4Result => env.ipv4Result.isNone
  | .varIsFailure .hostResult => env.hostResult.isNone
  | .varIsFailure _ => true
  | .varNotFailure (.runIPv4NumberParser .last) => (runNumFn env.last).isSome
  | .varNotFailure _ => false
  | .varIsNull .compress => env.compress.isNone
  | .varIsNull .ipv4Piece => env.ipv4Piece.isNone
  | .varIsNull _ => false
  | .varIsNonNull .input => env.input != ""
  | .varIsNonNull .compress => env.compress.isSome
  | .varIsNonNull .ipv4Piece => env.ipv4Piece.isSome
  | .varIsNonNull _ => false
  | .varIsEmptyStr v => (getHostStr env v).isEmpty
  | .varIsASCIIString v => isASCIIString (getHostStr env v)
  | .varNotASCIIString v => !isASCIIString (getHostStr env v)
  | .varContainsForbiddenDomainCP v => (getHostStr env v).toList.any isForbiddenDomainCP
  | .varContainsForbiddenHostCP v => (getHostStr env v).toList.any isForbiddenHostCP
  | .varStartsWithBracket v => (getHostStr env v).toList.head? == some '['
  | .varNotEndsWithBracket v => (getHostStr env v).toList.getLast? != some ']'
  | .varContainsPctByte v => hasPercentEncodedByte (getHostStr env v)
  | .varContainsNonURLNonPct v => hasNonURLNonPctList (getHostStr env v).toList
  | .varContainsBadPct v => hasBadPctList (getHostStr env v).toList
  | .varEndsInNumber v => runEndsFn (getHostStr env v)
  | .lastItemIsEmpty .parts => env.parts.getLast? == some []
  | .lastItemIsEmpty _ => false
  | .listLenGt .parts k => env.parts.length > k
  | .listLenGt .numbers k => env.numbers.length > k
  | .listLenGt _ _ => false
  | .listLenLt .parts k => env.parts.length < k
  | .listLenLt .numbers k => env.numbers.length < k
  | .listLenLt _ _ => false
  | .anyItemGt .numbers k => env.numbers.any (· > k)
  | .anyItemGt _ _ => false
  | .anyButLastItemGt .numbers k => env.numbers.dropLast.any (· > k)
  | .anyButLastItemGt _ _ => false
  | .lastItemGePow256 .numbers =>
      match env.numbers.getLast? with
      | none => true
      | some lastNum => lastNum ≥ pow256 (5 - env.numbers.length)
  | .lastItemGePow256 _ => true
  | .lastNonEmptyAllDigits .last => !env.last.isEmpty && env.last.all isASCIIDigit
  | .lastNonEmptyAllDigits _ => false
  | .tupleFlagTrue .ipv4Result _ =>
      match env.ipv4Result with
      | some (_, fl) => fl
      | none => false
  | .tupleFlagTrue _ _ => false
  | .lenAtLeast2Prefix0x .input =>
      match env.input.toList with
      | '0' :: 'x' :: _ | '0' :: 'X' :: _ => true
      | _ => false
  | .lenAtLeast2Prefix0x _ => false
  | .lenAtLeast2Prefix0 .input =>
      match env.input.toList with
      | '0' :: _ :: _ => true
      | _ => false
  | .lenAtLeast2Prefix0 _ => false
  | .varContainsNonRadixDigit .input rVar =>
      let r := getHostNat env rVar
      !env.input.toList.all (isHostRadixDigit r)
  | .varContainsNonRadixDigit _ _ => true
  | .cIsEOF => env.pointer ≥ env.cs.length
  | .cIsNotEOF => env.pointer < env.cs.length
  | .cIsChar ch _ => env.cs[env.pointer]? == some ch
  | .cNotASCIIDigit =>
      match env.cs[env.pointer]? with
      | some c => !isASCIIDigit c
      | none => true
  | .cIsASCIIDigit =>
      match env.cs[env.pointer]? with
      | some c => isASCIIDigit c
      | none => false
  | .cIsASCIIHexDigit =>
      match env.cs[env.pointer]? with
      | some c => isASCIIHexDigit c
      | none => false
  | .remainingNotStartsWithColon => env.cs[env.pointer + 1]? != some ':'
  | .varEqNat v k => getHostNat env v == k
  | .varNeNat v k => getHostNat env v != k
  | .varLtNat v k => getHostNat env v < k
  | .varGtNat v k => getHostNat env v > k
  | .lengthGt1LeadingZero => env.length > 1 && env.value < pow16 (env.length - 1)
  | .andCond a b => evalHostCond runNumFn runEndsFn env a && evalHostCond runNumFn runEndsFn env b
  | .orCond a b => evalHostCond runNumFn runEndsFn env a || evalHostCond runNumFn runEndsFn env b

/-- Structural loop-free interpreter for simple host algorithms (`ipv4NumberParser`, `domainParser`, `endsInNumber`, `opaqueHostParser`). -/
def execSimpleHostAssign (runNumFn : List Char → Option (Nat × Bool))
    (v : HostVar) (rhs : HostExpr) (env : HostEnv) : HostEnv × HostSig :=
  match v, rhs with
  | .strictResult, .domainParserToASCII dom (.boolLit st) =>
      let res := env.uts.bind (·.toASCII (getHostStr env dom) st)
      ({ env with strictResult := res }, .normal)
  | .result, .domainParserToASCII dom (.boolLit st) =>
      let res := env.uts.bind (·.toASCII (getHostStr env dom) st)
      ({ env with result := res }, .normal)
  | .result, .nullLit => ({ env with result := none }, .normal)
  | .result, .asciiLower dom =>
      ({ env with result := some (asciiLowercase (getHostStr env dom)) }, .normal)
  | .parts, .strictlySplitDot src =>
      ({ env with parts := splitOnChar '.' (getHostStr env src).toList }, .normal)
  | .last, .lastItem .parts =>
      ({ env with last := env.parts.getLast?.getD [] }, .normal)
  | .validationError, .boolLit b => ({ env with validationError := b }, .normal)
  | .R, .natLit k => ({ env with radix := k }, .normal)
  | .output, .parseRadix src rVar =>
      ({ env with output := parseHostRadix (getHostNat env rVar) (getHostStr env src).toList }, .normal)
  | .ipv4Result, .runIPv4NumberParser src =>
      let cs := match src with | .part => env.part | .last => env.last | _ => (getHostStr env src).toList
      ({ env with ipv4Result := runNumFn cs }, .normal)
  | _, _ => (env, .normal)

def execLoopFreeStmts
    (runNumFn : List Char → Option (Nat × Bool))
    (runEndsFn : String → Bool)
    (runSubFn : HostSubCall → String → ParseOutcome Host)
    (runDomFn : UTS46 → String → Bool → ParseOutcome String) :
    List HostStmt → HostEnv → HostEnv × HostSig
  | [], env => (env, .normal)
  | s :: ss, env =>
      let (env', sig) := execLoopFreeStmt runNumFn runEndsFn runSubFn runDomFn s env
      match sig with
      | .normal => execLoopFreeStmts runNumFn runEndsFn runSubFn runDomFn ss env'
      | _ => (env', sig)
where
  execLoopFreeStmt
      (runNumFn : List Char → Option (Nat × Bool))
      (runEndsFn : String → Bool)
      (runSubFn : HostSubCall → String → ParseOutcome Host)
      (runDomFn : UTS46 → String → Bool → ParseOutcome String) :
      HostStmt → HostEnv → HostEnv × HostSig
    | .assertStmt _, env => (env, .normal)
    | .emitError e, env => ({ env with errors := env.errors ++ [e] }, .normal)
    | .returnFailure, env => (env, .fail)
    | .returnBool b, env => (env, .ret (.bool b))
    | .returnExpr e, env =>
        match e with
        | .var .strictResult => (env, .ret (.optStr env.strictResult))
        | .var .result => (env, .ret (.optStr env.result))
        | .var .asciiDomain => (env, .ret (.host (.domain (env.asciiDomain.getD ""))))
        | .tuplePair (.natLit 0) (.boolLit fl) => (env, .ret (.numBool (some (0, fl))))
        | .tuplePair (.var .output) (.var .validationError) =>
            (env, .ret (.numBool (some (env.output, env.validationError))))
        | .utf8PercentEncodeC0 v =>
            let enc := utf8PercentEncodeString (getHostStr env v) inC0EncodeSet
            let h := if enc == "" then Host.empty else Host.opaque enc
            (env, .ret (.host h))
        | .runOpaqueHostParser v =>
            let res := runSubFn .opaqueHost (getHostStr env v)
            ({ env with errors := env.errors ++ res.errors },
             match res.value with | some h => .ret (.host h) | none => .fail)
        | .runIPv6StripBrackets v =>
            let inner := String.ofList ((getHostStr env v).toList.drop 1).dropLast
            let res := runSubFn .ipv6 inner
            ({ env with errors := env.errors ++ res.errors },
             match res.value with | some h => .ret (.host h) | none => .fail)
        | .runIPv4Parser v =>
            let res := runSubFn .ipv4 (getHostStr env v)
            ({ env with errors := env.errors ++ res.errors },
             match res.value with | some h => .ret (.host h) | none => .fail)
        | _ => (env, .fail)
    | .ifThen cond body, env =>
        if evalHostCond runNumFn runEndsFn env cond then
          execLoopFreeStmts runNumFn runEndsFn runSubFn runDomFn body env
        else (env, .normal)
    | .ifElseChain brs, env => execIfElse runNumFn runEndsFn runSubFn runDomFn brs env
    | .letVar .domain (.utf8DecodeWithoutBOMPercentDecode src), env =>
        ({ env with domain := utf8DecodeWithoutBOM (percentDecodeString (getHostStr env src)) }, .normal)
    | .letVar .asciiDomain (.runDomainParser dom strict), env =>
        match env.uts with
        | none => ({ env with asciiDomain := none }, .normal)
        | some uts =>
            let dr := runDomFn uts (getHostStr env dom) strict
            ({ env with asciiDomain := dr.value, errors := env.errors ++ dr.errors }, .normal)
    | .letVar v rhs, env => execSimpleHostAssign runNumFn v rhs env
    | .setVar v rhs, env => execSimpleHostAssign runNumFn v rhs env
    | .removeLastItem .parts, env => ({ env with parts := env.parts.dropLast }, .normal)
    | .removeFirstChars .input count, env =>
        ({ env with input := String.ofList (env.input.toList.drop count) }, .normal)
    | _, env => (env, .normal)
  execIfElse
      (runNumFn : List Char → Option (Nat × Bool))
      (runEndsFn : String → Bool)
      (runSubFn : HostSubCall → String → ParseOutcome Host)
      (runDomFn : UTS46 → String → Bool → ParseOutcome String) :
      List (Option HostCond × List HostStmt) → HostEnv → HostEnv × HostSig
    | [], env => (env, .normal)
    | (none, body) :: _, env => execLoopFreeStmts runNumFn runEndsFn runSubFn runDomFn body env
    | (some cond, body) :: more, env =>
        if evalHostCond runNumFn runEndsFn env cond then
          execLoopFreeStmts runNumFn runEndsFn runSubFn runDomFn body env
        else execIfElse runNumFn runEndsFn runSubFn runDomFn more env

def noSubHostFn : HostSubCall → String → ParseOutcome Host
  | _, _ => ⟨none, []⟩

def noDomHostFn : UTS46 → String → Bool → ParseOutcome String
  | _, _, _ => ⟨none, []⟩

def noNumFn : List Char → Option (Nat × Bool) := fun _ => none
def noEndsFn : String → Bool := fun _ => false

/-- Execute `ipv4NumberParserSpec`. -/
def parseIPv4Number (inp : String) : Option (Nat × Bool) :=
  let (_, sig) := execLoopFreeStmts noNumFn noEndsFn noSubHostFn noDomHostFn
    ipv4NumberParserSpec.steps { input := inp }
  match sig with
  | .ret (.numBool p?) => p?
  | _ => none

def parseIPv4NumberList (cs : List Char) : Option (Nat × Bool) :=
  parseIPv4Number (String.ofList cs)

/-- Execute `endsInNumberSpec`. -/
def endsInNumber (inp : String) : Bool :=
  let (_, sig) := execLoopFreeStmts parseIPv4NumberList noEndsFn noSubHostFn noDomHostFn
    endsInNumberSpec.steps { input := inp }
  match sig with
  | .ret (.bool b) => b
  | _ => false

/-- Execute `domainParserSpec`. -/
def domainParser (uts : UTS46) (domain : String) (beStrict : Bool) : ParseOutcome String :=
  let (env', sig) := execLoopFreeStmts noNumFn noEndsFn noSubHostFn noDomHostFn
    domainParserSpec.steps { uts := some uts, domain := domain, beStrict := beStrict }
  match sig with
  | .ret (.optStr s?) => ⟨s?, env'.errors⟩
  | _ => ⟨none, env'.errors⟩

/-- Execute `opaqueHostParserSpec`. -/
def opaqueHostParser (inp : String) : ParseOutcome Host :=
  let (env', sig) := execLoopFreeStmts noNumFn noEndsFn noSubHostFn noDomHostFn
    opaqueHostParserSpec.steps { input := inp }
  match sig with
  | .ret (.host h) => ⟨some h, env'.errors⟩
  | _ => ⟨none, env'.errors⟩

/-! ### Full Loop Interpreter for `IPv4 parser` and `IPv6 parser` -/

def loopMetric (kind : HostLoopKind) (env : HostEnv) : Nat :=
  match kind with
  | .scanHex4 => 4 - env.length
  | .ipv4InIPv6Digits | .ipv4InIPv6Outer | .ipv6Main => env.cs.length - env.pointer
  | .ipv6CompressSwap => env.swaps

def execSingleLoopStep (env : HostEnv) : HostStmt → HostEnv × HostSig
  | .assertStmt _ => (env, .normal)
  | .emitError e => ({ env with errors := env.errors ++ [e] }, .normal)
  | .returnFailure => (env, .fail)
  | .continueLoop => (env, .cont)
  | .breakLoop => (env, .brk)
  | .returnExpr (.var .ipv4) => (env, .ret (.ipv4 (UInt32.ofNat env.ipv4)))
  | .returnExpr (.var .address) => (env, .ret (.ipv6 env.address))
  | .letVar .parts (.strictlySplitDot .input) =>
      ({ env with parts := splitOnChar '.' env.input.toList }, .normal)
  | .letVar .numbers .emptyList => ({ env with numbers := [] }, .normal)
  | .letVar .ipv4Result (.runIPv4NumberParser .part) =>
      ({ env with ipv4Result := parseIPv4Number (String.ofList env.part) }, .normal)
  | .letVar .ipv4 (.lastItem .numbers) => ({ env with ipv4 := env.numbers.getLast?.getD 0 }, .normal)
  | .letVar .counter (.natLit k) => ({ env with counter := k }, .normal)
  | .letVar .address .zeroIPv6Address => ({ env with address := List.replicate 8 0 }, .normal)
  | .letVar .pieceIndex (.natLit k) => ({ env with pieceIndex := k }, .normal)
  | .letVar .compress .nullLit => ({ env with compress := none }, .normal)
  | .letVar .pointer .pointerForInput => ({ env with pointer := 0 }, .normal)
  | .letVar .value (.natLit k) => ({ env with value := k }, .normal)
  | .letVar .length (.natLit k) => ({ env with length := k }, .normal)
  | .letVar .numbersSeen (.natLit k) => ({ env with numbersSeen := k }, .normal)
  | .letVar .ipv4Piece .nullLit => ({ env with ipv4Piece := none }, .normal)
  | .letVar .number .cDecimalVal =>
      let ch := env.cs[env.pointer]?.getD '0'
      ({ env with number := decDigitVal ch }, .normal)
  | .letVar .swaps (.subVars .pieceIndex .compress) =>
      ({ env with swaps := env.pieceIndex - env.compress.getD 0 }, .normal)
  | .setVar .compress (.var .pieceIndex) => ({ env with compress := some env.pieceIndex }, .normal)
  | .setVar .value (.hexAdd .value) =>
      let ch := env.cs[env.pointer]?.getD '0'
      ({ env with value := env.value * 16 + hexDigitVal ch }, .normal)
  | .setVar .ipv4Piece (.var .number) => ({ env with ipv4Piece := some env.number }, .normal)
  | .setVar .ipv4Piece (.decAdd .ipv4Piece .number) =>
      ({ env with ipv4Piece := some (env.ipv4Piece.getD 0 * 10 + env.number) }, .normal)
  | .setVar .pieceIndex (.natLit k) => ({ env with pieceIndex := k }, .normal)
  | .appendList .numbers (.tupleElem .ipv4Result 0) =>
      ({ env with numbers := env.numbers ++ [(env.ipv4Result.map (·.1)).getD 0] }, .normal)
  | .removeLastItem .parts => ({ env with parts := env.parts.dropLast }, .normal)
  | .removeLastItem .numbers => ({ env with numbers := env.numbers.dropLast }, .normal)
  | .incrVar .counter d => ({ env with counter := env.counter + d }, .normal)
  | .incrVar .pointer d => ({ env with pointer := env.pointer + d }, .normal)
  | .incrVar .pieceIndex d => ({ env with pieceIndex := env.pieceIndex + d }, .normal)
  | .incrVar .length d => ({ env with length := env.length + d }, .normal)
  | .incrVar .numbersSeen d => ({ env with numbersSeen := env.numbersSeen + d }, .normal)
  | .decrVarByVar .pointer dVar => ({ env with pointer := env.pointer - getHostNat env dVar }, .normal)
  | .decrBothBy1 .pieceIndex .swaps =>
      ({ env with pieceIndex := env.pieceIndex - 1, swaps := env.swaps - 1 }, .normal)
  | .setAddressPiece .pieceIndex .ipv4Piece =>
      let curVal := (env.address[env.pieceIndex]?.getD 0).toNat
      let addr' := env.address.set env.pieceIndex (UInt16.ofNat (curVal * 0x100 + env.ipv4Piece.getD 0))
      ({ env with address := addr' }, .normal)
  | .setAddressPiece .pieceIndex .value =>
      ({ env with address := env.address.set env.pieceIndex (UInt16.ofNat env.value) }, .normal)
  | .swapAddressWithCompressed =>
      let j := env.compress.getD 0 + env.swaps - 1
      let ai := env.address[env.pieceIndex]?.getD 0
      let aj := env.address[j]?.getD 0
      let addr1 := env.address.set env.pieceIndex aj
      let addr2 := addr1.set j ai
      ({ env with address := addr2 }, .normal)
  | .incrIPv4By (.ipv4AddTerm .n .counter) =>
      ({ env with ipv4 := env.ipv4 + env.n * pow256 (3 - env.counter) }, .normal)
  | _ => (env, .normal)

mutual
  def execGeneralStmts : List HostStmt → HostEnv → HostEnv × HostSig
    | [], env => (env, .normal)
    | s :: ss, env =>
        let (env', sig) := execGeneralStmt s env
        match sig with
        | .normal => execGeneralStmts ss env'
        | _ => (env', sig)
  termination_by stmts _ => (sizeOf stmts, 0)
  decreasing_by
    · apply Prod.Lex.left; simp_wf; omega
    · apply Prod.Lex.left; simp_wf; omega

  def execGeneralStmt : HostStmt → HostEnv → HostEnv × HostSig
    | .ifThen cond body, env =>
        if evalHostCond parseIPv4NumberList endsInNumber env cond then
          execGeneralStmts body env
        else (env, .normal)
    | .ifElseChain brs, env => execGeneralIfElse brs env
    | .forEach .part .parts body, env => execForParts body env.parts env
    | .forEach .n .numbers body, env => execForNums body env.numbers env
    | .whileLoop kind cond body, env => execWhileBound kind cond body env (loopMetric kind env)
    | s, env => execSingleLoopStep env s
  termination_by s env =>
    (sizeOf s,
      match s with
      | .forEach .part .parts _ => env.parts.length + 1
      | .forEach .n .numbers _ => env.numbers.length + 1
      | .whileLoop kind _ _ => loopMetric kind env + 2
      | _ => 0)
  decreasing_by
    all_goals
      (apply Prod.Lex.left; simp_wf; try omega)

  def execGeneralIfElse : List (Option HostCond × List HostStmt) → HostEnv → HostEnv × HostSig
    | [], env => (env, .normal)
    | (none, body) :: _, env => execGeneralStmts body env
    | (some cond, body) :: more, env =>
        if evalHostCond parseIPv4NumberList endsInNumber env cond then
          execGeneralStmts body env
        else execGeneralIfElse more env
  termination_by brs _ => (sizeOf brs, 0)
  decreasing_by
    all_goals
      (apply Prod.Lex.left; simp_wf; try omega)

  def execForParts (body : List HostStmt) : List (List Char) → HostEnv → HostEnv × HostSig
    | [], env => (env, .normal)
    | p :: ps, env =>
        let (env', sig) := execGeneralStmts body { env with part := p }
        match sig with
        | .normal | .cont => execForParts body ps env'
        | .brk => (env', .normal)
        | _ => (env', sig)
  termination_by ps _ => (sizeOf body, ps.length + 1)
  decreasing_by
    · apply Prod.Lex.right; omega
    · apply Prod.Lex.right; simp_wf

  def execForNums (body : List HostStmt) : List Nat → HostEnv → HostEnv × HostSig
    | [], env => (env, .normal)
    | x :: xs, env =>
        let (env', sig) := execGeneralStmts body { env with n := x }
        match sig with
        | .normal | .cont => execForNums body xs env'
        | .brk => (env', .normal)
        | _ => (env', sig)
  termination_by xs _ => (sizeOf body, xs.length + 1)
  decreasing_by
    · apply Prod.Lex.right; omega
    · apply Prod.Lex.right; simp_wf

  def execWhileBound (kind : HostLoopKind) (cond : HostCond) (body : List HostStmt)
      (env : HostEnv) (rem : Nat) : HostEnv × HostSig :=
    if evalHostCond parseIPv4NumberList endsInNumber env cond then
      let (env', sig) := execGeneralStmts body env
      match sig with
      | .normal | .cont =>
          let nextRem := loopMetric kind env'
          if _hlt : nextRem < rem then
            execWhileBound kind cond body env' nextRem
          else
            (env', .fail)
      | .brk => (env', .normal)
      | _ => (env', sig)
    else (env, .normal)
  termination_by (sizeOf body, rem + 1)
  decreasing_by
    · apply Prod.Lex.right; omega
    · apply Prod.Lex.right; omega
end

/-- Execute `ipv4ParserSpec`. -/
def ipv4Parser (inp : String) : ParseOutcome UInt32 :=
  let (env', sig) := execGeneralStmts ipv4ParserSpec.steps { input := inp }
  match sig with
  | .ret (.ipv4 a) => ⟨some a, env'.errors⟩
  | _ => ⟨none, env'.errors⟩

/-- Execute `ipv6ParserSpec`. -/
def ipv6Parser (inp : String) : ParseOutcome (List UInt16) :=
  let (env', sig) := execGeneralStmts ipv6ParserSpec.steps { input := inp, cs := inp.toList }
  match sig with
  | .ret (.ipv6 ps) => ⟨some ps, env'.errors⟩
  | _ => ⟨none, env'.errors⟩

def hostSubDispatch : HostSubCall → String → ParseOutcome Host
  | .opaqueHost, inp => opaqueHostParser inp
  | .ipv6, inp =>
      let r := ipv6Parser inp
      ⟨r.value.map .ipv6, r.errors⟩
  | .ipv4, inp =>
      let r := ipv4Parser inp
      ⟨r.value.map .ipv4, r.errors⟩

/-- Execute `hostParserSpec checkBomInInput`. -/
def hostParser (checkBomInInput : Bool) (uts : UTS46) (inp : String) (isOpaque : Bool) :
    ParseOutcome Host :=
  let (env', sig) := execLoopFreeStmts parseIPv4NumberList endsInNumber hostSubDispatch domainParser
    (hostParserSpec checkBomInInput).steps { uts := some uts, input := inp, isOpaque := isOpaque }
  match sig with
  | .ret (.host h) => ⟨some h, env'.errors⟩
  | _ => ⟨none, env'.errors⟩

/-- Unmodified `url/url.bs` host parser (`url/url.bs` line 1140 checking `domain`). -/
def hostParser_unmodified := hostParser false

/-- Patched `url/url.bs` host parser checking `input` instead of `domain`. -/
def hostParser_patched := hostParser true

end URL
