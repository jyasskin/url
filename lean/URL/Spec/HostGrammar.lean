import URL.Spec.HostParser

/-!
Single Source of Truth for `#host-writing` (`url/url.bs` lines 1024–1095).

Defines both:
1. `hostGrammarSpec` / `hostWritingRules` (the inspectable grammar AST rendered to Bikeshed
   prose by `GenProse.lean` AND denoted as `HostSpecTree` / checked in `URL/Proofs/HostEquiv.lean`),
2. Component-aligned algebraic derivation types (`ValidHostDerivation`, `ValidOpaqueHostDerivation`)
   whose constants and constraints read directly from `hostGrammarSpec`.
-/

namespace URL

/-! ## Single-Source `#host-writing` Parameters & Grammar AST -/

structure HostGrammarSpec where
  ipv4OctetCount : Nat := 4
  ipv4OctetMax : Nat := 255
  ipv4Sep : Char := '.'
  ipv6FullPieces : Nat := 8
  ipv6CompressedMaxSum : Nat := 7
  ipv6IPv4EffectiveLen : Nat := 2
  ipv6PieceMaxHexLen : Nat := 4
  ipv6PieceMaxVal : Nat := 0xFFFF
  ipv6Sep : Char := ':'
  ipv6CompressMarker : String := "::"
  ipv6OpenChar : Char := '['
  ipv6CloseChar : Char := ']'
  domainStrict : Bool := true
  domainForbidEndsInNumber : Bool := true
  opaqueMinUnits : Nat := 1
  opaqueAllowIPv6 : Bool := true
  deriving Repr

abbrev hostGrammarSpec : HostGrammarSpec := {}

/-- Nonterminals in `#host-writing` (`url/url.bs` lines 1026–1091). -/
inductive HostNT where
  | validHostString
  | validDomain
  | validDomainString
  | validIPv4AddressString
  | validIPv6AddressString
  | validIPv6PiecesAndIPv4String
  | validIPv6PiecesString
  | validIPv6PieceString
  | validOpaqueHostString
  deriving DecidableEq, Repr

/-- Inspectable grammar expression AST for `#host-writing`. -/
inductive HostGExpr where
  | nt (target : HostNT)
  | charLit (c : Char) (desc : String)
  | lit (s : String)
  | seq (items : List HostGExpr)
  | alt (alts : List HostGExpr)
  | opt (inner : HostGExpr)
  | ipv4Octets (count maxVal : Nat) (sep : Char)
  | ipv6PiecesWithLen (len : Nat)
  | ipv6PiecesAndIPv4WithLen (len : Nat)
  | ipv6PieceHex (maxLen maxVal : Nat)
  | ipv6Compressed (pre : HostNT) (marker : String) (postAlts : List HostNT) (maxSum : Nat)
  | sepBy1 (item : HostNT) (sep : Char)
  | urlUnitsExcludingForbiddenHost (minCount : Nat)
  | validDomainSteps (beStrict : Bool) (forbidEndsInNum : Bool)
  deriving Repr

/-- Declarative definition of one `#host-writing` rule. -/
structure HostRuleDef where
  nt : HostNT
  dfnAttrs : String
  dfnText : String
  verb : String -- "must be" vs "is"
  briefList : Bool := false
  rhs : HostGExpr
  deriving Repr

/-- All `#host-writing` grammar rules (`url/url.bs` lines 1026–1091) driven by `hostGrammarSpec`. -/
def hostWritingRules : List HostRuleDef :=
  [ { nt := .validHostString
      dfnAttrs := "export oldids=syntax-host"
      dfnText := "valid host string"
      verb := "must be"
      rhs := .alt
        [ .nt .validDomainString
        , .nt .validIPv4AddressString
        , .seq
            [ .charLit hostGrammarSpec.ipv6OpenChar "U+005B ([)"
            , .nt .validIPv6AddressString
            , .charLit hostGrammarSpec.ipv6CloseChar "U+005D (])" ] ] }
  , { nt := .validDomain
      dfnAttrs := ""
      dfnText := "valid domain"
      verb := "steps"
      rhs := .validDomainSteps hostGrammarSpec.domainStrict hostGrammarSpec.domainForbidEndsInNumber }
  , { nt := .validDomainString
      dfnAttrs := "export oldids=syntax-host-domain"
      dfnText := "valid domain string"
      verb := "must be a string that is"
      rhs := .nt .validDomain }
  , { nt := .validIPv4AddressString
      dfnAttrs := "export oldids=syntax-host-ipv4"
      dfnText := "valid IPv4-address string"
      verb := "must be"
      rhs := .ipv4Octets hostGrammarSpec.ipv4OctetCount hostGrammarSpec.ipv4OctetMax hostGrammarSpec.ipv4Sep }
  , { nt := .validIPv6AddressString
      dfnAttrs := "export oldids=syntax-host-ipv6"
      dfnText := "valid IPv6-address string"
      verb := "must be one of the following:"
      briefList := true
      rhs := .alt
        [ .ipv6PiecesWithLen hostGrammarSpec.ipv6FullPieces
        , .ipv6PiecesAndIPv4WithLen hostGrammarSpec.ipv6FullPieces
        , .ipv6Compressed .validIPv6PiecesString hostGrammarSpec.ipv6CompressMarker
            [.validIPv6PiecesString, .validIPv6PiecesAndIPv4String]
            hostGrammarSpec.ipv6CompressedMaxSum ] }
  , { nt := .validIPv6PiecesAndIPv4String
      dfnAttrs := ""
      dfnText := "valid IPv6-pieces-and-IPv4 string"
      verb := "is"
      rhs := .alt
        [ .seq
            [ .nt .validIPv6PiecesString
            , .charLit hostGrammarSpec.ipv6Sep "U+003A (:)"
            , .nt .validIPv4AddressString ]
        , .nt .validIPv4AddressString ] }
  , { nt := .validIPv6PiecesString
      dfnAttrs := ""
      dfnText := "valid IPv6-pieces string"
      verb := "is"
      rhs := .sepBy1 .validIPv6PieceString hostGrammarSpec.ipv6Sep }
  , { nt := .validIPv6PieceString
      dfnAttrs := ""
      dfnText := "valid IPv6-piece string"
      verb := "is"
      rhs := .ipv6PieceHex hostGrammarSpec.ipv6PieceMaxHexLen hostGrammarSpec.ipv6PieceMaxVal }
  , { nt := .validOpaqueHostString
      dfnAttrs := "export"
      dfnText := "valid opaque-host string"
      verb := "must be one of the following:"
      briefList := true
      rhs := .alt
        ([ .urlUnitsExcludingForbiddenHost hostGrammarSpec.opaqueMinUnits ] ++
         if hostGrammarSpec.opaqueAllowIPv6 then
           [ .seq
               [ .charLit hostGrammarSpec.ipv6OpenChar "U+005B ([)"
               , .nt .validIPv6AddressString
               , .charLit hostGrammarSpec.ipv6CloseChar "U+005D (])" ] ]
         else []) }
  ]

/-! ## Component-Aligned Algebraic Derivation Types (`#host-writing`) -/

/-- A single `valid IPv4` decimal octet (`0..255`, shortest possible string). -/
structure ValidIPv4Part where
  chars : List Char
  valid : isValidIPv4PartList chars = true
  deriving DecidableEq, Repr

def ValidIPv4Part.val (p : ValidIPv4Part) : Nat :=
  parseDecNatList p.chars

/-- A `valid IPv4-address string` (`url/url.bs` lines 1051–1053): 4 valid octets separated by `.`. -/
structure ValidIPv4Derivation where
  p1 : ValidIPv4Part
  p2 : ValidIPv4Part
  p3 : ValidIPv4Part
  p4 : ValidIPv4Part
  deriving DecidableEq, Repr

def ValidIPv4Derivation.renderList (d : ValidIPv4Derivation) : List Char :=
  List.intercalate [hostGrammarSpec.ipv4Sep] [d.p1.chars, d.p2.chars, d.p3.chars, d.p4.chars]

def ValidIPv4Derivation.render (d : ValidIPv4Derivation) : String :=
  String.ofList d.renderList

def ValidIPv4Derivation.eval (d : ValidIPv4Derivation) : UInt32 :=
  UInt32.ofNat (d.p1.val * 16777216 + d.p2.val * 65536 + d.p3.val * 256 + d.p4.val)

def ValidIPv4Derivation.highPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p1.val * 256 + d.p2.val)

def ValidIPv4Derivation.lowPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p3.val * 256 + d.p4.val)

/-- Validity predicate for a `valid IPv6-piece string` (`url/url.bs` lines 1074–1075). -/
def isValidIPv6PieceList (cs : List Char) : Bool :=
  !cs.isEmpty && cs.length ≤ hostGrammarSpec.ipv6PieceMaxHexLen &&
    cs.all isASCIIHexDigit && (cs.length == 1 || cs.head? != some '0')

/-- A `valid IPv6-piece string` (`url/url.bs` lines 1074–1075). -/
structure ValidIPv6Piece where
  chars : List Char
  valid : isValidIPv6PieceList chars = true
  deriving DecidableEq, Repr

def ValidIPv6Piece.val (p : ValidIPv6Piece) : UInt16 :=
  UInt16.ofNat (parseHexNatList p.chars)

/-- A `valid IPv6-pieces string` (`url/url.bs` lines 1071–1072): 1 or more pieces separated by `:`. -/
structure ValidIPv6PiecesDerivation where
  pieces : List ValidIPv6Piece
  nonEmpty : pieces ≠ []
  deriving DecidableEq, Repr

def ValidIPv6PiecesDerivation.effLen (d : ValidIPv6PiecesDerivation) : Nat :=
  d.pieces.length

def ValidIPv6PiecesDerivation.vals (d : ValidIPv6PiecesDerivation) : List UInt16 :=
  d.pieces.map (·.val)

def ValidIPv6PiecesDerivation.renderList (d : ValidIPv6PiecesDerivation) : List Char :=
  List.intercalate [hostGrammarSpec.ipv6Sep] (d.pieces.map (·.chars))

/-- A `valid IPv6-pieces-and-IPv4 string` (`url/url.bs` lines 1067–1069). -/
inductive ValidIPv6PiecesAndIPv4Derivation where
  | piecesAndIPv4 (prefixPieces : ValidIPv6PiecesDerivation) (ipv4 : ValidIPv4Derivation)
  | ipv4Only (ipv4 : ValidIPv4Derivation)
  deriving DecidableEq, Repr

def ValidIPv6PiecesAndIPv4Derivation.effLen : ValidIPv6PiecesAndIPv4Derivation → Nat
  | .piecesAndIPv4 pre _ => pre.effLen + hostGrammarSpec.ipv6IPv4EffectiveLen
  | .ipv4Only _ => hostGrammarSpec.ipv6IPv4EffectiveLen

def ValidIPv6PiecesAndIPv4Derivation.vals : ValidIPv6PiecesAndIPv4Derivation → List UInt16
  | .piecesAndIPv4 pre v4 => pre.vals ++ [v4.highPiece, v4.lowPiece]
  | .ipv4Only v4 => [v4.highPiece, v4.lowPiece]

def ValidIPv6PiecesAndIPv4Derivation.renderList : ValidIPv6PiecesAndIPv4Derivation → List Char
  | .piecesAndIPv4 pre v4 => pre.renderList ++ hostGrammarSpec.ipv6Sep :: v4.renderList
  | .ipv4Only v4 => v4.renderList

/-- Optional suffix following `::` in `valid IPv6-address string` (`url/url.bs` lines 1061–1064). -/
inductive IPv6CompressedTail where
  | none
  | pieces (ps : ValidIPv6PiecesDerivation)
  | piecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation)
  deriving DecidableEq, Repr

def IPv6CompressedTail.effLen : IPv6CompressedTail → Nat
  | .none => 0
  | .pieces ps => ps.effLen
  | .piecesAndIPv4 pv4 => pv4.effLen

def IPv6CompressedTail.vals : IPv6CompressedTail → List UInt16
  | .none => []
  | .pieces ps => ps.vals
  | .piecesAndIPv4 pv4 => pv4.vals

def IPv6CompressedTail.renderList : IPv6CompressedTail → List Char
  | .none => []
  | .pieces ps => ps.renderList
  | .piecesAndIPv4 pv4 => pv4.renderList

/-- A `valid IPv6-address string` (`url/url.bs` lines 1055–1065). -/
inductive ValidIPv6Derivation where
  | fullPieces (pieces : ValidIPv6PiecesDerivation)
      (len8 : pieces.effLen = hostGrammarSpec.ipv6FullPieces)
  | fullPiecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation)
      (len8 : pv4.effLen = hostGrammarSpec.ipv6FullPieces)
  | compressed (pre : Option ValidIPv6PiecesDerivation) (post : IPv6CompressedTail)
      (lenLe7 : (pre.map (·.effLen) |>.getD 0) + post.effLen ≤ hostGrammarSpec.ipv6CompressedMaxSum)
  deriving DecidableEq, Repr

def ValidIPv6Derivation.renderList : ValidIPv6Derivation → List Char
  | .fullPieces ps _ => ps.renderList
  | .fullPiecesAndIPv4 pv4 _ => pv4.renderList
  | .compressed pre post _ =>
      (pre.map (·.renderList) |>.getD []) ++ hostGrammarSpec.ipv6CompressMarker.toList ++ post.renderList

def ValidIPv6Derivation.render (d : ValidIPv6Derivation) : String :=
  String.ofList d.renderList

def ValidIPv6Derivation.eval : ValidIPv6Derivation → List UInt16
  | .fullPieces ps _ => ps.vals
  | .fullPiecesAndIPv4 pv4 _ => pv4.vals
  | .compressed pre post _ =>
      let preVals := pre.map (·.vals) |>.getD []
      let preLen := pre.map (·.effLen) |>.getD 0
      preVals ++ List.replicate (hostGrammarSpec.ipv6FullPieces - preLen - post.effLen) 0 ++ post.vals

/-- A `valid domain string` (`url/url.bs` lines 1030–1049). -/
structure ValidDomainDerivation (uts : UTS46) where
  raw : String
  ascii : String
  strictValid : uts.toASCII raw hostGrammarSpec.domainStrict = some ascii
  noEndsInNumber :
    (if hostGrammarSpec.domainForbidEndsInNumber then endsInNumber ascii else false) = false
  deriving DecidableEq, Repr

/-- A `valid host string` (`url/url.bs` lines 1026–1028). -/
inductive ValidHostDerivation (uts : UTS46) where
  | domain (d : ValidDomainDerivation uts)
  | ipv4 (v4 : ValidIPv4Derivation)
  | ipv6 (v6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr

def renderHost {uts : UTS46} : ValidHostDerivation uts → String
  | .domain d => d.raw
  | .ipv4 v4 => v4.render
  | .ipv6 v6 =>
      String.singleton hostGrammarSpec.ipv6OpenChar ++ v6.render ++
        String.singleton hostGrammarSpec.ipv6CloseChar

def evalHostGrammar {uts : UTS46} : ValidHostDerivation uts → Host
  | .domain d => .domain d.ascii
  | .ipv4 v4 => .ipv4 v4.eval
  | .ipv6 v6 => .ipv6 v6.eval

/-- A `valid opaque-host string` (`url/url.bs` lines 1086–1091). -/
inductive ValidOpaqueHostDerivation where
  | units (us : List URLUnit) (nonEmpty : us.length ≥ hostGrammarSpec.opaqueMinUnits)
      (allValid : ∀ u ∈ us, u.valid isForbiddenHostCP = true)
  | ipv6 (v6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr

def renderOpaqueHost : ValidOpaqueHostDerivation → String
  | .units us _ _ => renderURLUnits us
  | .ipv6 v6 =>
      String.singleton hostGrammarSpec.ipv6OpenChar ++ v6.render ++
        String.singleton hostGrammarSpec.ipv6CloseChar

def evalOpaqueHostGrammar : ValidOpaqueHostDerivation → Host
  | .units us _ _ => .opaque (utf8PercentEncodeString (renderURLUnits us) inC0EncodeSet)
  | .ipv6 v6 => .ipv6 v6.eval

/-! ## Direct Tree Denotation of `hostWritingRules` (Verifying Zero Spec/Proof Drift) -/

/-- Exact derivation tree semantics matching `hostWritingRules` AST directly. -/
inductive HostSpecTree (uts : UTS46) : HostNT → String → Type
  | hostDomain {s} (d : HostSpecTree uts .validDomainString s) :
      HostSpecTree uts .validHostString s
  | hostIPv4 {s} (d : HostSpecTree uts .validIPv4AddressString s) :
      HostSpecTree uts .validHostString s
  | hostIPv6 {inner} (d : HostSpecTree uts .validIPv6AddressString inner) :
      HostSpecTree uts .validHostString
        (String.singleton hostGrammarSpec.ipv6OpenChar ++ inner ++
          String.singleton hostGrammarSpec.ipv6CloseChar)
  | domainSteps {raw ascii}
      (hs : uts.toASCII raw hostGrammarSpec.domainStrict = some ascii)
      (hne : (if hostGrammarSpec.domainForbidEndsInNumber then endsInNumber ascii else false) = false) :
      HostSpecTree uts .validDomain raw
  | domainStr {s} (d : HostSpecTree uts .validDomain s) :
      HostSpecTree uts .validDomainString s
  | ipv4Addr (d : ValidIPv4Derivation) :
      HostSpecTree uts .validIPv4AddressString d.render
  | ipv6Piece (p : ValidIPv6Piece) :
      HostSpecTree uts .validIPv6PieceString (String.ofList p.chars)
  | ipv6Pieces (d : ValidIPv6PiecesDerivation) :
      HostSpecTree uts .validIPv6PiecesString (String.ofList d.renderList)
  | ipv6PiecesAndIPv4 (d : ValidIPv6PiecesAndIPv4Derivation) :
      HostSpecTree uts .validIPv6PiecesAndIPv4String (String.ofList d.renderList)
  | ipv6Addr (d : ValidIPv6Derivation) :
      HostSpecTree uts .validIPv6AddressString d.render
  | opaqueUnits (us : List URLUnit)
      (hlen : us.length ≥ hostGrammarSpec.opaqueMinUnits)
      (hall : ∀ u ∈ us, u.valid isForbiddenHostCP = true) :
      HostSpecTree uts .validOpaqueHostString (renderURLUnits us)
  | opaqueIPv6 {inner} (d : HostSpecTree uts .validIPv6AddressString inner) :
      HostSpecTree uts .validOpaqueHostString
        (String.singleton hostGrammarSpec.ipv6OpenChar ++ inner ++
          String.singleton hostGrammarSpec.ipv6CloseChar)

end URL
