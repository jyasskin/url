import URL.Spec.UTS46

/-!
# Single-Source-of-Truth Specification for `#host-writing`

Defines:
1. Inspectable grammar AST `HostGrammarSpec` for every nonterminal and predicate in `#host-writing`
   (`url/url.bs` lines 1024–1102), rendered mechanically to uniform Bikeshed prose by `GenProse.lean`.
2. Direct AST-interpreted acceptance predicate `MatchesHostRule` (`AcceptsHostSpec`, `AcceptsOpaqueHostSpec`).
3. Structured `Type`-valued derivation trees (`ValidIPv4Derivation`, `ValidIPv6Derivation`,
   `ValidHostDerivation`, `ValidOpaqueHostDerivation`) and their evaluation semantics (`evalHostGrammar`,
   `evalOpaqueHostGrammar`), proved equivalent to `MatchesHostRule` in `URL/Proofs/HostBridge.lean`.
-/

namespace URL

/-! ## Inspectable `#host-writing` Grammar DSL & AST -/

inductive HostNonterminal where
  | validHost
  | validDomain
  | validDomainString
  | validIPv4
  | validIPv6
  | validIPv6PiecesAndIPv4
  | validIPv6Pieces
  | validIPv6Piece
  | validOpaqueHost
  deriving DecidableEq, Repr, Inhabited

def HostNonterminal.toSpecName : HostNonterminal → String
  | .validHost => "valid host string"
  | .validDomain => "valid domain"
  | .validDomainString => "valid domain string"
  | .validIPv4 => "valid IPv4-address string"
  | .validIPv6 => "valid IPv6-address string"
  | .validIPv6PiecesAndIPv4 => "valid IPv6-pieces-and-IPv4 string"
  | .validIPv6Pieces => "valid IPv6-pieces string"
  | .validIPv6Piece => "valid IPv6-piece string"
  | .validOpaqueHost => "valid opaque-host string"

def HostNonterminal.rank : HostNonterminal → Nat
  | .validIPv6Piece => 0
  | .validIPv6Pieces => 1
  | .validIPv4 => 1
  | .validIPv6PiecesAndIPv4 => 2
  | .validIPv6 => 3
  | .validDomain => 3
  | .validDomainString => 4
  | .validHost => 5
  | .validOpaqueHost => 5

inductive HostDigitKind where
  | decimal
  | hex
  deriving DecidableEq, Repr

inductive HostGrammarExpr where
  | ref (nt : HostNonterminal)
  | seq (items : List HostGrammarExpr)
  | alt (options : List HostGrammarExpr)
  | charLit (c : Char)
  | strLit (s : String)
  | sepByExact (item : HostNonterminal) (count : Nat) (sep : Char)
  | sepByAtLeast (item : HostNonterminal) (minCount : Nat) (sep : Char)
  | shortestNum (radixKind : HostDigitKind) (minVal maxVal : Nat)
  | effectiveLenEq (item : HostNonterminal) (targetLen : Nat)
  | compressedIPv6 (prefixPieces : HostNonterminal) (tailOptions : List HostNonterminal) (maxSum : Nat)
  | urlUnitsAtLeastExclForbiddenHost (minUnits : Nat)
  | domainAlgoPred (strict : Bool)
  deriving Repr

structure HostRuleSpec where
  nt : HostNonterminal
  isExport : Bool := false
  oldids : Option String := none
  rhs : HostGrammarExpr
  deriving Repr

/-- Inspectable single source of truth for `#host-writing` (`url/url.bs` lines 1024–1102). -/
def hostGrammarRule : HostNonterminal → HostRuleSpec
  | .validHost =>
      { nt := .validHost
      , isExport := true
      , oldids := some "syntax-host"
      , rhs := .alt
          [ .ref .validDomainString
          , .ref .validIPv4
          , .seq [.charLit '[', .ref .validIPv6, .charLit ']'] ] }
  | .validDomain =>
      { nt := .validDomain
      , rhs := .domainAlgoPred true }
  | .validDomainString =>
      { nt := .validDomainString
      , isExport := true
      , oldids := some "syntax-host-domain"
      , rhs := .ref .validDomain }
  | .validIPv4 =>
      { nt := .validIPv4
      , isExport := true
      , oldids := some "syntax-host-ipv4"
      , rhs := .sepByExact .validIPv4 4 '.' } -- 4 shortest decimal octets 0..255
  | .validIPv6 =>
      { nt := .validIPv6
      , isExport := true
      , oldids := some "syntax-host-ipv6"
      , rhs := .alt
          [ .effectiveLenEq .validIPv6Pieces 8
          , .effectiveLenEq .validIPv6PiecesAndIPv4 8
          , .compressedIPv6 .validIPv6Pieces [.validIPv6Pieces, .validIPv6PiecesAndIPv4] 7 ] }
  | .validIPv6PiecesAndIPv4 =>
      { nt := .validIPv6PiecesAndIPv4
      , rhs := .alt
          [ .seq [.ref .validIPv6Pieces, .charLit ':', .ref .validIPv4]
          , .ref .validIPv4 ] }
  | .validIPv6Pieces =>
      { nt := .validIPv6Pieces
      , rhs := .sepByAtLeast .validIPv6Piece 1 ':' }
  | .validIPv6Piece =>
      { nt := .validIPv6Piece
      , rhs := .shortestNum .hex 0 0xFFFF }
  | .validOpaqueHost =>
      { nt := .validOpaqueHost
      , isExport := true
      , rhs := .alt
          [ .urlUnitsAtLeastExclForbiddenHost 1
          , .seq [.charLit '[', .ref .validIPv6, .charLit ']'] ] }

/-- Effective piece length parameters (`url/url.bs` lines 1077–1080). -/
structure EffectivePieceLengthSpec where
  piecesMultiplier : Nat := 1
  ipv4PieceContribution : Nat := 2
  deriving DecidableEq, Repr

def effectivePieceLengthSpec : EffectivePieceLengthSpec := {}

def allHostRulesOrdered : List HostNonterminal :=
  [ .validHost
  , .validDomain
  , .validDomainString
  , .validIPv4
  , .validIPv6
  , .validIPv6PiecesAndIPv4
  , .validIPv6Pieces
  , .validIPv6Piece
  , .validOpaqueHost ]

/-! ## Direct AST Semantics of `#host-writing` -/

def isShortestDecimalInRange (maxVal : Nat) (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all isASCIIDigit && (cs.length == 1 || cs.head? != some '0') &&
    parseDecNatList cs ≤ maxVal

def isShortestHexInRange (maxVal : Nat) (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all isASCIIHexDigit && (cs.length == 1 || cs.head? != some '0') &&
    parseHexNatList cs ≤ maxVal

def isValidIPv6PieceList (cs : List Char) : Bool :=
  isShortestHexInRange 0xFFFF cs

def effectivePieceLengthOfPieces (cs : List Char) : Option Nat :=
  let segs := splitOnChar ':' cs
  if segs.length ≥ 1 && segs.all isValidIPv6PieceList then some segs.length else none

def effectivePieceLengthOfPiecesAndIPv4 (cs : List Char) : Option Nat :=
  match splitLastChar (· == ':') cs with
  | none =>
      if isValidIPv4String (String.ofList cs) then some effectivePieceLengthSpec.ipv4PieceContribution
      else none
  | some (pre, _, post) =>
      if isValidIPv4String (String.ofList post) then
        (effectivePieceLengthOfPieces pre).map (· + effectivePieceLengthSpec.ipv4PieceContribution)
      else
        none

def endsInNumberHostSpec (inp : String) : Bool :=
  if inp.isEmpty then false
  else
    let parts := splitOnChar '.' inp.toList
    let parts' := if parts.getLast? == some [] then parts.dropLast else parts
    match parts'.getLast? with
    | none => false
    | some last =>
        if !last.isEmpty && last.all isASCIIDigit then true
        else
          match last with
          | [] => false
          | '0' :: 'x' :: rest | '0' :: 'X' :: rest => rest.all isASCIIHexDigit
          | '0' :: d :: rest => (d :: rest).all (fun c => '0' ≤ c && c ≤ '7')
          | _ => last.all isASCIIDigit

/-- Direct `Prop`-level acceptance predicate evaluated strictly from `hostGrammarRule`. -/
def matchesHostExprAt (uts : UTS46) (curRank : Nat) (s : String) : HostGrammarExpr → Prop
  | .ref nt =>
      if _h : nt.rank < curRank then matchesHostExprAt uts nt.rank s (hostGrammarRule nt).rhs
      else False
  | .seq [] => s = ""
  | .seq [e] => matchesHostExprAt uts curRank s e
  | .seq (e :: es) =>
      ∃ s1 s2, s = s1 ++ s2 ∧ matchesHostExprAt uts curRank s1 e ∧
        matchesHostExprAt uts curRank s2 (.seq es)
  | .alt opts => ∃ e, ∃ (_ : e ∈ opts), matchesHostExprAt uts curRank s e
  | .charLit c => s = String.singleton c
  | .strLit lit => s = lit
  | .sepByExact _ count sep =>
      let parts := splitOnChar sep s.toList
      parts.length = count ∧ ∀ p ∈ parts, isShortestDecimalInRange 255 p = true
  | .sepByAtLeast item minCount sep =>
      let parts := splitOnChar sep s.toList
      parts.length ≥ minCount ∧
        ∀ p ∈ parts,
          if _h : item.rank < curRank then
            matchesHostExprAt uts item.rank (String.ofList p) (hostGrammarRule item).rhs
          else False
  | .shortestNum .decimal _ maxVal => isShortestDecimalInRange maxVal s.toList = true
  | .shortestNum .hex _ maxVal => isShortestHexInRange maxVal s.toList = true
  | .effectiveLenEq .validIPv6Pieces targetLen =>
      effectivePieceLengthOfPieces s.toList = some targetLen
  | .effectiveLenEq .validIPv6PiecesAndIPv4 targetLen =>
      effectivePieceLengthOfPiecesAndIPv4 s.toList = some targetLen
  | .effectiveLenEq nt targetLen =>
      (if _h : nt.rank < curRank then
        matchesHostExprAt uts nt.rank s (hostGrammarRule nt).rhs
       else False) ∧ s.length = targetLen
  | .compressedIPv6 preNt tailOpts maxSum =>
      ∃ preStr tailStr,
        s = preStr ++ "::" ++ tailStr ∧
        (preStr = "" ∨
          (if _h : preNt.rank < curRank then
            matchesHostExprAt uts preNt.rank preStr (hostGrammarRule preNt).rhs
           else False)) ∧
        (tailStr = "" ∨ ∃ t, ∃ (_ : t ∈ tailOpts),
          if _h : t.rank < curRank then
            matchesHostExprAt uts t.rank tailStr (hostGrammarRule t).rhs
          else False) ∧
        (let preLen := if preStr = "" then 0 else (splitOnChar ':' preStr.toList).length
         let tailLen :=
           if tailStr = "" then 0
           else match effectivePieceLengthOfPieces tailStr.toList with
             | some k => k
             | none => (effectivePieceLengthOfPiecesAndIPv4 tailStr.toList).getD 0
         preLen + tailLen ≤ maxSum)
  | .urlUnitsAtLeastExclForbiddenHost minUnits =>
      ∃ us : List URLUnit, us.length ≥ minUnits ∧
        (∀ u ∈ us, u.valid isForbiddenHostCP = true) ∧
        renderURLUnits us = s
  | .domainAlgoPred beStrict =>
      ∃ ascii, uts.toASCII s beStrict = some ascii ∧ endsInNumberHostSpec ascii = false
termination_by e => (curRank, sizeOf e)
decreasing_by
  all_goals
    try (apply Prod.Lex.left; assumption)
  all_goals
    apply Prod.Lex.right
    simp_wf
    try omega
  · have : sizeOf e < sizeOf opts := List.sizeOf_lt_of_mem (by assumption)
    omega

def matchesHostNt (uts : UTS46) (nt : HostNonterminal) (s : String) : Prop :=
  matchesHostExprAt uts nt.rank s (hostGrammarRule nt).rhs

/-- Top-level host acceptance predicate defined directly by `hostGrammarRule .validHost`. -/
def AcceptsHostSpec (uts : UTS46) (s : String) : Prop :=
  matchesHostNt uts .validHost s

/-- Top-level opaque-host acceptance predicate defined directly by `hostGrammarRule .validOpaqueHost`. -/
def AcceptsOpaqueHostSpec (uts : UTS46) (s : String) : Prop :=
  matchesHostNt uts .validOpaqueHost s

/-! ## Structured Derivation Trees & Compositional Evaluation (`url/url.bs` lines 1024–1095) -/

/-- A single `valid IPv4` decimal octet (`0..255`, shortest possible string). -/
structure ValidIPv4Part where
  chars : List Char
  valid : isValidIPv4PartList chars = true
  deriving DecidableEq, Repr

def ValidIPv4Part.val (p : ValidIPv4Part) : Nat :=
  parseDecNatList p.chars

/-- A `valid IPv4-address string` (`url/url.bs` lines 1055–1057): 4 valid octets separated by `.`. -/
structure ValidIPv4Derivation where
  p1 : ValidIPv4Part
  p2 : ValidIPv4Part
  p3 : ValidIPv4Part
  p4 : ValidIPv4Part
  deriving DecidableEq, Repr

def ValidIPv4Derivation.renderList (d : ValidIPv4Derivation) : List Char :=
  List.intercalate ['.'] [d.p1.chars, d.p2.chars, d.p3.chars, d.p4.chars]

def ValidIPv4Derivation.render (d : ValidIPv4Derivation) : String :=
  String.ofList d.renderList

def ValidIPv4Derivation.eval (d : ValidIPv4Derivation) : UInt32 :=
  UInt32.ofNat (d.p1.val * 16777216 + d.p2.val * 65536 + d.p3.val * 256 + d.p4.val)

def ValidIPv4Derivation.highPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p1.val * 256 + d.p2.val)

def ValidIPv4Derivation.lowPiece (d : ValidIPv4Derivation) : UInt16 :=
  UInt16.ofNat (d.p3.val * 256 + d.p4.val)

/-- A `valid IPv6-piece string` (`url/url.bs` lines 1078–1079). -/
structure ValidIPv6Piece where
  chars : List Char
  valid : isValidIPv6PieceList chars = true
  deriving DecidableEq, Repr

def ValidIPv6Piece.val (p : ValidIPv6Piece) : UInt16 :=
  UInt16.ofNat (parseHexNatList p.chars)

/-- A `valid IPv6-pieces string` (`url/url.bs` lines 1075–1076): 1 or more pieces separated by `:`. -/
structure ValidIPv6PiecesDerivation where
  pieces : List ValidIPv6Piece
  nonEmpty : pieces ≠ []
  deriving DecidableEq, Repr

def ValidIPv6PiecesDerivation.effLen (d : ValidIPv6PiecesDerivation) : Nat :=
  d.pieces.length

def ValidIPv6PiecesDerivation.vals (d : ValidIPv6PiecesDerivation) : List UInt16 :=
  d.pieces.map (·.val)

def ValidIPv6PiecesDerivation.renderList (d : ValidIPv6PiecesDerivation) : List Char :=
  List.intercalate [':'] (d.pieces.map (·.chars))

/-- A `valid IPv6-pieces-and-IPv4 string` (`url/url.bs` lines 1071–1073). -/
inductive ValidIPv6PiecesAndIPv4Derivation where
  | piecesAndIPv4 (prefixPieces : ValidIPv6PiecesDerivation) (ipv4 : ValidIPv4Derivation)
  | ipv4Only (ipv4 : ValidIPv4Derivation)
  deriving DecidableEq, Repr

def ValidIPv6PiecesAndIPv4Derivation.effLen : ValidIPv6PiecesAndIPv4Derivation → Nat
  | .piecesAndIPv4 pre _ => pre.effLen + 2
  | .ipv4Only _ => 2

def ValidIPv6PiecesAndIPv4Derivation.vals : ValidIPv6PiecesAndIPv4Derivation → List UInt16
  | .piecesAndIPv4 pre v4 => pre.vals ++ [v4.highPiece, v4.lowPiece]
  | .ipv4Only v4 => [v4.highPiece, v4.lowPiece]

def ValidIPv6PiecesAndIPv4Derivation.renderList : ValidIPv6PiecesAndIPv4Derivation → List Char
  | .piecesAndIPv4 pre v4 => pre.renderList ++ ':' :: v4.renderList
  | .ipv4Only v4 => v4.renderList

/-- Optional suffix following `::` in `valid IPv6-address string` (`url/url.bs` lines 1065–1068). -/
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

/-- A `valid IPv6-address string` (`url/url.bs` lines 1059–1069). -/
inductive ValidIPv6Derivation where
  | fullPieces (pieces : ValidIPv6PiecesDerivation) (len8 : pieces.effLen = 8)
  | fullPiecesAndIPv4 (pv4 : ValidIPv6PiecesAndIPv4Derivation) (len8 : pv4.effLen = 8)
  | compressed (pre : Option ValidIPv6PiecesDerivation) (post : IPv6CompressedTail)
      (lenLe7 : (pre.map (·.effLen) |>.getD 0) + post.effLen ≤ 7)
  deriving DecidableEq, Repr

def ValidIPv6Derivation.renderList : ValidIPv6Derivation → List Char
  | .fullPieces ps _ => ps.renderList
  | .fullPiecesAndIPv4 pv4 _ => pv4.renderList
  | .compressed pre post _ =>
      (pre.map (·.renderList) |>.getD []) ++ [':', ':'] ++ post.renderList

def ValidIPv6Derivation.render (d : ValidIPv6Derivation) : String :=
  String.ofList d.renderList

def ValidIPv6Derivation.eval : ValidIPv6Derivation → List UInt16
  | .fullPieces ps _ => ps.vals
  | .fullPiecesAndIPv4 pv4 _ => pv4.vals
  | .compressed pre post _ =>
      let preVals := pre.map (·.vals) |>.getD []
      let preLen := pre.map (·.effLen) |>.getD 0
      preVals ++ List.replicate (8 - preLen - post.effLen) 0 ++ post.vals

/-- A `valid domain string` (`url/url.bs` lines 1034–1053). -/
structure ValidDomainDerivation (uts : UTS46) where
  raw : String
  ascii : String
  strictValid : uts.toASCII raw true = some ascii
  noEndsInNumber : endsInNumberHostSpec ascii = false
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
  | .ipv6 v6 => "[" ++ v6.render ++ "]"

def evalHostGrammar {uts : UTS46} : ValidHostDerivation uts → Host
  | .domain d => .domain d.ascii
  | .ipv4 v4 => .ipv4 v4.eval
  | .ipv6 v6 => .ipv6 v6.eval

/-- A `valid opaque-host string` (`url/url.bs` lines 1090–1095). -/
inductive ValidOpaqueHostDerivation where
  | units (us : List URLUnit) (nonEmpty : us ≠ [])
      (allValid : ∀ u ∈ us, u.valid isForbiddenHostCP = true)
  | ipv6 (v6 : ValidIPv6Derivation)
  deriving DecidableEq, Repr

def renderOpaqueHost : ValidOpaqueHostDerivation → String
  | .units us _ _ => renderURLUnits us
  | .ipv6 v6 => "[" ++ v6.render ++ "]"

def evalOpaqueHostGrammar : ValidOpaqueHostDerivation → Host
  | .units us _ _ => .opaque (utf8PercentEncodeString (renderURLUnits us) inC0EncodeSet)
  | .ipv6 v6 => .ipv6 v6.eval

end URL
