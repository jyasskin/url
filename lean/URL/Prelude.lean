module

public import Bikeshed2Lean
public import Infra
public import Encoding
public import UTS46

/-!
# Prelude External-Spec & Non-Uniform Host Types for WHATWG URL

Contains ONLY:
1. Non-empty ASCII host wrappers (`Domain`, `OpaqueHost`) and the non-uniform `Host` sum type.
2. External-spec bridges not compiled from `url.bs`, `infra.bs`, or `encoding.bs`:
   - UTS #46 (`https://www.unicode.org/reports/tr46/`): `domainParserToASCII` backed by the
     standalone pure-Lean `UTS46` library (Unicode 18.0.0)
   - Document query encoding callback (`QueryEncoder`).

Zero WHATWG Infra primitives, WHATWG Encoding algorithms/types, `URLPath` sum types/helpers,
or URL algorithms belong here: Infra definitions are imported from `Infra`, Encoding definitions
are imported from `Encoding`, UTS #46 is imported from `UTS46`, and `URLPath`, `URLRecord`,
`URLRecord.Invariant`, sets, lookup tables, enums, writing grammars, parsers, and API setters
are compiled from `url.bs` into `URL.Generated`.
-/

namespace URL

@[expose] public section

/-! ## Non-Uniform Host Sum Type (`#host-representation`) -/

/-- Non-empty ASCII domain (`url.bs` `#concept-domain`). -/
structure Domain where
  val : Infra.ASCIIString
  nonEmpty : val.val ≠ ""

/-- Two domains are equal when their underlying ASCII strings are equal. -/
@[ext] theorem Domain.ext {left right : Domain} (sameVal : left.val = right.val) : left = right := by
  cases left; cases right; cases sameVal; rfl

instance : DecidableEq Domain := fun left right =>
  match decEq left.val right.val with
  | isTrue sameVal => isTrue (Domain.ext sameVal)
  | isFalse diffVal => isFalse (fun eqDomain => diffVal (congrArg Domain.val eqDomain))

instance : Bikeshed2Lean.ValueIdentity Domain where

instance : Repr Domain where
  reprPrec domain prec := reprPrec domain.val prec

instance : Coe Domain Infra.ASCIIString := ⟨Domain.val⟩

/-- Code-point list of a domain's ASCII string. -/
@[simp] def Domain.toList (domain : Domain) : List Char :=
  domain.val.toList

/-- Non-empty ASCII opaque host (`url.bs` `#opaque-host`). -/
structure OpaqueHost where
  val : Infra.ASCIIString
  nonEmpty : val.val ≠ ""

/-- Two opaque hosts are equal when their underlying ASCII strings are equal. -/
@[ext] theorem OpaqueHost.ext {left right : OpaqueHost} (sameVal : left.val = right.val) : left = right := by
  cases left; cases right; cases sameVal; rfl

instance : DecidableEq OpaqueHost := fun left right =>
  match decEq left.val right.val with
  | isTrue sameVal => isTrue (OpaqueHost.ext sameVal)
  | isFalse diffVal => isFalse (fun eqHost => diffVal (congrArg OpaqueHost.val eqHost))

instance : Bikeshed2Lean.ValueIdentity OpaqueHost where

instance : Repr OpaqueHost where
  reprPrec host prec := reprPrec host.val prec

instance : Coe OpaqueHost Infra.ASCIIString := ⟨OpaqueHost.val⟩

/-- Code-point list of an opaque host's ASCII string. -/
@[simp] def OpaqueHost.toList (host : OpaqueHost) : List Char :=
  host.val.toList

/-- Host representation (`url.bs` `#concept-host`). -/
inductive Host where
  | domain (value : Domain)
  | ipv4 (value : UInt32)
  | ipv6 (pieces : List UInt16)
  | opaque (value : OpaqueHost)
  | empty
  deriving DecidableEq, Repr, Inhabited

instance : Bikeshed2Lean.ValueIdentity Host where

instance : Coe Domain Host := ⟨Host.domain⟩
instance : Coe OpaqueHost Host := ⟨Host.opaque⟩
instance : Coe UInt32 Host := ⟨Host.ipv4⟩
instance : Coe (List UInt16) Host := ⟨Host.ipv6⟩

/-! ## External Spec Bridges (`QueryEncoder` & Pure-Lean UTS #46 `domainParserToASCII`) -/

/-- Pure computational interface for document query encoding (`percent-encode after encoding`),
    selecting the special-query vs. query percent-encode set via `isSpecial` and returning
    a proof-carrying `Infra.ASCIIString`. -/
structure QueryEncoder where
  encodeQuery : (isSpecial : Bool) → (query : String) → Infra.ASCIIString

/-- WHATWG URL `domain parser ToASCII` backed directly by the standalone pure-Lean
    Unicode 18.0.0 `UTS46.toASCII` specification:
    strict mode (`VerifyDnsLength = true`) yields a non-empty `Domain`;
    relaxed mode yields an `Infra.ASCIIString`. -/
def domainParserToASCII (domain : String) (beStrict : Bool) :
    Option (if beStrict then Domain else Infra.ASCIIString) :=
  match toASCIIResult : UTS46.toASCII domain beStrict with
  | none => none
  | some asciiStr =>
      let ascii : Infra.ASCIIString := ⟨asciiStr, UTS46.toASCII_returns_ascii domain beStrict asciiStr toASCIIResult⟩
      match beStrict, toASCIIResult with
      | true, toASCIIResult => some ⟨ascii, UTS46.strict_toASCII_returns_nonempty domain asciiStr toASCIIResult⟩
      | false, _ => some ascii

end

end URL
