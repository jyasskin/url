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

@[ext] theorem Domain.ext {a b : Domain} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq Domain := fun a b =>
  match decEq a.val b.val with
  | isTrue h => isTrue (Domain.ext h)
  | isFalse h => isFalse (fun heq => h (congrArg Domain.val heq))

instance : Bikeshed2Lean.ValueIdentity Domain where

instance : Repr Domain where
  reprPrec d prec := reprPrec d.val prec

instance : Coe Domain Infra.ASCIIString := ⟨Domain.val⟩

@[simp] def Domain.toList (d : Domain) : List Char :=
  d.val.toList

/-- Non-empty ASCII opaque host (`url.bs` `#opaque-host`). -/
structure OpaqueHost where
  val : Infra.ASCIIString
  nonEmpty : val.val ≠ ""

@[ext] theorem OpaqueHost.ext {a b : OpaqueHost} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq OpaqueHost := fun a b =>
  match decEq a.val b.val with
  | isTrue h => isTrue (OpaqueHost.ext h)
  | isFalse h => isFalse (fun heq => h (congrArg OpaqueHost.val heq))

instance : Bikeshed2Lean.ValueIdentity OpaqueHost where

instance : Repr OpaqueHost where
  reprPrec h prec := reprPrec h.val prec

instance : Coe OpaqueHost Infra.ASCIIString := ⟨OpaqueHost.val⟩

@[simp] def OpaqueHost.toList (h : OpaqueHost) : List Char :=
  h.val.toList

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
    returning a proof-carrying `Infra.ASCIIString`. -/
structure QueryEncoder where
  encodeQuery : Bool → String → Infra.ASCIIString

/-- WHATWG URL `domain parser ToASCII` backed directly by the standalone pure-Lean
    Unicode 18.0.0 `UTS46.toASCII` specification:
    strict mode (`VerifyDnsLength = true`) yields a non-empty `Domain`;
    relaxed mode yields an `Infra.ASCIIString`. -/
def domainParserToASCII (domain : String) (beStrict : Bool) :
    Option (if beStrict then Domain else Infra.ASCIIString) :=
  match h : UTS46.toASCII domain beStrict with
  | none => none
  | some s =>
      let ascii : Infra.ASCIIString := ⟨s, UTS46.toASCII_isASCII domain beStrict s h⟩
      match beStrict, h with
      | true, h => some ⟨ascii, UTS46.strict_nonempty domain s h⟩
      | false, _ => some ascii

end

end URL
