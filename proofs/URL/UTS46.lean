import URL.Types
import URL.Infra
import URL.Spec.Generated

namespace URL

/-- Delimiters and invalid host code points rejected on strict UTS #46 domain inputs. -/
def isStrictDomainDelimiter (c : Char) : Bool :=
  isC0OrSpace c || c == '%' || c == '/' || c == '\\' || c == '?' ||
  c == '#' || c == '@' || c == ':' || c == '[' || c == ']'

theorem isStrictDomainDelimiter_false_props {c : Char}
    (h : isStrictDomainDelimiter c = false) :
    isC0OrSpace c = false ∧ c ≠ '%' ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' ∧
      c ≠ '#' ∧ c ≠ '@' ∧ c ≠ ':' ∧ c ≠ '[' ∧ c ≠ ']' := by
  simp only [isStrictDomainDelimiter, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Abstract UTS #46 `ToASCII` oracle parameterized by the properties assumed in
    the WHATWG URL host-writing and host-parsing equivalence proofs. -/
structure UTS46 where
  toASCII : ToASCIIFn
  strict_valid : ∀ (domain res : String),
    toASCII domain true = some res →
      res ≠ "" ∧ isASCIIString res = true ∧ ∀ c ∈ res.toList, isForbiddenDomainCP c = false
  strict_ascii_eq_lower : ∀ (domain res : String),
    isASCIIString domain = true → toASCII domain true = some res → res = asciiLowercase domain
  strict_implies_relaxed : ∀ (domain res : String),
    isASCIIString domain = false → toASCII domain true = some res → toASCII domain false = some res
  strict_ipv4 : ∀ (s : String),
    isValidIPv4String s = true → toASCII s true = some s
  strict_no_delimiters : ∀ (domain res : String),
    toASCII domain true = some res → ∀ c ∈ domain.toList, isStrictDomainDelimiter c = false
  leading_bom_ignored : ∀ (s : String),
    toASCII ("\uFEFF" ++ s) true = toASCII s true

/-- Abstract query encoder (`isSpecial -> raw -> encoded`), defaulting to UTF-8. -/
abbrev QueryEncoder := QueryEncodeFn

def utf8QueryEncoder : QueryEncoder :=
  fun isSpecial s =>
    utf8PercentEncodeString (if isSpecial then inSpecialQueryEncodeSet else inQueryEncodeSet) s

def domainParser_uts (uts : UTS46) (domain : String) (beStrict : Bool) : ParseOutcome String :=
  domainParser uts.toASCII domain beStrict

def hostParser_uts (uts : UTS46) (input : String) (isOpaque : Bool := false) : ParseOutcome Host :=
  hostParser uts.toASCII input isOpaque

def basicURLParserFull_uts (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) (urlOverride : Option URLRecord := none)
    (stateOverride : Option ParserState := none) (encodingIsUTF8 : Bool := true) :
    ParseOutcome URLRecord :=
  basicURLParserFull uts.toASCII enc input base urlOverride stateOverride encodingIsUTF8

def basicURLParser_uts (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) (encodingIsUTF8 : Bool := true) :
    ParseOutcome URLRecord :=
  basicURLParser uts.toASCII enc input base encodingIsUTF8

def urlParser_uts (uts : UTS46) (enc : QueryEncoder) (input : String)
    (base : Option URLRecord := none) : ParseOutcome URLRecord :=
  urlParser uts.toASCII enc input base

def applyURLSetter_uts (uts : UTS46) (enc : QueryEncoder) (u : URLRecord)
    (setter newVal : String) : Option URLRecord :=
  applyURLSetter uts.toASCII enc u setter newVal

end URL
