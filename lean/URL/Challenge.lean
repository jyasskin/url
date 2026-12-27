module

public import URL.Spec

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `url.bs`.
-/

-- Challenge files intentionally carry `sorry` proof obligations checked by `lake comparator`;
-- silence only `warn.sorry` so package-level `warningAsError = true` still catches other warnings.
set_option warn.sorry false

namespace URL

public section

/--
Whenever the precondition of percent-encode after encoding holds, let result be the result of
running percent-encode after encoding; result is an ASCII string.

Compiled from `url.bs`:L725 (`#theorem-percent-encode-after-encoding-ascii`).
-/
public theorem stringPercentEncodeAfterEncoding_returns_ascii (encoding : Encoding.Encoding) (input : String) (percentEncodeSet : PercentEncodeSet) (precondition : Bikeshed2Lean.isIdentical (encoding) (Encoding.utf8) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.specialQuery) = true ∨ Bikeshed2Lean.isIdentical (percentEncodeSet) (PercentEncodeSet.formUrlencoded) = true) : let result := (stringPercentEncodeAfterEncoding encoding input percentEncodeSet precondition); Infra.isASCIIString result.val = true := by
  sorry

/--
For any input (a scalar value string), running the host parser with input and false succeeds
with no validation errors if and only if input is a valid host string.

Compiled from `url.bs`:L1729 (`#theorem-host-parser-grammar-equivalence`).
-/
public theorem hostParser_zero_errors_iff_validHostString (input : String) : ((∃ parsed, hostParser input false = ⟨some parsed, []⟩)) ↔ (ValidHostString input) := by
  sorry

/--
For any input (a valid host string), there exists a unique tree (a parse tree of a valid host
string) such that tree renders to input.

Compiled from `url.bs`:L1734 (`#theorem-valid-host-string-unique-parse-tree`).
-/
public theorem validHostString_has_unique_parse_tree (input : String) (inputValid : ValidHostString input) : ∃! (tree : ValidHostParseTree), tree.render = input := by
  sorry

/--
For any input (a scalar value string), running the host parser with input and true succeeds with
no validation errors if and only if input is the empty string or input is a valid opaque-host
string.

Compiled from `url.bs`:L1738 (`#theorem-opaque-host-parser-grammar-equivalence`).
-/
public theorem opaqueHostParser_zero_errors_iff_validOpaqueHostString (input : String) : ((∃ parsed, hostParser input true = ⟨some parsed, []⟩)) ↔ ((input = "") ∨ (ValidOpaqueHostString input)) := by
  sorry

/--
For any input (a valid opaque-host string), there exists a unique tree (a parse tree of a valid
opaque-host string) such that tree renders to input.

Compiled from `url.bs`:L1743 (`#theorem-valid-opaque-host-string-unique-parse-tree`).
-/
public theorem validOpaqueHostString_has_unique_parse_tree (input : String) (inputValid : ValidOpaqueHostString input) : ∃! (tree : ValidOpaqueHostParseTree), tree.render = input := by
  sorry

/--
For any input (a scalar value string), isOpaque (a boolean), and host (a host), if running the
host parser with input and isOpaque returns host (with or without validation errors), then: host
satisfies the invariants if isOpaque is false, then host is not an opaque host and host is not
an empty host if isOpaque is true, then host is not a domain and host is not an IPv4 address if
input is not the empty string, then host is not an empty host.

Compiled from `url.bs`:L1748 (`#theorem-host-parser-valid`).
-/
public theorem hostParser_produces_valid_hosts (input : String) (isOpaque : Bool) (host : Host) : ((∃ errors, hostParser input isOpaque = ⟨some host, errors⟩) → (Host.Invariant host) ∧ ((isOpaque = false → (Host.isOpaque host = false) ∧ (Host.isEmpty host = false))) ∧ ((isOpaque = true → (Host.isDomain host = false) ∧ (Host.isIpv4Address host = false))) ∧ ((input ≠ "" → Host.isEmpty host = false))) := by
  sorry

/--
For any input (an ASCII string), running the IPv4 parser with input succeeds with no validation
errors if and only if input is a valid IPv4-address string.

Compiled from `url.bs`:L1764 (`#theorem-ipv4-parser-grammar-equivalence`).
-/
public theorem ipv4Parser_zero_errors_iff_validIPv4AddressString (input : Infra.ASCIIString) : ((∃ parsed, ipv4Parser input = ⟨some parsed, []⟩)) ↔ (ValidIPv4AddressString input.val) := by
  sorry

/--
For any input (a valid IPv4-address string), there exists a unique tree (a parse tree of a valid
IPv4-address string) such that tree renders to input.

Compiled from `url.bs`:L1768 (`#theorem-valid-ipv4-address-string-unique-parse-tree`).
-/
public theorem validIPv4AddressString_has_unique_parse_tree (input : String) (inputValid : ValidIPv4AddressString input) : ∃! (tree : URL.ValidIPv4AddressParseTree), tree.render = input := by
  sorry

/--
For any input (a scalar value string), running the IPv6 parser with input succeeds with no
validation errors if and only if input is a valid IPv6-address string.

Compiled from `url.bs`:L1773 (`#theorem-ipv6-parser-grammar-equivalence`).
-/
public theorem ipv6Parser_zero_errors_iff_validIPv6AddressString (input : String) : ((∃ parsed, ipv6Parser input = ⟨some parsed, []⟩)) ↔ (ValidIPv6AddressString input) := by
  sorry

/--
For any input (a valid IPv6-address string), there exists a unique tree (a parse tree of a valid
IPv6-address string) such that tree renders to input.

Compiled from `url.bs`:L1778 (`#theorem-valid-ipv6-address-string-unique-parse-tree`).
-/
public theorem validIPv6AddressString_has_unique_parse_tree (input : String) (inputValid : ValidIPv6AddressString input) : ∃! (tree : URL.ValidIPv6AddressParseTree), tree.render = input := by
  sorry

/-- For any host (a host), the result of running the host serializer on host is an ASCII string.
Compiled from `url.bs`:L1814 (`#theorem-host-serializer-ascii`). -/
public theorem hostSerializer_returns_ascii (host : Host) : Infra.isASCIIString (hostSerializer host).val = true := by
  sorry

/--
For any address (an IPv4 address), the result of running the IPv4 serializer on address is an
ASCII string.

Compiled from `url.bs`:L1841 (`#theorem-ipv4-serializer-ascii`).
-/
public theorem ipv4Serializer_returns_ascii (address : UInt32) : Infra.isASCIIString (ipv4Serializer address).val = true := by
  sorry

/--
For any address (an IPv6 address), the result of running the IPv6 serializer on address is an
ASCII string.

Compiled from `url.bs`:L1891 (`#theorem-ipv6-serializer-ascii`).
-/
public theorem ipv6Serializer_returns_ascii (address : List UInt16) : Infra.isASCIIString (ipv6Serializer address).val = true := by
  sorry

/--
Whenever the preconditions of the basic URL parser hold, let result be the result of running the
basic URL parser; if result is special, then result does not have an opaque path.

Compiled from `url.bs`:L3672 (`#theorem-basic-url-parser-special-url-never-opaque`).
-/
public theorem basicURLParserWith_special_url_never_opaque (invariants : basicURLParserWith_Invariants) (input : String) (base : Option URLRecord) (encoding : Encoding.Encoding) (url : Option URLRecord) (stateOverride : Option URLParserState) (precondition1 : stateOverride = none ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.schemeStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.host) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.hostname) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.port) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.pathStart) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.query) = true ∨ Bikeshed2Lean.isIdentical (stateOverride) (some URLParserState.fragment) = true) (precondition2 : (stateOverride = none) → (url = none)) (baseValid : Option.elim base True URLRecord.Invariant) (urlValid : Option.elim url True URLRecord.Invariant) (entryStateValid : Option.elim stateOverride True (fun overrideState => basicURLParserWith_stateAssert base overrideState ({ encoding := encoding, url := url.getD ({} : URLRecord), buffer := "", atSignSeen := false, insideBrackets := false, passwordTokenSeen := false } : URLParserEnv))) : let result := (basicURLParserWith invariants input base encoding url stateOverride precondition1 precondition2 baseValid urlValid entryStateValid); (URLRecord.isSpecial result.env.url = true → URLRecord.opaquePath result.env.url = false) := by
  sorry

/--
For any encoding (an encoding), input (a scalar value string), base (null or a base URL), and
result (a URL) such that if base is non-null, then base satisfies the invariants, if running the
basic URL parser with input, base, encoding, url not passed, and state override not passed
returns result (with or without validation errors), then result satisfies the invariants.

Compiled from `url.bs`:L3674 (`#theorem-basic-url-parser-preserves-invariants`).
-/
public theorem basicURLParserWith_preserves_base_url_invariant (invariants : basicURLParserWith_Invariants) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord) (result : URLRecord) (precondition : Option.elim base True BaseURLInvariant) : ((∃ errors, Bikeshed2Lean.StateMachineResult.toParseOutcome (·.url) (basicURLParserWith invariants input base encoding none none (Or.inl rfl) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) (match base, precondition with | none, _ => trivial | some _, hv => hv.1) trivial trivial) = ⟨some result, errors⟩) → BaseURLInvariant result) := by
  sorry

/--
For any encoding (an encoding), input (a scalar value string), and base (null or a base URL)
such that if base is non-null, then base satisfies the representation invariants, running the
basic URL parser with input, base, encoding, url not passed, and state override not passed
succeeds with no validation errors if and only if input is a valid URL string relative to base.

Compiled from `url.bs`:L3676 (`#theorem-basic-url-parser-grammar-equivalence`).
-/
public theorem basicURLParserWith_zero_errors_iff_validURLString (invariants : basicURLParserWith_Invariants) (encoding : Encoding.Encoding) (input : String) (base : Option URLRecord) (precondition : Option.elim base True URLRecord.Invariant) : ((∃ parsed, Bikeshed2Lean.StateMachineResult.toParseOutcome (·.url) (basicURLParserWith invariants input base encoding none none (Or.inl rfl) (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)) precondition trivial trivial) = ⟨some parsed, []⟩)) ↔ (ValidURLString base input) := by
  sorry

/--
For any base (null or a base URL) and input (a valid URL string relative to base), there exists
a unique tree (a parse tree of a valid URL string relative to base) such that tree renders to
input.

Compiled from `url.bs`:L3678 (`#theorem-valid-url-string-unique-parse-tree`).
-/
public theorem validURLString_has_unique_parse_tree (base : Option URLRecord) (input : String) (inputValid : ValidURLString base input) : ∃! (tree : ValidURLParseTree base), tree.render = input := by
  sorry

/--
For any url (a URL), excludeScheme (a boolean), and excludeFragment (a boolean), the result of
running the URL serializer with url, excludeScheme, and excludeFragment is an ASCII string.

Compiled from `url.bs`:L3765 (`#theorem-url-serializer-ascii`).
-/
public theorem urlSerializer_returns_ascii (url : URLRecord) (excludeScheme : Bool) (excludeFragment : Bool) : Infra.isASCIIString (urlSerializer url excludeScheme excludeFragment).val = true := by
  sorry

/--
For any urlOrPath (a URL or a URL path), the result of running the URL path serializer on
urlOrPath is an ASCII string.

Compiled from `url.bs`:L3811 (`#theorem-url-path-serializer-ascii`).
-/
public theorem urlPathSerializer_returns_ascii (urlOrPath : Sum URLRecord URLPath) : Infra.isASCIIString (urlPathSerializer urlOrPath).val = true := by
  sorry

/-- All state-machine invariant assertions for `basicURLParserWith` are satisfiable.
Compiled from `url.bs`:L0 (`#concept-basic-url-parser`). -/
public theorem basicURLParserWith_state_assertions_hold : Nonempty basicURLParserWith_Invariants := by
  sorry

end

end URL
