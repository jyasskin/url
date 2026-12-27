module

public import URL.Spec

/-!
# ASCII Preservation Proofs for WHATWG Host & URL Serializers

Every serializer in `URL.Spec` returns `Infra.ASCIIString` by construction
(with zero `URLRecord.Invariant` or `Host.Invariant` preconditions required):
- `ipv4Serializer_returns_ascii`
- `ipv6Serializer_returns_ascii`
- `hostSerializer_returns_ascii`
- `urlPathSerializer_returns_ascii`
- `urlSerializer_returns_ascii`
-/

namespace URL.Proofs

open URL

@[expose] public section

theorem ipv4Serializer_returns_ascii (address : UInt32) :
    Infra.isASCIIString (ipv4Serializer address).val = true :=
  (ipv4Serializer address).valid

theorem ipv6Serializer_returns_ascii (pieces : List UInt16) :
    Infra.isASCIIString (ipv6Serializer pieces).val = true :=
  (ipv6Serializer pieces).valid

theorem hostSerializer_returns_ascii (h : Host) :
    Infra.isASCIIString (hostSerializer h).val = true :=
  (hostSerializer h).valid

theorem urlPathSerializer_returns_ascii (urlOrPath : Sum URLRecord URLPath) :
    Infra.isASCIIString (urlPathSerializer urlOrPath).val = true :=
  (urlPathSerializer urlOrPath).valid

theorem urlSerializer_returns_ascii (u : URLRecord) (excludeScheme excludeFragment : Bool) :
    Infra.isASCIIString (urlSerializer u excludeScheme excludeFragment).val = true :=
  (urlSerializer u excludeScheme excludeFragment).valid

end

end URL.Proofs
