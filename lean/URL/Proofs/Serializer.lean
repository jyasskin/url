module

public import URL.Spec

/-!
# ASCII Preservation Proofs for WHATWG Host & URL Serializers

Every serializer in `URL.Spec` returns `Infra.ASCIIString` by construction
(with zero `URLRecord.Invariant` or `Host.Invariant` preconditions required):
- `ipv4Serializer_isASCII`
- `ipv6Serializer_isASCII`
- `hostSerializer_isASCII`
- `urlPathSerializer_isASCII`
- `urlSerializer_isASCII`
-/

namespace URL.Proofs

open URL

@[expose] public section

theorem ipv4Serializer_isASCII (address : UInt32) :
    Infra.isASCIIString (ipv4Serializer address).val = true :=
  (ipv4Serializer address).valid

theorem ipv6Serializer_isASCII (pieces : List UInt16) :
    Infra.isASCIIString (ipv6Serializer pieces).val = true :=
  (ipv6Serializer pieces).valid

theorem hostSerializer_isASCII (h : Host) :
    Infra.isASCIIString (hostSerializer h).val = true :=
  (hostSerializer h).valid

theorem urlPathSerializer_isASCII (u : URLRecord) :
    Infra.isASCIIString (urlPathSerializer u).val = true :=
  (urlPathSerializer u).valid

theorem urlSerializer_isASCII (u : URLRecord) (excludeScheme excludeFragment : Bool) :
    Infra.isASCIIString (urlSerializer u excludeScheme excludeFragment).val = true :=
  (urlSerializer u excludeScheme excludeFragment).valid

end

end URL.Proofs
